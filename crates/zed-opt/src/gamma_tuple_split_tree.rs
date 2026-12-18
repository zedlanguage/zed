//! Nested `Gamma` tree analysis, constant/identical-arm `Gamma` collapse, and
//! `O(V + E)` use indexing for `gamma_tuple_split` (tuples & records).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_intern::SymId;
use zed_num::Int;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IdSpan, IntInterval, NodeId, NodeKind, PrimOp, Purity,
    RegionId, ValueId, ValueOrigin, ValueRepr, ZirModule, ZirType,
};

use crate::int_interval_prop::{prim_int_bounds, zir_int_closed_i128};

use super::MAX_GAMMA_TUPLE_SPLIT_ARITY;

/// Maximum nesting depth of `Gamma` trees scalarized atomically.
pub(super) const MAX_GAMMA_TREE_DEPTH: usize = 256;

#[derive(Clone)]
pub(super) struct TupleProjSite {
    pub(super) nid: NodeId,
    pub(super) out_vid: ValueId,
    pub(super) slot: usize,
}

#[derive(Clone, PartialEq, Eq)]
pub(super) enum AggShape {
    Tuple(Vec<ZirType>),
    Record(Vec<(SymId, ZirType)>),
}

impl AggShape {
    fn arity(&self) -> usize {
        match self {
            Self::Tuple(ts) => ts.len(),
            Self::Record(fs) => fs.len(),
        }
    }

    fn slot_ty(&self, k: usize) -> &ZirType {
        match self {
            Self::Tuple(ts) => &ts[k],
            Self::Record(fs) => &fs[k].1,
        }
    }
}

pub(super) enum BranchPlan {
    Make {
        br: RegionId,
        make_nid: NodeId,
        elems: Vec<ValueId>,
    },
    Nested {
        br: RegionId,
        child: GammaNodePlan,
    },
}

pub(super) struct GammaNodePlan {
    pub(super) gamma_nid: NodeId,
    pub(super) parent_rid: RegionId,
    pub(super) tup_out: ValueId,
    pub(super) branches: Vec<BranchPlan>,
    pub(super) elem_facts: Vec<EdgeFact>,
}

pub(super) struct SplitPlan {
    pub(super) root: GammaNodePlan,
    pub(super) projs: Vec<TupleProjSite>,
}

/// Precomputed `O(V + E)` value use counts and tuple/record projection sites.
pub(super) struct UseIndex {
    use_counts: Vec<usize>,
    tuples: Vec<(bool, Vec<TupleProjSite>)>,
}

impl UseIndex {
    pub(super) fn build(module: &ZirModule, preorder: &[RegionId], in_crypto: &[bool]) -> Self {
        let vlen = module.values.len();
        let mut use_counts = vec![0usize; vlen];
        let mut tuples: Vec<(bool, Vec<TupleProjSite>)> = vec![(false, Vec::new()); vlen];
        let is_agg: Vec<bool> = (0..vlen)
            .map(|i| {
                module
                    .edge_facts
                    .get(i)
                    .is_some_and(|ef| matches!(ef.ty, ZirType::Tuple(_) | ZirType::Record(_)))
            })
            .collect();

        for &rid in preorder {
            for reg in module.regions.get(rid).as_slice() {
                let crypto = in_crypto[rid.index()];
                for &v in &reg.results {
                    for c in use_counts.get_mut(v.index()).as_mut_slice() {
                        **c += 1;
                        tuples[v.index()].0 = true;
                    }
                }
                for &nid in &reg.nodes {
                    let ins = module.node_inputs(nid).unwrap_or(&[]);
                    for &v in ins {
                        for c in use_counts.get_mut(v.index()).as_mut_slice() {
                            **c += 1;
                        }
                        if !is_agg.get(v.index()).copied().unwrap_or(false) {
                            continue;
                        }
                        record_agg_use(module, crypto, nid, ins, v, &mut tuples[v.index()]);
                    }
                }
            }
        }
        Self { use_counts, tuples }
    }

    pub(super) fn use_count(&self, vid: ValueId) -> usize {
        self.use_counts.get(vid.index()).copied().unwrap_or(0)
    }

    pub(super) fn projs_for(&self, tup_out: ValueId, arity: usize) -> Option<&[TupleProjSite]> {
        let Some((false, projs)) = self.tuples.get(tup_out.index()) else {
            return None;
        };
        if projs.is_empty() || projs.iter().any(|p| p.slot >= arity) {
            return None;
        }
        Some(projs)
    }
}

fn record_agg_use(
    module: &ZirModule,
    crypto: bool,
    nid: NodeId,
    ins: &[ValueId],
    v: ValueId,
    entry: &mut (bool, Vec<TupleProjSite>),
) {
    let kind = module.nodes.get(nid).map(|n| n.kind);
    let outs = module.node_outputs(nid).unwrap_or(&[]);
    if crypto || ins.len() != 1 {
        entry.0 = true;
        return;
    }
    let &[out_vid] = outs else {
        entry.0 = true;
        return;
    };
    let slot = match (kind, module.edge_fact(v).map(|f| &f.ty)) {
        (Some(NodeKind::Prim(PrimOp::TupleGet(idx))), Some(ZirType::Tuple(_))) => {
            Some(idx as usize)
        }
        (Some(NodeKind::Prim(PrimOp::RecordGet(sym))), Some(ZirType::Record(fs))) => {
            fs.iter().position(|(k, _)| *k == sym)
        }
        _ => None,
    };
    if let Some(slot) = slot {
        entry.1.push(TupleProjSite { nid, out_vid, slot });
    } else {
        entry.0 = true;
    }
}

pub(super) const fn repr_conflict(a: ValueRepr, b: ValueRepr) -> bool {
    matches!(
        (a, b),
        (ValueRepr::HeapRc, ValueRepr::UnboxedScalar)
            | (ValueRepr::UnboxedScalar, ValueRepr::HeapRc)
    )
}

pub(super) fn val_repr(module: &ZirModule, vid: ValueId) -> ValueRepr {
    module
        .edge_fact(vid)
        .map_or(ValueRepr::Mixed, EdgeFact::value_repr)
}

pub(super) fn resolve_subst(subst: &[Option<ValueId>], mut v: ValueId) -> ValueId {
    while let Some(next) = subst.get(v.index()).copied().flatten() {
        v = next;
    }
    v
}

pub(super) fn elem_int_bounds(module: &ZirModule, vid: ValueId) -> Option<(i128, i128)> {
    zir_int_closed_i128(module, vid).or_else(|| {
        let Some(ValueOrigin::NodeOutput { node, index: 0 }) =
            module.values.get(vid).map(|v| v.origin)
        else {
            return None;
        };
        let Some(NodeKind::Prim(op)) = module
            .edge_fact(vid)
            .filter(|f| f.ty == ZirType::Int && f.purity == Purity::Pure)
            .and_then(|_| module.nodes.get(node))
            .map(|n| n.kind)
        else {
            return None;
        };
        module
            .node_inputs(node)
            .and_then(|ins| prim_int_bounds(module, op, ins))
    })
}

fn fact_int_bounds(fact: &EdgeFact) -> Option<(i128, i128)> {
    fact.domain
        .as_ref()
        .and_then(|d| d.interval.as_ref())
        .and_then(|iv| {
            iv.lo
                .as_ref()
                .and_then(Int::to_i128)
                .zip(iv.hi.as_ref().and_then(Int::to_i128))
        })
}

fn branch_slot_bounds(module: &ZirModule, bp: &BranchPlan, k: usize) -> Option<(i128, i128)> {
    match bp {
        BranchPlan::Make { elems, .. } => elem_int_bounds(module, elems[k]),
        BranchPlan::Nested { child, .. } => fact_int_bounds(&child.elem_facts[k]),
    }
}

fn branch_slot_repr(module: &ZirModule, bp: &BranchPlan, k: usize) -> ValueRepr {
    match bp {
        BranchPlan::Make { elems, .. } => val_repr(module, elems[k]),
        BranchPlan::Nested { child, .. } => child.elem_facts[k].value_repr(),
    }
}

pub(super) fn build_slot_fact(
    module: &ZirModule,
    ty: &ZirType,
    branches: &[BranchPlan],
    k: usize,
) -> EdgeFact {
    let base = EdgeFact::typed(ty.clone());
    if *ty != ZirType::Int {
        return base;
    }
    let hull = branches
        .iter()
        .try_fold((i128::MAX, i128::MIN), |(alo, ahi), bp| {
            let (lo, hi) = branch_slot_bounds(module, bp, k)?;
            Some((alo.min(lo), ahi.max(hi)))
        })
        .and_then(|(lo, hi)| i64::try_from(lo).ok().zip(i64::try_from(hi).ok()));
    match hull {
        Some((lo, hi)) => base.with_domain(DomainSummary::from_interval(IntInterval::closed(
            Int::from(lo),
            Int::from(hi),
        ))),
        None => base,
    }
}

fn pure_agg_gamma_out(module: &ZirModule, gamma_nid: NodeId) -> Option<(ValueId, AggShape)> {
    let &[tup_out] = module.node_outputs(gamma_nid)? else {
        return None;
    };
    let fact = module
        .edge_fact(tup_out)
        .filter(|f| f.purity == Purity::Pure)?;
    match &fact.ty {
        ZirType::Tuple(ts) => Some((tup_out, AggShape::Tuple(ts.clone()))),
        ZirType::Record(fs) => Some((tup_out, AggShape::Record(fs.clone()))),
        _ => None,
    }
}

fn key_atom_sym(module: &ZirModule, vid: ValueId) -> Option<SymId> {
    if let Some(ValueOrigin::NodeOutput { node, index: 0 }) =
        module.values.get(vid).map(|v| v.origin)
        && let Some(NodeKind::Const(cid)) = module.nodes.get(node).map(|n| n.kind)
        && let Some(ConstVal::Atom(sym)) = module.const_val(cid)
    {
        return Some(*sym);
    }
    match module.edge_fact(vid).map(|f| &f.ty) {
        Some(ZirType::Atom(Some(sym))) => Some(*sym),
        _ => None,
    }
}

fn extract_make_elems(
    module: &ZirModule,
    def_nid: NodeId,
    expected: &AggShape,
    subst: &[Option<ValueId>],
) -> Option<Vec<ValueId>> {
    let kind = module.nodes.get(def_nid).map(|n| n.kind)?;
    let ins = module.node_inputs(def_nid)?;
    match (kind, expected) {
        (NodeKind::Prim(PrimOp::TupleMake), AggShape::Tuple(ts)) if ins.len() == ts.len() => {
            Some(ins.iter().map(|&v| resolve_subst(subst, v)).collect())
        }
        (NodeKind::Prim(PrimOp::RecordMake), AggShape::Record(fs)) if ins.len() == fs.len() * 2 => {
            let mut slots: Vec<Option<ValueId>> = vec![None; fs.len()];
            for pair in ins.as_chunks::<2>().0 {
                let sym = key_atom_sym(module, pair[0])?;
                let pos = fs.iter().position(|(k, _)| *k == sym)?;
                if slots[pos].is_some() {
                    return None;
                }
                slots[pos] = Some(resolve_subst(subst, pair[1]));
            }
            slots.into_iter().collect()
        }
        _ => None,
    }
}

fn collect_branch_plans(
    module: &ZirModule,
    brs: &[RegionId],
    expected: &AggShape,
    depth: usize,
    in_crypto: &[bool],
    uses: &UseIndex,
    subst: &[Option<ValueId>],
) -> Option<Vec<BranchPlan>> {
    let mut plans = Vec::with_capacity(brs.len());
    for &br in brs {
        if in_crypto.get(br.index()).copied().unwrap_or(true) {
            return None;
        }
        let Some(&[br_res]) = module.regions.get(br).map(|r| r.results.as_slice()) else {
            return None;
        };
        let Some(ValueOrigin::NodeOutput {
            node: def_nid,
            index: 0,
        }) = module
            .values
            .get(br_res)
            .filter(|d| d.region == br && uses.use_count(br_res) == 1)
            .map(|d| d.origin)
        else {
            return None;
        };
        if let Some(elems) = extract_make_elems(module, def_nid, expected, subst) {
            plans.push(BranchPlan::Make {
                br,
                make_nid: def_nid,
                elems,
            });
        } else if let Some(NodeKind::Gamma { branches }) = module.nodes.get(def_nid).map(|n| n.kind)
        {
            let (child_out, child_shape) = pure_agg_gamma_out(module, def_nid)?;
            if child_shape != *expected {
                return None;
            }
            let child = analyze_gamma_node(
                module,
                br,
                def_nid,
                branches,
                child_out,
                expected,
                depth + 1,
                in_crypto,
                uses,
                subst,
            )?;
            plans.push(BranchPlan::Nested { br, child });
        } else {
            return None;
        }
    }
    Some(plans)
}

#[expect(
    clippy::too_many_arguments,
    reason = "recursive gamma tree analysis threads immutable context without cloning"
)]
fn analyze_gamma_node(
    module: &ZirModule,
    parent_rid: RegionId,
    gamma_nid: NodeId,
    branches: IdSpan,
    tup_out: ValueId,
    expected: &AggShape,
    depth: usize,
    in_crypto: &[bool],
    uses: &UseIndex,
    subst: &[Option<ValueId>],
) -> Option<GammaNodePlan> {
    if depth > MAX_GAMMA_TREE_DEPTH || in_crypto.get(parent_rid.index()).copied().unwrap_or(true) {
        return None;
    }
    let brs = module
        .gamma_branches(branches)
        .filter(|b| !b.is_empty())?
        .to_vec();
    let branch_plans = collect_branch_plans(module, &brs, expected, depth, in_crypto, uses, subst)?;
    let elem_facts: Vec<EdgeFact> = (0..expected.arity())
        .map(|k| build_slot_fact(module, expected.slot_ty(k), &branch_plans, k))
        .collect();
    for (k, ef) in elem_facts.iter().enumerate() {
        let out_r = ef.value_repr();
        if branch_plans
            .iter()
            .any(|bp| repr_conflict(out_r, branch_slot_repr(module, bp, k)))
        {
            return None;
        }
    }
    Some(GammaNodePlan {
        gamma_nid,
        parent_rid,
        tup_out,
        branches: branch_plans,
        elem_facts,
    })
}

pub(super) fn analyze_gamma_tuple(
    module: &ZirModule,
    parent_rid: RegionId,
    gamma_nid: NodeId,
    in_crypto: &[bool],
    uses: &UseIndex,
    subst: &[Option<ValueId>],
) -> Option<SplitPlan> {
    let Some(NodeKind::Gamma { branches }) = module.nodes.get(gamma_nid).map(|n| n.kind) else {
        return None;
    };
    let (tup_out, expected) = pure_agg_gamma_out(module, gamma_nid)?;
    let arity = expected.arity();
    if arity == 0 || arity > MAX_GAMMA_TUPLE_SPLIT_ARITY {
        return None;
    }
    let projs = uses.projs_for(tup_out, arity)?.to_vec();
    let root = analyze_gamma_node(
        module, parent_rid, gamma_nid, branches, tup_out, &expected, 0, in_crypto, uses, subst,
    )?;
    if projs.iter().any(|p| {
        repr_conflict(
            root.elem_facts[p.slot].value_repr(),
            val_repr(module, p.out_vid),
        )
    }) {
        return None;
    }
    Some(SplitPlan { root, projs })
}

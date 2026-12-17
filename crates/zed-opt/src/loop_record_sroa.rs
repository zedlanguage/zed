//! General loop-result and branch-result `RecordMake` / `RecordGet` Scalar
//! Replacement of Aggregates (SROA) pass (`O(V + E)` per bounded pass).
//!
//! Performs direct `RecordMake`/`RecordGet` SROA and `Gamma`-result record
//! scalarization (`1..=MAX_RECORD_SROA_FIELDS`), skipping `@cryptosafe` regions.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_num::Int;
use zed_zir::{
    ConstId, ConstVal, DomainSummary, EdgeFact, IdSpan, IntInterval, NodeId, NodeKind, PrimOp,
    Purity, RegionId, ValueId, ValueOrigin, ValueRepr, ZirError, ZirModule, ZirType,
    validate_module,
};

use crate::int_interval_prop::{prim_int_bounds, zir_int_closed_i128};
use crate::theta_unpack_state::extract_const_atom;
use crate::wave_o8_util::{
    alloc_value, compute_region_preorder_and_crypto, push_child_regions, push_value_pool,
    rewrite_uses_in_region_tree, rewrite_uses_map_in_region_tree,
};

/// Maximum number of live projected record fields scalarized across a `Gamma`.
pub const MAX_RECORD_SROA_FIELDS: usize = 16;
const MAX_SROA_PASSES: usize = 4;

/// Summary counters returned by [`sroa_loop_records`] and
/// [`sroa_loop_records_validated`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LoopRecordSroaReport {
    /// Number of `PrimOp::RecordGet` projections folded to direct field values.
    pub record_gets_folded: usize,
    /// Number of dead `PrimOp::RecordMake` allocations eliminated.
    pub record_makes_eliminated: usize,
    /// Number of `NodeKind::Gamma` record joins scalarized into direct outputs.
    pub gammas_split: usize,
}

impl LoopRecordSroaReport {
    /// Returns `true` iff any rewrite was applied.
    #[must_use]
    pub const fn changed(self) -> bool {
        self.record_gets_folded > 0 || self.record_makes_eliminated > 0 || self.gammas_split > 0
    }
}

struct GammaRecordPlan {
    gamma_nid: NodeId,
    rec_out: ValueId,
    branches: Vec<RegionId>,
    make_nids: Vec<NodeId>,
    br_elems: Vec<Vec<ValueId>>,
    elem_facts: Vec<EdgeFact>,
    projs: Vec<(RegionId, NodeId, ValueId, usize)>,
}

/// Validates `module`, runs [`sroa_loop_records_validated`], and re-validates
/// when any rewrite occurred.
///
/// # Errors
/// Returns [`ZirError`] if input or output ZIR fails structural validation.
pub fn sroa_loop_records(module: &mut ZirModule) -> Result<LoopRecordSroaReport, ZirError> {
    validate_module(module)?;
    let report = sroa_loop_records_validated(module);
    if report.changed() {
        validate_module(module)?;
    }
    Ok(report)
}

/// Runs general `RecordMake` / `RecordGet` and `Gamma`-record SROA on an
/// already-validated [`ZirModule`].
pub fn sroa_loop_records_validated(module: &mut ZirModule) -> LoopRecordSroaReport {
    let mut report = LoopRecordSroaReport::default();
    let mut unit_cid: Option<ConstId> = None;
    for _ in 0..MAX_SROA_PASSES {
        let before = report;
        let (preorder, in_crypto) = compute_region_preorder_and_crypto(module);
        for &rid in &preorder {
            if in_crypto[rid.index()] {
                continue;
            }
            sroa_direct_record_makes_in_region(module, rid, &in_crypto, &mut unit_cid, &mut report);
            let nodes = module
                .regions
                .get(rid)
                .map_or_else(Vec::new, |r| r.nodes.clone());
            for nid in nodes {
                if let Some(NodeKind::Gamma { branches }) = module.nodes.get(nid).map(|n| n.kind)
                    && let Some(plan) = analyze_gamma_record(module, rid, nid, branches, &in_crypto)
                {
                    let cid = *unit_cid.get_or_insert_with(|| module.consts.push(ConstVal::Unit));
                    apply_gamma_record_sroa(module, rid, plan, cid, &mut report);
                }
            }
        }
        if report == before {
            break;
        }
    }
    if report.changed() {
        module.ddg_ranks.clear();
    }
    report
}

const fn repr_conflict(a: ValueRepr, b: ValueRepr) -> bool {
    matches!(
        (a, b),
        (ValueRepr::HeapRc, ValueRepr::UnboxedScalar)
            | (ValueRepr::UnboxedScalar, ValueRepr::HeapRc)
    )
}

fn val_repr(module: &ZirModule, vid: ValueId) -> ValueRepr {
    module
        .edge_fact(vid)
        .map_or(ValueRepr::Mixed, EdgeFact::value_repr)
}

fn parse_record_make_fields(module: &ZirModule, make_nid: NodeId) -> Option<Vec<(SymId, ValueId)>> {
    let ins = module.node_inputs(make_nid)?;
    if !ins.len().is_multiple_of(2) {
        return None;
    }
    let mut fields = Vec::with_capacity(ins.len() / 2);
    let mut seen = FastHashSet::default();
    for pair in ins.as_chunks::<2>().0 {
        let sym = extract_const_atom(module, pair[0])?;
        if !seen.insert(sym) {
            return None;
        }
        fields.push((sym, pair[1]));
    }
    Some(fields)
}

fn lookup_field(fields: &[(SymId, ValueId)], sym: SymId) -> Option<ValueId> {
    fields.iter().find(|&&(k, _)| k == sym).map(|&(_, v)| v)
}

type DirectMakeMap = FastHashMap<ValueId, (NodeId, Vec<(SymId, ValueId)>)>;

fn scan_direct_record_uses(
    module: &ZirModule,
    parent_rid: RegionId,
    in_crypto: &[bool],
    makes: &DirectMakeMap,
) -> (Vec<(NodeId, ValueId, ValueId)>, FastHashSet<ValueId>) {
    let mut foldable = Vec::new();
    let mut escaping = FastHashSet::default();
    let mut stack = vec![(parent_rid, false)];
    while let Some((rid, _)) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &rv in &reg.results {
            if makes.contains_key(&rv) {
                escaping.insert(rv);
            }
        }
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            let ins = module.node_inputs(nid).unwrap_or(&[]);
            if !in_crypto[rid.index()]
                && let &[rec_val] = ins
                && let Some((_, fields)) = makes.get(&rec_val)
                && let NodeKind::Prim(PrimOp::RecordGet(sym)) = node.kind
                && let Some(&[out_vid]) = module.node_outputs(nid)
                && let Some(field_val) = lookup_field(fields, sym)
                && !repr_conflict(val_repr(module, field_val), val_repr(module, out_vid))
            {
                foldable.push((nid, out_vid, field_val));
            } else {
                for &v in ins {
                    if makes.contains_key(&v) {
                        escaping.insert(v);
                    }
                }
            }
            push_child_regions(module, node.kind, false, &mut stack);
        }
    }
    (foldable, escaping)
}

fn sroa_direct_record_makes_in_region(
    module: &mut ZirModule,
    parent_rid: RegionId,
    in_crypto: &[bool],
    unit_cid: &mut Option<ConstId>,
    report: &mut LoopRecordSroaReport,
) {
    let mut makes: DirectMakeMap = FastHashMap::default();
    let mut make_order = Vec::new();
    let nodes = module
        .regions
        .get(parent_rid)
        .map_or_else(Vec::new, |r| r.nodes.clone());
    for nid in nodes {
        if module.nodes.get(nid).map(|n| n.kind) == Some(NodeKind::Prim(PrimOp::RecordMake))
            && let Some(&[rec_val]) = module.node_outputs(nid)
            && let Some(fields) = parse_record_make_fields(module, nid)
        {
            makes.insert(rec_val, (nid, fields));
            make_order.push((nid, rec_val));
        }
    }
    let (foldable, escaping) = if makes.is_empty() {
        return;
    } else {
        scan_direct_record_uses(module, parent_rid, in_crypto, &makes)
    };
    let mut repl: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    for (nid, out_vid, field_val) in foldable {
        let cid = *unit_cid.get_or_insert_with(|| module.consts.push(ConstVal::Unit));
        neutralize_dead_node(module, nid, cid);
        repl.insert(out_vid, field_val);
        report.record_gets_folded += 1;
    }
    if !repl.is_empty() {
        let flat: FastHashMap<ValueId, ValueId> = repl
            .keys()
            .map(|&k| {
                let mut c = k;
                while let Some(&nv) = repl.get(&c) {
                    c = nv;
                }
                (k, c)
            })
            .collect();
        rewrite_uses_map_in_region_tree(module, parent_rid, &flat);
    }
    for (make_nid, rec_val) in make_order {
        if !escaping.contains(&rec_val) {
            let cid = *unit_cid.get_or_insert_with(|| module.consts.push(ConstVal::Unit));
            neutralize_dead_node(module, make_nid, cid);
            report.record_makes_eliminated += 1;
        }
    }
}

pub(crate) fn count_uses_in_subtree(module: &ZirModule, root: RegionId, needle: ValueId) -> usize {
    let (mut count, mut stack) = (0usize, vec![(root, false)]);
    while let Some((rid, _)) = stack.pop() {
        if let Some(reg) = module.regions.get(rid) {
            count += reg.results.iter().filter(|&&v| v == needle).count();
            for &nid in &reg.nodes {
                count += module
                    .node_inputs(nid)
                    .unwrap_or(&[])
                    .iter()
                    .filter(|&&v| v == needle)
                    .count();
                if let Some(node) = module.nodes.get(nid) {
                    push_child_regions(module, node.kind, false, &mut stack);
                }
            }
        }
    }
    count
}

type GammaConsumers = (Vec<SymId>, Vec<(RegionId, NodeId, ValueId, usize)>);

fn collect_gamma_record_consumers(
    module: &ZirModule,
    root: RegionId,
    rec_out: ValueId,
    in_crypto: &[bool],
) -> Option<GammaConsumers> {
    let (mut live_syms, mut projs, mut stack) = (Vec::new(), Vec::new(), vec![(root, false)]);
    while let Some((rid, _)) = stack.pop() {
        let reg = module.regions.get(rid)?;
        if reg.results.contains(&rec_out) {
            return None;
        }
        for &nid in &reg.nodes {
            let node = module.nodes.get(nid)?;
            let ins = module.node_inputs(nid).unwrap_or(&[]);
            if ins.contains(&rec_out) {
                if in_crypto[rid.index()] || ins != [rec_out] {
                    return None;
                }
                let (NodeKind::Prim(PrimOp::RecordGet(sym)), &[out_vid]) =
                    (node.kind, module.node_outputs(nid).unwrap_or(&[]))
                else {
                    return None;
                };
                let slot = match live_syms.iter().position(|&s| s == sym) {
                    Some(idx) => idx,
                    None if live_syms.len() < MAX_RECORD_SROA_FIELDS => {
                        live_syms.push(sym);
                        live_syms.len() - 1
                    }
                    None => return None,
                };
                projs.push((rid, nid, out_vid, slot));
            }
            push_child_regions(module, node.kind, false, &mut stack);
        }
    }
    (!projs.is_empty()).then_some((live_syms, projs))
}

fn collect_branch_records(
    module: &ZirModule,
    brs: &[RegionId],
    live_syms: &[SymId],
) -> Option<(Vec<NodeId>, Vec<Vec<ValueId>>)> {
    let mut make_nids = Vec::with_capacity(brs.len());
    let mut br_elems = Vec::with_capacity(brs.len());
    for &br in brs {
        let &[br_res] = module.regions.get(br)?.results.as_slice() else {
            return None;
        };
        let def = module.values.get(br_res)?;
        let ValueOrigin::NodeOutput {
            node: make_nid,
            index: 0,
        } = def.origin
        else {
            return None;
        };
        if def.region != br
            || module.nodes.get(make_nid)?.kind != NodeKind::Prim(PrimOp::RecordMake)
            || count_uses_in_subtree(module, br, br_res) != 1
        {
            return None;
        }
        let fields = parse_record_make_fields(module, make_nid)?;
        let elems = live_syms
            .iter()
            .map(|&sym| lookup_field(&fields, sym))
            .collect::<Option<Vec<_>>>()?;
        make_nids.push(make_nid);
        br_elems.push(elems);
    }
    Some((make_nids, br_elems))
}

fn elem_int_bounds(module: &ZirModule, vid: ValueId) -> Option<(i128, i128)> {
    zir_int_closed_i128(module, vid).or_else(|| {
        let fact = module.edge_fact(vid)?;
        let ValueOrigin::NodeOutput { node, index: 0 } = module.values.get(vid)?.origin else {
            return None;
        };
        match module.nodes.get(node)?.kind {
            NodeKind::Prim(op) if fact.ty == ZirType::Int && fact.purity == Purity::Pure => {
                prim_int_bounds(module, op, module.node_inputs(node)?)
            }
            _ => None,
        }
    })
}

fn build_slot_fact(module: &ZirModule, br_elems: &[Vec<ValueId>], slot: usize) -> EdgeFact {
    let first_ty = module
        .edge_fact(br_elems[0][slot])
        .map_or(ZirType::Unknown, |f| f.ty.clone());
    let common_ty = if br_elems[1..]
        .iter()
        .all(|es| module.edge_fact(es[slot]).is_some_and(|f| f.ty == first_ty))
    {
        first_ty
    } else {
        ZirType::Unknown
    };
    let base = EdgeFact::typed(common_ty.clone());
    if common_ty != ZirType::Int {
        return base;
    }
    let hull = br_elems
        .iter()
        .try_fold((i128::MAX, i128::MIN), |(alo, ahi), elems| {
            let (lo, hi) = elem_int_bounds(module, elems[slot])?;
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

fn analyze_gamma_record(
    module: &ZirModule,
    parent_rid: RegionId,
    gamma_nid: NodeId,
    branches: IdSpan,
    in_crypto: &[bool],
) -> Option<GammaRecordPlan> {
    let &[rec_out] = module.node_outputs(gamma_nid)? else {
        return None;
    };
    if module.edge_fact(rec_out)?.purity != Purity::Pure {
        return None;
    }
    let brs = module
        .gamma_branches(branches)
        .filter(|b| !b.is_empty())?
        .to_vec();
    let (live_syms, projs) =
        collect_gamma_record_consumers(module, parent_rid, rec_out, in_crypto)?;
    let (make_nids, br_elems) = collect_branch_records(module, &brs, &live_syms)?;
    let elem_facts: Vec<EdgeFact> = (0..live_syms.len())
        .map(|slot| build_slot_fact(module, &br_elems, slot))
        .collect();
    for (slot, ef) in elem_facts.iter().enumerate() {
        if br_elems
            .iter()
            .any(|es| repr_conflict(ef.value_repr(), val_repr(module, es[slot])))
        {
            return None;
        }
    }
    if projs.iter().any(|&(_, _, out_vid, slot)| {
        repr_conflict(elem_facts[slot].value_repr(), val_repr(module, out_vid))
    }) {
        return None;
    }
    Some(GammaRecordPlan {
        gamma_nid,
        rec_out,
        branches: brs,
        make_nids,
        br_elems,
        elem_facts,
        projs,
    })
}

fn set_edge_fact(module: &mut ZirModule, vid: ValueId, fact: EdgeFact) {
    if let Some(ef) = module.edge_facts.get_mut(vid.index()) {
        *ef = fact;
    }
}

fn neutralize_dead_node(module: &mut ZirModule, nid: NodeId, unit_cid: ConstId) {
    let outs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
    if let Some(node) = module.nodes.get_mut(nid) {
        node.kind = NodeKind::Const(unit_cid);
        node.inputs = IdSpan::new(0, 0);
    }
    for vid in outs {
        set_edge_fact(module, vid, EdgeFact::typed(ZirType::Unit));
    }
}

fn apply_gamma_record_sroa(
    module: &mut ZirModule,
    parent_rid: RegionId,
    plan: GammaRecordPlan,
    unit_cid: ConstId,
    report: &mut LoopRecordSroaReport,
) {
    let mut new_outs = Vec::with_capacity(plan.elem_facts.len());
    for (k, fact) in plan.elem_facts.into_iter().enumerate() {
        if k == 0 {
            set_edge_fact(module, plan.rec_out, fact);
            new_outs.push(plan.rec_out);
        } else {
            let origin = ValueOrigin::NodeOutput {
                node: plan.gamma_nid,
                index: u32::try_from(k).unwrap_or(u32::MAX),
            };
            new_outs.push(alloc_value(module, parent_rid, origin, fact));
        }
    }
    let out_span = push_value_pool(module, &new_outs);
    if let Some(gnode) = module.nodes.get_mut(plan.gamma_nid) {
        gnode.outputs = out_span;
    }
    for ((&br, make_nid), elems) in plan.branches.iter().zip(plan.make_nids).zip(plan.br_elems) {
        if let Some(breg) = module.regions.get_mut(br) {
            breg.results = elems;
        }
        neutralize_dead_node(module, make_nid, unit_cid);
    }
    for &(rid, nid, out_vid, slot) in &plan.projs {
        neutralize_dead_node(module, nid, unit_cid);
        rewrite_uses_in_region_tree(module, rid, out_vid, new_outs[slot]);
    }
    report.gammas_split += 1;
    report.record_makes_eliminated += plan.branches.len();
    report.record_gets_folded += plan.projs.len();
}

#[cfg(test)]
#[path = "loop_record_sroa_tests.rs"]
mod tests;

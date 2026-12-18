//! Shared iterative `O(V + E)` RVSDG region, `@cryptosafe`, and value-rewrite
//! helpers for Wave O8 passes (`gamma_refine` and `theta_licm`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_num::Int;
use zed_zir::{
    DomainSummary, EdgeFact, IdSpan, NodeKind, PrimOp, RegionId, ValueDef, ValueId, ValueOrigin,
    ZirModule,
};

/// Computes an iterative DFS region preorder and per-region `@cryptosafe` flag.
pub(crate) fn compute_region_preorder_and_crypto(module: &ZirModule) -> (Vec<RegionId>, Vec<bool>) {
    let r_len = module.regions.len();
    let mut in_crypto = vec![false; r_len];
    let mut preorder = Vec::with_capacity(r_len);
    let mut stack: Vec<(RegionId, bool)> = Vec::new();
    for (fid, func) in module.funcs.iter_enumerated() {
        stack.push((func.body, module.is_cryptosafe_func(fid)));
    }
    while let Some((rid, crypto)) = stack.pop() {
        for reg in module.regions.get(rid).as_slice() {
            in_crypto[rid.index()] = crypto;
            preorder.push(rid);
            for &nid in &reg.nodes {
                for node in module.nodes.get(nid).as_slice() {
                    push_child_regions(module, node.kind, crypto, &mut stack);
                }
            }
        }
    }
    (preorder, in_crypto)
}

/// Pushes all child regions of `kind` onto `stack` with inherited `@cryptosafe` flag.
pub(crate) fn push_child_regions(
    module: &ZirModule,
    kind: NodeKind,
    crypto: bool,
    stack: &mut Vec<(RegionId, bool)>,
) {
    match kind {
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push((body, crypto)),
        NodeKind::Gamma { branches }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                stack.push((br, crypto));
            }
        }
        NodeKind::ParBool {
            full_scan,
            branches,
            ..
        } => {
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                stack.push((br, crypto || full_scan));
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            stack.push((body, crypto));
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                stack.push((arm.handler, crypto));
            }
            if let Some(def) = default_arm {
                stack.push((def, crypto));
            }
        }
        NodeKind::Const(_)
        | NodeKind::Prim(_)
        | NodeKind::Apply { .. }
        | NodeKind::PortCall { .. }
        | NodeKind::LoadParam { .. }
        | NodeKind::Return => {}
    }
}

/// Collects all [`ValueId`]s used as a node input or region result in `root`'s subtree (`O(N)`).
pub(crate) fn collect_used_values_in_region_tree(
    module: &ZirModule,
    root: RegionId,
) -> FastHashSet<ValueId> {
    let mut used = FastHashSet::default();
    let mut stack = vec![(root, false)];
    while let Some((rid, _)) = stack.pop() {
        for reg in module.regions.get(rid).as_slice() {
            used.extend(reg.results.iter().copied());
            for &nid in &reg.nodes {
                used.extend(module.node_inputs(nid).unwrap_or(&[]).iter().copied());
                for node in module.nodes.get(nid).as_slice() {
                    push_child_regions(module, node.kind, false, &mut stack);
                }
            }
        }
    }
    used
}

/// Rewrites every use of keys in `repl` to their mapped values in `root`'s subtree (`O(N)`).
pub(crate) fn rewrite_uses_map_in_region_tree(
    module: &mut ZirModule,
    root: RegionId,
    repl: &FastHashMap<ValueId, ValueId>,
) {
    let mut stack = vec![(root, false)];
    while let Some((rid, _)) = stack.pop() {
        let mut nodes = Vec::new();
        for r in module.regions.get_mut(rid).as_mut_slice() {
            for rv in &mut r.results {
                if let Some(&to) = repl.get(rv) {
                    *rv = to;
                }
            }
            nodes = r.nodes.clone();
        }
        for nid in nodes {
            for &node in module.nodes.get(nid).as_slice() {
                for range in node
                    .inputs
                    .checked_range(module.value_pool.len())
                    .as_slice()
                {
                    for slot in &mut module.value_pool[range.clone()] {
                        if let Some(&to) = repl.get(slot) {
                            *slot = to;
                        }
                    }
                }
                push_child_regions(module, node.kind, false, &mut stack);
            }
        }
    }
}

/// Returns `true` if `needle` is used as a node input or region result in `root`'s subtree.
pub(crate) fn value_used_in_region_tree(
    module: &ZirModule,
    root: RegionId,
    needle: ValueId,
) -> bool {
    let mut stack = vec![(root, false)];
    while let Some((rid, _)) = stack.pop() {
        for reg in module.regions.get(rid).as_slice() {
            if reg.results.contains(&needle) {
                return true;
            }
            for &nid in &reg.nodes {
                if module.node_inputs(nid).unwrap_or(&[]).contains(&needle) {
                    return true;
                }
                for node in module.nodes.get(nid).as_slice() {
                    push_child_regions(module, node.kind, false, &mut stack);
                }
            }
        }
    }
    false
}

/// Rewrites every use of `from` to `to` in `root` and all nested child regions.
pub(crate) fn rewrite_uses_in_region_tree(
    module: &mut ZirModule,
    root: RegionId,
    from: ValueId,
    to: ValueId,
) {
    let mut stack = vec![(root, false)];
    while let Some((rid, _)) = stack.pop() {
        let mut nodes = Vec::new();
        for r in module.regions.get_mut(rid).as_mut_slice() {
            for rv in &mut r.results {
                if *rv == from {
                    *rv = to;
                }
            }
            nodes = r.nodes.clone();
        }
        for nid in nodes {
            for &node in module.nodes.get(nid).as_slice() {
                for range in node
                    .inputs
                    .checked_range(module.value_pool.len())
                    .as_slice()
                {
                    for slot in &mut module.value_pool[range.clone()] {
                        if *slot == from {
                            *slot = to;
                        }
                    }
                }
                push_child_regions(module, node.kind, false, &mut stack);
            }
        }
    }
}

/// Appends `vals` to `module.value_pool` and returns its [`IdSpan`].
pub(crate) fn push_value_pool(module: &mut ZirModule, vals: &[ValueId]) -> IdSpan {
    let start = u32::try_from(module.value_pool.len()).unwrap_or(u32::MAX);
    let len = u32::try_from(vals.len()).unwrap_or(u32::MAX);
    module.value_pool.extend_from_slice(vals);
    IdSpan::new(start, len)
}

/// Allocates a new [`ValueId`] in `module` with matching `edge_facts` entry.
pub(crate) fn alloc_value(
    module: &mut ZirModule,
    region: RegionId,
    origin: ValueOrigin,
    fact: EdgeFact,
) -> ValueId {
    let vid = module.values.push(ValueDef {
        region,
        origin,
        name: None,
    });
    module.edge_facts.push(fact);
    vid
}

fn closed_interval_i128(dom: &DomainSummary) -> Option<(i128, i128)> {
    let iv = dom.interval.as_ref()?;
    let lo = iv.lo.as_ref().and_then(Int::to_i128);
    let hi = iv.hi.as_ref().and_then(Int::to_i128);
    lo.zip(hi)
}

/// Extracts an exact singleton `i128` value from a non-bottom [`DomainSummary`].
pub(crate) fn domain_singleton(dom: &DomainSummary) -> Option<i128> {
    if dom.is_bottom {
        return None;
    }
    if let Some(cong) = &dom.congruence
        && cong.modulus.is_zero()
    {
        return cong.rem.to_i128();
    }
    if let Some(vals) = &dom.finite_set
        && vals.len() == 1
    {
        return vals[0].to_i128();
    }
    let (lo, hi) = closed_interval_i128(dom)?;
    (lo == hi).then_some(lo)
}

/// Extracts closed `(lo, hi)` `i128` bounds from a value's [`DomainSummary`].
pub(crate) fn domain_i128_bounds_of(module: &ZirModule, vid: ValueId) -> Option<(i128, i128)> {
    let dom: &DomainSummary = module.edge_fact(vid)?.domain.as_ref()?;
    if let Some(k) = domain_singleton(dom) {
        return Some((k, k));
    }
    let (lo, hi) = closed_interval_i128(dom)?;
    (lo <= hi).then_some((lo, hi))
}

/// Returns optional `(lo, hi)` `i128` interval bounds for `vid`, including known `ArrayLen`.
pub(crate) fn value_i128_interval(
    module: &ZirModule,
    vid: ValueId,
    array_lens: &[Option<i128>],
) -> Option<(Option<i128>, Option<i128>)> {
    if let Some(ValueOrigin::NodeOutput { node: nid, .. }) =
        module.values.get(vid).map(|d| d.origin)
        && let Some(NodeKind::Prim(PrimOp::ArrayLen)) = module.nodes.get(nid).map(|n| n.kind)
        && let Some(&arr) = module.node_inputs(nid).unwrap_or(&[]).first()
        && let Some(len) = array_lens.get(arr.index()).copied().flatten()
    {
        return Some((Some(len), Some(len)));
    }
    let iv = module.edge_fact(vid)?.domain.as_ref()?.interval.as_ref()?;
    Some((
        iv.lo.as_ref().and_then(Int::to_i128),
        iv.hi.as_ref().and_then(Int::to_i128),
    ))
}

/// Refined scalar comparison constraint extracted from a `Gamma` predicate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum PredConstraint {
    Eq(i128),
    Ne(i128),
    Ge(i128),
    Le(i128),
}

/// Exhaustive 6-way integer comparison operator for `Gamma` branch refinement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl CmpOp {
    pub(crate) const fn from_prim(op: PrimOp) -> Option<Self> {
        match op {
            PrimOp::Eq => Some(Self::Eq),
            PrimOp::Ne => Some(Self::Ne),
            PrimOp::Lt => Some(Self::Lt),
            PrimOp::Le => Some(Self::Le),
            PrimOp::Gt => Some(Self::Gt),
            PrimOp::Ge => Some(Self::Ge),
            _ => None,
        }
    }
    pub(crate) const fn negate(self) -> Self {
        match self {
            Self::Eq => Self::Ne,
            Self::Ne => Self::Eq,
            Self::Lt => Self::Ge,
            Self::Le => Self::Gt,
            Self::Gt => Self::Le,
            Self::Ge => Self::Lt,
        }
    }
    pub(crate) const fn flip(self) -> Self {
        match self {
            Self::Eq => Self::Eq,
            Self::Ne => Self::Ne,
            Self::Lt => Self::Gt,
            Self::Le => Self::Ge,
            Self::Gt => Self::Lt,
            Self::Ge => Self::Le,
        }
    }
    pub(crate) fn to_const_constraint(self, k: i128) -> Option<PredConstraint> {
        match self {
            Self::Eq => Some(PredConstraint::Eq(k)),
            Self::Ne => Some(PredConstraint::Ne(k)),
            Self::Ge => Some(PredConstraint::Ge(k)),
            Self::Le => Some(PredConstraint::Le(k)),
            Self::Gt => k.checked_add(1).map(PredConstraint::Ge),
            Self::Lt => k.checked_sub(1).map(PredConstraint::Le),
        }
    }
}

/// Runs both Wave O8 pure-RVSDG passes (`gamma_refine` then `theta_licm`) on
/// an already-validated [`ZirModule`]. Callers are expected to re-validate and
/// re-plan RC whenever `gr.facts_refined > 0 || tl.nodes_hoisted > 0`.
pub fn run_wave_o8_passes(
    module: &mut ZirModule,
) -> (crate::GammaRefineReport, crate::ThetaLicmReport) {
    let iv = crate::theta_iv_refine::refine_theta_iv_domains_validated(module);
    let mut gr = crate::gamma_refine::refine_gamma_predicates_validated(module);
    gr.facts_refined += iv.facts_refined;
    gr.facts_refined += crate::int_interval_prop::propagate_int_intervals_validated(module);
    let tl = crate::theta_licm::hoist_pure_theta_invariants_validated(module);
    let be = crate::bounds_elim::eliminate_bounds_checks_validated(module);
    gr.facts_refined += be.elided_else_handles;
    (gr, tl)
}

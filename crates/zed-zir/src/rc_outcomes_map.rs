//! Callee restitutable parameter-drop and transitive call propagation map
//! consumed by `zed-codegen`'s specialized `zed_fn_{fid}_rest` lowering (§2.4.1).

use std::collections::{BTreeMap, BTreeSet};

use zed_intern::SymId;

use crate::ir::{
    ApplyTarget, ConstVal, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule,
};
use crate::rc_borrow::BorrowPlan;
use crate::rc_outcomes::{ModuleOutcomes, RestitutedCallSite, is_owned_rc_param};
use crate::rc_outcomes_join::extract_prim_untouched;

/// Recognizes a `Gamma` selector proving `source_node`'s result has discriminant
/// `Atom(tag)` on branch `matched_branch`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct GammaTagGuard {
    pub source_node: NodeId,
    pub tag: SymId,
    pub matched_branch: usize,
    pub other_branch: usize,
}

/// Detects whether a 2-branch `Gamma` node tests a fallible node's output for
/// a specific failure atom discriminant (`AtomIs`, `Not(AtomIs)`, `IsAnyAtom`, `Not(IsAnyAtom)`).
#[must_use]
pub(crate) fn detect_gamma_tag_guard(
    module: &ZirModule,
    outcomes: &ModuleOutcomes,
    gamma_nid: NodeId,
    branches: crate::ir::IdSpan,
) -> Option<GammaTagGuard> {
    if module.gamma_branches(branches).map_or(0, <[RegionId]>::len) != 2 {
        return None;
    }
    let sel_vid = module
        .node_inputs(gamma_nid)
        .and_then(|ins| ins.first().copied())?;
    let (test_vid, negated) = unwrap_bool_not(module, sel_vid);
    let ValueOrigin::NodeOutput {
        node: test_nid,
        index: 0,
    } = module.values.get(test_vid)?.origin
    else {
        return None;
    };
    let (Some(test_node), Some(&scrutinee)) = (
        module.nodes.get(test_nid),
        module.node_inputs(test_nid).and_then(|ins| ins.first()),
    ) else {
        return None;
    };
    let ValueOrigin::NodeOutput {
        node: source_node,
        index: 0,
    } = module.values.get(scrutinee)?.origin
    else {
        return None;
    };
    let tag = match test_node.kind {
        NodeKind::Prim(PrimOp::AtomIs(sym)) => sym,
        NodeKind::Prim(PrimOp::IsAnyAtom) => {
            let (atoms, unknown) = outcomes.node_possible_atoms(module, source_node);
            if unknown {
                return None;
            }
            let mut it = atoms.iter();
            let (Some(&sole), None) = (it.next(), it.next()) else {
                return None;
            };
            sole
        }
        _ => return None,
    };
    let (matched_branch, other_branch) = if negated { (0, 1) } else { (1, 0) };
    Some(GammaTagGuard {
        source_node,
        tag,
        matched_branch,
        other_branch,
    })
}

fn unwrap_bool_not(module: &ZirModule, vid: ValueId) -> (ValueId, bool) {
    let mut cur = vid;
    let mut negated = false;
    while let Some(def) = module.values.get(cur) {
        let ValueOrigin::NodeOutput { node, index: 0 } = def.origin else {
            break;
        };
        let Some(n) = module.nodes.get(node) else {
            break;
        };
        if n.kind == NodeKind::Prim(PrimOp::Not)
            && let Some(&inner) = module.node_inputs(node).and_then(|ins| ins.first())
        {
            cur = inner;
            negated = !negated;
        } else {
            break;
        }
    }
    (cur, negated)
}

/// Maps restitutable callee parameter drop/propagation sites for `zed-codegen`'s
/// specialized `zed_fn_{fid}_rest` emission (`O(P · (V + E))`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CalleeRestituteMap {
    /// `(region, dropped_value) -> caller formal parameter index` for leaf atom-return
    /// drops that must be skipped when `(restitute_mask & (1 << param_idx)) != 0`.
    pub guarded_drops: BTreeMap<(RegionId, ValueId), u32>,
    /// `(parent_region, value, unhandled_tag) -> caller formal parameter index` for
    /// `ElseHandle` unmatched-atom fallthrough drops skipped when `restitute_mask` is set.
    pub guarded_unhandled_drops: BTreeMap<(RegionId, ValueId, SymId), u32>,
    /// `(call_or_prim_node, callee_slot) -> caller formal parameter index` for
    /// transitive calls/primitives that inherit the caller's `restitute_mask` bit.
    pub propagated_calls: BTreeMap<(NodeId, u32), u32>,
    /// `(call_node, callee_slot, extra_tag) -> caller formal parameter index` for
    /// post-call cleanup drops when a direct callee leaves `callee_slot` untouched on
    /// `extra_tag` outside the caller's own untouched tag set.
    pub extra_callee_tag_drops: BTreeMap<(NodeId, u32, SymId), u32>,
    /// Every `(region, value)` representing a restitutable formal parameter (or its
    /// forwarded alias) along any restitutable path; forbidden from §2.4.2 dismantling.
    pub restitutable_values: BTreeSet<(RegionId, ValueId)>,
}

impl CalleeRestituteMap {
    /// Returns `true` when `(rid, vid)` tracks a restitutable callee parameter whose
    /// payload must remain un-dismantled for potential failure restitution.
    #[must_use]
    pub fn is_restitutable_value(&self, rid: RegionId, vid: ValueId) -> bool {
        self.restitutable_values.contains(&(rid, vid))
    }
}

/// Computes the exact set of restitutable parameter drops and transitive call
/// propagations for every top-level function with non-empty [`crate::FuncOutcomeSummary`].
#[must_use]
pub fn compute_callee_restitute_map(
    module: &ZirModule,
    borrows: &BorrowPlan,
    outcomes: &ModuleOutcomes,
) -> CalleeRestituteMap {
    let empty = BTreeMap::new();
    compute_callee_restitute_map_with_calls(module, borrows, outcomes, &empty)
}

#[must_use]
pub(crate) fn compute_callee_restitute_map_with_calls(
    module: &ZirModule,
    borrows: &BorrowPlan,
    outcomes: &ModuleOutcomes,
    restituted_calls: &BTreeMap<NodeId, RestitutedCallSite>,
) -> CalleeRestituteMap {
    let mut map = CalleeRestituteMap::default();
    for (fid, func) in module.funcs.iter_enumerated() {
        let Some(summary) = outcomes.func_summary(fid) else {
            continue;
        };
        let Some(body_reg) = module.regions.get(func.body) else {
            continue;
        };
        for (p_idx, &pvid) in body_reg.params.iter().enumerate() {
            if p_idx >= 64 || !is_owned_rc_param(module, borrows, fid, p_idx) {
                continue;
            }
            let tags: BTreeSet<SymId> = summary
                .untouched_tags_for_param(p_idx)
                .into_iter()
                .collect();
            if tags.is_empty() {
                continue;
            }
            trace_callee_param_restitute(
                module,
                outcomes,
                restituted_calls,
                func.body,
                pvid,
                p_idx as u32,
                &tags,
                &mut map,
            );
        }
    }
    map
}

#[expect(
    clippy::too_many_arguments,
    reason = "iterative callee restitution tracer tracks restitutable aliases, guarded drops, and call propagations"
)]
fn trace_callee_param_restitute(
    module: &ZirModule,
    outcomes: &ModuleOutcomes,
    restituted_calls: &BTreeMap<NodeId, RestitutedCallSite>,
    root_rid: RegionId,
    root_vid: ValueId,
    param_idx: u32,
    tags: &BTreeSet<SymId>,
    map: &mut CalleeRestituteMap,
) {
    let mut stack = vec![(root_rid, root_vid)];
    while let Some((rid, vid)) = stack.pop() {
        map.restitutable_values.insert((rid, vid));
        let Some((res_nid, kind)) = resolve_trace_result_node(module, rid) else {
            continue;
        };
        trace_callee_node(
            module,
            outcomes,
            restituted_calls,
            rid,
            vid,
            res_nid,
            kind,
            param_idx,
            tags,
            map,
            &mut stack,
        );
    }
}

fn resolve_trace_result_node(module: &ZirModule, rid: RegionId) -> Option<(NodeId, NodeKind)> {
    let reg = module.regions.get(rid).filter(|r| r.results.len() == 1)?;
    let def = module.values.get(reg.results[0])?;
    let ValueOrigin::NodeOutput {
        node: res_nid,
        index: 0,
    } = def.origin
    else {
        return None;
    };
    let node = module.nodes.get(res_nid)?;
    if def.region != rid && !matches!(node.kind, NodeKind::Const(_)) {
        return None;
    }
    Some((res_nid, node.kind))
}

#[expect(
    clippy::too_many_arguments,
    reason = "callee restitution tracer classifies leaf guarded drops and propagates to nested regions"
)]
fn trace_callee_node(
    module: &ZirModule,
    outcomes: &ModuleOutcomes,
    restituted_calls: &BTreeMap<NodeId, RestitutedCallSite>,
    rid: RegionId,
    vid: ValueId,
    res_nid: NodeId,
    kind: NodeKind,
    param_idx: u32,
    tags: &BTreeSet<SymId>,
    map: &mut CalleeRestituteMap,
    stack: &mut Vec<(RegionId, ValueId)>,
) {
    let inputs = module.node_inputs(res_nid).unwrap_or(&[]);
    match kind {
        NodeKind::Const(cid) => {
            if let Some(ConstVal::Atom(sym)) = module.const_val(cid)
                && tags.contains(sym)
            {
                map.guarded_drops.insert((rid, vid), param_idx);
            }
        }
        NodeKind::Prim(PrimOp::AtomWrap(sym)) => {
            if tags.contains(&sym) && !inputs.contains(&vid) {
                map.guarded_drops.insert((rid, vid), param_idx);
            }
        }
        NodeKind::Prim(_) => {
            record_prim_propagation(
                module,
                restituted_calls,
                res_nid,
                inputs,
                vid,
                param_idx,
                tags,
                map,
            );
        }
        NodeKind::Apply {
            target: ApplyTarget::Direct(callee),
        } => {
            record_direct_apply_propagation(
                outcomes,
                restituted_calls,
                callee,
                res_nid,
                inputs,
                vid,
                param_idx,
                tags,
                map,
            );
        }
        NodeKind::Gamma { branches } => {
            let fwd = inputs.iter().skip(1).position(|&x| x == vid);
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                let bv = fwd.and_then(|s| region_param(module, br, s)).unwrap_or(vid);
                stack.push((br, bv));
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            if default_arm.is_none() {
                record_else_unhandled_guards(module, rid, vid, arms, param_idx, tags, map);
            }
            push_else_children(module, inputs, vid, body, arms, default_arm, stack);
        }
        _ => {}
    }
}

fn record_else_unhandled_guards(
    module: &ZirModule,
    rid: RegionId,
    vid: ValueId,
    arms: crate::ir::IdSpan,
    param_idx: u32,
    tags: &BTreeSet<SymId>,
    map: &mut CalleeRestituteMap,
) {
    let arm_slice = module.else_arms(arms).unwrap_or(&[]);
    for &tag in tags
        .iter()
        .filter(|&&t| !arm_slice.iter().any(|a| a.atom == t))
    {
        map.guarded_unhandled_drops
            .insert((rid, vid, tag), param_idx);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "propagates callee restitute_mask bits across primitive tail nodes"
)]
fn record_prim_propagation(
    module: &ZirModule,
    restituted_calls: &BTreeMap<NodeId, RestitutedCallSite>,
    res_nid: NodeId,
    inputs: &[ValueId],
    vid: ValueId,
    param_idx: u32,
    tags: &BTreeSet<SymId>,
    map: &mut CalleeRestituteMap,
) {
    let Some((prim_tag, mask)) = extract_prim_untouched(module, res_nid) else {
        return;
    };
    if !tags.contains(&prim_tag) {
        return;
    }
    for (slot, &inp) in inputs.iter().enumerate() {
        if inp == vid
            && slot < 64
            && (mask & (1u64 << slot)) != 0
            && !slot_locally_restituted(restituted_calls, res_nid, slot)
        {
            map.propagated_calls
                .insert((res_nid, slot as u32), param_idx);
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "propagates callee restitute_mask bits and records extra callee tag cleanup drops"
)]
fn record_direct_apply_propagation(
    outcomes: &ModuleOutcomes,
    restituted_calls: &BTreeMap<NodeId, RestitutedCallSite>,
    callee: crate::FuncId,
    res_nid: NodeId,
    inputs: &[ValueId],
    vid: ValueId,
    param_idx: u32,
    tags: &BTreeSet<SymId>,
    map: &mut CalleeRestituteMap,
) {
    let Some(summary) = outcomes.func_summary(callee) else {
        return;
    };
    for (slot, &inp) in inputs.iter().enumerate() {
        if inp == vid && slot < 64 && !slot_locally_restituted(restituted_calls, res_nid, slot) {
            let callee_tags = summary.untouched_tags_for_param(slot);
            if callee_tags.iter().any(|t| tags.contains(t)) {
                map.propagated_calls
                    .insert((res_nid, slot as u32), param_idx);
                for ctag in callee_tags {
                    if !tags.contains(&ctag) {
                        map.extra_callee_tag_drops
                            .insert((res_nid, slot as u32, ctag), param_idx);
                    }
                }
            }
        }
    }
}

fn slot_locally_restituted(
    restituted_calls: &BTreeMap<NodeId, RestitutedCallSite>,
    nid: NodeId,
    slot: usize,
) -> bool {
    restituted_calls
        .get(&nid)
        .is_some_and(|site| (site.slot_mask & (1u64 << slot)) != 0)
}

fn region_param(module: &ZirModule, rid: RegionId, idx: usize) -> Option<ValueId> {
    module
        .regions
        .get(rid)
        .and_then(|r| r.params.get(idx).copied())
}

fn push_else_children(
    module: &ZirModule,
    inputs: &[ValueId],
    vid: ValueId,
    body: RegionId,
    arms: crate::ir::IdSpan,
    default_arm: Option<RegionId>,
    stack: &mut Vec<(RegionId, ValueId)>,
) {
    let fwd = inputs.iter().position(|&x| x == vid);
    let bv = fwd
        .and_then(|s| region_param(module, body, s))
        .unwrap_or(vid);
    stack.push((body, bv));
    for arm in module.else_arms(arms).unwrap_or(&[]) {
        let hv = fwd
            .and_then(|s| region_param(module, arm.handler, s + 1))
            .unwrap_or(vid);
        stack.push((arm.handler, hv));
    }
    if let Some(def_rid) = default_arm {
        let dv = fwd
            .and_then(|s| region_param(module, def_rid, s + 1))
            .unwrap_or(vid);
        stack.push((def_rid, dv));
    }
}

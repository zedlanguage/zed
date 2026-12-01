//! Shape 2 (`Gamma` tag-guard) outcome-conditioned argument restitution planning (§2.4.1).

use std::collections::{BTreeMap, BTreeSet};

use crate::ir::{NodeId, RegionId, ValueId, ZirModule};
use crate::rc_borrow::BorrowPlan;
use crate::rc_liveness::{LastUseSite, ModuleLiveness};
use crate::rc_outcomes::{GammaTagGuard, ModuleOutcomes};
use crate::rc_plan::OwnershipMode;
use crate::rc_restitute_plan::{
    RestituteEntry, RestitutionPlan, is_live_after_in, node_children_mention,
    register_restituted_call,
};

#[expect(
    clippy::too_many_arguments,
    reason = "Shape 2 Gamma tag-guard restitution checks exclusivity between source_node and Gamma branches"
)]
pub(crate) fn try_gamma_tag_restitution(
    module: &ZirModule,
    rid: RegionId,
    gamma_nid: NodeId,
    gamma_pos: u32,
    src_pos: usize,
    guard: GammaTagGuard,
    brs: &[RegionId],
    gamma_inputs: &[ValueId],
    node_order: &[NodeId],
    owned_in_rid: &BTreeSet<ValueId>,
    outer_last: &BTreeMap<ValueId, LastUseSite>,
    liveness: &ModuleLiveness,
    borrows: &mut BorrowPlan,
    outcomes: &ModuleOutcomes,
    plan: &mut RestitutionPlan,
    already_restituted: &mut BTreeSet<ValueId>,
) {
    let src_inputs = module.node_inputs(guard.source_node).unwrap_or(&[]);
    let src_modes = borrows.node_inputs(guard.source_node).to_vec();
    let matched_br = brs[guard.matched_branch];
    let other_br = brs[guard.other_branch];

    for (slot, &v) in src_inputs.iter().enumerate() {
        if !is_gamma_slot_eligible(
            module,
            rid,
            slot,
            v,
            gamma_pos,
            src_pos,
            guard,
            src_inputs,
            &src_modes,
            gamma_inputs,
            node_order,
            owned_in_rid,
            outer_last,
            liveness,
            outcomes,
        ) {
            continue;
        }
        let fwd_slots: Vec<usize> = gamma_inputs
            .iter()
            .skip(1)
            .enumerate()
            .filter_map(|(s, &x)| (x == v).then_some(s))
            .collect();
        if fwd_slots.is_empty() {
            try_gamma_outer_restitution(
                guard,
                slot,
                v,
                gamma_nid,
                matched_br,
                other_br,
                liveness,
                plan,
                already_restituted,
            );
        } else if fwd_slots.len() == 1 {
            try_record_gamma_restitute_fwd(
                module,
                guard,
                slot,
                fwd_slots[0],
                v,
                gamma_nid,
                matched_br,
                other_br,
                liveness,
                borrows,
                plan,
                already_restituted,
            );
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "commits outer-capture Gamma tag-guard restitution when exclusively live in matched_br"
)]
fn try_gamma_outer_restitution(
    guard: GammaTagGuard,
    slot: usize,
    v: ValueId,
    gamma_nid: NodeId,
    matched_br: RegionId,
    other_br: RegionId,
    liveness: &ModuleLiveness,
    plan: &mut RestitutionPlan,
    already_restituted: &mut BTreeSet<ValueId>,
) {
    let in_matched = liveness
        .region(matched_br)
        .is_some_and(|r| r.outer_live_in.binary_search(&v).is_ok());
    let in_other = liveness
        .region(other_br)
        .is_some_and(|r| r.outer_live_in.binary_search(&v).is_ok());
    if in_matched && !in_other {
        record_gamma_restitute_outer(
            guard,
            slot,
            v,
            gamma_nid,
            matched_br,
            plan,
            already_restituted,
        );
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks single-owned-slot, sole-tag, and non-interference conditions for Gamma restitution"
)]
fn is_gamma_slot_eligible(
    module: &ZirModule,
    rid: RegionId,
    slot: usize,
    v: ValueId,
    gamma_pos: u32,
    src_pos: usize,
    guard: GammaTagGuard,
    src_inputs: &[ValueId],
    src_modes: &[OwnershipMode],
    gamma_inputs: &[ValueId],
    node_order: &[NodeId],
    owned_in_rid: &BTreeSet<ValueId>,
    outer_last: &BTreeMap<ValueId, LastUseSite>,
    liveness: &ModuleLiveness,
    outcomes: &ModuleOutcomes,
) -> bool {
    if slot >= 64
        || src_modes.get(slot).copied() != Some(OwnershipMode::Owned)
        || !owned_in_rid.contains(&v)
        || is_live_after_in(module, rid, liveness, outer_last, v, gamma_pos)
        || gamma_inputs.first() == Some(&v)
    {
        return false;
    }
    if src_inputs.iter().filter(|&&x| x == v).count() != 1 {
        return false;
    }
    if outcomes.node_untouched_tags(module, guard.source_node, slot) != vec![guard.tag] {
        return false;
    }
    !value_used_in_slice(
        module,
        liveness,
        &node_order[src_pos + 1..gamma_pos as usize],
        v,
    )
}

fn value_used_in_slice(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    nodes: &[NodeId],
    vid: ValueId,
) -> bool {
    nodes.iter().any(|&nid| {
        module
            .node_inputs(nid)
            .is_some_and(|ins| ins.contains(&vid))
            || node_children_mention(module, liveness, nid, vid)
    })
}

fn record_gamma_restitute_outer(
    guard: GammaTagGuard,
    slot: usize,
    v: ValueId,
    gamma_nid: NodeId,
    matched_br: RegionId,
    plan: &mut RestitutionPlan,
    already_restituted: &mut BTreeSet<ValueId>,
) {
    already_restituted.insert(v);
    plan.gamma_source_moves
        .entry(guard.source_node)
        .or_default()
        .insert(v);
    plan.gamma_consumed_by_source
        .entry(gamma_nid)
        .or_default()
        .insert(v);
    if let Some(rs) = plan.region_restituted.get_mut(matched_br) {
        rs.push(RestituteEntry {
            value: v,
            source_node: guard.source_node,
            tag: guard.tag,
        });
    }
    register_restituted_call(plan, guard.source_node, slot, &[guard.tag], Vec::new());
}

#[expect(
    clippy::too_many_arguments,
    reason = "validates and commits forwarded-param Gamma tag-guard restitution"
)]
fn try_record_gamma_restitute_fwd(
    module: &ZirModule,
    guard: GammaTagGuard,
    slot: usize,
    fslot: usize,
    v: ValueId,
    gamma_nid: NodeId,
    matched_br: RegionId,
    other_br: RegionId,
    liveness: &ModuleLiveness,
    borrows: &mut BorrowPlan,
    plan: &mut RestitutionPlan,
    already_restituted: &mut BTreeSet<ValueId>,
) {
    let m_used = liveness
        .region(matched_br)
        .is_some_and(|r| r.live_in_params.contains(fslot));
    let o_used = liveness
        .region(other_br)
        .is_some_and(|r| r.live_in_params.contains(fslot));
    let in_any_outer = liveness
        .region(matched_br)
        .is_some_and(|r| r.outer_live_in.binary_search(&v).is_ok())
        || liveness
            .region(other_br)
            .is_some_and(|r| r.outer_live_in.binary_search(&v).is_ok());
    if !m_used || o_used || in_any_outer {
        return;
    }
    let (Some(&mp), Some(&op)) = (
        module
            .regions
            .get(matched_br)
            .and_then(|r| r.params.get(fslot)),
        module
            .regions
            .get(other_br)
            .and_then(|r| r.params.get(fslot)),
    ) else {
        return;
    };

    already_restituted.insert(v);
    plan.gamma_source_moves
        .entry(guard.source_node)
        .or_default()
        .insert(v);
    plan.gamma_consumed_by_source
        .entry(gamma_nid)
        .or_default()
        .insert(v);
    if let Some(modes) = borrows.node_input_modes.get_mut(gamma_nid)
        && let Some(m) = modes.get_mut(fslot + 1)
    {
        *m = OwnershipMode::Borrowed;
    }
    if let Some(modes) = borrows.region_param_modes.get_mut(matched_br)
        && let Some(m) = modes.get_mut(fslot)
    {
        *m = OwnershipMode::Borrowed;
    }
    if let Some(modes) = borrows.region_param_modes.get_mut(other_br)
        && let Some(m) = modes.get_mut(fslot)
    {
        *m = OwnershipMode::Borrowed;
    }
    if let Some(rs) = plan.region_restituted.get_mut(matched_br) {
        rs.push(RestituteEntry {
            value: mp,
            source_node: guard.source_node,
            tag: guard.tag,
        });
    }
    if let Some(dead) = plan.region_dead_values.get_mut(other_br) {
        dead.insert(op);
    }
    register_restituted_call(plan, guard.source_node, slot, &[guard.tag], Vec::new());
}

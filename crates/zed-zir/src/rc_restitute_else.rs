//! Shape 1 (`ElseHandle`) outcome-conditioned argument restitution planning (§2.4.1).

use std::collections::{BTreeMap, BTreeSet};

use zed_intern::SymId;

use crate::ir::{IdSpan, NodeId, RegionId, ValueId, ValueOrigin, ZirModule};
use crate::rc_borrow::BorrowPlan;
use crate::rc_liveness::{LastUseSite, ModuleLiveness};
use crate::rc_outcomes::ModuleOutcomes;
use crate::rc_plan::OwnershipMode;
use crate::rc_restitute_plan::{
    RestituteEntry, RestitutionPlan, is_live_after_in, node_children_mention,
    register_restituted_call,
};

#[expect(
    clippy::too_many_arguments,
    reason = "ElseHandle planner handles Shape 1 outer-capture and forwarded-param restitution"
)]
pub(crate) fn plan_else_node(
    module: &ZirModule,
    rid: RegionId,
    eh_nid: NodeId,
    pos: u32,
    body: RegionId,
    arms: IdSpan,
    default_arm: Option<RegionId>,
    owned_in_rid: &BTreeSet<ValueId>,
    outer_last: &BTreeMap<ValueId, LastUseSite>,
    moved_child_uses: &BTreeMap<RegionId, Vec<ValueId>>,
    liveness: &ModuleLiveness,
    borrows: &mut BorrowPlan,
    outcomes: &ModuleOutcomes,
    plan: &mut RestitutionPlan,
) {
    let Some(body_reg) = module.regions.get(body) else {
        return;
    };
    if body_reg.results.len() != 1 {
        return;
    }
    let res = body_reg.results[0];
    let Some(ValueOrigin::NodeOutput {
        node: call_nid,
        index: 0,
    }) = module.values.get(res).map(|d| d.origin)
    else {
        return;
    };
    if module.values.get(res).is_none_or(|d| d.region != body) {
        return;
    }
    let eh_inputs = module.node_inputs(eh_nid).unwrap_or(&[]).to_vec();
    let arm_list: Vec<(SymId, RegionId)> = module
        .else_arms(arms)
        .unwrap_or(&[])
        .iter()
        .map(|a| (a.atom, a.handler))
        .collect();

    plan_else_outer_restitutions(
        module,
        rid,
        eh_nid,
        pos,
        body,
        call_nid,
        &eh_inputs,
        &arm_list,
        default_arm,
        owned_in_rid,
        outer_last,
        moved_child_uses,
        liveness,
        borrows,
        outcomes,
        plan,
    );
    plan_else_fwd_restitutions(
        module,
        rid,
        eh_nid,
        pos,
        body,
        call_nid,
        &eh_inputs,
        &arm_list,
        default_arm,
        owned_in_rid,
        outer_last,
        liveness,
        borrows,
        outcomes,
        plan,
    );
}

#[expect(
    clippy::too_many_arguments,
    reason = "plans Pattern A outer-capture ElseHandle restitution for dead outer captures"
)]
fn plan_else_outer_restitutions(
    module: &ZirModule,
    rid: RegionId,
    eh_nid: NodeId,
    pos: u32,
    body: RegionId,
    call_nid: NodeId,
    eh_inputs: &[ValueId],
    arm_list: &[(SymId, RegionId)],
    default_arm: Option<RegionId>,
    owned_in_rid: &BTreeSet<ValueId>,
    outer_last: &BTreeMap<ValueId, LastUseSite>,
    moved_child_uses: &BTreeMap<RegionId, Vec<ValueId>>,
    liveness: &ModuleLiveness,
    borrows: &BorrowPlan,
    outcomes: &ModuleOutcomes,
    plan: &mut RestitutionPlan,
) {
    let eh_inputs_set: BTreeSet<ValueId> = eh_inputs.iter().copied().collect();
    let mut body_outer: Vec<ValueId> = liveness.top_captures(body).to_vec();
    if let Some(extra) = moved_child_uses.get(&body) {
        body_outer.extend(extra.iter().copied());
        body_outer.sort_unstable();
        body_outer.dedup();
    }
    for v in body_outer {
        if !owned_in_rid.contains(&v)
            || eh_inputs_set.contains(&v)
            || is_live_after_in(module, rid, liveness, outer_last, v, pos)
        {
            continue;
        }
        let Some((call_slot, tags)) =
            check_else_body_consumer(module, liveness, borrows, outcomes, body, call_nid, v)
        else {
            continue;
        };
        if check_else_handlers_sound(liveness, arm_list, default_arm, &tags, ElseTarget::Outer(v)) {
            commit_else_restitute_outer(
                eh_nid,
                body,
                call_nid,
                call_slot,
                v,
                arm_list,
                default_arm,
                &tags,
                plan,
            );
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "plans Pattern B forwarded-param ElseHandle restitution for dead forwarded inputs"
)]
fn plan_else_fwd_restitutions(
    module: &ZirModule,
    rid: RegionId,
    eh_nid: NodeId,
    pos: u32,
    body: RegionId,
    call_nid: NodeId,
    eh_inputs: &[ValueId],
    arm_list: &[(SymId, RegionId)],
    default_arm: Option<RegionId>,
    owned_in_rid: &BTreeSet<ValueId>,
    outer_last: &BTreeMap<ValueId, LastUseSite>,
    liveness: &ModuleLiveness,
    borrows: &mut BorrowPlan,
    outcomes: &ModuleOutcomes,
    plan: &mut RestitutionPlan,
) {
    let Some(body_reg) = module.regions.get(body) else {
        return;
    };
    let mut input_counts: BTreeMap<ValueId, usize> = BTreeMap::new();
    for &x in eh_inputs {
        *input_counts.entry(x).or_insert(0) += 1;
    }
    for (k, &v) in eh_inputs.iter().enumerate() {
        let captured_outer = liveness.region_subtree_uses(body, v)
            || arm_list
                .iter()
                .any(|&(_, h_rid)| liveness.region_subtree_uses(h_rid, v))
            || default_arm.is_some_and(|d| liveness.region_subtree_uses(d, v));
        if !owned_in_rid.contains(&v)
            || is_live_after_in(module, rid, liveness, outer_last, v, pos)
            || input_counts.get(&v).copied() != Some(1)
            || captured_outer
        {
            continue;
        }
        let Some(&v_body) = body_reg.params.get(k) else {
            continue;
        };
        let Some((call_slot, tags)) =
            check_else_body_consumer(module, liveness, borrows, outcomes, body, call_nid, v_body)
        else {
            continue;
        };
        if check_else_handlers_sound(liveness, arm_list, default_arm, &tags, ElseTarget::Fwd(k)) {
            commit_else_restitute_fwd(
                module,
                eh_nid,
                body,
                call_nid,
                call_slot,
                k,
                v,
                arm_list,
                default_arm,
                &tags,
                borrows,
                plan,
            );
        }
    }
}

fn check_else_body_consumer(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    borrows: &BorrowPlan,
    outcomes: &ModuleOutcomes,
    body: RegionId,
    call_nid: NodeId,
    v_body: ValueId,
) -> Option<(usize, Vec<SymId>)> {
    let call_inputs = module.node_inputs(call_nid)?;
    let call_modes = borrows.node_inputs(call_nid);
    let mut call_slot: Option<usize> = None;
    for (slot, &inp) in call_inputs.iter().enumerate() {
        if inp == v_body {
            if call_slot.is_some()
                || slot >= 64
                || call_modes.get(slot).copied() != Some(OwnershipMode::Owned)
            {
                return None;
            }
            call_slot = Some(slot);
        }
    }
    let call_slot = call_slot?;
    let tags = outcomes.node_untouched_tags(module, call_nid, call_slot);
    if tags.is_empty() {
        return None;
    }
    let border = &liveness.region(body)?.node_order;
    let call_pos = border.iter().position(|&n| n == call_nid)?;
    for (p, &nid) in border.iter().enumerate() {
        if nid == call_nid {
            continue;
        }
        let ins = module.node_inputs(nid).unwrap_or(&[]);
        let modes = borrows.node_inputs(nid);
        if p > call_pos {
            let lp_uses = module.nodes.get(nid).is_some_and(|n| {
                matches!(
                    n.kind,
                    crate::ir::NodeKind::LoadParam { index }
                        if module
                            .regions
                            .get(n.region)
                            .and_then(|r| r.params.get(index as usize))
                            == Some(&v_body)
                )
            });
            if ins.contains(&v_body)
                || lp_uses
                || node_children_mention(module, liveness, nid, v_body)
            {
                return None;
            }
        } else {
            let owned_before = ins
                .iter()
                .enumerate()
                .any(|(s, &x)| x == v_body && modes.get(s).copied() == Some(OwnershipMode::Owned));
            if owned_before || node_children_mention(module, liveness, nid, v_body) {
                return None;
            }
        }
    }
    Some((call_slot, tags))
}

#[derive(Clone, Copy)]
enum ElseTarget {
    Fwd(usize),
    Outer(ValueId),
}

fn check_else_handlers_sound(
    liveness: &ModuleLiveness,
    arm_list: &[(SymId, RegionId)],
    default_arm: Option<RegionId>,
    tags: &[SymId],
    target: ElseTarget,
) -> bool {
    let tag_set: BTreeSet<SymId> = tags.iter().copied().collect();
    let handler_uses = |h_rid: RegionId| -> bool {
        match target {
            ElseTarget::Fwd(k) => liveness
                .region(h_rid)
                .is_some_and(|r| r.live_in_params.contains(k + 1)),
            ElseTarget::Outer(v) => liveness.region_subtree_uses(h_rid, v),
        }
    };
    for &(atom, h_rid) in arm_list {
        if handler_uses(h_rid) && !tag_set.contains(&atom) {
            return false;
        }
    }
    if let Some(def_rid) = default_arm {
        if handler_uses(def_rid) {
            return false;
        }
        if !tags.iter().all(|t| arm_list.iter().any(|&(a, _)| a == *t)) {
            return false;
        }
    }
    true
}

#[expect(
    clippy::too_many_arguments,
    reason = "commits Pattern A outer-capture ElseHandle restitution across parent, body, and arms"
)]
fn commit_else_restitute_outer(
    eh_nid: NodeId,
    body: RegionId,
    call_nid: NodeId,
    call_slot: usize,
    v: ValueId,
    arm_list: &[(SymId, RegionId)],
    default_arm: Option<RegionId>,
    tags: &[SymId],
    plan: &mut RestitutionPlan,
) {
    let tag_set: BTreeSet<SymId> = tags.iter().copied().collect();
    plan.moved_outer.entry(eh_nid).or_default().push(v);
    plan.push_owned_outer(body, v);
    for &(atom, h_rid) in arm_list {
        if tag_set.contains(&atom) {
            plan.push_restituted(
                h_rid,
                RestituteEntry {
                    value: v,
                    source_node: call_nid,
                    tag: atom,
                },
            );
        } else if let Some(dead) = plan.region_dead_values.get_mut(h_rid) {
            dead.insert(v);
        }
    }
    if let Some(def_rid) = default_arm
        && let Some(dead) = plan.region_dead_values.get_mut(def_rid)
    {
        dead.insert(v);
    }
    let mut unhandled = Vec::new();
    if default_arm.is_none() {
        for &t in tags {
            if !arm_list.iter().any(|&(a, _)| a == t) {
                unhandled.push((v, t));
            }
        }
    }
    register_restituted_call(plan, call_nid, call_slot, tags, unhandled);
}

#[expect(
    clippy::too_many_arguments,
    reason = "commits Pattern B forwarded-param ElseHandle restitution across borrows and plan tables"
)]
fn commit_else_restitute_fwd(
    module: &ZirModule,
    eh_nid: NodeId,
    body: RegionId,
    call_nid: NodeId,
    call_slot: usize,
    k: usize,
    v_parent: ValueId,
    arm_list: &[(SymId, RegionId)],
    default_arm: Option<RegionId>,
    tags: &[SymId],
    borrows: &mut BorrowPlan,
    plan: &mut RestitutionPlan,
) {
    let tag_set: BTreeSet<SymId> = tags.iter().copied().collect();
    if let Some(modes) = borrows.node_input_modes.get_mut(eh_nid)
        && let Some(m) = modes.get_mut(k)
    {
        *m = OwnershipMode::Owned;
    }
    if let Some(modes) = borrows.region_param_modes.get_mut(body)
        && let Some(m) = modes.get_mut(k)
    {
        *m = OwnershipMode::Owned;
    }
    for &(atom, h_rid) in arm_list {
        if let Some(&hp) = module.regions.get(h_rid).and_then(|r| r.params.get(k + 1)) {
            if tag_set.contains(&atom) {
                plan.push_restituted(
                    h_rid,
                    RestituteEntry {
                        value: hp,
                        source_node: call_nid,
                        tag: atom,
                    },
                );
            } else if let Some(dead) = plan.region_dead_values.get_mut(h_rid) {
                dead.insert(hp);
            }
        }
    }
    if let Some(def_rid) = default_arm
        && let Some(&dp) = module
            .regions
            .get(def_rid)
            .and_then(|r| r.params.get(k + 1))
        && let Some(dead) = plan.region_dead_values.get_mut(def_rid)
    {
        dead.insert(dp);
    }
    let mut unhandled = Vec::new();
    if default_arm.is_none() {
        for &t in tags {
            if !arm_list.iter().any(|&(a, _)| a == t) {
                unhandled.push((v_parent, t));
            }
        }
    }
    register_restituted_call(plan, call_nid, call_slot, tags, unhandled);
}

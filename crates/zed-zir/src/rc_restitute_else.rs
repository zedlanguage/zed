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

struct ElseCtx<'a> {
    module: &'a ZirModule,
    rid: RegionId,
    eh_nid: NodeId,
    pos: u32,
    body: RegionId,
    call_nid: NodeId,
    eh_inputs: &'a [ValueId],
    arm_list: &'a [(SymId, RegionId)],
    default_arm: Option<RegionId>,
    owned_in_rid: &'a BTreeSet<ValueId>,
    outer_last: &'a BTreeMap<ValueId, LastUseSite>,
    liveness: &'a ModuleLiveness,
    outcomes: &'a ModuleOutcomes,
}

#[derive(Clone, Copy)]
enum ElseTarget {
    Fwd(usize),
    Outer(ValueId),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DefaultRestitute {
    Dead,
    Restitute(SymId),
}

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
    let ctx = ElseCtx {
        module,
        rid,
        eh_nid,
        pos,
        body,
        call_nid,
        eh_inputs: &eh_inputs,
        arm_list: &arm_list,
        default_arm,
        owned_in_rid,
        outer_last,
        liveness,
        outcomes,
    };
    plan_else_outer_restitutions(&ctx, moved_child_uses, borrows, plan);
    plan_else_fwd_restitutions(&ctx, borrows, plan);
}

fn plan_else_outer_restitutions(
    ctx: &ElseCtx<'_>,
    moved_child_uses: &BTreeMap<RegionId, Vec<ValueId>>,
    borrows: &BorrowPlan,
    plan: &mut RestitutionPlan,
) {
    let eh_inputs_set: BTreeSet<ValueId> = ctx.eh_inputs.iter().copied().collect();
    let mut body_outer: Vec<ValueId> = ctx.liveness.top_captures(ctx.body).to_vec();
    if let Some(extra) = moved_child_uses.get(&ctx.body) {
        body_outer.extend(extra.iter().copied());
        body_outer.sort_unstable();
        body_outer.dedup();
    }
    for v in body_outer {
        if !ctx.owned_in_rid.contains(&v)
            || eh_inputs_set.contains(&v)
            || is_live_after_in(
                ctx.module,
                ctx.rid,
                ctx.liveness,
                ctx.outer_last,
                v,
                ctx.pos,
            )
        {
            continue;
        }
        let Some((call_slot, tags)) = check_else_body_consumer(ctx, borrows, v) else {
            continue;
        };
        if let Some(default_rest) = check_else_handlers_sound(ctx, &tags, ElseTarget::Outer(v)) {
            commit_else_restitute_outer(ctx, call_slot, v, default_rest, &tags, plan);
        }
    }
}

fn plan_else_fwd_restitutions(
    ctx: &ElseCtx<'_>,
    borrows: &mut BorrowPlan,
    plan: &mut RestitutionPlan,
) {
    let Some(body_reg) = ctx.module.regions.get(ctx.body) else {
        return;
    };
    let mut input_counts: BTreeMap<ValueId, usize> = BTreeMap::new();
    for &x in ctx.eh_inputs {
        *input_counts.entry(x).or_insert(0) += 1;
    }
    for (k, &v) in ctx.eh_inputs.iter().enumerate() {
        let captured_outer = ctx.liveness.region_subtree_uses(ctx.body, v)
            || ctx
                .arm_list
                .iter()
                .any(|&(_, h_rid)| ctx.liveness.region_subtree_uses(h_rid, v))
            || ctx
                .default_arm
                .is_some_and(|d| ctx.liveness.region_subtree_uses(d, v));
        if !ctx.owned_in_rid.contains(&v)
            || is_live_after_in(
                ctx.module,
                ctx.rid,
                ctx.liveness,
                ctx.outer_last,
                v,
                ctx.pos,
            )
            || input_counts.get(&v).copied() != Some(1)
            || captured_outer
        {
            continue;
        }
        let Some(&v_body) = body_reg.params.get(k) else {
            continue;
        };
        let Some((call_slot, tags)) = check_else_body_consumer(ctx, borrows, v_body) else {
            continue;
        };
        if let Some(default_rest) = check_else_handlers_sound(ctx, &tags, ElseTarget::Fwd(k)) {
            commit_else_restitute_fwd(ctx, call_slot, k, v, default_rest, &tags, borrows, plan);
        }
    }
}

fn check_else_body_consumer(
    ctx: &ElseCtx<'_>,
    borrows: &BorrowPlan,
    v_body: ValueId,
) -> Option<(usize, Vec<SymId>)> {
    let call_inputs = ctx.module.node_inputs(ctx.call_nid)?;
    let call_modes = borrows.node_inputs(ctx.call_nid);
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
    let tags = ctx
        .outcomes
        .node_untouched_tags(ctx.module, ctx.call_nid, call_slot);
    if tags.is_empty() {
        return None;
    }
    let border = &ctx.liveness.region(ctx.body)?.node_order;
    let call_pos = border.iter().position(|&n| n == ctx.call_nid)?;
    for (p, &nid) in border.iter().enumerate() {
        if nid == ctx.call_nid {
            continue;
        }
        let ins = ctx.module.node_inputs(nid).unwrap_or(&[]);
        let modes = borrows.node_inputs(nid);
        if p > call_pos {
            let lp_uses = ctx.module.nodes.get(nid).is_some_and(|n| {
                matches!(
                    n.kind,
                    crate::ir::NodeKind::LoadParam { index }
                        if ctx
                            .module
                            .regions
                            .get(n.region)
                            .and_then(|r| r.params.get(index as usize))
                            == Some(&v_body)
                )
            });
            if ins.contains(&v_body)
                || lp_uses
                || node_children_mention(ctx.module, ctx.liveness, nid, v_body)
            {
                return None;
            }
        } else {
            let owned_before = ins
                .iter()
                .enumerate()
                .any(|(s, &x)| x == v_body && modes.get(s).copied() == Some(OwnershipMode::Owned));
            if owned_before || node_children_mention(ctx.module, ctx.liveness, nid, v_body) {
                return None;
            }
        }
    }
    Some((call_slot, tags))
}

fn check_else_handlers_sound(
    ctx: &ElseCtx<'_>,
    tags: &[SymId],
    target: ElseTarget,
) -> Option<DefaultRestitute> {
    let tag_set: BTreeSet<SymId> = tags.iter().copied().collect();
    let handler_uses = |h_rid: RegionId| -> bool {
        match target {
            ElseTarget::Fwd(k) => ctx
                .liveness
                .region(h_rid)
                .is_some_and(|r| r.live_in_params.contains(k + 1)),
            ElseTarget::Outer(v) => ctx.liveness.region_subtree_uses(h_rid, v),
        }
    };
    for &(atom, h_rid) in ctx.arm_list {
        if handler_uses(h_rid) && !tag_set.contains(&atom) {
            return None;
        }
    }
    let Some(def_rid) = ctx.default_arm else {
        return Some(DefaultRestitute::Dead);
    };
    let (all_atoms, unknown) = ctx.outcomes.node_possible_atoms(ctx.module, ctx.call_nid);
    let mut first_uncaught: Option<SymId> = None;
    let mut all_uncaught_ok = !unknown;
    for atom in all_atoms {
        if !ctx.arm_list.iter().any(|&(arm_a, _)| arm_a == atom) {
            if first_uncaught.is_none() {
                first_uncaught = Some(atom);
            }
            if !tag_set.contains(&atom) {
                all_uncaught_ok = false;
            }
        }
    }
    let can_restitute_default = all_uncaught_ok && first_uncaught.is_some();
    let all_tags_explicit = tags
        .iter()
        .all(|t| ctx.arm_list.iter().any(|&(a, _)| a == *t));
    if (handler_uses(def_rid) && !can_restitute_default)
        || (!can_restitute_default && !all_tags_explicit)
    {
        return None;
    }
    if can_restitute_default && let Some(tag) = first_uncaught {
        return Some(DefaultRestitute::Restitute(tag));
    }
    Some(DefaultRestitute::Dead)
}

fn record_default_arm(
    plan: &mut RestitutionPlan,
    def_rid: RegionId,
    value: ValueId,
    source_node: NodeId,
    default_rest: DefaultRestitute,
) {
    match default_rest {
        DefaultRestitute::Restitute(tag) => {
            plan.push_restituted(
                def_rid,
                RestituteEntry {
                    value,
                    source_node,
                    tag,
                },
            );
        }
        DefaultRestitute::Dead => {
            if let Some(dead) = plan.region_dead_values.get_mut(def_rid) {
                dead.insert(value);
            }
        }
    }
}

fn collect_unhandled(ctx: &ElseCtx<'_>, tags: &[SymId], v: ValueId) -> Vec<(ValueId, SymId)> {
    let mut unhandled = Vec::new();
    if ctx.default_arm.is_none() {
        for &t in tags {
            if !ctx.arm_list.iter().any(|&(a, _)| a == t) {
                unhandled.push((v, t));
            }
        }
    }
    unhandled
}

fn commit_else_restitute_outer(
    ctx: &ElseCtx<'_>,
    call_slot: usize,
    v: ValueId,
    default_rest: DefaultRestitute,
    tags: &[SymId],
    plan: &mut RestitutionPlan,
) {
    let tag_set: BTreeSet<SymId> = tags.iter().copied().collect();
    plan.moved_outer.entry(ctx.eh_nid).or_default().push(v);
    plan.push_owned_outer(ctx.body, v);
    for &(atom, h_rid) in ctx.arm_list {
        if tag_set.contains(&atom) {
            plan.push_restituted(
                h_rid,
                RestituteEntry {
                    value: v,
                    source_node: ctx.call_nid,
                    tag: atom,
                },
            );
        } else if let Some(dead) = plan.region_dead_values.get_mut(h_rid) {
            dead.insert(v);
        }
    }
    if let Some(def_rid) = ctx.default_arm {
        record_default_arm(plan, def_rid, v, ctx.call_nid, default_rest);
    }
    let unhandled = collect_unhandled(ctx, tags, v);
    register_restituted_call(plan, ctx.call_nid, call_slot, tags, unhandled);
}

#[expect(
    clippy::too_many_arguments,
    reason = "commits Pattern B forwarded-param ElseHandle restitution across borrows and plan tables"
)]
fn commit_else_restitute_fwd(
    ctx: &ElseCtx<'_>,
    call_slot: usize,
    k: usize,
    v_parent: ValueId,
    default_rest: DefaultRestitute,
    tags: &[SymId],
    borrows: &mut BorrowPlan,
    plan: &mut RestitutionPlan,
) {
    let tag_set: BTreeSet<SymId> = tags.iter().copied().collect();
    if let Some(modes) = borrows.node_input_modes.get_mut(ctx.eh_nid)
        && let Some(m) = modes.get_mut(k)
    {
        *m = OwnershipMode::Owned;
    }
    if let Some(modes) = borrows.region_param_modes.get_mut(ctx.body)
        && let Some(m) = modes.get_mut(k)
    {
        *m = OwnershipMode::Owned;
    }
    for &(atom, h_rid) in ctx.arm_list {
        if let Some(&hp) = ctx
            .module
            .regions
            .get(h_rid)
            .and_then(|r| r.params.get(k + 1))
        {
            if tag_set.contains(&atom) {
                plan.push_restituted(
                    h_rid,
                    RestituteEntry {
                        value: hp,
                        source_node: ctx.call_nid,
                        tag: atom,
                    },
                );
            } else if let Some(dead) = plan.region_dead_values.get_mut(h_rid) {
                dead.insert(hp);
            }
        }
    }
    if let Some(def_rid) = ctx.default_arm
        && let Some(&dp) = ctx
            .module
            .regions
            .get(def_rid)
            .and_then(|r| r.params.get(k + 1))
    {
        record_default_arm(plan, def_rid, dp, ctx.call_nid, default_rest);
    }
    let unhandled = collect_unhandled(ctx, tags, v_parent);
    register_restituted_call(plan, ctx.call_nid, call_slot, tags, unhandled);
}

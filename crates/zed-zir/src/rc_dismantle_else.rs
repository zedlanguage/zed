//! Composition of §2.4.2 (`DismantleTake` / residual shells) with §2.4.1
//! (`Restitute`) for inline `ElseHandle` patterns such as
//! `state with { xs = state.xs.set(i, v) else #outOfBounds -> state.xs }`.

use std::collections::BTreeSet;

use zed_intern::SymId;

use crate::ir::{NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin};
use crate::rc_dismantle::{
    AggScan, DismantleCtx, DropLoc, ElseNodeRef, replace_drop_with_residual,
};
use crate::rc_dismantle_layout::{
    AggregateOwnershipLayout, FieldSlotInfo, RecordWithRefillIndex, SlotMask,
};
use crate::rc_liveness::LastUseSite;
use crate::rc_outcomes::{RestitutedCallSite, ShellRefill};
use crate::rc_restitute_plan::node_children_mention;
use crate::rc_reuse::RcOp;

struct ElseBodyTake {
    get_nid: NodeId,
    info: FieldSlotInfo,
    dst: ValueId,
    call_nid: NodeId,
    call_slot: usize,
    tags: Vec<SymId>,
}

/// Composes §2.4.2 (`DismantleTake`) with §2.4.1 (`Restitute`) when `agg` is
/// dismantled inside `ElseBody` and refilled via `ShellRefill` on untouched
/// failure arms before a parent `RecordWith` refill or `DropResidual`.
#[expect(
    clippy::too_many_arguments,
    reason = "composes ElseHandle residual-shell dismantle using the region's shared RecordWith index"
)]
pub(crate) fn try_apply_else_shell_dismantle(
    ctx: &mut DismantleCtx<'_>,
    rid: RegionId,
    agg: ValueId,
    layout: &AggregateOwnershipLayout,
    scan: &AggScan,
    eh_ref: ElseNodeRef,
    node_order: &[NodeId],
    rw_index: &mut Option<RecordWithRefillIndex>,
) -> Option<SlotMask> {
    let ElseNodeRef {
        pos: eh_pos,
        body,
        arms,
        default_arm,
    } = eh_ref;
    if scan.min_take_pos > eh_pos {
        return None;
    }
    let body_take = find_else_body_dismantle_call(ctx, body, agg, layout)?;
    if scan
        .last_slot_read
        .get(&body_take.info.field_index)
        .is_some_and(|&p| p >= eh_pos)
    {
        return None;
    }
    let drop_ending = verify_parent_shell_ending(
        ctx,
        rid,
        layout,
        scan,
        eh_pos,
        body_take.info.mask,
        node_order,
        rw_index,
    )?;

    let arm_list: Vec<(SymId, RegionId)> = ctx
        .module
        .else_arms(arms)
        .unwrap_or(&[])
        .iter()
        .map(|a| (a.atom, a.handler))
        .collect();
    let handlers =
        collect_verified_handler_actions(ctx, agg, layout, &body_take, &arm_list, default_arm)?;

    commit_else_shell_dismantle(
        ctx,
        agg,
        layout,
        &body_take,
        &arm_list,
        default_arm,
        handlers,
        drop_ending,
    );
    Some(body_take.info.mask)
}

/// Returns `Some(None)` for valid `RecordWith` refill ending, `Some(Some(loc))` for valid
/// `Drop(agg)` ending, or `None` when the parent ending is incompatible.
#[expect(
    clippy::too_many_arguments,
    reason = "verifies parent RecordWith refill mask or Drop site using shared region index"
)]
fn verify_parent_shell_ending(
    ctx: &DismantleCtx<'_>,
    rid: RegionId,
    layout: &AggregateOwnershipLayout,
    scan: &AggScan,
    eh_pos: usize,
    slot_mask: u64,
    node_order: &[NodeId],
    rw_index: &mut Option<RecordWithRefillIndex>,
) -> Option<Option<DropLoc>> {
    match (scan.with_node, scan.drop_site) {
        (Some((w_pos, w_nid, first_sym)), None) if w_pos > eh_pos => {
            let idx = rw_index.get_or_insert_with(|| {
                RecordWithRefillIndex::build(ctx.module, ctx.liveness, rid, node_order)
            });
            let refill = idx.trace_refill_mask(ctx.module, layout, w_nid, first_sym)?;
            ((refill & slot_mask) == slot_mask).then_some(None)
        }
        (None, Some(loc)) => Some(Some(loc)),
        _ => None,
    }
}

fn collect_verified_handler_actions(
    ctx: &DismantleCtx<'_>,
    agg: ValueId,
    layout: &AggregateOwnershipLayout,
    body_take: &ElseBodyTake,
    arm_list: &[(SymId, RegionId)],
    default_arm: Option<RegionId>,
) -> Option<Vec<(SymId, RegionId, Option<NodeId>)>> {
    let tag_set: BTreeSet<SymId> = body_take.tags.iter().copied().collect();
    let mut actions = Vec::new();
    for &(atom, h_rid) in arm_list {
        let h_get = check_handler_agg_access(ctx, h_rid, agg, layout, body_take.info)?;
        if h_get.is_some() && !tag_set.contains(&atom) {
            return None;
        }
        if tag_set.contains(&atom) {
            actions.push((atom, h_rid, h_get));
        }
    }
    if let Some(def_rid) = default_arm {
        let d_get = check_handler_agg_access(ctx, def_rid, agg, layout, body_take.info)?;
        let (all_atoms, unknown) = ctx
            .outcomes
            .node_possible_atoms(ctx.module, body_take.call_nid);
        let uncaught: Vec<SymId> = all_atoms
            .into_iter()
            .filter(|a| !arm_list.iter().any(|&(arm_a, _)| arm_a == *a))
            .collect();
        let all_untouched =
            !unknown && !uncaught.is_empty() && uncaught.iter().all(|a| tag_set.contains(a));
        let all_tags_explicit = body_take
            .tags
            .iter()
            .all(|t| arm_list.iter().any(|&(a, _)| a == *t));
        if d_get.is_some() && !all_untouched {
            return None;
        }
        if !all_untouched && !all_tags_explicit {
            return None;
        }
        if all_untouched && let Some(&first_uncaught) = uncaught.first() {
            actions.push((first_uncaught, def_rid, d_get));
        }
    }
    Some(actions)
}

#[expect(
    clippy::too_many_arguments,
    reason = "commits DismantleTake, Restitute, ShellRefill, and DropResidual across ElseHandle regions"
)]
fn commit_else_shell_dismantle(
    ctx: &mut DismantleCtx<'_>,
    agg: ValueId,
    layout: &AggregateOwnershipLayout,
    body_take: &ElseBodyTake,
    arm_list: &[(SymId, RegionId)],
    default_arm: Option<RegionId>,
    handlers: Vec<(SymId, RegionId, Option<NodeId>)>,
    drop_ending: Option<DropLoc>,
) {
    let mut unhandled_drops = Vec::new();
    if default_arm.is_none() {
        for &t in &body_take.tags {
            if !arm_list.iter().any(|&(a, _)| a == t) {
                unhandled_drops.push((body_take.dst, t));
            }
        }
    }

    if let Some(pre) = ctx.pre_map.get_mut(body_take.get_nid) {
        pre.push(RcOp::DismantleTake {
            agg,
            field_index: body_take.info.field_index,
            slot_mask: body_take.info.mask,
            dst: body_take.dst,
        });
    }
    merge_else_restituted_call(ctx, body_take, unhandled_drops);

    for (tag, h_rid, h_get) in handlers {
        commit_single_handler_refill(ctx, agg, body_take, tag, h_rid, h_get);
    }

    if let Some(loc) = drop_ending {
        let remaining_mask = layout.full_mask & !body_take.info.mask;
        replace_drop_with_residual(ctx, loc, agg, remaining_mask);
    }
}

fn merge_else_restituted_call(
    ctx: &mut DismantleCtx<'_>,
    body_take: &ElseBodyTake,
    unhandled_drops: Vec<(ValueId, SymId)>,
) {
    let entry = ctx
        .restituted_calls
        .entry(body_take.call_nid)
        .or_insert_with(|| RestitutedCallSite {
            slot_mask: 0,
            tags: Vec::new(),
            unhandled_drops: Vec::new(),
        });
    entry.slot_mask |= 1u64 << body_take.call_slot;
    for &t in &body_take.tags {
        if !entry.tags.contains(&t) {
            entry.tags.push(t);
        }
    }
    for pair in unhandled_drops {
        if !entry.unhandled_drops.contains(&pair) {
            entry.unhandled_drops.push(pair);
        }
    }
}

fn commit_single_handler_refill(
    ctx: &mut DismantleCtx<'_>,
    agg: ValueId,
    body_take: &ElseBodyTake,
    tag: SymId,
    h_rid: RegionId,
    h_get: Option<NodeId>,
) {
    if let Some(hplan) = ctx.regions.get_mut(h_rid) {
        hplan.entry_ops.insert(
            0,
            RcOp::Restitute {
                value: body_take.dst,
                source_node: body_take.call_nid,
                tag,
            },
        );
        if h_get.is_none() {
            hplan.entry_ops.insert(1, RcOp::Drop(body_take.dst));
        }
    }
    if let Some(get_nid) = h_get {
        let h_dst = ctx
            .module
            .node_outputs(get_nid)
            .and_then(|o| o.first())
            .copied()
            .unwrap_or(body_take.dst);
        ctx.refill_sites
            .entry(h_rid)
            .or_default()
            .push(ShellRefill {
                agg,
                value: body_take.dst,
                field_name: body_take.info.field_name,
                field_index: body_take.info.field_index,
                slot_mask: body_take.info.mask,
            });
        if let Some(pre) = ctx.pre_map.get_mut(get_nid) {
            pre.push(RcOp::DismantleTake {
                agg,
                field_index: body_take.info.field_index,
                slot_mask: body_take.info.mask,
                dst: h_dst,
            });
        }
    }
}

fn find_else_body_dismantle_call(
    ctx: &DismantleCtx<'_>,
    body: RegionId,
    agg: ValueId,
    layout: &AggregateOwnershipLayout,
) -> Option<ElseBodyTake> {
    let (Some(breg), Some(rplan)) = (ctx.module.regions.get(body), ctx.regions.get(body)) else {
        return None;
    };
    if breg.results.len() != 1 {
        return None;
    }
    let res = breg.results[0];
    let def = ctx.module.values.get(res)?;
    let ValueOrigin::NodeOutput {
        node: call_nid,
        index: 0,
    } = def.origin
    else {
        return None;
    };
    if def.region != body {
        return None;
    }
    let border = &rplan.node_order;
    let (get_nid, info, dst) = find_single_body_agg_get(ctx, border, agg, layout)?;
    let call_inputs = ctx.module.node_inputs(call_nid)?;
    let mut call_slot: Option<usize> = None;
    for (slot, &inp) in call_inputs.iter().enumerate() {
        if inp == dst {
            if call_slot.is_some() || slot >= 64 {
                return None;
            }
            call_slot = Some(slot);
        }
    }
    let call_slot = call_slot?;
    if ctx
        .pre_map
        .get(call_nid)
        .is_some_and(|ops| ops.contains(&RcOp::Dup(dst)))
    {
        return None;
    }
    let call_pos = border.iter().position(|&n| n == call_nid)?;
    if ctx.liveness.is_live_after(dst, call_pos as u32) {
        return None;
    }
    for &nid in border {
        if nid != call_nid
            && (ctx
                .module
                .node_inputs(nid)
                .is_some_and(|ins| ins.contains(&dst))
                || node_children_mention(ctx.module, ctx.liveness, nid, dst))
        {
            return None;
        }
    }
    let tags = ctx
        .outcomes
        .node_untouched_tags(ctx.module, call_nid, call_slot);
    (!tags.is_empty()).then_some(ElseBodyTake {
        get_nid,
        info,
        dst,
        call_nid,
        call_slot,
        tags,
    })
}

fn first_output(ctx: &DismantleCtx<'_>, nid: NodeId) -> Option<ValueId> {
    ctx.module
        .node_outputs(nid)
        .and_then(|o| o.first().copied())
}

fn find_single_body_agg_get(
    ctx: &DismantleCtx<'_>,
    border: &[NodeId],
    agg: ValueId,
    layout: &AggregateOwnershipLayout,
) -> Option<(NodeId, FieldSlotInfo, ValueId)> {
    let mut found_get: Option<(NodeId, FieldSlotInfo, ValueId)> = None;
    for &nid in border {
        let node = ctx.module.nodes.get(nid)?;
        if node_children_mention(ctx.module, ctx.liveness, nid, agg) {
            return None;
        }
        if !ctx
            .module
            .node_inputs(nid)
            .is_some_and(|ins| ins.contains(&agg))
        {
            continue;
        }
        match node.kind {
            NodeKind::Prim(op @ (PrimOp::RecordGet(_) | PrimOp::TupleGet(_))) => {
                let info = layout.field_for_op(op)?;
                if info.slot_count == 0 {
                    continue;
                }
                if found_get.is_some() {
                    return None;
                }
                let dst = first_output(ctx, nid)?;
                found_get = Some((nid, info, dst));
            }
            _ => return None,
        }
    }
    found_get
}

/// Checks how an `ElseHandler` region accesses `agg`. Returns `None` if unsafe,
/// `Some(None)` if `h_rid` does not read `info`'s slot, or `Some(Some(get_nid))`
/// for a single live `RecordGet`/`TupleGet` of `info`.
fn check_handler_agg_access(
    ctx: &DismantleCtx<'_>,
    h_rid: RegionId,
    agg: ValueId,
    layout: &AggregateOwnershipLayout,
    info: FieldSlotInfo,
) -> Option<Option<NodeId>> {
    let hreg = ctx.module.regions.get(h_rid)?;
    if hreg.results.contains(&agg) {
        return None;
    }
    let mut found_get: Option<NodeId> = None;
    for &nid in &hreg.nodes {
        let node = ctx.module.nodes.get(nid)?;
        if node_children_mention(ctx.module, ctx.liveness, nid, agg) {
            return None;
        }
        if !ctx
            .module
            .node_inputs(nid)
            .is_some_and(|ins| ins.contains(&agg))
        {
            continue;
        }
        match node.kind {
            NodeKind::Prim(op @ (PrimOp::RecordGet(_) | PrimOp::TupleGet(_))) => {
                let f = layout.field_for_op(op)?;
                if (f.mask & info.mask) == 0 {
                    continue;
                }
                if f.mask != info.mask || found_get.is_some() {
                    return None;
                }
                let dst = first_output(ctx, nid)?;
                if ctx.liveness.last_use(dst) == LastUseSite::Unused {
                    return None;
                }
                found_get = Some(nid);
            }
            _ => return None,
        }
    }
    Some(found_get)
}

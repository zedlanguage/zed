//! Dying-aggregate field-take (`DismantleTake` / `DropResidual`) planning
//! (`design/05-compilation-and-runtime/01-zir-and-memory.md` §2.4.2).
//!
//! Detects dying owned `Record` and `Tuple` values whose refcounted fields are
//! projected for immediate consumption or `RecordWith` update, moving those
//! slots out at `rc == 1` into residual shells and releasing remaining sibling
//! slots via `DropResidual`.

use std::collections::{BTreeMap, BTreeSet};

use zed_ds::DenseMap;
use zed_intern::SymId;

use crate::facts::AliasClass;
use crate::ir::{NodeId, NodeKind, PrimOp, Region, RegionId, ValueId, ZirModule};
use crate::rc_borrow::value_needs_rc;
use crate::rc_dismantle_else::try_apply_else_shell_dismantle;
pub use crate::rc_dismantle_layout::{
    AggregateOwnershipLayout, FieldSlotInfo, SlotMask, compute_ownership_layout,
};
use crate::rc_dismantle_layout::{RecordWithRefillIndex, resolve_region_ownership_layouts};
use crate::rc_liveness::{LastUseSite, ModuleLiveness, collect_child_regions};
use crate::rc_model::RegionRcPlan;
use crate::rc_outcomes::{CalleeRestituteMap, ModuleOutcomes, RestitutedCallSite, ShellRefill};
use crate::rc_plan::OwnershipMode;
use crate::rc_reuse::RcOp;

/// Context passed into the module-wide dismantle planner.
pub(crate) struct DismantleCtx<'a> {
    pub(crate) module: &'a ZirModule,
    pub(crate) liveness: &'a ModuleLiveness,
    pub(crate) outcomes: &'a ModuleOutcomes,
    pub(crate) callee_restitute: &'a CalleeRestituteMap,
    pub(crate) aliases: &'a DenseMap<ValueId, AliasClass>,
    pub(crate) regions: &'a mut DenseMap<RegionId, RegionRcPlan>,
    pub(crate) pre_map: &'a mut DenseMap<NodeId, Vec<RcOp>>,
    pub(crate) post_map: &'a mut DenseMap<NodeId, Vec<RcOp>>,
    pub(crate) moved_outer: &'a BTreeMap<NodeId, Vec<ValueId>>,
    pub(crate) restituted_calls: &'a mut BTreeMap<NodeId, RestitutedCallSite>,
    pub(crate) refill_sites: &'a mut BTreeMap<RegionId, Vec<ShellRefill>>,
}

#[derive(Clone, Copy)]
pub(crate) struct FieldTakeCand {
    pub(crate) pos: usize,
    pub(crate) nid: NodeId,
    pub(crate) info: FieldSlotInfo,
    pub(crate) dst: ValueId,
}

pub(crate) type DropLoc = (NodeId, usize);

#[derive(Clone, Copy)]
pub(crate) struct ElseNodeRef {
    pub(crate) pos: usize,
    pub(crate) body: RegionId,
    pub(crate) arms: crate::ir::IdSpan,
    pub(crate) default_arm: Option<RegionId>,
}

#[derive(Default)]
pub(crate) struct AggScan {
    pub(crate) takes: Vec<FieldTakeCand>,
    pub(crate) last_slot_read: BTreeMap<u32, usize>,
    pub(crate) has_dup: bool,
    pub(crate) escaped: bool,
    pub(crate) min_take_pos: usize,
    pub(crate) with_node: Option<(usize, NodeId, SymId)>,
    pub(crate) else_node: Option<ElseNodeRef>,
    pub(crate) drop_site: Option<DropLoc>,
}

/// Plans `DismantleTake` + `DropResidual` (and Version 2 `ElseHandle` shell refill)
/// across every region in `O(V + E)` time.
pub(crate) fn plan_module_dismantle(ctx: &mut DismantleCtx<'_>) {
    let rids: Vec<RegionId> = ctx.liveness.region_postorder.clone();
    for rid in rids {
        plan_region_dismantle(ctx, rid);
    }
}

fn plan_region_dismantle(ctx: &mut DismantleCtx<'_>, rid: RegionId) {
    let Some(region) = ctx.module.regions.get(rid) else {
        return;
    };
    let Some(rplan) = ctx.regions.get(rid) else {
        return;
    };
    let node_order = rplan.node_order.clone();
    let owned_set = collect_region_owned_candidates(ctx, rid, rplan);
    if owned_set.is_empty() {
        return;
    }

    let layouts = resolve_region_ownership_layouts(ctx.module, &owned_set);
    if layouts.is_empty() {
        return;
    }
    let mut scans: BTreeMap<ValueId, AggScan> = layouts
        .keys()
        .map(|&vid| (vid, AggScan::default()))
        .collect();

    scan_region_agg_uses(ctx, rid, region, &node_order, &layouts, &mut scans);

    let mut rw_index: Option<RecordWithRefillIndex> = None;
    for ((agg, scan), (_, layout)) in scans.into_iter().zip(layouts.iter()) {
        if scan.has_dup || scan.escaped {
            continue;
        }
        let barrier = if let Some(eh) = scan.else_node {
            let m = try_apply_else_shell_dismantle(
                ctx,
                rid,
                agg,
                layout,
                &scan,
                eh,
                &node_order,
                &mut rw_index,
            )
            .unwrap_or(0);
            (scan.min_take_pos.max(eh.pos + 1), m)
        } else {
            (scan.min_take_pos, 0)
        };
        apply_direct_dismantle(
            ctx,
            rid,
            (agg, layout, &scan),
            &node_order,
            &mut rw_index,
            barrier,
        );
    }
}

fn collect_region_owned_candidates(
    ctx: &DismantleCtx<'_>,
    rid: RegionId,
    rplan: &RegionRcPlan,
) -> Vec<ValueId> {
    let Some(region) = ctx.module.regions.get(rid) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    let mut consider = |vid: ValueId| {
        if !value_needs_rc(ctx.module, vid) || ctx.callee_restitute.is_restitutable_value(rid, vid)
        {
            return;
        }
        let alias = ctx.aliases.get(vid).copied().unwrap_or(AliasClass::Unknown);
        if !matches!(alias, AliasClass::Shared | AliasClass::Borrowed) {
            out.push(vid);
        }
    };
    for (idx, &p) in region.params.iter().enumerate() {
        if rplan.param_modes.get(idx).copied() == Some(OwnershipMode::Owned) {
            consider(p);
        }
    }
    if let Some(owner_nid) = ctx.liveness.region_owner.get(rid).copied().flatten()
        && let Some(owner_node) = ctx.module.nodes.get(owner_nid)
        && matches!(owner_node.kind, NodeKind::Gamma { .. })
        && let Some(moved) = ctx.moved_outer.get(&owner_nid)
    {
        for &ov in moved {
            consider(ov);
        }
    }
    for &op in &rplan.entry_ops {
        if let RcOp::Restitute { value, .. } = op {
            consider(value);
        }
    }
    for &nid in &region.nodes {
        for &ov in ctx.module.node_outputs(nid).unwrap_or(&[]) {
            consider(ov);
        }
    }
    out.sort_unstable();
    out.dedup();
    out
}

fn scan_region_agg_uses(
    ctx: &DismantleCtx<'_>,
    rid: RegionId,
    region: &Region,
    node_order: &[NodeId],
    layouts: &BTreeMap<ValueId, AggregateOwnershipLayout>,
    scans: &mut BTreeMap<ValueId, AggScan>,
) {
    for &op in ctx
        .regions
        .get(rid)
        .into_iter()
        .flat_map(|rplan| rplan.entry_ops.iter().chain(rplan.exit_ops.iter()))
    {
        record_rc_op_on_scans(op, None, scans);
    }
    for &res in &region.results {
        if let Some(sc) = scans.get_mut(&res) {
            sc.escaped = true;
        }
    }

    let tracked_outer: Vec<ValueId> = scans
        .keys()
        .copied()
        .filter(|&vid| ctx.module.values.get(vid).is_some_and(|d| d.region != rid))
        .collect();
    let moved_child_uses = ctx
        .liveness
        .collect_child_uses_for_tracked(rid, &tracked_outer);

    let mut child_buf: Vec<RegionId> = Vec::new();
    for (pos, &nid) in node_order.iter().enumerate() {
        for &op in ctx.pre_map.get(nid).into_iter().flatten() {
            record_rc_op_on_scans(op, None, scans);
        }
        for (idx, &op) in ctx.post_map.get(nid).into_iter().flatten().enumerate() {
            record_rc_op_on_scans(op, Some((nid, idx)), scans);
        }
        scan_node_agg_use(
            ctx,
            pos,
            nid,
            layouts,
            &moved_child_uses,
            scans,
            &mut child_buf,
        );
    }
}

fn record_rc_op_on_scans(
    op: RcOp,
    drop_loc: Option<DropLoc>,
    scans: &mut BTreeMap<ValueId, AggScan>,
) {
    match op {
        RcOp::Dup(v) => {
            if let Some(sc) = scans.get_mut(&v) {
                sc.has_dup = true;
            }
        }
        RcOp::Drop(v) => {
            if let Some(sc) = scans.get_mut(&v) {
                if sc.drop_site.is_some() {
                    sc.escaped = true;
                } else {
                    sc.drop_site = drop_loc;
                }
            }
        }
        _ => {}
    }
}

fn scan_node_agg_use(
    ctx: &DismantleCtx<'_>,
    pos: usize,
    nid: NodeId,
    layouts: &BTreeMap<ValueId, AggregateOwnershipLayout>,
    moved_child_uses: &BTreeMap<RegionId, Vec<ValueId>>,
    scans: &mut BTreeMap<ValueId, AggScan>,
    child_buf: &mut Vec<RegionId>,
) {
    let Some(node) = ctx.module.nodes.get(nid) else {
        return;
    };
    let inputs = ctx.module.node_inputs(nid).unwrap_or(&[]);
    let outputs = ctx.module.node_outputs(nid).unwrap_or(&[]);

    match node.kind {
        NodeKind::Prim(op @ (PrimOp::RecordGet(_) | PrimOp::TupleGet(_))) => {
            if let Some(&agg) = inputs.first()
                && let Some(sc) = scans.get_mut(&agg)
                && let Some(layout) = layouts.get(&agg)
            {
                if let Some(info) = layout.field_for_op(op) {
                    if info.slot_count > 0 {
                        sc.last_slot_read.insert(info.field_index, pos);
                        if let Some(&dst) = outputs.first()
                            && value_needs_rc(ctx.module, dst)
                            && ctx.liveness.last_use(dst) != LastUseSite::Unused
                        {
                            sc.takes.push(FieldTakeCand {
                                pos,
                                nid,
                                info,
                                dst,
                            });
                        }
                    }
                } else {
                    sc.escaped = true;
                }
            }
        }
        NodeKind::Prim(PrimOp::RecordWith(sym)) => {
            if let Some(&agg) = inputs.first()
                && let Some(sc) = scans.get_mut(&agg)
            {
                if sc.with_node.is_some() || inputs.get(1) == Some(&agg) {
                    sc.escaped = true;
                } else {
                    sc.with_node = Some((pos, nid, sym));
                }
            }
            if let Some(&rhs) = inputs.get(1)
                && inputs.first() != Some(&rhs)
                && let Some(sc) = scans.get_mut(&rhs)
            {
                sc.escaped = true;
            }
        }
        NodeKind::ElseHandle { .. } => scan_else_node_agg(
            ctx,
            pos,
            node.kind,
            inputs,
            moved_child_uses,
            scans,
            child_buf,
        ),
        _ => mark_inputs_and_children_barrier(
            ctx,
            pos,
            node.kind,
            inputs,
            moved_child_uses,
            scans,
            child_buf,
        ),
    }
}

fn scan_else_node_agg(
    ctx: &DismantleCtx<'_>,
    pos: usize,
    kind: NodeKind,
    inputs: &[ValueId],
    moved_child_uses: &BTreeMap<RegionId, Vec<ValueId>>,
    scans: &mut BTreeMap<ValueId, AggScan>,
    child_buf: &mut Vec<RegionId>,
) {
    for &inp in inputs {
        if let Some(sc) = scans.get_mut(&inp) {
            sc.escaped = true;
        }
    }
    child_buf.clear();
    let _ = collect_child_regions(ctx.module, kind, child_buf);
    let mut touched: BTreeSet<ValueId> = BTreeSet::new();
    for &child in child_buf.iter() {
        let extra = moved_child_uses.get(&child).map_or(&[][..], Vec::as_slice);
        for &ov in ctx.liveness.top_captures(child).iter().chain(extra) {
            if scans.contains_key(&ov) {
                touched.insert(ov);
            }
        }
    }
    if let NodeKind::ElseHandle {
        body,
        arms,
        default_arm,
    } = kind
    {
        for ov in touched {
            if let Some(sc) = scans.get_mut(&ov) {
                if let Some(prev) = sc.else_node {
                    sc.min_take_pos = sc.min_take_pos.max(prev.pos + 1);
                }
                sc.else_node = Some(ElseNodeRef {
                    pos,
                    body,
                    arms,
                    default_arm,
                });
            }
        }
    }
}

fn mark_inputs_and_children_barrier(
    ctx: &DismantleCtx<'_>,
    pos: usize,
    kind: NodeKind,
    inputs: &[ValueId],
    moved_child_uses: &BTreeMap<RegionId, Vec<ValueId>>,
    scans: &mut BTreeMap<ValueId, AggScan>,
    child_buf: &mut Vec<RegionId>,
) {
    let barrier_pos = pos + 1;
    for &inp in inputs {
        if let Some(sc) = scans.get_mut(&inp) {
            sc.min_take_pos = sc.min_take_pos.max(barrier_pos);
        }
    }
    child_buf.clear();
    let _ = collect_child_regions(ctx.module, kind, child_buf);
    for &child in child_buf.iter() {
        let extra = moved_child_uses.get(&child).map_or(&[][..], Vec::as_slice);
        for &ov in ctx.liveness.top_captures(child).iter().chain(extra) {
            if let Some(sc) = scans.get_mut(&ov) {
                sc.min_take_pos = sc.min_take_pos.max(barrier_pos);
            }
        }
    }
}

fn apply_direct_dismantle(
    ctx: &mut DismantleCtx<'_>,
    rid: RegionId,
    target: (ValueId, &AggregateOwnershipLayout, &AggScan),
    node_order: &[NodeId],
    rw_index: &mut Option<RecordWithRefillIndex>,
    barrier: (usize, SlotMask),
) {
    let (agg, layout, scan) = target;
    let (min_pos, pre_taken_mask) = barrier;
    if scan.takes.is_empty() {
        return;
    }
    let (limit_pos, refilled_mask) = match (scan.with_node, scan.drop_site) {
        (Some((w_pos, w_nid, first_sym)), None) => {
            let idx = rw_index.get_or_insert_with(|| {
                RecordWithRefillIndex::build(ctx.module, ctx.liveness, rid, node_order)
            });
            let Some(mask) = idx.trace_refill_mask(ctx.module, layout, w_nid, first_sym) else {
                return;
            };
            (Some(w_pos), Some(mask))
        }
        (None, Some(_)) => (None, None),
        _ => return,
    };

    let mut chosen: Vec<FieldTakeCand> = Vec::new();
    let mut taken_mask: SlotMask = pre_taken_mask;
    for &cand in &scan.takes {
        if cand.pos < min_pos
            || limit_pos.is_some_and(|lp| cand.pos >= lp)
            || scan.last_slot_read.get(&cand.info.field_index).copied() != Some(cand.pos)
            || refilled_mask.is_some_and(|rf| (rf & cand.info.mask) != cand.info.mask)
            || (taken_mask & cand.info.mask) != 0
        {
            continue;
        }
        taken_mask |= cand.info.mask;
        chosen.push(cand);
    }
    if chosen.is_empty() {
        return;
    }
    for cand in chosen {
        if let Some(pre) = ctx.pre_map.get_mut(cand.nid) {
            pre.push(RcOp::DismantleTake {
                agg,
                field_index: cand.info.field_index,
                slot_mask: cand.info.mask,
                dst: cand.dst,
            });
        }
    }
    if let Some(drop_loc) = scan.drop_site {
        let remaining_mask = layout.full_mask & !taken_mask;
        replace_drop_with_residual(ctx, drop_loc, agg, remaining_mask);
    }
}

pub(crate) fn replace_drop_with_residual(
    ctx: &mut DismantleCtx<'_>,
    loc: DropLoc,
    agg: ValueId,
    remaining_mask: SlotMask,
) {
    let (nid, idx) = loc;
    if let Some(post) = ctx.post_map.get_mut(nid)
        && matches!(
            post.get(idx),
            Some(RcOp::Drop(v) | RcOp::DropResidual { agg: v, .. }) if *v == agg
        )
    {
        post[idx] = RcOp::DropResidual {
            agg,
            remaining_mask,
        };
    }
}

//! [`NodeKind::ParFork`] and [`NodeKind::DagSchedule`] compaction and
//! attached-plan remapping helpers for [`super::compact`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_zir::{
    DagSchedulePlan, ElseArm, IdSpan, NodeId, NodeKind, ParForkPlan, RegionId, ValueId, ZirModule,
};

/// Remaps a [`NodeKind::ElseHandle`] node's handler-region span into `out`.
pub(super) fn remap_else_handle_kind(
    module: &ZirModule,
    body: RegionId,
    arms: IdSpan,
    default_arm: Option<RegionId>,
    region_map: &[Option<RegionId>],
    out: &mut ZirModule,
) -> NodeKind {
    let map_r = |r: RegionId| region_map[r.index()].unwrap_or(r);
    let start = u32::try_from(out.else_arm_pool.len()).unwrap_or(u32::MAX);
    for arm in module.else_arms(arms).unwrap_or(&[]) {
        out.else_arm_pool.push(ElseArm {
            atom: arm.atom,
            handler: map_r(arm.handler),
        });
    }
    let len = u32::try_from(out.else_arm_pool.len())
        .unwrap_or(0)
        .saturating_sub(start);
    NodeKind::ElseHandle {
        body: map_r(body),
        arms: IdSpan::new(start, len),
        default_arm: default_arm.map(map_r),
    }
}

/// Enqueues all child regions referenced by structured node `kind` during compaction BFS.
pub(super) fn enqueue_child_regions(
    module: &ZirModule,
    kind: NodeKind,
    region_map: &mut [Option<RegionId>],
    next_r: &mut u32,
    queue: &mut Vec<RegionId>,
) {
    match kind {
        NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => {
            super::compact::visit_region(body, region_map, next_r, queue);
        }
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                super::compact::visit_region(br, region_map, next_r, queue);
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            super::compact::visit_region(body, region_map, next_r, queue);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                super::compact::visit_region(arm.handler, region_map, next_r, queue);
            }
            if let Some(def) = default_arm {
                super::compact::visit_region(def, region_map, next_r, queue);
            }
        }
        _ => {}
    }
}

/// Remaps a [`NodeKind::ParFork`] node's branch-region span into `out`.
pub(super) fn remap_par_fork_kind(
    module: &ZirModule,
    spec: (zed_zir::JoinMode, zed_zir::ForkMode, u32, IdSpan),
    region_map: &[Option<RegionId>],
    out: &mut ZirModule,
) -> NodeKind {
    let (join_mode, fork_mode, spec_arm_mask, branches) = spec;
    let map_r = |r: RegionId| region_map[r.index()].unwrap_or(r);
    let start = u32::try_from(out.region_pool.len()).unwrap_or(u32::MAX);
    for &br in module.par_fork_branches(branches).unwrap_or(&[]) {
        out.region_pool.push(map_r(br));
    }
    let len = u32::try_from(out.region_pool.len())
        .unwrap_or(0)
        .saturating_sub(start);
    NodeKind::ParFork {
        join_mode,
        fork_mode,
        spec_arm_mask,
        branches: IdSpan::new(start, len),
    }
}

/// Remaps a [`NodeKind::DagSchedule`] node's chunk-region span and pushes its
/// remapped [`DagSchedulePlan`] into `out`.
pub(super) fn remap_dag_schedule_kind(
    module: &ZirModule,
    old_nid: NodeId,
    spec: (zed_zir::ForkMode, IdSpan, u32),
    region_map: &[Option<RegionId>],
    node_map: &[Option<NodeId>],
    out: &mut ZirModule,
) -> NodeKind {
    let (fork_mode, chunks, schedule_idx) = spec;
    let map_r = |r: RegionId| region_map[r.index()].unwrap_or(r);
    let start = u32::try_from(out.region_pool.len()).unwrap_or(u32::MAX);
    for &ch in module.dag_schedule_chunks(chunks).unwrap_or(&[]) {
        out.region_pool.push(map_r(ch));
    }
    let len = u32::try_from(out.region_pool.len())
        .unwrap_or(0)
        .saturating_sub(start);
    let new_idx = u32::try_from(out.dag_schedules.len()).unwrap_or(u32::MAX);
    if let Some(plan) = module.dag_schedule_plan(schedule_idx) {
        let new_nid = node_map[old_nid.index()].unwrap_or(old_nid);
        let new_chunks = plan
            .chunks
            .iter()
            .map(|c| {
                let mut cloned = c.clone();
                cloned.region = map_r(c.region);
                cloned
            })
            .collect();
        out.dag_schedules.push(DagSchedulePlan {
            node: new_nid,
            fork_mode: plan.fork_mode,
            chunks: new_chunks,
            edges: plan.edges.clone(),
            output_sources: plan.output_sources.clone(),
        });
    }
    NodeKind::DagSchedule {
        fork_mode,
        chunks: IdSpan::new(start, len),
        schedule_idx: new_idx,
    }
}

/// Remaps attached [`ParForkPlan`] metadata for all surviving `ParFork` nodes.
pub(super) fn remap_par_fork_plans(
    module: &ZirModule,
    node_map: &[Option<NodeId>],
    map_live: impl Fn(ValueId) -> Option<ValueId>,
    out: &mut ZirModule,
) {
    for plan in &module.par_fork_plans {
        if let Some(new_nid) = node_map.get(plan.node.index()).copied().flatten() {
            out.par_fork_plans.push(ParForkPlan {
                node: new_nid,
                branch_quanta: plan.branch_quanta.clone(),
                guard: plan.guard.and_then(&map_live),
                spec_mem_headroom_pct: plan.spec_mem_headroom_pct,
                cryptosafe: plan.cryptosafe,
            });
        }
    }
}

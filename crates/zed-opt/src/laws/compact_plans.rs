//! [`NodeKind::ParFork`] and [`NodeKind::DagSchedule`] compaction and
//! attached-plan remapping helpers for [`super::compact`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FxHashSet;
use zed_zir::{
    DagSchedulePlan, ElseArm, IdSpan, NodeId, NodeKind, ParForkPlan, RegionId, ValueDdgRank,
    ValueId, ZirModule,
};

use super::index::ModuleIndex;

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

/// Preserves module-level side tables (`ddg_ranks`, attached loop/frame/patch/splice/stream
/// plans, and intrinsic/`@cryptosafe`/`--cpu-tiers` metadata) across compaction.
pub(super) fn preserve_module_side_tables(
    module: &ZirModule,
    value_map: &[Option<ValueId>],
    map_live: impl Fn(ValueId) -> Option<ValueId>,
    out: &mut ZirModule,
) {
    for rank in &module.ddg_ranks {
        let Some(new_val) = value_map.get(rank.value.index()).copied().flatten() else {
            continue;
        };
        let new_src = match rank.source {
            Some(s) => match map_live(s) {
                Some(ns) => Some(ns),
                None => continue,
            },
            None => None,
        };
        out.ddg_ranks.push(ValueDdgRank::new(
            new_val,
            new_src,
            rank.edge_rank,
            rank.version_rank,
        ));
    }
    out.theta_plans = module.theta_plans.clone();
    out.frame_plans = module.frame_plans.clone();
    out.patch_plans = module.patch_plans.clone();
    out.splice_plans = module.splice_plans.clone();
    out.stream_plans = module.stream_plans.clone();
    out.intrinsics = module.intrinsics.clone();
    out.cryptosafe_funcs = module.cryptosafe_funcs.clone();
    out.memoized_funcs = module.memoized_funcs.clone();
    out.cpu_tiers = module.cpu_tiers.clone();
    out.tier_variants = module.tier_variants.clone();
    out.foreign_imports = module.foreign_imports.clone();
    out.c_exports = module.c_exports.clone();
}

/// Clones the attached [`DagSchedulePlan`] for a cloned `DagSchedule` node, updating chunk
/// region handles to `new_chunks` and returning the new `schedule_idx`.
pub(super) fn clone_dag_schedule_plan(
    module: &mut ZirModule,
    old_idx: u32,
    new_chunks: IdSpan,
) -> u32 {
    let new_idx = u32::try_from(module.dag_schedules.len()).unwrap_or(u32::MAX);
    let cloned_regions = module
        .dag_schedule_chunks(new_chunks)
        .unwrap_or(&[])
        .to_vec();
    if let Some(plan) = module.dag_schedule_plan(old_idx).cloned() {
        let chunks = plan
            .chunks
            .into_iter()
            .enumerate()
            .map(|(i, mut c)| {
                if let Some(&r) = cloned_regions.get(i) {
                    c.region = r;
                }
                c
            })
            .collect();
        module.dag_schedules.push(DagSchedulePlan {
            node: NodeId(0),
            fork_mode: plan.fork_mode,
            chunks,
            edges: plan.edges,
            output_sources: plan.output_sources,
        });
    }
    new_idx
}

/// Clones any [`ParForkPlan`] or updates the owner node of a cloned [`DagSchedulePlan`].
pub(super) fn attach_cloned_parallel_plan(
    module: &mut ZirModule,
    src_nid: NodeId,
    new_nid: NodeId,
    new_kind: NodeKind,
    map_val: impl Fn(ValueId) -> ValueId,
) {
    match new_kind {
        NodeKind::ParFork { .. } => {
            if let Some(plan) = module.par_fork_plan_for(src_nid).cloned() {
                module.par_fork_plans.push(ParForkPlan {
                    node: new_nid,
                    branch_quanta: plan.branch_quanta,
                    guard: plan.guard.map(map_val),
                    spec_mem_headroom_pct: plan.spec_mem_headroom_pct,
                    cryptosafe: plan.cryptosafe,
                });
            }
        }
        NodeKind::DagSchedule { schedule_idx, .. } => {
            if let Some(plan) = module.dag_schedules.get_mut(schedule_idx as usize) {
                plan.node = new_nid;
            }
        }
        _ => {}
    }
}

/// Iteratively checks whether `root` or any nested child region references any
/// value in `needles` as a node input or region result (`O(|subtree|)`).
pub(crate) fn region_tree_uses_any_set(
    module: &ZirModule,
    root: RegionId,
    needles: &FxHashSet<ValueId>,
) -> bool {
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        if reg.results.iter().any(|v| needles.contains(v)) {
            return true;
        }
        for &nid in &reg.nodes {
            if module
                .node_inputs(nid)
                .unwrap_or(&[])
                .iter()
                .any(|v| needles.contains(v))
            {
                return true;
            }
            super::purity_cache::for_each_child_region(module, nid, |ch| stack.push(ch));
        }
    }
    false
}

/// Returns `true` iff `pred` is a 2-arg `(k, v) -> bool` lambda whose value
/// parameter (`params[1]`) is completely unused in its region tree.
pub(crate) fn is_key_only_binary_pred(
    module: &ZirModule,
    idx: &ModuleIndex,
    pred: ValueId,
) -> bool {
    let Some(NodeKind::Lambda {
        body,
        param_count: 2,
        result_count: 1,
    }) = idx
        .producer(pred)
        .and_then(|p| module.nodes.get(p))
        .map(|n| n.kind)
    else {
        return false;
    };
    module.regions.get(body).is_some_and(|reg| {
        let mut val_param = FxHashSet::default();
        if let Some(&p1) = reg.params.get(1) {
            val_param.insert(p1);
        }
        reg.params.len() >= 2
            && reg.results.len() == 1
            && !region_tree_uses_any_set(module, body, &val_param)
            && !reg.nodes.iter().any(|&nid| {
                matches!(
                    module.nodes.get(nid).map(|n| n.kind),
                    Some(NodeKind::LoadParam { index: 1 })
                )
            })
    })
}

#[cfg(test)]
#[path = "compact_plans_tests.rs"]
mod tests;

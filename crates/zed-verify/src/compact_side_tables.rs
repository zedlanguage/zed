//! Side-table preservation and remapping across RVSDG compaction in `zed-verify`.
//!
//! Mirrors `zed-opt/src/laws/compact_ddg.rs` and `compact_plans.rs` without
//! depending on `zed-opt`, preserving `ddg_ranks`, `dag_schedules`,
//! `par_fork_plans`, `intrinsics`, `cryptosafe_funcs`, `cpu_tiers`,
//! `tier_variants`, and attached plans identically so `alpha_hash_module`
//! matches across `law_replay` and `fuse_check`.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_zir::{
    DagSchedulePlan, DdgEdgeRank, ForkMode, NodeId, NodeKind, ParForkPlan, RegionId, ValueDdgRank,
    ValueId, ZirModule,
};

/// Remaps a surviving `NodeKind::DagSchedule` plan into `out.dag_schedules` and
/// returns the newly assigned `schedule_idx`.
pub(crate) fn remap_dag_schedule_plan(
    module: &ZirModule,
    old_nid: NodeId,
    schedule_idx: u32,
    region_map: &[Option<RegionId>],
    node_map: &[Option<NodeId>],
    out: &mut ZirModule,
) -> u32 {
    let map_r = |r: RegionId| region_map[r.index()].unwrap_or(r);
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
    new_idx
}

/// Preserves all module-level side tables (`ddg_ranks`, `par_fork_plans`,
/// attached plans, and intrinsic/`@cryptosafe`/`--cpu-tiers` metadata) across
/// verifier compaction.
pub(crate) fn preserve_verify_side_tables(
    module: &ZirModule,
    value_map: &[Option<ValueId>],
    node_map: &[Option<NodeId>],
    map_live: &impl Fn(ValueId) -> Option<ValueId>,
    out: &mut ZirModule,
) {
    preserve_ddg_ranks(module, value_map, map_live, out);
    remap_par_fork_plans(module, node_map, map_live, out);
    zed_zir::copy_attached_plans(module, out, map_live, Some);
    out.intrinsics = module.intrinsics.clone();
    out.cryptosafe_funcs = module.cryptosafe_funcs.clone();
    out.memoized_funcs = module.memoized_funcs.clone();
    out.cpu_tiers = module.cpu_tiers.clone();
    out.tier_variants = module.tier_variants.clone();
    out.foreign_imports = module.foreign_imports.clone();
    out.c_exports = module.c_exports.clone();
    out.linalg_tags = module.linalg_tags.clone();
    out.ad_sites = module.ad_sites.clone();
}

/// Remaps attached [`ParForkPlan`] metadata for all surviving `ParFork` nodes.
fn remap_par_fork_plans(
    module: &ZirModule,
    node_map: &[Option<NodeId>],
    map_live: &impl Fn(ValueId) -> Option<ValueId>,
    out: &mut ZirModule,
) {
    for plan in &module.par_fork_plans {
        if let Some(new_nid) = node_map.get(plan.node.index()).copied().flatten() {
            out.par_fork_plans.push(ParForkPlan {
                node: new_nid,
                branch_quanta: plan.branch_quanta.clone(),
                guard: plan.guard.and_then(map_live),
                spec_mem_headroom_pct: plan.spec_mem_headroom_pct,
                cryptosafe: plan.cryptosafe,
            });
        }
    }
}

/// Strictly `O(V + E + R)` DDG-rank preservation and monotone closure pruning.
fn preserve_ddg_ranks(
    module: &ZirModule,
    value_map: &[Option<ValueId>],
    map_live: &impl Fn(ValueId) -> Option<ValueId>,
    out: &mut ZirModule,
) {
    if module.ddg_ranks.is_empty() {
        return;
    }
    let n_vals = out.values.len();
    let mut by_val: Vec<Option<ValueDdgRank>> = vec![None; n_vals];
    let mut order: Vec<(ValueId, ValueDdgRank)> = Vec::with_capacity(module.ddg_ranks.len());
    for rank in &module.ddg_ranks {
        let Some(new_val) = value_map.get(rank.value.index()).copied().flatten() else {
            continue;
        };
        if new_val.index() >= n_vals || by_val[new_val.index()].is_some() {
            continue;
        }
        let new_src = match rank.source {
            Some(s) => match map_live(s) {
                Some(ns) if ns != new_val && ns.index() < n_vals => Some(ns),
                _ => continue,
            },
            None => None,
        };
        let remapped = ValueDdgRank::new(new_val, new_src, rank.edge_rank, rank.version_rank);
        by_val[new_val.index()] = Some(remapped);
        order.push((new_val, remapped));
    }

    let mut dependents: Vec<Vec<ValueId>> = vec![Vec::new(); n_vals];
    let mut queue: Vec<ValueId> = Vec::new();
    collect_source_constraints(&order, &mut by_val, &mut dependents, &mut queue);
    collect_node_constraints(out, &mut by_val, &mut dependents, &mut queue);

    while let Some(dropped) = queue.pop() {
        for &dep in &dependents[dropped.index()] {
            if by_val[dep.index()].take().is_some() {
                queue.push(dep);
            }
        }
    }

    for (v, _) in order {
        if let Some(rank) = by_val[v.index()] {
            out.ddg_ranks.push(rank);
        }
    }
}

fn drop_val(v: ValueId, by_val: &mut [Option<ValueDdgRank>], queue: &mut Vec<ValueId>) {
    if by_val[v.index()].take().is_some() {
        queue.push(v);
    }
}

fn require_precedes(
    pred: ValueId,
    succ: ValueId,
    by_val: &mut [Option<ValueDdgRank>],
    dependents: &mut [Vec<ValueId>],
    queue: &mut Vec<ValueId>,
) {
    let Some(sr) = by_val[succ.index()] else {
        return;
    };
    let ok =
        by_val[pred.index()].is_some_and(|pr| pr.version_rank.strictly_precedes(sr.version_rank));
    if ok {
        dependents[pred.index()].push(succ);
    } else {
        drop_val(succ, by_val, queue);
    }
}

fn collect_source_constraints(
    order: &[(ValueId, ValueDdgRank)],
    by_val: &mut [Option<ValueDdgRank>],
    dependents: &mut [Vec<ValueId>],
    queue: &mut Vec<ValueId>,
) {
    for &(v, entry) in order {
        let Some(src) = entry.source else {
            continue;
        };
        let ok = by_val[src.index()].is_some_and(|sr| {
            let epoch_ok = match entry.edge_rank {
                DdgEdgeRank::Tier2VersionedRead { ver_epoch } => sr.version_rank.epoch == ver_epoch,
                _ => true,
            };
            epoch_ok && sr.version_rank.strictly_precedes(entry.version_rank)
        });
        if ok {
            dependents[src.index()].push(v);
        } else {
            drop_val(v, by_val, queue);
        }
    }
}

fn collect_node_constraints(
    out: &ZirModule,
    by_val: &mut [Option<ValueDdgRank>],
    dependents: &mut [Vec<ValueId>],
    queue: &mut Vec<ValueId>,
) {
    for (nid, node) in out.nodes.iter_enumerated() {
        collect_child_param_edges(out, nid, node.kind, by_val, dependents, queue);
        let outputs = out.node_outputs(nid).unwrap_or(&[]);
        if !outputs.iter().any(|&o| by_val[o.index()].is_some()) {
            continue;
        }
        for &inp in out.node_inputs(nid).unwrap_or(&[]) {
            for &o in outputs {
                require_precedes(inp, o, by_val, dependents, queue);
            }
        }
        if let NodeKind::LoadParam { index } = node.kind
            && let Some(&first_out) = outputs.first()
            && let Some(&param) = out
                .values
                .get(first_out)
                .and_then(|d| out.regions.get(d.region))
                .and_then(|r| r.params.get(index as usize))
        {
            for &o in outputs {
                require_precedes(param, o, by_val, dependents, queue);
            }
        }
        if !matches!(node.kind, NodeKind::Lambda { .. }) {
            for_each_child_region(out, nid, |rid| {
                if let Some(reg) = out.regions.get(rid) {
                    for &rv in &reg.results {
                        for &o in outputs {
                            require_precedes(rv, o, by_val, dependents, queue);
                        }
                    }
                }
            });
        }
    }
}

fn collect_child_param_edges(
    out: &ZirModule,
    nid: NodeId,
    kind: NodeKind,
    by_val: &mut [Option<ValueDdgRank>],
    dependents: &mut [Vec<ValueId>],
    queue: &mut Vec<ValueId>,
) {
    let inputs = out.node_inputs(nid).unwrap_or(&[]);
    let mut bind_slice = |rid: RegionId, inp_slice: &[ValueId], param_off: usize| {
        let params = out.regions.get(rid).map_or(&[][..], |r| &r.params);
        for (&inp, &param) in inp_slice.iter().zip(params.iter().skip(param_off)) {
            require_precedes(inp, param, by_val, dependents, queue);
        }
    };
    match kind {
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. } => {
            let strip_pred = matches!(
                kind,
                NodeKind::Gamma { .. }
                    | NodeKind::ParFork {
                        fork_mode: ForkMode::Guarded,
                        ..
                    }
            );
            let fwd = if strip_pred {
                inputs.get(1..).unwrap_or(&[])
            } else {
                inputs
            };
            for &br in out.gamma_branches(branches).unwrap_or(&[]) {
                bind_slice(br, fwd, 0);
            }
        }
        NodeKind::Theta { body } => bind_slice(body, inputs, 0),
        NodeKind::Lambda {
            body, param_count, ..
        } => bind_slice(body, inputs, param_count as usize),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            bind_slice(body, inputs, 0);
            for arm in out.else_arms(arms).unwrap_or(&[]) {
                bind_slice(arm.handler, inputs, 1);
            }
            if let Some(def_r) = default_arm {
                bind_slice(def_r, inputs, 1);
            }
        }
        _ => {}
    }
}

fn for_each_child_region(module: &ZirModule, nid: NodeId, mut f: impl FnMut(RegionId)) {
    let Some(node) = module.nodes.get(nid) else {
        return;
    };
    match node.kind {
        NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => f(body),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                f(br);
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            f(body);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                f(arm.handler);
            }
            if let Some(def_r) = default_arm {
                f(def_r);
            }
        }
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use crate::fuse_check::compact::compact_module_with_node_map;
    use crate::fuse_check::index::EditBatch;
    use zed_zir::{
        OrderTag, StreamEffect, StreamPlan, StreamStage, StreamStageId, StreamStageKind,
        WaveScopeDepth, ZirModule,
    };

    #[test]
    fn compact_module_preserves_attached_stream_plans() {
        let mut m = ZirModule::new();
        m.stream_plans.push(StreamPlan {
            stages: vec![StreamStage {
                id: StreamStageId(0),
                region_id: 0,
                scope: WaveScopeDepth(0),
                order: OrderTag::Lex,
                effect: StreamEffect::Pure,
                kind: StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: true,
                },
            }],
            outputs: vec![StreamStageId(0)],
        });
        let expected = m.stream_plans.clone();
        let mut batch = EditBatch::new(&m);
        let (out, _) = compact_module_with_node_map(&mut m, &mut batch);
        assert_eq!(out.stream_plans, expected);
    }
}

//! Fusion-driven call-site inlining, stream-producer consumer hoisting,
//! downstream Weld/`rec_fuse` fallback, and atomic zero-bloat rollback on miss
//! for [`super`] (`Wave O24`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_zir::{
    ApplyTarget, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule, validate_module,
};

use crate::OptError;
use crate::fuse::{FuseConfig, fuse_module_owned};
use crate::inline_small_clone::{apply_subst_in_region_tree, push_child_regions, resolve_subst};
use crate::laws::compact::compact_module;
use crate::laws::index::RewriteBatch;
use crate::rec_fuse::{RecFuseConfig, optimize_rec_fuse};

use super::analyze::{FuncAnalysis, refresh_func_summary};
use super::clone::{
    clone_func_body_detached, clone_region_nodes_full, collect_subtree_regions,
    topo_reorder_region_nodes,
};
use super::hoist::hoist_stream_producers_in_tree;
use super::simplify::simplify_region_tree;
use super::sites::{FusionCluster, find_caller_fusion_clusters};
use super::{CrossFnFuseConfig, CrossFnFuseResult, CrossFnFuseStats};

#[derive(Clone, Copy)]
struct FallbackCaller {
    caller_fid: FuncId,
    cand_body: RegionId,
    pre_builders: usize,
    cluster_count: usize,
    call_count: usize,
    has_horizontal: bool,
}

pub(super) fn lower_cross_function_fusions(
    module: &ZirModule,
    interner: &Interner,
    cfg: &CrossFnFuseConfig,
    fa: &mut FuncAnalysis,
) -> Result<CrossFnFuseResult, OptError> {
    let initial_roles = fa.roles.clone();
    let module_budget = cfg.effective_module_budget(module.nodes.len());
    let mut work = module.clone();
    let mut stats = CrossFnFuseStats::default();
    let mut module_growth = 0usize;
    let mut fallback_queue = Vec::new();
    let order = fa.bottom_up_order.clone();

    for caller_fid in order {
        process_caller_fusions(
            &mut work,
            caller_fid,
            fa,
            cfg,
            &mut module_growth,
            module_budget,
            &mut stats,
            &mut fallback_queue,
        );
    }

    if !fallback_queue.is_empty() {
        run_fallback_sweep(&mut work, interner, cfg, &fallback_queue, &mut stats)?;
    }

    if stats.cross_fn_collections_fused == 0 {
        drop(work);
        return Ok(CrossFnFuseResult {
            module: module.clone(),
            stats,
            roles: initial_roles,
        });
    }

    let mut batch = RewriteBatch::new(&work, 0);
    let final_module = compact_module(&mut work, &mut batch)?;
    validate_module(&final_module)?;
    Ok(CrossFnFuseResult {
        module: final_module,
        stats,
        roles: initial_roles,
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "orchestrates per-caller atomic cluster hoisting and queues downstream fallback candidates"
)]
fn process_caller_fusions(
    work: &mut ZirModule,
    caller_fid: FuncId,
    fa: &mut FuncAnalysis,
    cfg: &CrossFnFuseConfig,
    module_growth: &mut usize,
    module_budget: usize,
    stats: &mut CrossFnFuseStats,
    fallback_queue: &mut Vec<FallbackCaller>,
) {
    let mut failed_roots: FastHashSet<NodeId> = FastHashSet::default();
    let mut caller_spent = 0usize;
    for round in 0..8 {
        let rem_caller = cfg.max_caller_growth.saturating_sub(caller_spent);
        if rem_caller == 0 {
            break;
        }
        let round_cfg = CrossFnFuseConfig {
            max_caller_growth: rem_caller,
            ..*cfg
        };
        let mut scratch = CrossFnFuseStats::default();
        let target_stats = if round == 0 {
            &mut *stats
        } else {
            &mut scratch
        };
        let clusters = find_caller_fusion_clusters(
            work,
            caller_fid,
            fa,
            &round_cfg,
            *module_growth,
            module_budget,
            target_stats,
        );
        let Some(cluster) = clusters.into_iter().find(|c| {
            c.call_nodes
                .first()
                .is_some_and(|r| !failed_roots.contains(r))
        }) else {
            break;
        };
        if try_commit_hoisted_cluster(work, caller_fid, &cluster, fa, cfg, stats) {
            caller_spent += cluster.estimated_growth;
            *module_growth += cluster.estimated_growth;
            failed_roots.clear();
        } else {
            failed_roots.extend(cluster.call_nodes.first().copied());
        }
    }
    if !failed_roots.is_empty() {
        queue_remaining_fallback(
            work,
            caller_fid,
            fa,
            cfg,
            caller_spent,
            module_growth,
            module_budget,
            fallback_queue,
        );
    }
}

pub(super) fn try_commit_hoisted_cluster(
    work: &mut ZirModule,
    caller_fid: FuncId,
    cluster: &FusionCluster,
    fa: &mut FuncAnalysis,
    cfg: &CrossFnFuseConfig,
    stats: &mut CrossFnFuseStats,
) -> bool {
    let Some(cur_body) = work.funcs.get(caller_fid).map(|f| f.body) else {
        return false;
    };
    let Some((cand_body, pre_builders)) =
        build_inlined_candidate(work, cur_body, std::slice::from_ref(cluster))
    else {
        return false;
    };
    let hoist_stats = hoist_stream_producers_in_tree(
        work,
        cand_body,
        cfg.enable_horizontal,
        cfg.enable_range_hoist,
        &fa.pure_body,
    );
    let post_builders = count_collection_producers(work, cand_body);
    if post_builders >= pre_builders {
        return false;
    }
    if let Some(f) = work.funcs.get_mut(caller_fid) {
        f.body = cand_body;
    }
    stats.cross_fn_collections_fused += 1;
    stats.cross_fn_intermediate_arrays_eliminated +=
        (pre_builders - post_builders).max(hoist_stats.intermediates_eliminated);
    stats.inlined_calls += cluster.call_nodes.len();
    stats.horizontal_fusions +=
        usize::from(cluster.has_horizontal || hoist_stats.horizontal_fusions > 0);
    stats.range_stream_hoists += hoist_stats.range_stream_hoists;
    refresh_func_summary(work, caller_fid, cfg, fa);
    true
}

#[expect(
    clippy::too_many_arguments,
    reason = "packages clusters missed by direct hoisting for the single batched Weld/rec_fuse sweep"
)]
fn queue_remaining_fallback(
    work: &mut ZirModule,
    caller_fid: FuncId,
    fa: &FuncAnalysis,
    cfg: &CrossFnFuseConfig,
    caller_spent: usize,
    module_growth: &mut usize,
    module_budget: usize,
    fallback_queue: &mut Vec<FallbackCaller>,
) {
    let rem_cfg = CrossFnFuseConfig {
        max_caller_growth: cfg.max_caller_growth.saturating_sub(caller_spent),
        ..*cfg
    };
    let mut scratch = CrossFnFuseStats::default();
    let clusters = find_caller_fusion_clusters(
        work,
        caller_fid,
        fa,
        &rem_cfg,
        *module_growth,
        module_budget,
        &mut scratch,
    );
    if clusters.is_empty() {
        return;
    }
    let Some(cur_body) = work.funcs.get(caller_fid).map(|f| f.body) else {
        return;
    };
    let Some((cand_body, pre_builders)) = build_inlined_candidate(work, cur_body, &clusters) else {
        return;
    };
    let growth: usize = clusters.iter().map(|c| c.estimated_growth).sum();
    let call_count: usize = clusters.iter().map(|c| c.call_nodes.len()).sum();
    let has_horizontal = clusters.iter().any(|c| c.has_horizontal);
    *module_growth += growth;
    fallback_queue.push(FallbackCaller {
        caller_fid,
        cand_body,
        pre_builders,
        cluster_count: clusters.len(),
        call_count,
        has_horizontal,
    });
}

pub(super) fn build_inlined_candidate(
    module: &mut ZirModule,
    cur_body: RegionId,
    clusters: &[FusionCluster],
) -> Option<(RegionId, usize)> {
    let cand_body = clone_func_body_detached(module, cur_body)?;
    let (region_map, node_map) = map_body_clone_ids(module, cur_body, cand_body)?;
    let mut by_region: FastHashMap<RegionId, FastHashSet<NodeId>> = FastHashMap::default();
    for cluster in clusters {
        let cand_rid = *region_map.get(&cluster.region)?;
        let entry = by_region.entry(cand_rid).or_default();
        for orig_nid in &cluster.call_nodes {
            entry.insert(*node_map.get(orig_nid)?);
        }
    }
    let mut subst: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    for (cand_rid, targets) in &by_region {
        inline_target_calls_in_region(module, *cand_rid, targets, &mut subst)?;
    }
    if !subst.is_empty() {
        apply_subst_in_region_tree(module, cand_body, &subst);
    }
    for &cand_rid in by_region.keys() {
        topo_reorder_region_nodes(module, cand_rid);
    }
    simplify_region_tree(module, cand_body);
    let pre_builders = count_collection_producers(module, cand_body);
    Some((cand_body, pre_builders))
}

pub(super) fn map_body_clone_ids(
    module: &ZirModule,
    orig_body: RegionId,
    cand_body: RegionId,
) -> Option<(FastHashMap<RegionId, RegionId>, FastHashMap<NodeId, NodeId>)> {
    let orig_regs = collect_subtree_regions(module, orig_body);
    let cand_regs = collect_subtree_regions(module, cand_body);
    if orig_regs.len() != cand_regs.len() {
        return None;
    }
    let mut rmap = FastHashMap::default();
    let mut nmap = FastHashMap::default();
    for (&orid, &crid) in orig_regs.iter().zip(cand_regs.iter()) {
        rmap.insert(orid, crid);
        let o_nodes: Vec<NodeId> = module
            .regions
            .get(orid)?
            .nodes
            .iter()
            .copied()
            .filter(|&n| !matches!(module.nodes.get(n).map(|x| x.kind), Some(NodeKind::Return)))
            .collect();
        let c_nodes = &module.regions.get(crid)?.nodes;
        if o_nodes.len() != c_nodes.len() {
            return None;
        }
        for (&on, &cn) in o_nodes.iter().zip(c_nodes.iter()) {
            nmap.insert(on, cn);
        }
    }
    Some((rmap, nmap))
}

pub(super) fn inline_target_calls_in_region(
    module: &mut ZirModule,
    rid: RegionId,
    targets: &FastHashSet<NodeId>,
    subst: &mut FastHashMap<ValueId, ValueId>,
) -> Option<()> {
    topo_reorder_region_nodes(module, rid);
    let orig_nodes = module.regions.get(rid)?.nodes.clone();
    let mut rebuilt = Vec::with_capacity(orig_nodes.len() + targets.len() * 8);
    for nid in orig_nodes {
        if !targets.contains(&nid) {
            rebuilt.push(nid);
            continue;
        }
        let NodeKind::Apply {
            target: ApplyTarget::Direct(callee_fid),
        } = module.nodes.get(nid)?.kind
        else {
            return None;
        };
        let callee_body = module.funcs.get(callee_fid)?.body;
        let callee_params = module.regions.get(callee_body)?.params.clone();
        let call_in: Vec<ValueId> = module
            .node_inputs(nid)?
            .iter()
            .map(|&v| resolve_subst(subst, v))
            .collect();
        let call_out = module.node_outputs(nid)?.to_vec();
        if call_in.len() != callee_params.len() {
            return None;
        }
        let mut val_map: FastHashMap<ValueId, ValueId> = callee_params
            .into_iter()
            .zip(call_in.iter().copied())
            .collect();
        let (cloned, results) =
            clone_region_nodes_full(module, callee_body, rid, true, &call_in, &mut val_map)?;
        if results.len() != call_out.len() {
            return None;
        }
        for (&old_o, &new_r) in call_out.iter().zip(results.iter()) {
            subst.insert(old_o, new_r);
        }
        rebuilt.extend(cloned);
    }
    if let Some(reg) = module.regions.get_mut(rid) {
        reg.nodes = rebuilt;
    }
    Some(())
}

fn run_fallback_sweep(
    work: &mut ZirModule,
    interner: &Interner,
    cfg: &CrossFnFuseConfig,
    queue: &[FallbackCaller],
    stats: &mut CrossFnFuseStats,
) -> Result<(), OptError> {
    let (after_all, weld_all, rec_all) = execute_downstream_fusers(work, interner, cfg, queue)?;
    let mut winners: Vec<FallbackCaller> = Vec::new();
    for &fb in queue {
        if after_all
            .funcs
            .get(fb.caller_fid)
            .is_some_and(|f| count_collection_producers(&after_all, f.body) < fb.pre_builders)
        {
            winners.push(fb);
        }
    }
    stats.rollbacks += queue.len().saturating_sub(winners.len());
    if winners.is_empty() {
        return Ok(());
    }
    let (committed, weld_cnt, rec_cnt) = if winners.len() == queue.len() {
        (after_all, weld_all, rec_all)
    } else {
        drop(after_all);
        execute_downstream_fusers(work, interner, cfg, &winners)?
    };
    for w in &winners {
        if let Some(post_body) = committed.funcs.get(w.caller_fid).map(|f| f.body) {
            let post = count_collection_producers(&committed, post_body);
            if post < w.pre_builders {
                stats.cross_fn_collections_fused += w.cluster_count;
                stats.cross_fn_intermediate_arrays_eliminated += w.pre_builders - post;
                stats.inlined_calls += w.call_count;
                stats.horizontal_fusions += usize::from(w.has_horizontal);
            }
        }
    }
    stats.downstream_weld_fusions += weld_cnt;
    stats.downstream_rec_fusions += rec_cnt;
    *work = committed;
    Ok(())
}

fn execute_downstream_fusers(
    base: &ZirModule,
    interner: &Interner,
    cfg: &CrossFnFuseConfig,
    active: &[FallbackCaller],
) -> Result<(ZirModule, usize, usize), OptError> {
    let compacted = {
        let mut trial = base.clone();
        for fb in active {
            if let Some(f) = trial.funcs.get_mut(fb.caller_fid) {
                f.body = fb.cand_body;
            }
        }
        let mut batch = RewriteBatch::new(&trial, 0);
        compact_module(&mut trial, &mut batch)?
    };
    let fuse_cfg = FuseConfig {
        enable_horizontal: cfg.enable_horizontal,
        ..FuseConfig::release()
    };
    let fuse_res = fuse_module_owned(compacted, interner, &fuse_cfg)?;
    let weld_cnt = fuse_res.stats.fusions_applied;
    let mut cur = fuse_res.module;
    let mut rec_cnt = 0usize;
    let rec_cfg = RecFuseConfig {
        emit_binary_cert: false,
        ..RecFuseConfig::release()
    };
    if let Ok(rec_res) = optimize_rec_fuse(&cur, interner, &rec_cfg) {
        rec_cnt = rec_res.stats.steps_applied;
        cur = rec_res.module;
    }
    Ok((cur, weld_cnt, rec_cnt))
}

pub(super) fn count_collection_producers(module: &ZirModule, root: RegionId) -> usize {
    let mut count = 0usize;
    for rid in collect_subtree_regions(module, root) {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            match module.nodes.get(nid).map(|n| n.kind) {
                Some(NodeKind::Prim(
                    PrimOp::Reindex | PrimOp::Discard | PrimOp::Group | PrimOp::PrefixScan,
                )) => count += 1,
                Some(NodeKind::Theta { body }) if theta_owns_builder_op(module, body) => {
                    count += 1;
                }
                _ => {}
            }
        }
    }
    count
}

fn theta_owns_builder_op(module: &ZirModule, theta_body: RegionId) -> bool {
    let mut work = vec![theta_body];
    while let Some(rid) = work.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(kind) = module.nodes.get(nid).map(|n| n.kind) else {
                continue;
            };
            if matches!(
                kind,
                NodeKind::Prim(PrimOp::ArrayPush | PrimOp::MapSet | PrimOp::SetInsert)
            ) {
                return true;
            }
            if !matches!(kind, NodeKind::Theta { .. } | NodeKind::Lambda { .. }) {
                push_child_regions(module, kind, &mut work);
            }
        }
    }
    false
}

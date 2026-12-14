//! Inter-procedural vertical call-chain and horizontal multi-consumer
//! fusion-cluster matcher with fail-closed non-escape negative-control guards
//! for [`super`] (`Wave O24`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{ApplyTarget, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};

use crate::inline_small_clone::push_child_regions;

use super::analyze::FuncAnalysis;
use super::clone::collect_subtree_regions;
use super::role_scan::{is_local_loop_consumer, value_in_keypaths, verify_local_len_exclusivity};
use super::{CrossFnFuseConfig, CrossFnFuseStats};

pub(super) struct FusionCluster {
    pub(super) region: RegionId,
    pub(super) call_nodes: Vec<NodeId>,
    pub(super) estimated_growth: usize,
    pub(super) has_horizontal: bool,
}

pub(super) fn find_caller_fusion_clusters(
    module: &ZirModule,
    caller_fid: FuncId,
    fa: &FuncAnalysis,
    cfg: &CrossFnFuseConfig,
    module_growth: usize,
    module_budget: usize,
    stats: &mut CrossFnFuseStats,
) -> Vec<FusionCluster> {
    let c_idx = caller_fid.index();
    if fa.recursive[c_idx] || fa.cryptosafe[c_idx] || fa.special_caller[c_idx] {
        if fa.cryptosafe[c_idx] {
            count_cryptosafe_caller_skips(module, caller_fid, fa, stats);
        }
        return Vec::new();
    }
    let Some(caller_body) = module.funcs.get(caller_fid).map(|f| f.body) else {
        return Vec::new();
    };
    let all_regions = collect_subtree_regions(module, caller_body);
    let mut clusters = Vec::new();
    let mut caller_growth = 0usize;

    for &rid in &all_regions {
        if fa
            .cryptosafe_regions
            .get(rid.index())
            .copied()
            .unwrap_or(false)
        {
            continue;
        }
        find_region_clusters(
            module,
            caller_fid,
            &all_regions,
            rid,
            fa,
            cfg,
            module_growth,
            module_budget,
            &mut caller_growth,
            stats,
            &mut clusters,
        );
    }
    clusters
}

fn count_cryptosafe_caller_skips(
    module: &ZirModule,
    caller_fid: FuncId,
    fa: &FuncAnalysis,
    stats: &mut CrossFnFuseStats,
) {
    let Some(body) = module.funcs.get(caller_fid).map(|f| f.body) else {
        return;
    };
    for rid in collect_subtree_regions(module, body) {
        if let Some(reg) = module.regions.get(rid) {
            for &nid in &reg.nodes {
                if let Some(NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                }) = module.nodes.get(nid).map(|n| n.kind)
                    && callee.index() < fa.roles.len()
                    && (fa.roles[callee.index()].is_producer()
                        || fa.roles[callee.index()].is_consumer()
                        || !fa.cryptosafe[callee.index()])
                {
                    stats.skipped_cryptosafe += 1;
                }
            }
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "region cluster matcher threads caller, analysis, growth caps, stats, and output"
)]
fn find_region_clusters(
    module: &ZirModule,
    caller_fid: FuncId,
    all_regions: &[RegionId],
    rid: RegionId,
    fa: &FuncAnalysis,
    cfg: &CrossFnFuseConfig,
    module_growth: usize,
    module_budget: usize,
    caller_growth: &mut usize,
    stats: &mut CrossFnFuseStats,
    out: &mut Vec<FusionCluster>,
) {
    let nodes = module
        .regions
        .get(rid)
        .map(|r| r.nodes.clone())
        .unwrap_or_default();
    let mut pos_of: FastHashMap<NodeId, usize> = FastHashMap::default();
    for (p, &nid) in nodes.iter().enumerate() {
        pos_of.insert(nid, p);
    }
    let mut claimed: FastHashSet<NodeId> = FastHashSet::default();

    for &nid in &nodes {
        if claimed.contains(&nid) {
            continue;
        }
        let Some(NodeKind::Apply {
            target: ApplyTarget::Direct(prod_fid),
        }) = module.nodes.get(nid).map(|n| n.kind)
        else {
            continue;
        };
        let Some(prod_cost) = check_callee_for_site(caller_fid, prod_fid, fa, cfg, true, stats)
        else {
            continue;
        };
        let Some(&mid) = module
            .node_outputs(nid)
            .filter(|o| o.len() == 1)
            .and_then(|o| o.first())
        else {
            continue;
        };
        if let Some(mut cluster) = expand_cluster_from(
            module,
            caller_fid,
            all_regions,
            rid,
            (nid, prod_cost, mid),
            &claimed,
            fa,
            cfg,
            stats,
        ) {
            if *caller_growth + cluster.estimated_growth > cfg.max_caller_growth
                || module_growth + *caller_growth + cluster.estimated_growth > module_budget
            {
                stats.skipped_budget += 1;
                continue;
            }
            cluster
                .call_nodes
                .sort_unstable_by_key(|n| pos_of.get(n).copied().unwrap_or(usize::MAX));
            cluster.call_nodes.dedup();
            for &cn in &cluster.call_nodes {
                claimed.insert(cn);
            }
            *caller_growth += cluster.estimated_growth;
            out.push(cluster);
        }
    }
}

fn check_callee_for_site(
    caller_fid: FuncId,
    callee_fid: FuncId,
    fa: &FuncAnalysis,
    cfg: &CrossFnFuseConfig,
    require_producer: bool,
    stats: &mut CrossFnFuseStats,
) -> Option<usize> {
    let idx = callee_fid.index();
    if idx >= fa.roles.len() || callee_fid == caller_fid || fa.recursive[idx] {
        if idx < fa.roles.len() && (callee_fid == caller_fid || fa.recursive[idx]) {
            stats.skipped_recursive += 1;
        }
        return None;
    }
    if fa.cryptosafe[caller_fid.index()] || fa.cryptosafe[idx] {
        stats.skipped_cryptosafe += 1;
        return None;
    }
    if fa.special_callee[idx] || !fa.pure_clonable[idx] {
        if fa.node_counts[idx] > cfg.max_callee_nodes {
            stats.skipped_budget += 1;
        } else {
            stats.skipped_impure_or_special += 1;
        }
        return None;
    }
    if require_producer && !fa.roles[idx].is_producer() {
        return None;
    }
    Some(fa.node_counts[idx])
}

#[expect(
    clippy::too_many_arguments,
    reason = "BFS cluster expansion threads caller, regions, root call, analysis, and stats"
)]
fn expand_cluster_from(
    module: &ZirModule,
    caller_fid: FuncId,
    all_regions: &[RegionId],
    rid: RegionId,
    (root_nid, root_cost, root_mid): (NodeId, usize, ValueId),
    claimed: &FastHashSet<NodeId>,
    fa: &FuncAnalysis,
    cfg: &CrossFnFuseConfig,
    stats: &mut CrossFnFuseStats,
) -> Option<FusionCluster> {
    let mut call_nodes = vec![root_nid];
    let mut estimated_growth = root_cost;
    let mut has_intermediate = false;
    let mut has_horizontal = false;
    let mut queue = vec![(root_mid, true)];

    while let Some((mid, is_root)) = queue.pop() {
        let Some((cons_calls, fan_out)) = inspect_mid_consumers(
            module,
            caller_fid,
            all_regions,
            rid,
            mid,
            claimed,
            fa,
            cfg,
            is_root,
            stats,
        ) else {
            if is_root {
                return None;
            }
            continue;
        };
        if fan_out >= 2 && !cfg.enable_horizontal {
            if is_root {
                return None;
            }
            continue;
        }
        has_intermediate = true;
        has_horizontal |= fan_out >= 2;
        for (cnid, c_fid, cost) in cons_calls {
            if !call_nodes.contains(&cnid) {
                call_nodes.push(cnid);
                estimated_growth += cost;
                if fa.roles[c_fid.index()].is_producer()
                    && let Some(&next_mid) = module
                        .node_outputs(cnid)
                        .filter(|o| o.len() == 1)
                        .and_then(|o| o.first())
                {
                    queue.push((next_mid, false));
                }
            }
        }
    }
    has_intermediate.then_some(FusionCluster {
        region: rid,
        call_nodes,
        estimated_growth,
        has_horizontal,
    })
}

fn node_subtree_mentions_val(module: &ZirModule, nid: NodeId, target: ValueId) -> bool {
    let mut stack = Vec::new();
    if let Some(node) = module.nodes.get(nid) {
        push_child_regions(module, node.kind, &mut stack);
    }
    while let Some(rid) = stack.pop() {
        if let Some(reg) = module.regions.get(rid) {
            if reg.results.contains(&target) {
                return true;
            }
            for &cnid in &reg.nodes {
                if !matches!(
                    module.nodes.get(cnid).map(|n| n.kind),
                    Some(NodeKind::Return)
                ) && module.node_inputs(cnid).unwrap_or(&[]).contains(&target)
                {
                    return true;
                }
                if let Some(cnode) = module.nodes.get(cnid) {
                    push_child_regions(module, cnode.kind, &mut stack);
                }
            }
        }
    }
    false
}

fn mid_escapes_outside_rid(
    module: &ZirModule,
    all_regions: &[RegionId],
    rid: RegionId,
    mid: ValueId,
) -> bool {
    if value_in_keypaths(module, mid) {
        return true;
    }
    let sub: FastHashSet<RegionId> = collect_subtree_regions(module, rid).into_iter().collect();
    for &orid in all_regions {
        if sub.contains(&orid) {
            continue;
        }
        if let Some(oreg) = module.regions.get(orid)
            && (oreg.results.contains(&mid)
                || oreg.nodes.iter().any(|&on| {
                    !matches!(module.nodes.get(on).map(|x| x.kind), Some(NodeKind::Return))
                        && module.node_inputs(on).unwrap_or(&[]).contains(&mid)
                }))
        {
            return true;
        }
    }
    module
        .regions
        .get(rid)
        .is_none_or(|reg| reg.results.contains(&mid))
}

#[expect(
    clippy::too_many_arguments,
    reason = "consumer validator verifies every direct, child-captured, and length-guard use of mid"
)]
fn inspect_mid_consumers(
    module: &ZirModule,
    caller_fid: FuncId,
    all_regions: &[RegionId],
    rid: RegionId,
    mid: ValueId,
    claimed: &FastHashSet<NodeId>,
    fa: &FuncAnalysis,
    cfg: &CrossFnFuseConfig,
    is_root: bool,
    stats: &mut CrossFnFuseStats,
) -> Option<(Vec<(NodeId, FuncId, usize)>, usize)> {
    if mid_escapes_outside_rid(module, all_regions, rid, mid) {
        stats.skipped_escaping += usize::from(is_root);
        return None;
    }
    let reg = module.regions.get(rid)?;
    let (mut cons_calls, mut len_nodes, mut loop_nodes, mut fan_out) =
        (Vec::new(), Vec::new(), Vec::new(), 0usize);

    for &unid in &reg.nodes {
        let Some(kind) = module.nodes.get(unid).map(|n| n.kind) else {
            continue;
        };
        if matches!(kind, NodeKind::Return) {
            continue;
        }
        let ins = module.node_inputs(unid).unwrap_or(&[]);
        let direct_hits = ins.iter().filter(|&&v| v == mid).count();
        let child_hit = node_subtree_mentions_val(module, unid, mid);
        if direct_hits == 0 && !child_hit {
            continue;
        }
        if !classify_mid_use_in_region(
            module,
            MidUseSite {
                caller_fid,
                unid,
                kind,
                ins,
                mid,
                direct_hits,
                child_hit,
                is_root,
            },
            claimed,
            fa,
            cfg,
            stats,
            MidUseAccum {
                cons_calls: &mut cons_calls,
                len_nodes: &mut len_nodes,
                loop_nodes: &mut loop_nodes,
                fan_out: &mut fan_out,
            },
        ) {
            return None;
        }
    }
    if !verify_local_len_exclusivity(module, all_regions, rid, &len_nodes, &loop_nodes) {
        stats.skipped_escaping += usize::from(is_root);
        return None;
    }
    (fan_out > 0).then_some((cons_calls, fan_out))
}

struct MidUseSite<'a> {
    caller_fid: FuncId,
    unid: NodeId,
    kind: NodeKind,
    ins: &'a [ValueId],
    mid: ValueId,
    direct_hits: usize,
    child_hit: bool,
    is_root: bool,
}

struct MidUseAccum<'a> {
    cons_calls: &'a mut Vec<(NodeId, FuncId, usize)>,
    len_nodes: &'a mut Vec<NodeId>,
    loop_nodes: &'a mut Vec<NodeId>,
    fan_out: &'a mut usize,
}

fn classify_mid_use_in_region(
    module: &ZirModule,
    s: MidUseSite<'_>,
    claimed: &FastHashSet<NodeId>,
    fa: &FuncAnalysis,
    cfg: &CrossFnFuseConfig,
    stats: &mut CrossFnFuseStats,
    acc: MidUseAccum<'_>,
) -> bool {
    match s.kind {
        NodeKind::Apply {
            target: ApplyTarget::Direct(cons_fid),
        } if !s.child_hit && s.direct_hits == 1 && !claimed.contains(&s.unid) => {
            let slot = s.ins.iter().position(|&v| v == s.mid).unwrap_or(usize::MAX);
            let role_param = fa
                .roles
                .get(cons_fid.index())
                .and_then(|r| r.consumed_param());
            if role_param != Some(u32::try_from(slot).unwrap_or(u32::MAX)) {
                let before = stats.total_skips();
                let _ = check_callee_for_site(s.caller_fid, cons_fid, fa, cfg, false, stats);
                if s.is_root && stats.total_skips() == before {
                    stats.skipped_escaping += 1;
                }
                return false;
            }
            let Some(cost) = check_callee_for_site(s.caller_fid, cons_fid, fa, cfg, false, stats)
            else {
                return false;
            };
            acc.cons_calls.push((s.unid, cons_fid, cost));
            *acc.fan_out += 1;
            true
        }
        NodeKind::Prim(
            PrimOp::Reindex
            | PrimOp::Discard
            | PrimOp::Group
            | PrimOp::PrefixScan
            | PrimOp::ParFold,
        ) if !s.child_hit && s.direct_hits == 1 && s.ins.first() == Some(&s.mid) => {
            *acc.fan_out += 1;
            true
        }
        NodeKind::Prim(PrimOp::ArrayLen | PrimOp::RangeLen) if !s.child_hit && s.ins == [s.mid] => {
            acc.len_nodes.push(s.unid);
            true
        }
        NodeKind::Gamma { .. } | NodeKind::Theta { .. }
            if is_local_loop_consumer(module, s.unid, s.mid) =>
        {
            acc.loop_nodes.push(s.unid);
            *acc.fan_out += 1;
            true
        }
        _ => {
            stats.skipped_escaping += usize::from(s.is_root);
            false
        }
    }
}

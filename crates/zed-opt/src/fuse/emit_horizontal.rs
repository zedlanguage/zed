//! Strictly `O(V + E)` horizontal multi-consumer Weld loop fusion over shared
//! producers (`design/05-03 §4.1`).
//!
//! Collapses `k >= 2` independent pure counted loops reading the same source
//! collection in the same region (e.g. `(sum(xs), max(xs), count(xs))`) into a
//! single-pass `Theta` carrying all accumulators in lockstep. Precomputes per-
//! region barrier prefix sums and earliest top-level value use positions once
//! in `O(V + E)` so cluster partitioning runs in `O(1)` per candidate, and
//! partitions emitted sweeps by [`BuilderKind`] so every `FusionCert.builder`
//! is exact.

use std::collections::BTreeMap;

use zed_ds::Id;
use zed_verify::BuilderKind;
use zed_zir::{AliasClass, EdgeFact, NodeId, RegionId, ValueId, ZirModule};

use crate::laws::clone::{inline_region_filtered, node_span};
use crate::laws::index::{ModuleIndex, RewriteBatch};

use super::analyze::{LoopRole, ModuleFuseView};
use super::analyze_loop::node_ins;
use super::emit_common::{emit_guarded_theta, emit_source_elem, emit_source_setup};
use super::guards::is_node_directly_impure;
use super::prune::collect_child_regions;
use super::{FuseConfig, FusionDirection, PendingFusion};

enum HorizFrame {
    EnterRegion(RegionId),
    StepRegion {
        rid: RegionId,
        pos: usize,
    },
    ExitNode {
        rid: RegionId,
        nid: NodeId,
        child_start: usize,
        child_len: usize,
    },
}

struct HorizDfs {
    visited: Vec<bool>,
    active_pos: Vec<usize>,
    earliest_use: Vec<usize>,
    node_impure: Vec<bool>,
    region_impure: Vec<bool>,
    child_pool: Vec<RegionId>,
    tmp_children: Vec<RegionId>,
    stack: Vec<HorizFrame>,
}

/// Whole-module `O(V + E)` summary for horizontal barrier and dominance queries
/// across arbitrarily deep region nesting without re-walking subtrees.
struct ModuleHorizSummary {
    earliest_use: Vec<usize>,
    node_impure: Vec<bool>,
    barrier_prefixes: Vec<Option<Vec<u32>>>,
}

impl ModuleHorizSummary {
    fn build(module: &ZirModule) -> Self {
        let num_regions = module.regions.len();
        let mut dfs = HorizDfs {
            visited: vec![false; num_regions],
            active_pos: vec![usize::MAX; num_regions],
            earliest_use: vec![usize::MAX; module.values.len()],
            node_impure: vec![false; module.nodes.len()],
            region_impure: vec![false; num_regions],
            child_pool: Vec::new(),
            tmp_children: Vec::new(),
            stack: Vec::new(),
        };
        let roots = find_root_regions(module, num_regions);
        for root in roots {
            dfs_region_tree(module, root, &mut dfs);
        }
        Self {
            earliest_use: dfs.earliest_use,
            node_impure: dfs.node_impure,
            barrier_prefixes: vec![None; num_regions],
        }
    }

    fn barrier_prefix(&mut self, module: &ZirModule, rid: RegionId) -> &[u32] {
        let idx = rid.index();
        let slot = &mut self.barrier_prefixes[idx];
        let node_impure = &self.node_impure;
        slot.get_or_insert_with(|| {
            let nodes = module
                .regions
                .get(rid)
                .map_or(&[][..], |r| r.nodes.as_slice());
            let mut prefix = Vec::with_capacity(nodes.len() + 1);
            prefix.push(0u32);
            let mut running = 0u32;
            for &nid in nodes {
                if node_impure.get(nid.index()).copied().unwrap_or(true) {
                    running = running.saturating_add(1);
                }
                prefix.push(running);
            }
            prefix
        })
    }

    /// `O(1)` lookup: earliest top-level position in `vid`'s defining region using `vid`.
    fn earliest_use(&self, vid: ValueId) -> usize {
        self.earliest_use
            .get(vid.index())
            .copied()
            .unwrap_or(usize::MAX)
    }
}

fn find_root_regions(module: &ZirModule, num_regions: usize) -> Vec<RegionId> {
    let mut has_parent = vec![false; num_regions];
    let mut children = Vec::new();
    for (nid, _) in module.nodes.iter_enumerated() {
        children.clear();
        collect_child_regions(module, nid, &mut children);
        for &crid in &children {
            if let Some(slot) = has_parent.get_mut(crid.index()) {
                *slot = true;
            }
        }
    }
    (0..num_regions)
        .filter(|&i| !has_parent[i])
        .map(|i| RegionId(u32::try_from(i).unwrap_or(u32::MAX)))
        .collect()
}

#[inline]
fn record_use(module: &ZirModule, active_pos: &[usize], earliest_use: &mut [usize], iv: ValueId) {
    if let Some(val) = module.values.get(iv) {
        let p = active_pos[val.region.index()];
        let slot = &mut earliest_use[iv.index()];
        if p < *slot {
            *slot = p;
        }
    }
}

fn dfs_region_tree(module: &ZirModule, root: RegionId, dfs: &mut HorizDfs) {
    dfs.stack.push(HorizFrame::EnterRegion(root));
    while let Some(frame) = dfs.stack.pop() {
        match frame {
            HorizFrame::EnterRegion(rid) => {
                if !dfs.visited[rid.index()] {
                    dfs.visited[rid.index()] = true;
                    dfs.stack.push(HorizFrame::StepRegion { rid, pos: 0 });
                }
            }
            HorizFrame::StepRegion { rid, pos } => {
                let Some(reg) = module.regions.get(rid) else {
                    continue;
                };
                if pos < reg.nodes.len() {
                    let nid = reg.nodes[pos];
                    dfs.active_pos[rid.index()] = pos;
                    for &iv in node_ins(module, nid) {
                        record_use(module, &dfs.active_pos, &mut dfs.earliest_use, iv);
                    }
                    let direct = is_node_directly_impure(module, nid);
                    dfs.node_impure[nid.index()] = direct;
                    dfs.stack.push(HorizFrame::StepRegion { rid, pos: pos + 1 });
                    dfs.tmp_children.clear();
                    collect_child_regions(module, nid, &mut dfs.tmp_children);
                    if dfs.tmp_children.is_empty() {
                        dfs.region_impure[rid.index()] |= direct;
                    } else {
                        let child_start = dfs.child_pool.len();
                        dfs.child_pool.extend_from_slice(&dfs.tmp_children);
                        let child_len = dfs.tmp_children.len();
                        dfs.stack.push(HorizFrame::ExitNode {
                            rid,
                            nid,
                            child_start,
                            child_len,
                        });
                        for &crid in dfs.tmp_children.iter().rev() {
                            dfs.stack.push(HorizFrame::EnterRegion(crid));
                        }
                    }
                } else {
                    dfs.active_pos[rid.index()] = usize::MAX;
                    for &rv in &reg.results {
                        record_use(module, &dfs.active_pos, &mut dfs.earliest_use, rv);
                    }
                }
            }
            HorizFrame::ExitNode {
                rid,
                nid,
                child_start,
                child_len,
            } => {
                let child_impure = dfs.child_pool[child_start..child_start + child_len]
                    .iter()
                    .any(|&crid| dfs.region_impure[crid.index()]);
                dfs.child_pool.truncate(child_start);
                let impure = dfs.node_impure[nid.index()] | child_impure;
                dfs.node_impure[nid.index()] = impure;
                dfs.region_impure[rid.index()] |= impure;
            }
        }
    }
}

/// `O(1)` check: no impure node strictly between `pos_a` and `pos_b`.
fn no_barrier_between(barrier_prefix: &[u32], pos_a: usize, pos_b: usize) -> bool {
    let (lo, hi) = if pos_a <= pos_b {
        (pos_a, pos_b)
    } else {
        (pos_b, pos_a)
    };
    let b_lo = barrier_prefix.get(lo + 1).copied().unwrap_or(0);
    let b_hi = barrier_prefix.get(hi).copied().unwrap_or(0);
    b_hi == b_lo
}

/// Runs one strictly `O(V + E)` horizontal multi-consumer fusion sweep across
/// all regions, emitting ONLY clusters whose resolved builder equals `target_builder`.
pub(crate) fn run_horizontal_fusion_sweep(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    view: &ModuleFuseView,
    target_builder: BuilderKind,
    config: &FuseConfig,
    batch: &mut RewriteBatch,
) -> Vec<PendingFusion> {
    let mut by_key: BTreeMap<(RegionId, ValueId), Vec<usize>> = BTreeMap::new();
    for (li, cl) in view.loops.iter().enumerate() {
        if config.is_builder_enabled(cl.role.builder_kind()) && !batch.is_dead(cl.outer_node) {
            by_key.entry((cl.region, cl.src)).or_default().push(li);
        }
    }
    if !by_key.values().any(|v| v.len() >= 2) {
        return Vec::new();
    }

    let mut summary = ModuleHorizSummary::build(module);
    let mut out = Vec::new();
    for ((rid, src), mut indices) in by_key {
        if indices.len() < 2 {
            continue;
        }
        indices.sort_by_key(|&i| view.loops[i].pos_in_region);
        let clusters = partition_independent_clusters(&mut summary, module, rid, view, &indices);
        for cluster in clusters {
            if pick_horizontal_builder(view, &cluster) != target_builder {
                continue;
            }
            if !batch.has_budget() {
                batch.budget_hit = true;
                break;
            }
            if let Some(pf) = emit_horizontal_cluster(
                module,
                idx,
                view,
                rid,
                src,
                target_builder,
                &cluster,
                batch,
            ) {
                batch.remaining_budget = batch.remaining_budget.saturating_sub(1);
                out.push(pf);
            }
        }
    }
    out
}

/// `O(k)` cluster partitioning using `O(1)` barrier prefix queries and `O(1)`
/// running `min_out_use` dominance tracking.
///
/// Notice `cand.pos_in_region < min_out_use` simultaneously proves:
/// 1. No node strictly between `cur[0]` and `cand` uses any output of `cur`, AND
/// 2. `cand` itself does not depend on any output of `cur` (which would give
///    `min_out_use <= cand.pos_in_region`).
fn partition_independent_clusters(
    summary: &mut ModuleHorizSummary,
    module: &ZirModule,
    rid: RegionId,
    view: &ModuleFuseView,
    indices: &[usize],
) -> Vec<Vec<usize>> {
    let prefix = summary.barrier_prefix(module, rid).to_vec();
    let mut clusters: Vec<Vec<usize>> = Vec::new();
    let mut cur: Vec<usize> = Vec::new();
    let mut min_out_use = usize::MAX;

    for &li in indices {
        let cand = &view.loops[li];
        let can_join = cur.first().is_some_and(|&first_i| {
            let first = &view.loops[first_i];
            no_barrier_between(&prefix, first.pos_in_region, cand.pos_in_region)
                && cand.pos_in_region < min_out_use
        });
        if cur.is_empty() || can_join {
            for &ov in &cand.out_vals {
                min_out_use = min_out_use.min(summary.earliest_use(ov));
            }
            cur.push(li);
        } else {
            if cur.len() >= 2 {
                clusters.push(cur);
            }
            min_out_use = cand
                .out_vals
                .iter()
                .map(|&ov| summary.earliest_use(ov))
                .min()
                .unwrap_or(usize::MAX);
            cur = vec![li];
        }
    }
    if cur.len() >= 2 {
        clusters.push(cur);
    }
    clusters
}

#[expect(
    clippy::too_many_arguments,
    reason = "horizontal cluster emitter coordinates region, source, builder, cluster slice, and batch"
)]
fn emit_horizontal_cluster(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    view: &ModuleFuseView,
    rid: RegionId,
    src: ValueId,
    builder: BuilderKind,
    cluster: &[usize],
    batch: &mut RewriteBatch,
) -> Option<PendingFusion> {
    let last_loop = &view.loops[*cluster.last()?];
    let anchor = last_loop.outer_node;
    let span = node_span(module, anchor);
    let iter = emit_source_setup(module, batch, rid, anchor, src, span)?;

    let (init_accs, acc_facts, slot_ranges, fold_plans, preserves_unique) =
        collect_cluster_slots(view, cluster);

    let (theta_nid, fused_outs) = emit_guarded_theta(
        module,
        batch,
        rid,
        anchor,
        &iter,
        &init_accs,
        &acc_facts,
        span,
        |m, b, body, idx_param, acc_params| {
            let (_cur_key, cur_elem) = emit_source_elem(m, b, body, &iter, idx_param, span);
            let mut next_accs = Vec::with_capacity(acc_params.len());
            for (&ci, &(lo, hi)) in cluster.iter().zip(slot_ranges.iter()) {
                let cl = &view.loops[ci];
                let mut args = Vec::with_capacity(cl.acc_params.len() + 1);
                args.push(idx_param);
                args.extend_from_slice(&acc_params[lo..hi]);
                next_accs.extend(inline_region_filtered(
                    b,
                    m,
                    idx,
                    cl.theta_body,
                    body,
                    None,
                    &args,
                    &[(cl.elem_val, cur_elem)],
                    &cl.skip_nodes,
                    &cl.acc_nexts,
                ));
            }
            next_accs
        },
    );

    let (producers, consumers) =
        finalize_horizontal_dead(view, cluster, &slot_ranges, &fused_outs, batch);
    Some(PendingFusion {
        builder,
        direction: FusionDirection::Horizontal,
        producers,
        consumers,
        pre_compact_theta: theta_nid,
        deforested_intermediates: Vec::new(),
        has_layout_bijection: false,
        is_affine_layout: true,
        linear_stride_eligible: true,
        preserves_unique_reuse: preserves_unique,
        fold_plans,
    })
}

type ClusterSlots = (
    Vec<ValueId>,
    Vec<EdgeFact>,
    Vec<(usize, usize)>,
    Vec<crate::fold_plan::FoldPlan>,
    bool,
);

fn collect_cluster_slots(view: &ModuleFuseView, cluster: &[usize]) -> ClusterSlots {
    let mut init_accs = Vec::new();
    let mut acc_facts = Vec::new();
    let mut slot_ranges = Vec::with_capacity(cluster.len());
    let mut fold_plans = Vec::new();
    let mut preserves_unique = true;
    for &ci in cluster {
        let cl = &view.loops[ci];
        let start = init_accs.len();
        init_accs.extend_from_slice(&cl.acc_inits);
        let u_pres = cl.role.preserves_unique_reuse();
        let is_merger = matches!(cl.role, LoopRole::Merger { .. });
        for (slot_i, fact) in cl.acc_facts.iter().enumerate() {
            let mut f = fact.clone();
            if slot_i == 0 && !u_pres && !is_merger && matches!(f.alias, AliasClass::Unique) {
                f.alias = AliasClass::Shared;
            }
            acc_facts.push(f);
        }
        slot_ranges.push((start, init_accs.len()));
        fold_plans.extend(cl.role.fold_plans());
        preserves_unique &= u_pres;
    }
    (
        init_accs,
        acc_facts,
        slot_ranges,
        fold_plans,
        preserves_unique,
    )
}

fn finalize_horizontal_dead(
    view: &ModuleFuseView,
    cluster: &[usize],
    slot_ranges: &[(usize, usize)],
    fused_outs: &[ValueId],
    batch: &mut RewriteBatch,
) -> (Vec<u32>, Vec<u32>) {
    let mut producers = Vec::new();
    let mut consumers = Vec::new();
    for (pos_in_c, (&ci, &(lo, hi))) in cluster.iter().zip(slot_ranges.iter()).enumerate() {
        let cl = &view.loops[ci];
        for (&old_v, &new_v) in cl.out_vals.iter().zip(fused_outs[lo..hi].iter()) {
            batch.substitute(old_v, new_v);
        }
        batch.mark_dead(cl.outer_node);
        if pos_in_c == 0 {
            producers.push(cl.outer_node.0);
        } else {
            consumers.push(cl.outer_node.0);
        }
    }
    (producers, consumers)
}

fn pick_horizontal_builder(view: &ModuleFuseView, cluster: &[usize]) -> BuilderKind {
    let mut has_dict = false;
    let mut has_group = false;
    let mut has_vec = false;
    let mut has_app = false;
    for &ci in cluster {
        match view.loops[ci].role.builder_kind() {
            BuilderKind::DictMerger => has_dict = true,
            BuilderKind::GroupMerger => has_group = true,
            BuilderKind::VecMerger => has_vec = true,
            BuilderKind::Appender => has_app = true,
            BuilderKind::Merger => {}
        }
    }
    if has_dict {
        BuilderKind::DictMerger
    } else if has_group {
        BuilderKind::GroupMerger
    } else if has_vec {
        BuilderKind::VecMerger
    } else if has_app {
        BuilderKind::Appender
    } else {
        BuilderKind::Merger
    }
}

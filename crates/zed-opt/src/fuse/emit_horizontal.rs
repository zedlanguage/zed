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
use zed_hash::FxHashMap;
use zed_verify::BuilderKind;
use zed_zir::{AliasClass, EdgeFact, RegionId, ValueId, ZirModule};

use crate::laws::clone::{inline_region_filtered, node_span};
use crate::laws::index::{ModuleIndex, RewriteBatch};

use super::analyze::{LoopRole, ModuleFuseView};
use super::analyze_loop::node_ins;
use super::emit_common::{emit_guarded_theta, emit_source_elem, emit_source_setup};
use super::guards::node_contains_impure;
use super::prune::collect_child_regions;
use super::{FuseConfig, FusionDirection, PendingFusion};

/// Per-region `O(V + E)` index supporting `O(1)` barrier and dominance checks.
struct RegionHorizIndex {
    barrier_prefix: Vec<u32>,
    first_use_pos: FxHashMap<ValueId, usize>,
}

impl RegionHorizIndex {
    fn build(module: &ZirModule, rid: RegionId) -> Self {
        let Some(reg) = module.regions.get(rid) else {
            return Self {
                barrier_prefix: Vec::new(),
                first_use_pos: FxHashMap::default(),
            };
        };
        let mut barrier_prefix = Vec::with_capacity(reg.nodes.len() + 1);
        barrier_prefix.push(0u32);
        let mut first_use_pos: FxHashMap<ValueId, usize> = FxHashMap::default();
        let mut child_stack = Vec::new();
        let mut running = 0u32;

        for (pos, &nid) in reg.nodes.iter().enumerate() {
            if node_contains_impure(module, nid) {
                running = running.saturating_add(1);
            }
            barrier_prefix.push(running);
            record_subtree_uses(module, nid, pos, &mut first_use_pos, &mut child_stack);
        }
        Self {
            barrier_prefix,
            first_use_pos,
        }
    }

    /// `O(1)` check: no impure node strictly between `pos_a` and `pos_b`.
    fn no_barrier_between(&self, pos_a: usize, pos_b: usize) -> bool {
        let (lo, hi) = if pos_a <= pos_b {
            (pos_a, pos_b)
        } else {
            (pos_b, pos_a)
        };
        let b_lo = self.barrier_prefix.get(lo + 1).copied().unwrap_or(0);
        let b_hi = self.barrier_prefix.get(hi).copied().unwrap_or(0);
        b_hi == b_lo
    }

    /// `O(1)` lookup: earliest top-level node position in this region using `vid`.
    fn earliest_use(&self, vid: ValueId) -> usize {
        self.first_use_pos.get(&vid).copied().unwrap_or(usize::MAX)
    }
}

fn record_subtree_uses(
    module: &ZirModule,
    root_nid: zed_zir::NodeId,
    pos: usize,
    first_use_pos: &mut FxHashMap<ValueId, usize>,
    stack: &mut Vec<RegionId>,
) {
    for &iv in node_ins(module, root_nid) {
        first_use_pos.entry(iv).or_insert(pos);
    }
    stack.clear();
    collect_child_regions(module, root_nid, stack);
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &rv in &reg.results {
            first_use_pos.entry(rv).or_insert(pos);
        }
        for &nid in &reg.nodes {
            for &iv in node_ins(module, nid) {
                first_use_pos.entry(iv).or_insert(pos);
            }
            collect_child_regions(module, nid, stack);
        }
    }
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

    let mut region_indices: Vec<Option<RegionHorizIndex>> =
        (0..module.regions.len()).map(|_| None).collect();
    let mut out = Vec::new();
    for ((rid, src), mut indices) in by_key {
        if indices.len() < 2 {
            continue;
        }
        indices.sort_by_key(|&i| view.loops[i].pos_in_region);
        let r_idx =
            region_indices[rid.index()].get_or_insert_with(|| RegionHorizIndex::build(module, rid));
        let clusters = partition_independent_clusters(r_idx, view, &indices);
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
    r_idx: &RegionHorizIndex,
    view: &ModuleFuseView,
    indices: &[usize],
) -> Vec<Vec<usize>> {
    let mut clusters: Vec<Vec<usize>> = Vec::new();
    let mut cur: Vec<usize> = Vec::new();
    let mut min_out_use = usize::MAX;

    for &li in indices {
        let cand = &view.loops[li];
        let can_join = cur.first().is_some_and(|&first_i| {
            let first = &view.loops[first_i];
            r_idx.no_barrier_between(first.pos_in_region, cand.pos_in_region)
                && cand.pos_in_region < min_out_use
        });
        if cur.is_empty() || can_join {
            for &ov in &cand.out_vals {
                min_out_use = min_out_use.min(r_idx.earliest_use(ov));
            }
            cur.push(li);
        } else {
            if cur.len() >= 2 {
                clusters.push(cur);
            }
            min_out_use = cand
                .out_vals
                .iter()
                .map(|&ov| r_idx.earliest_use(ov))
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

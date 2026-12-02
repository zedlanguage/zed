//! Strictly `O(V + E)` horizontal multi-consumer fusion replay and barrier audit.

use std::collections::BTreeMap;

use zed_ds::Id;
use zed_hash::FxHashMap;
use zed_zir::{AliasClass, NodeId, RegionId, ValueId, ZirModule};

use crate::cert::{BuilderKind, FusionCert};

use super::FuseCheckError;
use super::analyze::{AnalyzedNode, CountedLoop, LoopRole};
use super::emit::{emit_guarded_theta, emit_source_elem, emit_source_setup};
use super::guards::first_impure_node;
use super::index::{EditBatch, VerifyIndex, collect_child_regions, node_ins, node_span};
use super::inliner::inline_region_filtered;
use super::replay::{ReplayedFusion, finish_replay};

struct RegionHorizIndex {
    barrier_prefix: Vec<u32>,
    barrier_node: Vec<Option<NodeId>>,
    first_use_pos: FxHashMap<ValueId, usize>,
}

impl RegionHorizIndex {
    fn build(module: &ZirModule, rid: RegionId) -> Self {
        let Some(reg) = module.regions.get(rid) else {
            return Self {
                barrier_prefix: Vec::new(),
                barrier_node: Vec::new(),
                first_use_pos: FxHashMap::default(),
            };
        };
        let mut barrier_prefix = Vec::with_capacity(reg.nodes.len() + 1);
        barrier_prefix.push(0u32);
        let mut barrier_node = Vec::with_capacity(reg.nodes.len());
        let mut first_use_pos = FxHashMap::default();
        let mut child_stack = Vec::new();
        let mut running = 0u32;
        for (pos, &nid) in reg.nodes.iter().enumerate() {
            let bn = first_impure_node(module, nid);
            if bn.is_some() {
                running = running.saturating_add(1);
            }
            barrier_prefix.push(running);
            barrier_node.push(bn);
            record_subtree_uses(module, nid, pos, &mut first_use_pos, &mut child_stack);
        }
        Self {
            barrier_prefix,
            barrier_node,
            first_use_pos,
        }
    }

    /// `O(1)` fast path via prefix sum; only scans on the error path to report exact node ID.
    fn first_barrier_between(&self, pos_a: usize, pos_b: usize) -> Option<NodeId> {
        let (lo, hi) = if pos_a <= pos_b {
            (pos_a, pos_b)
        } else {
            (pos_b, pos_a)
        };
        let b_lo = self.barrier_prefix.get(lo + 1).copied().unwrap_or(0);
        let b_hi = self.barrier_prefix.get(hi).copied().unwrap_or(0);
        if b_lo == b_hi {
            return None;
        }
        for pos in (lo + 1)..hi {
            if let Some(bn) = self.barrier_node.get(pos).copied().flatten() {
                return Some(bn);
            }
        }
        None
    }

    fn earliest_use(&self, vid: ValueId) -> usize {
        self.first_use_pos.get(&vid).copied().unwrap_or(usize::MAX)
    }
}

fn record_subtree_uses(
    module: &ZirModule,
    root_nid: NodeId,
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

pub(crate) fn replay_horizontal(
    before: &ZirModule,
    idx: &VerifyIndex,
    fusion: &FusionCert,
    prod_map: &FxHashMap<NodeId, AnalyzedNode>,
    cons_map: &FxHashMap<NodeId, AnalyzedNode>,
    step_idx: usize,
) -> Result<ReplayedFusion, FuseCheckError> {
    let mut by_key: BTreeMap<(RegionId, ValueId), Vec<(&CountedLoop, bool)>> = BTreeMap::new();
    for a in prod_map.values() {
        if let AnalyzedNode::Loop(cl) = a {
            by_key
                .entry((cl.region, cl.src))
                .or_default()
                .push((cl, true));
        }
    }
    for a in cons_map.values() {
        if let AnalyzedNode::Loop(cl) = a {
            by_key
                .entry((cl.region, cl.src))
                .or_default()
                .push((cl, false));
        }
    }

    let mut module = before.clone();
    let mut batch = EditBatch::new(&module);
    let mut region_indices: Vec<Option<RegionHorizIndex>> =
        (0..before.regions.len()).map(|_| None).collect();
    let mut pre_thetas: Vec<(NodeId, Vec<bool>)> = Vec::new();
    let mut all_unique = true;

    for ((rid, src), mut items) in by_key {
        items.sort_by_key(|(cl, _)| cl.pos_in_region);
        let clusters = split_horizontal_clusters(&items, step_idx)?;
        let r_idx =
            region_indices[rid.index()].get_or_insert_with(|| RegionHorizIndex::build(before, rid));
        for cluster in clusters {
            verify_horizontal_cluster(r_idx, &cluster, fusion.builder, step_idx)?;
            let (theta_nid, slot_unique, cluster_unique) = emit_horizontal_cluster(
                &mut module,
                idx,
                rid,
                src,
                &cluster,
                &mut batch,
                step_idx,
            )?;
            all_unique &= cluster_unique;
            pre_thetas.push((theta_nid, slot_unique));
        }
    }

    finish_replay(
        &mut module,
        &mut batch,
        pre_thetas,
        0,
        true,
        all_unique,
        step_idx,
    )
}

fn split_horizontal_clusters<'a>(
    items: &[(&'a CountedLoop, bool)],
    step_idx: usize,
) -> Result<Vec<Vec<&'a CountedLoop>>, FuseCheckError> {
    let mut clusters: Vec<Vec<&'a CountedLoop>> = Vec::new();
    let mut cur: Vec<&'a CountedLoop> = Vec::new();
    for &(cl, is_prod) in items {
        if is_prod {
            if !cur.is_empty() {
                if cur.len() < 2 {
                    return Err(FuseCheckError::ReplayMismatch {
                        step: step_idx,
                        reason: "horizontal cluster must have at least one consumer",
                    });
                }
                clusters.push(cur);
            }
            cur = vec![cl];
        } else {
            if cur.is_empty() {
                return Err(FuseCheckError::ReplayMismatch {
                    step: step_idx,
                    reason: "horizontal consumer precedes its producer in region order",
                });
            }
            cur.push(cl);
        }
    }
    if cur.len() < 2 {
        return Err(FuseCheckError::ReplayMismatch {
            step: step_idx,
            reason: "horizontal cluster has fewer than 2 loops",
        });
    }
    clusters.push(cur);
    Ok(clusters)
}

fn verify_horizontal_cluster(
    r_idx: &RegionHorizIndex,
    cluster: &[&CountedLoop],
    declared: BuilderKind,
    step_idx: usize,
) -> Result<(), FuseCheckError> {
    let first = cluster[0];
    let mut min_out_use = first
        .out_vals
        .iter()
        .map(|&ov| r_idx.earliest_use(ov))
        .min()
        .unwrap_or(usize::MAX);
    for &cand in &cluster[1..] {
        if let Some(bn) = r_idx.first_barrier_between(first.pos_in_region, cand.pos_in_region) {
            return Err(FuseCheckError::ImpureBarrier { node: bn });
        }
        if cand.pos_in_region >= min_out_use {
            return Err(FuseCheckError::ReplayMismatch {
                step: step_idx,
                reason: "horizontal cluster loops are not independent (intervening use)",
            });
        }
        for &ov in &cand.out_vals {
            min_out_use = min_out_use.min(r_idx.earliest_use(ov));
        }
    }
    let inferred = pick_horizontal_builder(cluster);
    if inferred != declared {
        return Err(FuseCheckError::BuilderMismatch { declared, inferred });
    }
    Ok(())
}

fn pick_horizontal_builder(cluster: &[&CountedLoop]) -> BuilderKind {
    let (mut dict, mut group, mut vec_m, mut app) = (false, false, false, false);
    for cl in cluster {
        match cl.role.builder_kind() {
            BuilderKind::DictMerger => dict = true,
            BuilderKind::GroupMerger => group = true,
            BuilderKind::VecMerger => vec_m = true,
            BuilderKind::Appender => app = true,
            BuilderKind::Merger => {}
        }
    }
    if dict {
        BuilderKind::DictMerger
    } else if group {
        BuilderKind::GroupMerger
    } else if vec_m {
        BuilderKind::VecMerger
    } else if app {
        BuilderKind::Appender
    } else {
        BuilderKind::Merger
    }
}

struct HorizSlots {
    init_accs: Vec<ValueId>,
    acc_facts: Vec<zed_zir::EdgeFact>,
    slot_ranges: Vec<(usize, usize)>,
    slot_unique: Vec<bool>,
    preserves_unique: bool,
}

fn collect_horizontal_slots(cluster: &[&CountedLoop]) -> HorizSlots {
    let mut init_accs = Vec::new();
    let mut acc_facts = Vec::new();
    let mut slot_ranges = Vec::with_capacity(cluster.len());
    let mut slot_unique = Vec::new();
    let mut preserves_unique = true;
    for cl in cluster {
        let start = init_accs.len();
        init_accs.extend_from_slice(&cl.acc_inits);
        let u_pres = cl.role.preserves_unique_reuse();
        let is_merger = matches!(cl.role, LoopRole::Merger { .. });
        for (slot_i, fact) in cl.acc_facts.iter().enumerate() {
            let mut f = fact.clone();
            if slot_i == 0 && !u_pres && !is_merger && matches!(f.alias, AliasClass::Unique) {
                f.alias = AliasClass::Shared;
            }
            slot_unique.push(matches!(f.alias, AliasClass::Unique));
            acc_facts.push(f);
        }
        slot_ranges.push((start, init_accs.len()));
        preserves_unique &= u_pres;
    }
    HorizSlots {
        init_accs,
        acc_facts,
        slot_ranges,
        slot_unique,
        preserves_unique,
    }
}

fn emit_horizontal_cluster(
    module: &mut ZirModule,
    idx: &VerifyIndex,
    rid: RegionId,
    src: ValueId,
    cluster: &[&CountedLoop],
    batch: &mut EditBatch,
    step_idx: usize,
) -> Result<(NodeId, Vec<bool>, bool), FuseCheckError> {
    let anchor = cluster[cluster.len() - 1].outer_node;
    let span = node_span(module, anchor);
    let iter = emit_source_setup(module, batch, rid, anchor, src, span).ok_or(
        FuseCheckError::ReplayMismatch {
            step: step_idx,
            reason: "unsupported horizontal source collection type",
        },
    )?;
    let slots = collect_horizontal_slots(cluster);
    let (theta_nid, fused_outs) = emit_guarded_theta(
        module,
        batch,
        rid,
        anchor,
        &iter,
        &slots.init_accs,
        &slots.acc_facts,
        span,
        |m, b, body, idx_param, acc_params| {
            let (_cur_key, cur_elem) = emit_source_elem(m, b, body, &iter, idx_param, span);
            let mut next_accs = Vec::with_capacity(acc_params.len());
            for (cl, &(lo, hi)) in cluster.iter().zip(slots.slot_ranges.iter()) {
                let mut args = Vec::with_capacity(cl.acc_params.len() + 1);
                args.push(idx_param);
                args.extend_from_slice(&acc_params[lo..hi]);
                next_accs.extend(inline_region_filtered(
                    b,
                    m,
                    idx,
                    cl.theta_body,
                    body,
                    &args,
                    &[(cl.elem_val, cur_elem)],
                    &cl.skip_nodes,
                    &cl.acc_nexts,
                ));
            }
            next_accs
        },
    );

    for (cl, &(lo, hi)) in cluster.iter().zip(slots.slot_ranges.iter()) {
        for (&old_v, &new_v) in cl.out_vals.iter().zip(fused_outs[lo..hi].iter()) {
            batch.substitute(old_v, new_v);
        }
        batch.mark_dead(cl.outer_node);
    }
    Ok((theta_nid, slots.slot_unique, slots.preserves_unique))
}

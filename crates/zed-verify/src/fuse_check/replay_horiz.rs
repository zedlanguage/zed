//! Strictly `O(V + E)` horizontal multi-consumer fusion replay and barrier audit.

use std::collections::BTreeMap;

use zed_ds::Id;
use zed_hash::FxHashMap;
use zed_zir::{AliasClass, NodeId, RegionId, ValueId, ZirModule};

use crate::cert::{BuilderKind, FusionCert};

use super::FuseCheckError;
use super::analyze::{AnalyzedNode, CountedLoop, LoopRole};
use super::emit::{emit_guarded_theta, emit_source_elem, emit_source_setup};
use super::guards::is_node_directly_impure;
use super::index::{EditBatch, VerifyIndex, collect_child_regions, node_ins, node_span};
use super::inliner::inline_region_filtered;
use super::replay::{ReplayedFusion, finish_replay};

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
    node_impure: Vec<Option<NodeId>>,
    region_impure: Vec<Option<NodeId>>,
    child_pool: Vec<RegionId>,
    tmp_children: Vec<RegionId>,
    stack: Vec<HorizFrame>,
}

/// Whole-module `O(V + E)` summary for horizontal barrier and dominance replay.
struct ModuleHorizSummary {
    earliest_use: Vec<usize>,
    node_impure: Vec<Option<NodeId>>,
    barrier_prefixes: Vec<Option<Vec<u32>>>,
}

impl ModuleHorizSummary {
    fn build(module: &ZirModule) -> Self {
        let num_regions = module.regions.len();
        let mut dfs = HorizDfs {
            visited: vec![false; num_regions],
            active_pos: vec![usize::MAX; num_regions],
            earliest_use: vec![usize::MAX; module.values.len()],
            node_impure: vec![None; module.nodes.len()],
            region_impure: vec![None; num_regions],
            child_pool: Vec::new(),
            tmp_children: Vec::new(),
            stack: Vec::new(),
        };
        for root in find_root_regions(module, num_regions) {
            dfs_region_tree(module, root, &mut dfs);
        }
        Self {
            earliest_use: dfs.earliest_use,
            node_impure: dfs.node_impure,
            barrier_prefixes: vec![None; num_regions],
        }
    }

    fn ensure_prefix(&mut self, module: &ZirModule, rid: RegionId) {
        let slot = &mut self.barrier_prefixes[rid.index()];
        if slot.is_some() {
            return;
        }
        let nodes = module
            .regions
            .get(rid)
            .map_or(&[][..], |r| r.nodes.as_slice());
        let mut prefix = Vec::with_capacity(nodes.len() + 1);
        prefix.push(0u32);
        let mut running = 0u32;
        for &nid in nodes {
            if self
                .node_impure
                .get(nid.index())
                .copied()
                .flatten()
                .is_some()
            {
                running = running.saturating_add(1);
            }
            prefix.push(running);
        }
        *slot = Some(prefix);
    }

    /// `O(1)` fast path via prefix sum; scans only on the error path to report exact node ID.
    fn first_barrier_between(
        &self,
        module: &ZirModule,
        rid: RegionId,
        pos_a: usize,
        pos_b: usize,
    ) -> Option<NodeId> {
        let prefix = self.barrier_prefixes.get(rid.index())?.as_ref()?;
        let (lo, hi) = if pos_a <= pos_b {
            (pos_a, pos_b)
        } else {
            (pos_b, pos_a)
        };
        let b_lo = prefix.get(lo + 1).copied().unwrap_or(0);
        let b_hi = prefix.get(hi).copied().unwrap_or(0);
        if b_lo == b_hi {
            return None;
        }
        let nodes = module.regions.get(rid)?.nodes.as_slice();
        for &nid in nodes.get((lo + 1)..hi).unwrap_or(&[]) {
            if let Some(bn) = self.node_impure.get(nid.index()).copied().flatten() {
                return Some(bn);
            }
        }
        None
    }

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
                    let direct = is_node_directly_impure(module, nid).then_some(nid);
                    dfs.node_impure[nid.index()] = direct;
                    dfs.stack.push(HorizFrame::StepRegion { rid, pos: pos + 1 });
                    dfs.tmp_children.clear();
                    collect_child_regions(module, nid, &mut dfs.tmp_children);
                    if dfs.tmp_children.is_empty() {
                        if dfs.region_impure[rid.index()].is_none() {
                            dfs.region_impure[rid.index()] = direct;
                        }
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
                    .find_map(|&crid| dfs.region_impure[crid.index()]);
                dfs.child_pool.truncate(child_start);
                let impure = dfs.node_impure[nid.index()].or(child_impure);
                dfs.node_impure[nid.index()] = impure;
                if dfs.region_impure[rid.index()].is_none() {
                    dfs.region_impure[rid.index()] = impure;
                }
            }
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
    let mut summary = (!by_key.is_empty()).then(|| ModuleHorizSummary::build(before));
    let mut pre_thetas: Vec<(NodeId, Vec<bool>)> = Vec::new();
    let mut all_unique = true;

    for ((rid, src), mut items) in by_key {
        items.sort_by_key(|(cl, _)| cl.pos_in_region);
        let clusters = split_horizontal_clusters(&items, step_idx)?;
        if let Some(s) = summary.as_mut() {
            s.ensure_prefix(before, rid);
            for cluster in &clusters {
                verify_horizontal_cluster(s, before, rid, cluster, fusion.builder, step_idx)?;
            }
        }
        for cluster in clusters {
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
    summary: &ModuleHorizSummary,
    before: &ZirModule,
    rid: RegionId,
    cluster: &[&CountedLoop],
    declared: BuilderKind,
    step_idx: usize,
) -> Result<(), FuseCheckError> {
    let first = cluster[0];
    let mut min_out_use = first
        .out_vals
        .iter()
        .map(|&ov| summary.earliest_use(ov))
        .min()
        .unwrap_or(usize::MAX);
    for &cand in &cluster[1..] {
        if let Some(bn) =
            summary.first_barrier_between(before, rid, first.pos_in_region, cand.pos_in_region)
        {
            return Err(FuseCheckError::ImpureBarrier { node: bn });
        }
        if cand.pos_in_region >= min_out_use {
            return Err(FuseCheckError::ReplayMismatch {
                step: step_idx,
                reason: "horizontal cluster loops are not independent (intervening use)",
            });
        }
        for &ov in &cand.out_vals {
            min_out_use = min_out_use.min(summary.earliest_use(ov));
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

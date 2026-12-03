//! Persistent `O((n + s) log n)` incremental certificate replay state:
//! persistent mutable graph, `RegionNodeTree` + `Fenwick` compact-ID
//! translator, incremental `ReplayIndex`, and 3-tier BLAKE3 hash state.

use std::collections::BTreeMap;

use zed_ds::Id;
use zed_hash::{Digest, FxHashMap};
use zed_intern::Interner;
use zed_zir::hash::FuncDigestTrie;
use zed_zir::{AliasClass, FuncId, NodeId, RegionId, ValueId, ZirModule, alpha_hash_func};

use crate::cert::{DomainFactKind, LinearWitness, RewriteStep, StepJustification};
use crate::cert_replay::CombinedReplayError;
use crate::cert_validate::verify_linear_witness;
use crate::domain_fact::verify_domain_fact_nodes;

use super::btree_seq::{Fenwick, RegionNodeTree};
use super::compact::compact_module;
use super::incremental_edits::{build_bfs_regions, build_use_and_call_tables, in_region_producer};
use super::incremental_extract::extract_single_func_module;
use super::incremental_hash::{
    finalize_region_digest, hash_node_and_outputs, hash_param_digest, is_order_sensitive,
    module_digest_from_trie,
};
use super::index::{ReplayBatch, ReplayIndex};
use super::purity_cache::for_each_child_region;
use super::{LawReplayContext, LawReplayError, check_linear_obligations, dispatch_law};

const MAX_TIER1_EFFECTS: usize = 16;

type MatchedTranslation = (Vec<u32>, Vec<NodeId>, Vec<usize>);

/// Persistent mutable state threaded across multi-step certificate replay.
pub(crate) struct IncrementalReplayState {
    pub(super) module: ZirModule,
    pub(super) idx: ReplayIndex,
    pub(super) value_users: Vec<Vec<NodeId>>,
    pub(super) region_results_users: FxHashMap<ValueId, Vec<RegionId>>,
    pub(super) bfs_regions: Vec<RegionId>,
    pub(super) region_bfs_pos: Vec<Option<usize>>,
    pub(super) region_owner_func: Vec<Option<FuncId>>,
    pub(super) region_nodes_dirty: Vec<bool>,
    pub(super) node_tree: RegionNodeTree,
    pub(super) fenwick: Fenwick,
    pub(super) func_digests: Vec<Digest>,
    pub(super) func_trie: FuncDigestTrie,
    pub(super) func_has_calls: Vec<bool>,
    pub(super) has_any_unique_conflict: bool,
    pub(super) func_tier1_ok: Vec<bool>,
    pub(super) all_func_digests_valid: bool,
    pub(super) region_digests: Vec<Option<Digest>>,
    pub(super) node_digests: Vec<Option<Digest>>,
    pub(super) value_digests: Vec<Option<Digest>>,
    pub(super) reach_count: Vec<u32>,
    pub(super) region_effect_nodes: Vec<Vec<NodeId>>,
    pub(super) region_unreached: Vec<BTreeMap<Digest, u32>>,
    pub(super) use_raw_ids: bool,
    pub(super) current_digest: Digest,
}

impl IncrementalReplayState {
    /// Builds the initial `O(V + E)` persistent replay state from a validated `before`.
    pub(crate) fn new(before: &ZirModule, before_hash: Digest, interner: &Interner) -> Self {
        Self::from_owned(before.clone(), before_hash, interner, true)
    }

    pub(super) fn from_owned(
        module: ZirModule,
        before_hash: Digest,
        interner: &Interner,
        use_raw_ids: bool,
    ) -> Self {
        let idx = ReplayIndex::build(&module);
        let (bfs_regions, region_bfs_pos, region_owner_func) = build_bfs_regions(&module);
        let node_tree = RegionNodeTree::build(&module, &bfs_regions);
        let counts: Vec<usize> = bfs_regions
            .iter()
            .map(|&r| node_tree.region_len(r))
            .collect();
        let fenwick = Fenwick::build(&counts);
        let (value_users, region_results_users, func_has_calls) =
            build_use_and_call_tables(&module, &bfs_regions, &region_owner_func);

        let r_len = module.regions.len();
        let n_len = module.nodes.len();
        let v_len = module.values.len();
        let f_len = module.funcs.len();
        let has_any_unique_conflict =
            !crate::fuse_check::find_multi_use_unique_values(&module).is_empty();

        let mut state = Self {
            module,
            idx,
            value_users,
            region_results_users,
            bfs_regions,
            region_bfs_pos,
            region_owner_func,
            region_nodes_dirty: vec![false; r_len],
            node_tree,
            fenwick,
            func_digests: vec![Digest::ZERO; f_len],
            func_trie: FuncDigestTrie::new(),
            func_has_calls,
            has_any_unique_conflict,
            func_tier1_ok: vec![false; f_len],
            all_func_digests_valid: false,
            region_digests: vec![None; r_len],
            node_digests: vec![None; n_len],
            value_digests: vec![None; v_len],
            reach_count: vec![0; n_len],
            region_effect_nodes: vec![Vec::new(); r_len],
            region_unreached: vec![BTreeMap::new(); r_len],
            use_raw_ids,
            current_digest: before_hash,
        };
        state.init_hashes(before_hash, interner);
        state
    }

    fn init_hashes(&mut self, expected_hash: Digest, interner: &Interner) {
        if self.has_any_unique_conflict || self.func_has_calls.iter().any(|&c| c) {
            return;
        }
        let mut all_ok = true;
        for fid_idx in 0..self.module.funcs.len() {
            let fid = FuncId(u32::try_from(fid_idx).unwrap_or(u32::MAX));
            if let Some(d) = self.init_func_tier1(fid, interner) {
                self.func_digests[fid_idx] = d;
                self.func_tier1_ok[fid_idx] = true;
            } else if let Some(mini) =
                extract_single_func_module(&self.module, &self.idx, &self.node_tree, fid)
                && let Ok(d) = alpha_hash_func(&mini, FuncId(0), interner)
            {
                self.func_digests[fid_idx] = d;
            } else {
                all_ok = false;
                break;
            }
        }
        if all_ok {
            let trie = FuncDigestTrie::from_entries(
                self.module
                    .funcs
                    .iter_enumerated()
                    .map(|(fid, f)| (f.exported, self.func_digests[fid.index()])),
            );
            if module_digest_from_trie(&self.module, &self.func_digests, &trie) == expected_hash {
                self.func_trie = trie;
                self.all_func_digests_valid = true;
                return;
            }
        }
        self.func_tier1_ok.fill(false);
    }

    fn init_func_tier1(&mut self, fid: FuncId, interner: &Interner) -> Option<Digest> {
        let root = self.module.funcs.get(fid)?.body;
        let mut stack: Vec<(RegionId, u32, usize)> = Vec::new();
        self.enter_region_hash(root, 0, interner, &mut stack)?;
        while let Some((rid, depth, cursor)) = stack.last_mut() {
            let (rid, depth) = (*rid, *depth);
            let nodes_len = self.module.regions.get(rid).map_or(0, |r| r.nodes.len());
            if *cursor < nodes_len {
                let nid = self
                    .module
                    .regions
                    .get(rid)
                    .and_then(|r| r.nodes.get(*cursor))
                    .copied()
                    .unwrap_or(NodeId(0));
                if let Some(child) = self.next_unhashed_child(nid) {
                    self.enter_region_hash(child, depth + 1, interner, &mut stack)?;
                    continue;
                }
                if depth > 0 && self.has_outer_ref(rid, self.module.node_inputs(nid).unwrap_or(&[]))
                {
                    return None;
                }
                let (nd, out_ds) = hash_node_and_outputs(
                    &self.module,
                    &self.idx,
                    nid,
                    &self.value_digests,
                    &self.region_digests,
                    interner,
                )?;
                self.node_digests[nid.index()] = Some(nd);
                for (&ov, d) in self
                    .module
                    .node_outputs(nid)
                    .unwrap_or(&[])
                    .iter()
                    .zip(out_ds)
                {
                    if self
                        .module
                        .edge_fact(ov)
                        .is_some_and(|f| matches!(f.alias, AliasClass::Unique))
                        && self.idx.use_count(ov) > 1
                    {
                        return None;
                    }
                    self.value_digests[ov.index()] = Some(d);
                }
                *cursor += 1;
            } else {
                stack.pop();
                if depth > 0
                    && self.has_outer_ref(
                        rid,
                        self.module
                            .regions
                            .get(rid)
                            .map_or(&[][..], |r| r.results.as_slice()),
                    )
                {
                    return None;
                }
                let rd = self.init_region_reach_and_finalize(rid, interner)?;
                self.region_digests[rid.index()] = Some(rd);
            }
        }
        self.region_digests[root.index()]
    }

    fn has_outer_ref(&self, rid: RegionId, vals: &[ValueId]) -> bool {
        vals.iter()
            .any(|&v| self.module.values.get(v).map(|vd| vd.region) != Some(rid))
    }

    fn enter_region_hash(
        &mut self,
        rid: RegionId,
        depth: u32,
        interner: &Interner,
        stack: &mut Vec<(RegionId, u32, usize)>,
    ) -> Option<()> {
        let reg = self.module.regions.get(rid)?;
        let fallback_fact = zed_zir::EdgeFact::unknown();
        for (pi, &pvid) in reg.params.iter().enumerate() {
            if self.idx.keypath_of(&self.module, pvid).is_some() {
                return None;
            }
            let fact = self.module.edge_fact(pvid).unwrap_or(&fallback_fact);
            if matches!(fact.alias, AliasClass::Unique) && self.idx.use_count(pvid) > 1 {
                return None;
            }
            let d =
                hash_param_digest(depth, u32::try_from(pi).unwrap_or(u32::MAX), fact, interner)?;
            self.value_digests[pvid.index()] = Some(d);
        }
        stack.push((rid, depth, 0));
        Some(())
    }

    fn next_unhashed_child(&self, nid: NodeId) -> Option<RegionId> {
        let mut next = None;
        for_each_child_region(&self.module, nid, |child| {
            if next.is_none() && self.region_digests[child.index()].is_none() {
                next = Some(child);
            }
        });
        next
    }

    fn init_region_reach_and_finalize(
        &mut self,
        rid: RegionId,
        interner: &Interner,
    ) -> Option<Digest> {
        let reg = self.module.regions.get(rid)?;
        let effects: Vec<NodeId> = reg
            .nodes
            .iter()
            .copied()
            .filter(|&nid| is_order_sensitive(&self.module, nid))
            .collect();
        if effects.len() > MAX_TIER1_EFFECTS {
            return None;
        }
        let mut queue: Vec<NodeId> = Vec::new();
        for &res in &reg.results {
            if let Some(prod) = in_region_producer(&self.module, rid, res) {
                if self.reach_count[prod.index()] == 0 {
                    queue.push(prod);
                }
                self.reach_count[prod.index()] += 1;
            }
        }
        for &enid in &effects {
            if self.reach_count[enid.index()] == 0 {
                queue.push(enid);
            }
            self.reach_count[enid.index()] += 1;
        }
        while let Some(nid) = queue.pop() {
            for &inp in self.module.node_inputs(nid).unwrap_or(&[]) {
                if let Some(prod) = in_region_producer(&self.module, rid, inp) {
                    if self.reach_count[prod.index()] == 0 {
                        queue.push(prod);
                    }
                    self.reach_count[prod.index()] += 1;
                }
            }
        }
        let mut unreached: BTreeMap<Digest, u32> = BTreeMap::new();
        for &nid in &reg.nodes {
            if self.reach_count[nid.index()] == 0 {
                *unreached
                    .entry(self.node_digests[nid.index()]?)
                    .or_insert(0) += 1;
            }
        }
        let digest = finalize_region_digest(
            &self.module,
            rid,
            &self.value_digests,
            &self.node_digests,
            &effects,
            &unreached,
            interner,
        )?;
        self.region_effect_nodes[rid.index()] = effects;
        self.region_unreached[rid.index()] = unreached;
        Some(digest)
    }

    fn translate_matched(
        &self,
        matched: &[u32],
        step_idx: usize,
    ) -> Result<MatchedTranslation, LawReplayError> {
        if matched.is_empty() {
            return Err(LawReplayError::EmptyMatchedNodes { step: step_idx });
        }
        if !matched.windows(2).all(|w| w[0] < w[1]) {
            return Err(LawReplayError::UnsortedMatchedNodes { step: step_idx });
        }
        if self.use_raw_ids {
            let node_count = self.module.nodes.len();
            let mut entries = Vec::with_capacity(matched.len());
            for &id in matched {
                if (id as usize) >= node_count {
                    return Err(LawReplayError::MatchedNodeOutOfBounds {
                        step: step_idx,
                        node: id,
                        node_count,
                    });
                }
                let nid = NodeId(id);
                let rid_key = self.module.nodes.get(nid).map_or(u32::MAX, |n| n.region.0);
                let rank = self.node_tree.rank_of(nid).unwrap_or(usize::MAX);
                entries.push((rid_key, rank, id, nid));
            }
            entries.sort_unstable_by_key(|&(rid_key, rank, id, _)| (rid_key, rank, id));
            let mut compact = Vec::with_capacity(entries.len());
            let mut nodes = Vec::with_capacity(entries.len());
            let mut ranks = Vec::with_capacity(entries.len());
            for (_, rank, id, nid) in entries {
                compact.push(id);
                nodes.push(nid);
                ranks.push(rank);
            }
            return Ok((compact, nodes, ranks));
        }
        let node_count = self.fenwick.total();
        let mut nodes = Vec::with_capacity(matched.len());
        let mut ranks = Vec::with_capacity(matched.len());
        for &compact in matched {
            let Some((bfs_idx, offset)) = self.fenwick.find(compact as usize) else {
                return Err(LawReplayError::MatchedNodeOutOfBounds {
                    step: step_idx,
                    node: compact,
                    node_count,
                });
            };
            let rid = self.bfs_regions[bfs_idx];
            let Some(phys) = self.node_tree.nth(rid, offset) else {
                return Err(LawReplayError::MatchedNodeOutOfBounds {
                    step: step_idx,
                    node: compact,
                    node_count,
                });
            };
            nodes.push(phys);
            ranks.push(offset);
        }
        Ok((matched.to_vec(), nodes, ranks))
    }

    /// Replays one `StepJustification::Law` step incrementally in-place.
    pub(crate) fn apply_law_step(
        &mut self,
        step: &RewriteStep,
        step_idx: usize,
        interner: &Interner,
        ctx: &LawReplayContext,
    ) -> Result<(), LawReplayError> {
        let StepJustification::Law { law, side } = &step.justification else {
            return Err(LawReplayError::UnsupportedJustification {
                step: step_idx,
                rule: step.justification.rule(),
            });
        };
        let (m_compact, m_nodes, m_ranks) = self.translate_matched(&step.matched, step_idx)?;
        let side_conclusion = match side {
            Some(lw) => Some(verify_linear_witness(lw).map_err(|source| {
                LawReplayError::InvalidLinearWitness {
                    step: step_idx,
                    source,
                }
            })?),
            None => None,
        };

        let mut batch = ReplayBatch::new(&self.module, m_compact, m_nodes, m_ranks);
        dispatch_law(*law, &mut self.module, &self.idx, interner, ctx, &mut batch);
        if let Some(uncovered) = batch.first_uncovered() {
            return Err(LawReplayError::SideConditionFailed {
                step: step_idx,
                law: *law,
                node: uncovered,
            });
        }
        check_linear_obligations(step_idx, *law, side.as_ref(), side_conclusion, &batch)?;
        self.commit_batch(batch, *law, step_idx, interner)?;
        self.use_raw_ids = false;
        if self.current_digest != step.after {
            return Err(LawReplayError::ReplayHashMismatch {
                step: step_idx,
                law: *law,
            });
        }
        Ok(())
    }

    /// Verifies a `StepJustification::DomainFact` step in `O(|matched| log n)`.
    pub(crate) fn verify_domain_fact(
        &self,
        step: &RewriteStep,
        kind: DomainFactKind,
        witness: &LinearWitness,
        step_idx: usize,
    ) -> Result<(), CombinedReplayError> {
        let bad = |reason| CombinedReplayError::InvalidDomainFactMatched {
            step: step_idx,
            reason,
        };
        if step.matched.is_empty() {
            return Err(bad("domain-fact step has an empty matched node set"));
        }
        if !step.matched.windows(2).all(|w| w[0] < w[1]) {
            return Err(bad(
                "domain-fact matched node ids must be strictly ascending",
            ));
        }
        let oob = "domain-fact matched node id is out of bounds";
        let mut matched_nodes = Vec::with_capacity(step.matched.len());
        if self.use_raw_ids {
            let count = self.module.nodes.len();
            for &id in &step.matched {
                if (id as usize) >= count {
                    return Err(bad(oob));
                }
                matched_nodes.push(NodeId(id));
            }
        } else {
            for &compact in &step.matched {
                let Some((bfs_idx, offset)) = self.fenwick.find(compact as usize) else {
                    return Err(bad(oob));
                };
                let rid = self.bfs_regions[bfs_idx];
                let Some(phys) = self.node_tree.nth(rid, offset) else {
                    return Err(bad(oob));
                };
                matched_nodes.push(phys);
            }
        }
        verify_domain_fact_nodes(&self.module, step, &matched_nodes, kind, witness, step_idx)
    }

    /// Materializes a dense compacted `ZirModule` (used only when handing off to `Fusion`).
    pub(crate) fn materialize_compacted(&mut self) -> ZirModule {
        self.sync_all_dirty_regions();
        let mut empty = ReplayBatch::new(&self.module, Vec::new(), Vec::new(), Vec::new());
        compact_module(&mut self.module, &mut empty)
    }
}

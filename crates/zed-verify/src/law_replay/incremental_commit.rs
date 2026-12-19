//! Tier-1/2/3 commit classification and Merkle hash propagation for
//! [`super::incremental::IncrementalReplayState`].

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use zed_ds::Id;
use zed_hash::{FxHashMap, FxHashSet};
use zed_intern::Interner;
use zed_zir::{
    AliasClass, FuncId, NodeId, NodeKind, Purity, RegionId, RegionKind, ValueId, ZirError,
    ZirModule, alpha_hash_func, alpha_hash_module, validate_module,
};

use crate::cert::AlgebraLawId;

use super::LawReplayError;
use super::compact::{compact_module, flatten_substitutions};
use super::incremental::IncrementalReplayState;
use super::incremental_edits::{has_child_regions, remove_unreached};
use super::incremental_extract::extract_single_func_module;
use super::incremental_hash::{
    finalize_region_digest, hash_node_and_outputs, is_order_sensitive, module_digest_from_trie,
};
use super::incremental_validate::{validate_deferred_edits_inc, validate_tier1_edits_inc};
use super::index::ReplayBatch;
use super::purity_cache::ReplayPurityCache;

impl IncrementalReplayState {
    pub(super) fn commit_batch(
        &mut self,
        mut batch: ReplayBatch,
        _law: AlgebraLawId,
        step_idx: usize,
        interner: &Interner,
    ) -> Result<(), LawReplayError> {
        flatten_substitutions(&mut batch.subst);
        let rewrites_keypath = batch
            .subst_order
            .iter()
            .any(|(old_v, _)| self.keypath_deps.contains(old_v));
        let drops_keypath = !self.module.keypaths.is_empty()
            && batch.dead_order.iter().any(|&nid| {
                self.module
                    .node_outputs(nid)
                    .unwrap_or(&[])
                    .iter()
                    .any(|&ov| self.idx.keypath_of(&self.module, ov).is_some())
            });
        if !self.has_any_unique_conflict && !rewrites_keypath && !drops_keypath {
            if let Some(touched_rids) = self.eligible_tier1(&batch) {
                return self.commit_tier1(batch, &touched_rids, step_idx, interner);
            }
            if let Some(touched_funcs) = self.eligible_tier2(&batch) {
                return self.commit_tier2(batch, &touched_funcs, step_idx, interner);
            }
            if let Some(touched_funcs) = self.eligible_deferred(&batch) {
                return self.commit_deferred(batch, &touched_funcs, step_idx);
            }
        }
        self.commit_tier3(batch, step_idx, interner)
    }

    fn eligible_tier1(&self, batch: &ReplayBatch) -> Option<Vec<RegionId>> {
        if !self.all_func_digests_valid
            || batch.alias_downgraded
            || !batch.created_regions.is_empty()
            || !self.module.keypaths.is_empty()
            || self.module.remaps.len() != batch.orig_remaps_len
            || self.batch_may_create_multi_use_unique(batch)
        {
            return None;
        }
        let mut touched_rids: Vec<RegionId> = Vec::new();
        let mut seen_rids: FxHashSet<RegionId> = FxHashSet::default();
        let fallback_fact = zed_zir::EdgeFact::unknown();
        for &nid in &batch.emitted_nodes {
            let node = self.module.nodes.get(nid)?;
            if !matches!(node.kind, NodeKind::Const(_) | NodeKind::Prim(_)) {
                return None;
            }
            for &ov in self.module.node_outputs(nid).unwrap_or(&[]) {
                let fact = self.module.edge_fact(ov).unwrap_or(&fallback_fact);
                if fact.purity != Purity::Pure || matches!(fact.alias, AliasClass::Region(_)) {
                    return None;
                }
            }
            self.record_tier1_rid(node.region, &mut seen_rids, &mut touched_rids)?;
        }
        for &nid in &batch.dead_order {
            let node = self.module.nodes.get(nid)?;
            if has_child_regions(&self.module, nid) || is_order_sensitive(&self.module, nid) {
                return None;
            }
            self.record_tier1_rid(node.region, &mut seen_rids, &mut touched_rids)?;
        }
        for &(old_v, _) in &batch.subst_order {
            let def_rid = self.module.values.get(old_v)?.region;
            self.record_tier1_rid(def_rid, &mut seen_rids, &mut touched_rids)?;
        }
        Some(touched_rids)
    }

    fn batch_may_create_multi_use_unique(&self, batch: &ReplayBatch) -> bool {
        let mut added: FxHashMap<ValueId, u32> = FxHashMap::default();
        let mut bump = |v: ValueId, delta: u32| -> bool {
            let e = added.entry(v).or_insert(0);
            *e = e.saturating_add(delta);
            self.idx.use_count(v).saturating_add(*e) > 1
        };
        for &nid in &batch.emitted_nodes {
            let node_reg = self.module.nodes.get(nid).map(|n| n.region);
            for &iv in self.module.node_inputs(nid).unwrap_or(&[]) {
                let rv = batch.subst.get(&iv).copied().unwrap_or(iv);
                if !is_unique_value(&self.module, rv) {
                    continue;
                }
                if self.module.values.get(rv).map(|vd| vd.region) != node_reg || bump(rv, 1) {
                    return true;
                }
            }
        }
        for &(old_v, _) in &batch.subst_order {
            let rv = batch.subst.get(&old_v).copied().unwrap_or(old_v);
            if rv == old_v || !is_unique_value(&self.module, rv) {
                continue;
            }
            let rv_reg = self.module.values.get(rv).map(|vd| vd.region);
            if bump(rv, self.idx.use_count(old_v))
                || self.subst_reaches_other_region(old_v, rv_reg, batch)
            {
                return true;
            }
        }
        false
    }

    fn subst_reaches_other_region(
        &self,
        old_v: ValueId,
        rv_reg: Option<RegionId>,
        batch: &ReplayBatch,
    ) -> bool {
        if !self.module.keypaths.is_empty() {
            return true;
        }
        for &u in self
            .value_users
            .get(old_v.index())
            .map_or(&[][..], Vec::as_slice)
        {
            if !batch.is_dead(u)
                && self.node_tree.is_live(u)
                && self.module.nodes.get(u).map(|n| n.region) != rv_reg
            {
                return true;
            }
        }
        self.region_results_users
            .get(&old_v)
            .is_some_and(|rids| rids.iter().any(|&rid| Some(rid) != rv_reg))
    }

    fn record_tier1_rid(
        &self,
        rid: RegionId,
        seen: &mut FxHashSet<RegionId>,
        out: &mut Vec<RegionId>,
    ) -> Option<()> {
        if !self
            .module
            .regions
            .get(rid)
            .is_some_and(|r| r.kind == RegionKind::Function)
        {
            return None;
        }
        let fid = self.region_owner_func.get(rid.index()).copied().flatten()?;
        if !self.func_tier1_ok[fid.index()] {
            return None;
        }
        if seen.insert(rid) {
            out.push(rid);
        }
        Some(())
    }

    fn eligible_tier2(&self, batch: &ReplayBatch) -> Option<Vec<FuncId>> {
        if !self.all_func_digests_valid || self.module.funcs.len() <= 1 {
            return None;
        }
        self.eligible_in_place_funcs(batch, false)
    }

    fn eligible_deferred(&self, batch: &ReplayBatch) -> Option<Vec<FuncId>> {
        self.eligible_in_place_funcs(batch, true)
    }

    fn eligible_in_place_funcs(
        &self,
        batch: &ReplayBatch,
        check_remaps: bool,
    ) -> Option<Vec<FuncId>> {
        if batch.alias_downgraded
            || !batch.created_regions.is_empty()
            || (check_remaps && self.module.remaps.len() != batch.orig_remaps_len)
            || self.batch_may_create_multi_use_unique(batch)
        {
            return None;
        }
        for &nid in &batch.dead_order {
            if has_child_regions(&self.module, nid) {
                return None;
            }
        }
        let mut funcs = Vec::new();
        let mut seen_funcs: FxHashSet<FuncId> = FxHashSet::default();
        let mut add_rid = |rid: RegionId| -> Option<()> {
            let fid = self.region_owner_func.get(rid.index()).copied().flatten()?;
            if seen_funcs.insert(fid) {
                funcs.push(fid);
            }
            Some(())
        };
        for &nid in batch.emitted_nodes.iter().chain(batch.dead_order.iter()) {
            add_rid(self.module.nodes.get(nid)?.region)?;
        }
        for &(old_v, _) in &batch.subst_order {
            add_rid(self.module.values.get(old_v)?.region)?;
        }
        Some(funcs)
    }

    fn commit_tier1(
        &mut self,
        batch: ReplayBatch,
        touched_rids: &[RegionId],
        step_idx: usize,
        interner: &Interner,
    ) -> Result<(), LawReplayError> {
        let emitted_set: FxHashSet<NodeId> = batch.emitted_nodes.iter().copied().collect();
        let dirty_nodes = map_invalid_zir(self.apply_in_place_edits(&batch, true), step_idx)?;
        self.refresh_tier1_purity(&dirty_nodes);
        map_invalid_zir(
            validate_tier1_edits_inc(
                &self.module,
                &self.node_tree,
                &batch.emitted_nodes,
                &dirty_nodes,
                &emitted_set,
                touched_rids,
            ),
            step_idx,
        )?;
        map_invalid_zir(
            self.hash_dirty_frontier(&dirty_nodes, &emitted_set, interner),
            step_idx,
        )?;
        map_invalid_zir(
            self.finalize_touched_regions(touched_rids, interner),
            step_idx,
        )?;
        self.current_digest =
            module_digest_from_trie(&self.module, &self.func_digests, &self.func_trie);
        Ok(())
    }

    fn hash_dirty_frontier(
        &mut self,
        seed_dirty: &[NodeId],
        emitted_set: &FxHashSet<NodeId>,
        interner: &Interner,
    ) -> Result<(), ZirError> {
        let mut heap: BinaryHeap<Reverse<(usize, NodeId)>> = BinaryHeap::new();
        let mut queued: FxHashSet<NodeId> = FxHashSet::default();
        for &nid in seed_dirty {
            if self.node_tree.is_live(nid)
                && queued.insert(nid)
                && let Some(rank) = self.node_tree.rank_of(nid)
            {
                heap.push(Reverse((rank, nid)));
            }
        }
        while let Some(Reverse((_, nid))) = heap.pop() {
            let rid = self.module.nodes.get(nid).map_or(RegionId(0), |n| n.region);
            let old_nd = self.node_digests[nid.index()];
            let Some((new_nd, out_ds)) = hash_node_and_outputs(
                &self.module,
                &self.idx,
                nid,
                &self.value_digests,
                &self.region_digests,
                interner,
            ) else {
                return Err(ZirError::NodeOutOfBounds {
                    node: nid,
                    count: self.module.nodes.len(),
                });
            };
            self.node_digests[nid.index()] = Some(new_nd);
            if self.reach_count[nid.index()] == 0 {
                if !emitted_set.contains(&nid)
                    && let Some(prev) = old_nd
                {
                    remove_unreached(&mut self.region_unreached[rid.index()], prev);
                }
                *self.region_unreached[rid.index()]
                    .entry(new_nd)
                    .or_insert(0) += 1;
            }
            let outs = self.module.node_outputs(nid).unwrap_or(&[]).to_vec();
            for (ov, d) in outs.into_iter().zip(out_ds) {
                let changed = self.value_digests[ov.index()] != Some(d);
                self.value_digests[ov.index()] = Some(d);
                if changed {
                    for &user in self
                        .value_users
                        .get(ov.index())
                        .map_or(&[][..], Vec::as_slice)
                    {
                        if self.node_tree.is_live(user)
                            && queued.insert(user)
                            && let Some(rank) = self.node_tree.rank_of(user)
                        {
                            heap.push(Reverse((rank, user)));
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn finalize_touched_regions(
        &mut self,
        touched_rids: &[RegionId],
        interner: &Interner,
    ) -> Result<(), ZirError> {
        for &rid in touched_rids {
            let rd = finalize_region_digest(
                &self.module,
                rid,
                &self.value_digests,
                &self.node_digests,
                &self.region_effect_nodes[rid.index()],
                &self.region_unreached[rid.index()],
                interner,
            )
            .ok_or(ZirError::RegionOutOfBounds {
                region: rid,
                count: self.module.regions.len(),
            })?;
            self.region_digests[rid.index()] = Some(rd);
            if let Some(fid) = self.region_owner_func[rid.index()] {
                let old_d = self.func_digests[fid.index()];
                self.func_digests[fid.index()] = rd;
                if let Some(f) = self.module.funcs.get(fid) {
                    self.func_trie.update(f.exported, old_d, rd);
                }
            }
        }
        Ok(())
    }

    fn commit_tier2(
        &mut self,
        batch: ReplayBatch,
        touched_funcs: &[FuncId],
        step_idx: usize,
        interner: &Interner,
    ) -> Result<(), LawReplayError> {
        let _ = map_invalid_zir(self.apply_in_place_edits(&batch, false), step_idx)?;
        for &fid in touched_funcs {
            self.func_tier1_ok[fid.index()] = false;
            let mini = map_invalid_zir(
                extract_single_func_module(&self.module, &self.idx, &self.node_tree, fid).ok_or(
                    ZirError::FuncOutOfBounds {
                        func: fid,
                        count: self.module.funcs.len(),
                    },
                ),
                step_idx,
            )?;
            map_invalid_zir(validate_module(&mini), step_idx)?;
            let new_d = map_invalid_zir(alpha_hash_func(&mini, FuncId(0), interner), step_idx)?;
            let old_d = self.func_digests[fid.index()];
            self.func_digests[fid.index()] = new_d;
            if let Some(f) = self.module.funcs.get(fid) {
                self.func_trie.update(f.exported, old_d, new_d);
            }
            self.refresh_func_purity(fid);
        }
        self.current_digest =
            module_digest_from_trie(&self.module, &self.func_digests, &self.func_trie);
        Ok(())
    }

    fn refresh_func_purity(&mut self, fid: FuncId) {
        if let Some(root) = self.module.funcs.get(fid).map(|f| f.body) {
            if self.region_nodes_dirty[root.index()] {
                let nodes = self.node_tree.collect_region(root);
                if let Some(reg) = self.module.regions.get_mut(root) {
                    reg.nodes = nodes;
                }
                self.region_nodes_dirty[root.index()] = false;
            }
            let mut purity = std::mem::replace(&mut self.idx.purity, ReplayPurityCache::empty());
            purity.refresh_func(&self.module, &self.idx, root);
            self.idx.purity = purity;
        }
    }

    fn commit_deferred(
        &mut self,
        batch: ReplayBatch,
        touched_funcs: &[FuncId],
        step_idx: usize,
    ) -> Result<(), LawReplayError> {
        let all_simple = batch.emitted_nodes.iter().all(|&nid| {
            self.module
                .nodes
                .get(nid)
                .is_some_and(|n| matches!(n.kind, NodeKind::Const(_) | NodeKind::Prim(_)))
        });
        let dirty_nodes = map_invalid_zir(self.apply_in_place_edits(&batch, false), step_idx)?;
        let all_top_level = batch
            .emitted_nodes
            .iter()
            .chain(batch.dead_order.iter())
            .chain(dirty_nodes.iter())
            .all(|&nid| self.node_in_function_region(nid));
        if all_simple && all_top_level {
            self.refresh_tier1_purity(&dirty_nodes);
        } else {
            for &fid in touched_funcs {
                self.refresh_func_purity(fid);
            }
        }
        map_invalid_zir(
            validate_deferred_edits_inc(
                &self.module,
                &self.node_tree,
                &dirty_nodes,
                &batch.subst_order,
            ),
            step_idx,
        )?;
        self.all_func_digests_valid = false;
        self.digest_deferred = true;
        Ok(())
    }

    fn node_in_function_region(&self, nid: NodeId) -> bool {
        self.module
            .nodes
            .get(nid)
            .and_then(|n| self.module.regions.get(n.region))
            .is_some_and(|r| r.kind == RegionKind::Function)
    }

    fn commit_tier3(
        &mut self,
        mut batch: ReplayBatch,
        step_idx: usize,
        interner: &Interner,
    ) -> Result<(), LawReplayError> {
        let prev_t3 = self.tier3_commits;
        self.sync_all_dirty_regions();
        let compacted = compact_module(&mut self.module, &mut batch);
        map_invalid_zir(validate_module(&compacted), step_idx)?;
        let after = map_invalid_zir(alpha_hash_module(&compacted, interner), step_idx)?;
        *self = Self::from_owned(compacted, after, interner, false);
        self.tier3_commits = prev_t3.saturating_add(1);
        Ok(())
    }
}

fn is_unique_value(module: &ZirModule, vid: ValueId) -> bool {
    module
        .edge_fact(vid)
        .is_some_and(|f| matches!(f.alias, AliasClass::Unique))
}

pub(super) fn map_invalid_zir<T>(
    res: Result<T, ZirError>,
    step: usize,
) -> Result<T, LawReplayError> {
    res.map_err(|source| LawReplayError::InvalidReplayedZir { step, source })
}

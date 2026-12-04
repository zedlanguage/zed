//! In-place RVSDG graph mutation, incremental def-use maintenance, and exact
//! DAG reachability updates for [`super::incremental::IncrementalReplayState`].

use std::collections::BTreeMap;

use zed_ds::Id;
use zed_hash::{Digest, FxHashMap};
use zed_zir::{
    ApplyTarget, FuncId, NodeId, NodeKind, RegionId, RegionKind, ValueId, ValueOrigin, ZirError,
    ZirModule,
};

use super::incremental::IncrementalReplayState;
use super::index::ReplayBatch;
use super::purity_cache::{ReplayPurityCache, for_each_child_region, node_pure_total_with_table};

impl IncrementalReplayState {
    pub(super) fn apply_in_place_edits(
        &mut self,
        batch: &ReplayBatch,
        track_reach: bool,
    ) -> Result<Vec<NodeId>, ZirError> {
        self.grow_tables_for_emitted();
        let (mut dirty_nodes, mut touched_child_regions) = (Vec::new(), Vec::new());

        for &(rid, anchor, new_nid) in &batch.insert_before {
            if !self.node_tree.insert_before(rid, anchor, new_nid) {
                let count = self.module.nodes.len();
                return Err(ZirError::NodeOutOfBounds {
                    node: anchor,
                    count,
                });
            }
            if let Some(bfs_pos) = self.region_bfs_pos[rid.index()] {
                self.fenwick.add(bfs_pos, 1);
            }
            self.mark_region_nodes_mutated(rid, &mut touched_child_regions);
        }
        for &nid in &batch.emitted_nodes {
            self.register_emitted_node(nid, batch);
            dirty_nodes.push(nid);
        }
        for r_idx in batch.orig_remaps_len..self.module.remaps.len() {
            let nid = self.module.remaps[r_idx].node;
            self.idx.remap_by_node[nid.index()] = Some(r_idx);
        }
        self.apply_substitutions(batch, track_reach, &mut dirty_nodes);
        self.remove_dead_nodes(batch, track_reach, &mut touched_child_regions)?;
        for rid in touched_child_regions {
            let nodes = self.node_tree.collect_region(rid);
            if let Some(reg) = self.module.regions.get_mut(rid) {
                reg.nodes = nodes;
            }
            self.region_nodes_dirty[rid.index()] = false;
        }
        Ok(dirty_nodes)
    }

    fn grow_tables_for_emitted(&mut self) {
        let (n_len, v_len) = (self.module.nodes.len(), self.module.values.len());
        if self.idx.remap_by_node.len() < n_len {
            self.idx.remap_by_node.resize(n_len, None);
            self.idx.purity.node_pure.resize(n_len, true);
            self.node_digests.resize(n_len, None);
            self.reach_count.resize(n_len, 0);
        }
        if self.idx.value_producer.len() < v_len {
            self.idx.value_producer.resize(v_len, None);
            self.idx.use_counts.resize(v_len, 0);
            self.idx.keypath_by_value.resize(v_len, None);
            self.idx.value_const.resize(v_len, None);
            self.value_users.resize(v_len, Vec::new());
            self.value_digests.resize(v_len, None);
        }
    }

    fn register_emitted_node(&mut self, nid: NodeId, batch: &ReplayBatch) {
        if let Some(node) = self.module.nodes.get(nid).copied() {
            let cid = if let NodeKind::Const(c) = node.kind {
                Some(c)
            } else {
                None
            };
            for &ov in self.module.node_outputs(nid).unwrap_or(&[]) {
                self.idx.value_producer[ov.index()] = Some(nid);
                self.idx.value_const[ov.index()] = cid;
            }
            let s = node.inputs.start as usize;
            let count_uses = !matches!(node.kind, NodeKind::Return);
            for pos in s..s + node.inputs.len as usize {
                let raw = self.module.value_pool[pos];
                let resolved = batch.subst.get(&raw).copied().unwrap_or(raw);
                self.module.value_pool[pos] = resolved;
                if count_uses {
                    self.idx.use_counts[resolved.index()] =
                        self.idx.use_counts[resolved.index()].saturating_add(1);
                }
                self.value_users[resolved.index()].push(nid);
            }
        }
    }

    fn apply_substitutions(&mut self, batch: &ReplayBatch, reach: bool, dirty: &mut Vec<NodeId>) {
        for &(old_v, _) in &batch.subst_order {
            let new_v = batch.subst.get(&old_v).copied().unwrap_or(old_v);
            if old_v == new_v {
                continue;
            }
            self.rewrite_node_users(old_v, new_v, batch, reach, dirty);
            self.rewrite_region_results(old_v, new_v, reach);
        }
    }

    fn rewrite_node_users(
        &mut self,
        old_v: ValueId,
        new_v: ValueId,
        batch: &ReplayBatch,
        track_reach: bool,
        dirty_nodes: &mut Vec<NodeId>,
    ) {
        let users = std::mem::take(&mut self.value_users[old_v.index()]);
        for c in users {
            if batch.is_dead(c) || !self.node_tree.is_live(c) {
                continue;
            }
            let Some(node) = self.module.nodes.get(c).copied() else {
                continue;
            };
            let s = node.inputs.start as usize;
            let mut rewrote = 0u32;
            for slot in &mut self.module.value_pool[s..s + node.inputs.len as usize] {
                if *slot == old_v {
                    *slot = new_v;
                    rewrote += 1;
                }
            }
            if rewrote > 0 {
                if !matches!(node.kind, NodeKind::Return) {
                    self.idx.use_counts[old_v.index()] =
                        self.idx.use_counts[old_v.index()].saturating_sub(rewrote);
                    self.idx.use_counts[new_v.index()] =
                        self.idx.use_counts[new_v.index()].saturating_add(rewrote);
                }
                self.value_users[new_v.index()].push(c);
                dirty_nodes.push(c);
                if track_reach && self.reach_count[c.index()] > 0 {
                    for _ in 0..rewrote {
                        self.dec_reach_val(node.region, old_v);
                        self.inc_reach_val(node.region, new_v);
                    }
                }
            }
        }
    }

    fn rewrite_region_results(&mut self, old_v: ValueId, new_v: ValueId, track_reach: bool) {
        let Some(rids) = self.region_results_users.remove(&old_v) else {
            return;
        };
        for rid in rids {
            let mut rewrote = 0u32;
            if let Some(reg) = self.module.regions.get_mut(rid) {
                for rv in &mut reg.results {
                    if *rv == old_v {
                        *rv = new_v;
                        rewrote += 1;
                    }
                }
            }
            if rewrote > 0 {
                self.idx.use_counts[old_v.index()] =
                    self.idx.use_counts[old_v.index()].saturating_sub(rewrote);
                if let Some(cnt) = self.idx.use_counts.get_mut(new_v.index()) {
                    *cnt = cnt.saturating_add(rewrote);
                }
                self.region_results_users
                    .entry(new_v)
                    .or_default()
                    .push(rid);
                if track_reach {
                    for _ in 0..rewrote {
                        self.dec_reach_val(rid, old_v);
                        self.inc_reach_val(rid, new_v);
                    }
                }
            }
        }
    }

    fn remove_dead_nodes(
        &mut self,
        batch: &ReplayBatch,
        track_reach: bool,
        touched_child_regions: &mut Vec<RegionId>,
    ) -> Result<(), ZirError> {
        let mut removed = Vec::with_capacity(batch.dead_order.len());
        for &nid in &batch.dead_order {
            let Some(node) = self.module.nodes.get(nid).copied() else {
                continue;
            };
            removed.push((nid, node.region));
            if track_reach
                && self.reach_count[nid.index()] == 0
                && let Some(old_nd) = self.node_digests[nid.index()]
            {
                remove_unreached(&mut self.region_unreached[node.region.index()], old_nd);
            }
            if !matches!(node.kind, NodeKind::Return) {
                let r = &self.module.regions;
                if let NodeKind::LoadParam { index } = node.kind
                    && let Some(&pv) = r
                        .get(node.region)
                        .and_then(|x| x.params.get(index as usize))
                {
                    let slot = &mut self.idx.use_counts[pv.index()];
                    *slot = slot.saturating_sub(1);
                }
                for &inp in self.module.node_inputs(nid).unwrap_or(&[]) {
                    self.idx.use_counts[inp.index()] =
                        self.idx.use_counts[inp.index()].saturating_sub(1);
                }
            }
            self.idx.purity.update_node_purity(node.region, nid, true);
            self.idx.remap_by_node[nid.index()] = None;
            if self.node_tree.remove(node.region, nid)
                && let Some(bfs_pos) = self.region_bfs_pos[node.region.index()]
            {
                self.fenwick.add(bfs_pos, -1);
            }
            self.mark_region_nodes_mutated(node.region, touched_child_regions);
        }
        for (nid, r) in removed {
            for &ov in self.module.node_outputs(nid).unwrap_or(&[]) {
                if self.idx.use_count(ov) > 0 {
                    return Err(ZirError::ScopeViolation {
                        value: ov,
                        def_region: r,
                        use_region: r,
                        use_node: None,
                    });
                }
            }
        }
        Ok(())
    }

    fn mark_region_nodes_mutated(&mut self, rid: RegionId, touched_child: &mut Vec<RegionId>) {
        self.region_nodes_dirty[rid.index()] = true;
        let is_child = self
            .module
            .regions
            .get(rid)
            .is_some_and(|r| r.kind != RegionKind::Function);
        if is_child && !touched_child.contains(&rid) {
            touched_child.push(rid);
        }
    }

    fn inc_reach_val(&mut self, rid: RegionId, vid: ValueId) {
        let Some(root) = in_region_producer(&self.module, rid, vid) else {
            return;
        };
        let mut stack = vec![root];
        while let Some(nid) = stack.pop() {
            let prev = self.reach_count[nid.index()];
            self.reach_count[nid.index()] = prev + 1;
            if prev == 0 {
                if let Some(nd) = self.node_digests[nid.index()] {
                    remove_unreached(&mut self.region_unreached[rid.index()], nd);
                }
                for &inp in self.module.node_inputs(nid).unwrap_or(&[]) {
                    if let Some(p) = in_region_producer(&self.module, rid, inp) {
                        stack.push(p);
                    }
                }
            }
        }
    }

    fn dec_reach_val(&mut self, rid: RegionId, vid: ValueId) {
        let Some(root) = in_region_producer(&self.module, rid, vid) else {
            return;
        };
        let mut stack = vec![root];
        while let Some(nid) = stack.pop() {
            let cur = self.reach_count[nid.index()];
            if cur == 0 {
                continue;
            }
            let next = cur - 1;
            self.reach_count[nid.index()] = next;
            if next == 0 {
                if let Some(nd) = self.node_digests[nid.index()] {
                    *self.region_unreached[rid.index()].entry(nd).or_insert(0) += 1;
                }
                for &inp in self.module.node_inputs(nid).unwrap_or(&[]) {
                    if let Some(p) = in_region_producer(&self.module, rid, inp) {
                        stack.push(p);
                    }
                }
            }
        }
    }

    pub(super) fn refresh_tier1_purity(&mut self, dirty_nodes: &[NodeId]) {
        let mut purity = std::mem::replace(&mut self.idx.purity, ReplayPurityCache::empty());
        for &nid in dirty_nodes {
            if !self.node_tree.is_live(nid) {
                continue;
            }
            if let Some(node) = self.module.nodes.get(nid) {
                let rt = &purity.region_pure_total;
                let ok = node_pure_total_with_table(&self.module, &self.idx, nid, rt);
                purity.update_node_purity(node.region, nid, ok);
            }
        }
        self.idx.purity = purity;
    }

    pub(super) fn sync_all_dirty_regions(&mut self) {
        for &rid in &self.bfs_regions {
            if self.region_nodes_dirty[rid.index()] {
                let nodes = self.node_tree.collect_region(rid);
                if let Some(reg) = self.module.regions.get_mut(rid) {
                    reg.nodes = nodes;
                }
                self.region_nodes_dirty[rid.index()] = false;
            }
        }
    }
}

pub(super) fn build_bfs_regions(
    module: &ZirModule,
) -> (Vec<RegionId>, Vec<Option<usize>>, Vec<Option<FuncId>>) {
    let r_len = module.regions.len();
    let (mut bfs, mut head) = (Vec::with_capacity(r_len), 0usize);
    let (mut pos, mut owner) = (vec![None; r_len], vec![None; r_len]);
    for (fid, func) in module.funcs.iter_enumerated() {
        let ri = func.body.index();
        if ri < r_len && pos[ri].is_none() {
            pos[ri] = Some(bfs.len());
            owner[ri] = Some(fid);
            bfs.push(func.body);
        }
    }
    while head < bfs.len() {
        let rid = bfs[head];
        head += 1;
        let fid = owner[rid.index()];
        if let Some(reg) = module.regions.get(rid) {
            for &nid in &reg.nodes {
                for_each_child_region(module, nid, |child| {
                    let ci = child.index();
                    if ci < r_len && pos[ci].is_none() {
                        pos[ci] = Some(bfs.len());
                        owner[ci] = fid;
                        bfs.push(child);
                    }
                });
            }
        }
    }
    (bfs, pos, owner)
}

pub(super) type UseAndCallTables = (
    Vec<Vec<NodeId>>,
    FxHashMap<ValueId, Vec<RegionId>>,
    Vec<bool>,
);

pub(super) fn build_use_and_call_tables(
    module: &ZirModule,
    bfs_regions: &[RegionId],
    region_owner_func: &[Option<FuncId>],
) -> UseAndCallTables {
    let mut value_users = vec![Vec::new(); module.values.len()];
    let mut region_results_users: FxHashMap<ValueId, Vec<RegionId>> = FxHashMap::default();
    let mut func_has_calls = vec![false; module.funcs.len()];
    for &rid in bfs_regions {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        let caller = region_owner_func[rid.index()];
        for &nid in &reg.nodes {
            match module.nodes.get(nid).map(|n| n.kind) {
                Some(NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                }) => {
                    if let Some(c) = caller {
                        func_has_calls[c.index()] = true;
                    }
                    if callee.index() < func_has_calls.len() {
                        func_has_calls[callee.index()] = true;
                    }
                }
                Some(NodeKind::LoadParam { index }) => {
                    if let Some(&pv) = reg.params.get(index as usize) {
                        value_users[pv.index()].push(nid);
                    }
                }
                _ => {}
            }
            for &iv in module.node_inputs(nid).unwrap_or(&[]) {
                value_users[iv.index()].push(nid);
            }
        }
        for &rv in &reg.results {
            region_results_users.entry(rv).or_default().push(rid);
        }
    }
    (value_users, region_results_users, func_has_calls)
}

pub(super) fn remove_unreached(map: &mut BTreeMap<Digest, u32>, d: Digest) {
    if let Some(cnt) = map.get_mut(&d) {
        if *cnt <= 1 {
            map.remove(&d);
        } else {
            *cnt -= 1;
        }
    }
}

pub(super) fn in_region_producer(m: &ZirModule, rid: RegionId, vid: ValueId) -> Option<NodeId> {
    let def = m.values.get(vid)?;
    match (def.region == rid, def.origin) {
        (true, ValueOrigin::NodeOutput { node, .. }) => Some(node),
        _ => None,
    }
}

pub(super) fn has_child_regions(module: &ZirModule, nid: NodeId) -> bool {
    matches!(
        module.nodes.get(nid).map(|n| n.kind),
        Some(
            NodeKind::Lambda { .. }
                | NodeKind::Theta { .. }
                | NodeKind::Gamma { .. }
                | NodeKind::ElseHandle { .. }
        )
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::law_replay::{LawReplayContext, replay_law_step};
    use crate::{AlgebraLawId::DeadPruning, RewriteStep, StepJustification::Law};
    use zed_intern::Interner;
    use zed_span::{BytePos, FileId, Span};
    use zed_zir::{EdgeFact, ModuleBuilder, ParamSpec, ZirType, alpha_hash_module};

    #[test]
    fn load_param_replay_and_cross_region_producer() {
        let mut it = Interner::new();
        let f = it.intern("lp_inc");
        let sp = Span::new(FileId(0), BytePos(0), BytePos(0));
        let fi = EdgeFact::typed(ZirType::Int);
        let mk = |idx: Option<u32>| {
            let mut b = ModuleBuilder::new();
            b.begin_function(f, &[ParamSpec::new(fi.clone())], true, sp)
                .and_then(|(fid, r, ps)| {
                    b.set_entry(fid);
                    let dn = idx.and_then(|i| b.emit_load_param(r, i, fi.clone(), sp).ok());
                    b.set_region_results(r, &[ps[0]])
                        .map(|()| (b.finish(), ps[0], dn.map(|x| x.0)))
                })
                .ok()
        };
        let ok = mk(Some(0)).zip(mk(None)).zip(mk(Some(99))).is_some_and(
            |(((b, p0, dn), (a, _, _)), (mo, po, _))| {
                assert!(in_region_producer(&b, RegionId(99), p0).is_none());
                let (bfs, _, ow) = build_bfs_regions(&mo);
                assert!(build_use_and_call_tables(&mo, &bfs, &ow).0[po.index()].is_empty());
                let justification = Law {
                    law: DeadPruning,
                    side: None,
                };
                let matched = dn.into_iter().map(|n| n.0).collect();
                alpha_hash_module(&b, &it)
                    .ok()
                    .zip(alpha_hash_module(&a, &it).ok())
                    .is_some_and(|(before, after)| {
                        let s = RewriteStep {
                            before,
                            after,
                            matched,
                            justification,
                        };
                        replay_law_step(&b, &a, &s, &it, &LawReplayContext::strict()).is_ok()
                    })
            },
        );
        assert!(ok);
    }
}

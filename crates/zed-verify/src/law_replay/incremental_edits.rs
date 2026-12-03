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
        let mut dirty_nodes: Vec<NodeId> = Vec::new();
        let mut touched_child_regions: Vec<RegionId> = Vec::new();

        for &(rid, anchor, new_nid) in &batch.insert_before {
            if !self.node_tree.insert_before(rid, anchor, new_nid) {
                return Err(ZirError::NodeOutOfBounds {
                    node: anchor,
                    count: self.module.nodes.len(),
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
            if let Some(slot) = self.idx.remap_by_node.get_mut(nid.index()) {
                *slot = Some(r_idx);
            }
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
        let n_len = self.module.nodes.len();
        let v_len = self.module.values.len();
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
            let cid = match node.kind {
                NodeKind::Const(c) => Some(c),
                _ => None,
            };
            for &ov in self.module.node_outputs(nid).unwrap_or(&[]) {
                self.idx.value_producer[ov.index()] = Some(nid);
                self.idx.value_const[ov.index()] = cid;
            }
            let in_start = node.inputs.start as usize;
            let in_end = in_start + node.inputs.len as usize;
            let count_uses = !matches!(node.kind, NodeKind::Return);
            for pos in in_start..in_end {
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

    fn apply_substitutions(
        &mut self,
        batch: &ReplayBatch,
        track_reach: bool,
        dirty_nodes: &mut Vec<NodeId>,
    ) {
        for &(old_v, _) in &batch.subst_order {
            let new_v = batch.subst.get(&old_v).copied().unwrap_or(old_v);
            if old_v == new_v {
                continue;
            }
            self.rewrite_node_users(old_v, new_v, batch, track_reach, dirty_nodes);
            self.rewrite_region_results(old_v, new_v, track_reach);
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
            let start = node.inputs.start as usize;
            let end = start + node.inputs.len as usize;
            let mut rewrote = 0u32;
            for slot in &mut self.module.value_pool[start..end] {
                if *slot == old_v {
                    *slot = new_v;
                    rewrote += 1;
                }
            }
            if rewrote > 0 {
                if !matches!(node.kind, NodeKind::Return) {
                    self.idx.use_counts[old_v.index()] =
                        self.idx.use_counts[old_v.index()].saturating_sub(rewrote);
                    if let Some(cnt) = self.idx.use_counts.get_mut(new_v.index()) {
                        *cnt = cnt.saturating_add(rewrote);
                    }
                }
                if let Some(users) = self.value_users.get_mut(new_v.index()) {
                    users.push(c);
                }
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
        for (nid, region) in removed {
            for &ov in self.module.node_outputs(nid).unwrap_or(&[]) {
                if self.idx.use_count(ov) > 0 {
                    return Err(ZirError::ScopeViolation {
                        value: ov,
                        def_region: region,
                        use_region: region,
                        use_node: None,
                    });
                }
            }
        }
        Ok(())
    }

    fn mark_region_nodes_mutated(&mut self, rid: RegionId, touched_child: &mut Vec<RegionId>) {
        self.region_nodes_dirty[rid.index()] = true;
        if self
            .module
            .regions
            .get(rid)
            .is_some_and(|r| r.kind != RegionKind::Function)
            && !touched_child.contains(&rid)
        {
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
                let ok = node_pure_total_with_table(
                    &self.module,
                    &self.idx,
                    nid,
                    &purity.region_pure_total,
                );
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
    let mut bfs = Vec::with_capacity(r_len);
    let mut pos = vec![None; r_len];
    let mut owner = vec![None; r_len];
    for (fid, func) in module.funcs.iter_enumerated() {
        let ri = func.body.index();
        if ri < r_len && pos[ri].is_none() {
            pos[ri] = Some(bfs.len());
            owner[ri] = Some(fid);
            bfs.push(func.body);
        }
    }
    let mut head = 0usize;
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
            if let Some(NodeKind::Apply {
                target: ApplyTarget::Direct(callee),
            }) = module.nodes.get(nid).map(|n| n.kind)
            {
                if let Some(c) = caller {
                    func_has_calls[c.index()] = true;
                }
                if callee.index() < func_has_calls.len() {
                    func_has_calls[callee.index()] = true;
                }
            }
            for &iv in module.node_inputs(nid).unwrap_or(&[]) {
                if let Some(slot) = value_users.get_mut(iv.index()) {
                    slot.push(nid);
                }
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

pub(super) fn in_region_producer(
    module: &ZirModule,
    rid: RegionId,
    vid: ValueId,
) -> Option<NodeId> {
    let def = module.values.get(vid)?;
    if def.region != rid {
        return None;
    }
    match def.origin {
        ValueOrigin::NodeOutput { node, .. } => Some(node),
        ValueOrigin::RegionParam { .. } => None,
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

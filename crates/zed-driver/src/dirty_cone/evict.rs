//! Eviction-aware dirty-cone queuing and pre-propagation scheduling helpers
//! for [`super::DirtyConeEngine`].
//!
//! Maintains `evicted_nodes`, per-node `evicted_derived_preds` (`O(1)` seed
//! lookup), and a lazily cached backward closure `evicted_ancestors` with its
//! sparse forward map `evicted_succs`. Rebuilt only when `evicted_nodes` grows;
//! restores incrementally prune removed nodes (`mark_restored_node`) and
//! compact `evicted_succs` when dead entries exceed live entries. Forward scans
//! skip uncompacted stale entries (`evicted_ancestors_gen[idx] != cur_gen`) and
//! skip predecessor scans whenever `evicted_derived_preds[idx] == 0`.

use std::cmp::Reverse;

use zed_hash::{FastHashMap, FastHashSet};
use zed_rt::RtHeap;

use crate::dirty_cone::ConeNodeId;
use crate::dirty_cone::engine::DirtyConeEngine;
use crate::dirty_cone::stage::WaveCtx;

/// Bookkeeping state for lazily cached eviction backward-closure tracking.
pub(super) struct EvictState {
    pub(super) evicted_nodes: FastHashSet<ConeNodeId>,
    pub(super) evict_gen: u64,
    pub(super) evicted_ancestors_gen: Vec<u64>,
    pub(super) evicted_ancestors_dirty: bool,
    pub(super) evicted_succs: FastHashMap<ConeNodeId, Vec<ConeNodeId>>,
    pub(super) evicted_succs_live: Vec<u32>,
    pub(super) evicted_derived_preds: Vec<u32>,
}

impl EvictState {
    pub(super) fn new(node_count: usize) -> Self {
        Self {
            evicted_nodes: FastHashSet::default(),
            evict_gen: 0,
            evicted_ancestors_gen: vec![0u64; node_count],
            evicted_ancestors_dirty: false,
            evicted_succs: FastHashMap::default(),
            evicted_succs_live: vec![0u32; node_count],
            evicted_derived_preds: vec![0u32; node_count],
        }
    }
}

impl DirtyConeEngine {
    /// Queues direct forward successors of `src` and marks them for normal
    /// forward propagation in the current wave.
    pub(super) fn enqueue_succs(&mut self, src: ConeNodeId, ctx: &mut WaveCtx) {
        for &dst in self.graph.succs(src) {
            let idx = dst.index();
            self.propagate_stamp[idx] = ctx.stamp;
            if self.queued_stamp[idx] != ctx.stamp {
                self.queued_stamp[idx] = ctx.stamp;
                let rank = self.graph.nodes()[idx].rank;
                ctx.heap_q.push(Reverse((rank, dst)));
            }
        }
    }

    /// Synchronizes `evicted_nodes` and `evicted_derived_preds` after
    /// `MemoArena::evict_older_than` removes one or more entries, marking the
    /// lazy `evicted_ancestors` cache dirty.
    pub(super) fn sync_evicted_after_evict(&mut self, heap: &RtHeap) {
        if self.arena.len() >= self.initialized_count {
            return;
        }
        let prev_len = self.evict.evicted_nodes.len();
        let nodes = self.graph.nodes();
        for (idx, node) in nodes.iter().enumerate() {
            if self.initialized[idx] {
                let id = ConeNodeId(idx as u32);
                if !self.evict.evicted_nodes.contains(&id)
                    && matches!(self.arena.get_ref(heap, node.fact_addr), Ok(None))
                {
                    self.evict.evicted_nodes.insert(id);
                    if !self.graph.preds(id).is_empty() {
                        for &succ in self.graph.succs(id) {
                            self.evict.evicted_derived_preds[succ.index()] += 1;
                        }
                    }
                }
            }
        }
        if self.evict.evicted_nodes.len() != prev_len {
            self.evict.evicted_ancestors_dirty = true;
        }
    }

    /// Removes `id` from `evicted_nodes` when a committed wave restores it and
    /// removes from the cached `evicted_ancestors` exactly the nodes that no
    /// longer belong to it, in time proportional to the removed part.
    ///
    /// A node stays in `evicted_ancestors` iff it is a seed (`is_evicted_seed`)
    /// or has a successor in the set (`evicted_succs_live > 0`); because
    /// [`DirtyConeGraph`] enforces a duplicate-free DAG, this fixpoint is unique
    /// and equals a fresh rebuild. Entries of removed nodes stay in a non-empty
    /// `evicted_succs` list until they outnumber live entries, then compact.
    pub(super) fn mark_restored_node(&mut self, id: ConeNodeId) {
        if !self.evict.evicted_nodes.remove(&id) {
            return;
        }
        let derived = !self.graph.preds(id).is_empty();
        if derived {
            for &succ in self.graph.succs(id) {
                let count = &mut self.evict.evicted_derived_preds[succ.index()];
                *count = count.saturating_sub(1);
            }
        }
        if self.evict.evicted_ancestors_dirty {
            return;
        }
        let cur_gen = self.evict.evict_gen;
        let mut work = vec![id];
        if derived {
            work.extend_from_slice(self.graph.succs(id));
        }
        while let Some(node) = work.pop() {
            let idx = node.index();
            if self.evict.evicted_ancestors_gen[idx] != cur_gen
                || self.evict.evicted_succs_live[idx] != 0
                || self.is_evicted_seed(node)
            {
                continue;
            }
            self.evict.evicted_ancestors_gen[idx] = cur_gen.wrapping_sub(1);
            for &pred in self.graph.preds(node) {
                let live = self.evict.evicted_succs_live[pred.index()].saturating_sub(1);
                self.evict.evicted_succs_live[pred.index()] = live;
                if live == 0 {
                    self.evict.evicted_succs.remove(&pred);
                    work.push(pred);
                } else if let Some(list) = self.evict.evicted_succs.get_mut(&pred)
                    && list.len() > 2 * live as usize
                {
                    let gens = &self.evict.evicted_ancestors_gen;
                    list.retain(|n| gens[n.index()] == cur_gen);
                }
            }
        }
    }

    /// Returns `true` iff `id` is evicted or a direct successor of an evicted
    /// derived node (the seeds of `evicted_ancestors`), in exact `O(1)`.
    fn is_evicted_seed(&self, id: ConeNodeId) -> bool {
        self.evict.evicted_nodes.contains(&id) || self.evict.evicted_derived_preds[id.index()] != 0
    }

    /// Clears all eviction tracking state on full arena teardown (`release_all`).
    pub(super) fn clear_eviction_tracking(&mut self) {
        self.evict.evicted_nodes.clear();
        self.evict.evicted_derived_preds.fill(0);
        self.clear_evicted_succs();
        self.evict.evicted_ancestors_dirty = false;
        self.evict.evict_gen = self.evict.evict_gen.wrapping_add(1);
    }

    fn clear_evicted_succs(&mut self) {
        for (pred, _) in self.evict.evicted_succs.drain() {
            self.evict.evicted_succs_live[pred.index()] = 0;
        }
    }

    /// Rebuilds the backward closure `evicted_ancestors` and its exact sparse
    /// forward edge map `evicted_succs` from `evicted_nodes`.
    fn rebuild_evicted_ancestors(&mut self) {
        self.evict.evicted_ancestors_dirty = false;
        self.evict.evict_gen = self.evict.evict_gen.wrapping_add(1);
        let cur_gen = self.evict.evict_gen;
        self.clear_evicted_succs();

        let mut work: Vec<ConeNodeId> = Vec::with_capacity(self.evict.evicted_nodes.len());
        for &ev in &self.evict.evicted_nodes {
            if self.evict.evicted_ancestors_gen[ev.index()] != cur_gen {
                self.evict.evicted_ancestors_gen[ev.index()] = cur_gen;
                work.push(ev);
            }
            if !self.graph.preds(ev).is_empty() {
                for &succ in self.graph.succs(ev) {
                    if self.evict.evicted_ancestors_gen[succ.index()] != cur_gen {
                        self.evict.evicted_ancestors_gen[succ.index()] = cur_gen;
                        work.push(succ);
                    }
                }
            }
        }
        while let Some(node) = work.pop() {
            for &pred in self.graph.preds(node) {
                self.evict.evicted_succs.entry(pred).or_default().push(node);
                self.evict.evicted_succs_live[pred.index()] += 1;
                if self.evict.evicted_ancestors_gen[pred.index()] != cur_gen {
                    self.evict.evicted_ancestors_gen[pred.index()] = cur_gen;
                    work.push(pred);
                }
            }
        }
    }

    /// Pre-queues evicted descendants in the active wave's forward cone and
    /// evicted derived predecessors of both evicted and cached active consumers
    /// before `propagate_dirty_cone` starts.
    pub(super) fn prequeue_evicted_cones(&mut self, heap: &RtHeap, ctx: &mut WaveCtx) {
        if self.evict.evicted_nodes.is_empty() {
            return;
        }
        if self.evict.evicted_ancestors_dirty {
            self.rebuild_evicted_ancestors();
        }
        let cur_gen = self.evict.evict_gen;
        if !ctx
            .input_digests
            .iter()
            .any(|&(id, _)| self.evict.evicted_ancestors_gen[id.index()] == cur_gen)
        {
            return;
        }
        let evicted_propagating = self.scan_evicted_forward(ctx);
        self.scan_active_cached_preds(heap, ctx, &evicted_propagating);
        while let Some(pred) = ctx.pending.pop() {
            let idx = pred.index();
            if self.queued_stamp[idx] == ctx.stamp {
                continue;
            }
            self.queued_stamp[idx] = ctx.stamp;
            let rank = self.graph.nodes()[idx].rank;
            ctx.heap_q.push(Reverse((rank, pred)));
            self.push_evicted_derived_preds(pred, ctx);
        }
    }

    fn scan_evicted_forward(&mut self, ctx: &mut WaveCtx) -> Vec<ConeNodeId> {
        let cur_gen = self.evict.evict_gen;
        let mut evicted_propagating = Vec::new();
        for &(input_id, _) in &ctx.input_digests {
            if let Some(succs) = self.evict.evicted_succs.get(&input_id) {
                ctx.evict_scan.extend(succs.iter().copied());
            }
        }
        while let Some(node) = ctx.evict_scan.pop() {
            let idx = node.index();
            if self.evict.evicted_ancestors_gen[idx] != cur_gen
                || self.evict_scan_stamp[idx] == ctx.stamp
            {
                continue;
            }
            self.evict_scan_stamp[idx] = ctx.stamp;
            if self.is_evicted(node, ctx.stamp) {
                self.propagate_stamp[idx] = ctx.stamp;
                evicted_propagating.push(node);
                if self.queued_stamp[idx] != ctx.stamp {
                    self.queued_stamp[idx] = ctx.stamp;
                    let rank = self.graph.nodes()[idx].rank;
                    ctx.heap_q.push(Reverse((rank, node)));
                }
                self.push_evicted_derived_preds(node, ctx);
            }
            if let Some(succs) = self.evict.evicted_succs.get(&node) {
                ctx.evict_scan.extend(succs.iter().copied());
            }
        }
        evicted_propagating
    }

    fn scan_active_cached_preds(
        &mut self,
        heap: &RtHeap,
        ctx: &mut WaveCtx,
        evicted_propagating: &[ConeNodeId],
    ) {
        if ctx.updated_inputs.is_empty() && evicted_propagating.is_empty() {
            return;
        }
        let cur_gen = self.evict.evict_gen;
        let mut missing_memo: FastHashMap<ConeNodeId, Option<ConeNodeId>> = FastHashMap::default();
        for &src in ctx.updated_inputs.iter().chain(evicted_propagating.iter()) {
            if let Some(succs) = self.evict.evicted_succs.get(&src) {
                ctx.evict_scan.extend(succs.iter().copied());
            }
        }
        while let Some(node) = ctx.evict_scan.pop() {
            let idx = node.index();
            if self.evict.evicted_ancestors_gen[idx] != cur_gen
                || self.active_scan_stamp[idx] == ctx.stamp
            {
                continue;
            }
            self.active_scan_stamp[idx] = ctx.stamp;
            if !self.is_evicted(node, ctx.stamp) {
                if self.queued_stamp[idx] == ctx.stamp {
                    self.push_evicted_derived_preds(node, ctx);
                } else {
                    self.push_restorable_evicted_preds(heap, node, ctx, &mut missing_memo);
                }
            }
            if let Some(succs) = self.evict.evicted_succs.get(&node) {
                ctx.evict_scan.extend(succs.iter().copied());
            }
        }
    }

    fn push_evicted_derived_preds(&self, node: ConeNodeId, ctx: &mut WaveCtx) {
        if self.evict.evicted_derived_preds[node.index()] == 0 {
            return;
        }
        for &pred in self.graph.preds(node) {
            if !self.graph.preds(pred).is_empty() && self.is_evicted(pred, ctx.stamp) {
                ctx.pending.push(pred);
            }
        }
    }

    fn push_restorable_evicted_preds(
        &self,
        heap: &RtHeap,
        node: ConeNodeId,
        ctx: &mut WaveCtx,
        memo: &mut FastHashMap<ConeNodeId, Option<ConeNodeId>>,
    ) {
        if self.evict.evicted_derived_preds[node.index()] == 0 {
            return;
        }
        for &pred in self.graph.preds(node) {
            if !self.graph.preds(pred).is_empty()
                && self.is_evicted(pred, ctx.stamp)
                && self
                    .find_missing_input_root(heap, pred, ctx.stamp, memo)
                    .is_none()
            {
                ctx.pending.push(pred);
            }
        }
    }

    /// Iteratively checks whether recomputing `start` requires any missing
    /// (un-staged and un-cached) graph input root (`preds(r).is_empty()`),
    /// memoizing over visited evicted ancestors in `O(|evicted_ancestors|)`.
    pub(super) fn find_missing_input_root(
        &self,
        heap: &RtHeap,
        start: ConeNodeId,
        stamp: u64,
        memo: &mut FastHashMap<ConeNodeId, Option<ConeNodeId>>,
    ) -> Option<ConeNodeId> {
        if let Some(&cached) = memo.get(&start) {
            return cached;
        }
        let mut stack: Vec<(ConeNodeId, bool)> = vec![(start, false)];
        while let Some((node, expanded)) = stack.pop() {
            if memo.contains_key(&node) {
                continue;
            }
            if !self.is_missing_from_cache(heap, node, stamp) {
                memo.insert(node, None);
                continue;
            }
            let preds = self.graph.preds(node);
            if preds.is_empty() {
                memo.insert(node, Some(node));
                continue;
            }
            if !expanded {
                stack.push((node, true));
                for &p in preds.iter().rev() {
                    if !memo.contains_key(&p) {
                        stack.push((p, false));
                    }
                }
            } else {
                let mut missing = None;
                for &p in preds {
                    if let Some(root) = memo.get(&p).copied().flatten() {
                        missing = Some(root);
                        break;
                    }
                }
                memo.insert(node, missing);
            }
        }
        memo.get(&start).copied().flatten()
    }

    /// Returns `true` iff `id` is currently evicted and has not been staged in
    /// the current wave.
    fn is_evicted(&self, id: ConeNodeId, stamp: u64) -> bool {
        self.staged_stamp[id.index()] != stamp && self.evict.evicted_nodes.contains(&id)
    }

    fn is_missing_from_cache(&self, heap: &RtHeap, id: ConeNodeId, stamp: u64) -> bool {
        let idx = id.index();
        self.staged_stamp[idx] != stamp
            && matches!(
                self.arena.get_ref(heap, self.graph.nodes()[idx].fact_addr),
                Ok(None)
            )
    }
}

#[cfg(test)]
mod tests {
    use zed_rt::{FactDomain, FactHasher, OwnedWord, RtHeap};
    use zed_zir::VersionRank;

    use crate::dirty_cone::{
        ConeEdgeSpec, ConeNodeId, ConeNodeSpec, DirtyConeEngine, DirtyConeError, DirtyConeGraph,
        NodeMode,
    };

    fn eval_clamp(
        id: ConeNodeId,
        p: &[OwnedWord],
        _: &mut RtHeap,
    ) -> Result<OwnedWord, DirtyConeError> {
        let s = p
            .iter()
            .filter_map(OwnedWord::as_int)
            .fold(0i64, i64::wrapping_add);
        let out = if id == ConeNodeId(1) || id == ConeNodeId(10) {
            s.clamp(0, 10)
        } else {
            s + i64::from(id.0)
        };
        Ok(OwnedWord::int(out))
    }

    #[test]
    fn whitebox_compaction_stale_skip_derived_preds_and_dirty_restore()
    -> Result<(), Box<dyn std::error::Error>> {
        // 0 -> 1(clamp) -> {2,3,4,5}, 0 -> 10(clamp) -> {2,5}; roots 6->2, 7->3, 8->4;
        // evicted 11 -> 9 -> 5 (cached seed); 5 -> 12 <- 13 touches 5 at epoch 60.
        let ranks = [0, 1, 2, 2, 2, 2, 0, 0, 0, 1, 1, 0, 3, 0];
        let nodes = (0u32..14)
            .map(|id| {
                let mut h = FactHasher::new(FactDomain::FactAddr);
                h.write_u64(u64::from(id) + 1);
                ConeNodeSpec {
                    id: ConeNodeId(id),
                    fact_addr: h.finish(),
                    rank: VersionRank::new(ranks[id as usize], u64::from(id)),
                    mode: NodeMode::Monotone,
                    zir_value: None,
                }
            })
            .collect();
        let edges = [
            (0, 1),
            (0, 10),
            (10, 2),
            (10, 5),
            (11, 9),
            (9, 5),
            (5, 12),
            (13, 12),
        ]
        .into_iter()
        .chain((0u32..3).flat_map(|i| [(1, 2 + i), (6 + i, 2 + i)]))
        .chain(std::iter::once((1, 5)))
        .map(|(s, d)| ConeEdgeSpec {
            src: ConeNodeId(s),
            dst: ConeNodeId(d),
        })
        .collect();
        let mut heap = RtHeap::new();
        let mut eng = DirtyConeEngine::new(DirtyConeGraph::new(nodes, edges)?);
        let mk = |ds: &[(u32, i64)]| {
            ds.iter()
                .map(|&(i, v)| (ConeNodeId(i), OwnedWord::int(v)))
                .collect()
        };
        let d1 = mk(&[(0, 15), (6, 1), (7, 1), (8, 1), (11, 1), (13, 1)]);
        eng.commit_wave(&mut heap, 1, d1, eval_clamp)?;
        let d2 = mk(&[(0, 16), (6, 1), (7, 1), (8, 1), (13, 2)]);
        eng.commit_wave(&mut heap, 60, d2, eval_clamp)?;
        assert_eq!(eng.evict_older_than(&mut heap, 50)?, 5);
        assert_eq!(eng.evict.evicted_derived_preds[5], 1);
        assert!(eng.evict.evicted_ancestors_dirty);
        // Cover & kill M6: dirty-state restore updates `evicted_derived_preds` before returning.
        eng.mark_restored_node(ConeNodeId(9));
        assert_eq!(eng.evict.evicted_derived_preds[5], 0);
        assert!(eng.evict.evicted_ancestors_dirty);
        eng.evict.evicted_nodes.insert(ConeNodeId(9));
        eng.evict.evicted_derived_preds[5] = 1;
        // Wave 61 restores 2: evicted_succs[10] keeps stale 2 (len=2 <= 2*1).
        eng.commit_wave(&mut heap, 61, mk(&[(6, 2)]), eval_clamp)?;
        assert_eq!(eng.evict.evicted_succs_live[10], 1);
        assert_eq!(eng.evict.evicted_succs[&ConeNodeId(10)].len(), 2);
        // Waves 62-63 restore 3 and 4: evicted_succs[1] compacts (4 > 2*1 -> len=1), killing M3.
        eng.commit_wave(&mut heap, 62, mk(&[(7, 2)]), eval_clamp)?;
        eng.commit_wave(&mut heap, 63, mk(&[(8, 2)]), eval_clamp)?;
        assert_eq!(eng.evict.evicted_succs_live[1], 1);
        assert_eq!(eng.evict.evicted_succs[&ConeNodeId(1)].len(), 1);
        // Cutoff wave 64 on root 0 MUST skip uncompacted stale node 2 under hub 10.
        eng.commit_wave(&mut heap, 64, mk(&[(0, 17)]), eval_clamp)?;
        assert_ne!(eng.evict_scan_stamp[2], eng.wave_stamp);
        assert_ne!(eng.active_scan_stamp[2], eng.wave_stamp);
        eng.release_all(&mut heap)?;
        assert!(eng.evict.evicted_derived_preds.iter().all(|&c| c == 0));
        assert_eq!(heap.live_objects(), 0);
        Ok(())
    }
}

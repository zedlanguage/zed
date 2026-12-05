//! Eviction-aware dirty-cone queuing and pre-propagation scheduling helpers
//! for [`super::DirtyConeEngine`].
//!
//! Tracks the exact set of currently evicted nodes (`evicted_nodes`) and a
//! lazily cached backward closure `evicted_ancestors = ancestors(evicted_nodes
//! U { succs(e) | e in evicted_nodes, !preds(e).is_empty() })` along with its
//! sparse forward subgraph `evicted_succs`, rebuilt ONLY when `evicted_nodes`
//! grows in `evict_older_than`. A restore in `commit_staged` removes exactly
//! the nodes that leave the closure (`mark_restored_node`), so a wave that
//! restores one entry does not pay for the entries that stay evicted:
//! - Fast path (`O(|deltas|)`): when `evicted_nodes` is empty OR no wave input
//!   lies in `evicted_ancestors`, [`DirtyConeEngine::prequeue_evicted_cones`]
//!   returns immediately with zero fan-out traversal so early cutoff remains
//!   strictly `O(1)` even with unrelated evicted entries.
//! - Restricted forward scans (`scan_evicted_forward` & `scan_active_cached_preds`):
//!   walk ONLY `evicted_succs` (the exact subgraph of `evicted_ancestors`),
//!   skipping all cached fan-out leaves outside `evicted_ancestors` while
//!   producing the mathematically identical queued set by backward closure.
//! - Pass 2 (backward DFS over `ctx.pending`) queues restore-only evicted
//!   derived predecessors *without* `propagate_stamp` so they evaluate strictly
//!   before consumers in ascending `(VersionRank, ConeNodeId)` order.

use std::cmp::Reverse;

use zed_hash::FastHashMap;
use zed_rt::RtHeap;

use crate::dirty_cone::ConeNodeId;
use crate::dirty_cone::engine::DirtyConeEngine;
use crate::dirty_cone::stage::WaveCtx;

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

    /// Synchronizes `evicted_nodes` after `MemoArena::evict_older_than` removes
    /// one or more entries, marking the lazy `evicted_ancestors` cache dirty.
    pub(super) fn sync_evicted_after_evict(&mut self, heap: &RtHeap) {
        if self.arena.len() >= self.initialized_count {
            return;
        }
        let prev_len = self.evicted_nodes.len();
        let nodes = self.graph.nodes();
        for (idx, node) in nodes.iter().enumerate() {
            if self.initialized[idx] {
                let id = ConeNodeId(idx as u32);
                if !self.evicted_nodes.contains(&id)
                    && matches!(self.arena.get_ref(heap, node.fact_addr), Ok(None))
                {
                    self.evicted_nodes.insert(id);
                }
            }
        }
        if self.evicted_nodes.len() != prev_len {
            self.evicted_ancestors_dirty = true;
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
        if !self.evicted_nodes.remove(&id) || self.evicted_ancestors_dirty {
            return;
        }
        let cur_gen = self.evict_gen;
        let mut work = vec![id];
        if !self.graph.preds(id).is_empty() {
            work.extend_from_slice(self.graph.succs(id));
        }
        while let Some(node) = work.pop() {
            let idx = node.index();
            if self.evicted_ancestors_gen[idx] != cur_gen
                || self.evicted_succs_live[idx] != 0
                || self.is_evicted_seed(node)
            {
                continue;
            }
            self.evicted_ancestors_gen[idx] = cur_gen.wrapping_sub(1);
            for &pred in self.graph.preds(node) {
                let live = self.evicted_succs_live[pred.index()].saturating_sub(1);
                self.evicted_succs_live[pred.index()] = live;
                if live == 0 {
                    self.evicted_succs.remove(&pred);
                    work.push(pred);
                } else if let Some(list) = self.evicted_succs.get_mut(&pred)
                    && list.len() > 2 * live as usize
                {
                    let gens = &self.evicted_ancestors_gen;
                    list.retain(|n| gens[n.index()] == cur_gen);
                }
            }
        }
    }

    /// Returns `true` iff `id` is evicted or a direct successor of an evicted
    /// derived node (the seeds of `evicted_ancestors`).
    fn is_evicted_seed(&self, id: ConeNodeId) -> bool {
        self.evicted_nodes.contains(&id)
            || self
                .graph
                .preds(id)
                .iter()
                .any(|p| self.evicted_nodes.contains(p) && !self.graph.preds(*p).is_empty())
    }

    /// Clears all eviction tracking state on full arena teardown (`release_all`).
    pub(super) fn clear_eviction_tracking(&mut self) {
        self.evicted_nodes.clear();
        self.clear_evicted_succs();
        self.evicted_ancestors_dirty = false;
        self.evict_gen = self.evict_gen.wrapping_add(1);
    }

    fn clear_evicted_succs(&mut self) {
        for (pred, _) in self.evicted_succs.drain() {
            self.evicted_succs_live[pred.index()] = 0;
        }
    }

    /// Rebuilds the backward closure `evicted_ancestors` and its exact sparse
    /// forward edge map `evicted_succs` from `evicted_nodes`.
    fn rebuild_evicted_ancestors(&mut self) {
        self.evicted_ancestors_dirty = false;
        self.evict_gen = self.evict_gen.wrapping_add(1);
        let cur_gen = self.evict_gen;
        self.clear_evicted_succs();

        let mut work: Vec<ConeNodeId> = Vec::with_capacity(self.evicted_nodes.len());
        for &ev in &self.evicted_nodes {
            if self.evicted_ancestors_gen[ev.index()] != cur_gen {
                self.evicted_ancestors_gen[ev.index()] = cur_gen;
                work.push(ev);
            }
            if !self.graph.preds(ev).is_empty() {
                for &succ in self.graph.succs(ev) {
                    if self.evicted_ancestors_gen[succ.index()] != cur_gen {
                        self.evicted_ancestors_gen[succ.index()] = cur_gen;
                        work.push(succ);
                    }
                }
            }
        }
        while let Some(node) = work.pop() {
            for &pred in self.graph.preds(node) {
                self.evicted_succs.entry(pred).or_default().push(node);
                self.evicted_succs_live[pred.index()] += 1;
                if self.evicted_ancestors_gen[pred.index()] != cur_gen {
                    self.evicted_ancestors_gen[pred.index()] = cur_gen;
                    work.push(pred);
                }
            }
        }
    }

    /// Pre-queues evicted descendants in the active wave's forward cone and
    /// evicted derived predecessors of both evicted and cached active consumers
    /// before `propagate_dirty_cone` starts.
    pub(super) fn prequeue_evicted_cones(&mut self, heap: &RtHeap, ctx: &mut WaveCtx) {
        if self.evicted_nodes.is_empty() {
            return;
        }
        if self.evicted_ancestors_dirty {
            self.rebuild_evicted_ancestors();
        }
        let cur_gen = self.evict_gen;
        if !ctx
            .input_digests
            .iter()
            .any(|&(id, _)| self.evicted_ancestors_gen[id.index()] == cur_gen)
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
        let mut evicted_propagating = Vec::new();
        for &(input_id, _) in &ctx.input_digests {
            if let Some(succs) = self.evicted_succs.get(&input_id) {
                ctx.evict_scan.extend(succs.iter().copied());
            }
        }
        while let Some(node) = ctx.evict_scan.pop() {
            let idx = node.index();
            if self.evict_scan_stamp[idx] == ctx.stamp {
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
            if let Some(succs) = self.evicted_succs.get(&node) {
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
        let mut missing_memo: FastHashMap<ConeNodeId, Option<ConeNodeId>> = FastHashMap::default();
        for &src in ctx.updated_inputs.iter().chain(evicted_propagating.iter()) {
            if let Some(succs) = self.evicted_succs.get(&src) {
                ctx.evict_scan.extend(succs.iter().copied());
            }
        }
        while let Some(node) = ctx.evict_scan.pop() {
            let idx = node.index();
            if self.active_scan_stamp[idx] == ctx.stamp {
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
            if let Some(succs) = self.evicted_succs.get(&node) {
                ctx.evict_scan.extend(succs.iter().copied());
            }
        }
    }

    fn push_evicted_derived_preds(&self, node: ConeNodeId, ctx: &mut WaveCtx) {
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
        self.staged_stamp[id.index()] != stamp && self.evicted_nodes.contains(&id)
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

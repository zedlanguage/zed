//! Eviction-aware dirty-cone queuing and pre-propagation scheduling helpers
//! for [`super::DirtyConeEngine`].
//!
//! When no eviction is active (`!self.evicted_any`), [`DirtyConeEngine::prequeue_evicted_cones`]
//! returns immediately in `O(1)` so early cutoff stays `O(1)`. Whenever at least
//! one previously initialized node has been evicted from `self.arena`, a single
//! pre-propagation pass runs after staging wave deltas and before
//! `propagate_dirty_cone`:
//! - Pass 1a (forward DFS from all wave inputs) queues every evicted descendant
//!   in the active inputs' forward cone with `propagate_stamp = ctx.stamp` and
//!   collects their evicted derived predecessors in `ctx.pending`.
//! - Pass 1b (forward DFS from both changed inputs in `ctx.updated_inputs` AND
//!   propagating evicted derived nodes queued by Pass 1a) checks *cached*
//!   consumers whose derived predecessors may have been evicted while the
//!   consumer stayed cached via `retain_cached_pred`: direct successors of
//!   changed inputs pull evicted derived predecessors unconditionally; transitive
//!   cached descendants (including cached successors woken when a propagating
//!   evicted node recomputes on an unchanged-input wave) pull restorable evicted
//!   derived predecessors whose transitive input ancestors are all present,
//!   avoiding spurious `MissingInputValue` aborts.
//! - Pass 2 (backward DFS over `ctx.pending`) queues restore-only evicted
//!   derived predecessors *without* `propagate_stamp` so they evaluate strictly
//!   before consumers in ascending `(VersionRank, ConeNodeId)` order without
//!   escaping into unrelated branches or emitting spurious sink digests.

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

    /// Pre-queues evicted descendants in the active wave's forward cone and
    /// evicted derived predecessors of both evicted and cached active consumers
    /// before `propagate_dirty_cone` starts.
    pub(super) fn prequeue_evicted_cones(&mut self, heap: &RtHeap, ctx: &mut WaveCtx) {
        if !self.evicted_any {
            return;
        }
        let evicted_propagating = self.scan_evicted_forward(heap, ctx);
        self.scan_active_cached_preds(heap, ctx, &evicted_propagating);
        while let Some(pred) = ctx.pending.pop() {
            let idx = pred.index();
            if self.queued_stamp[idx] == ctx.stamp {
                continue;
            }
            self.queued_stamp[idx] = ctx.stamp;
            let rank = self.graph.nodes()[idx].rank;
            ctx.heap_q.push(Reverse((rank, pred)));
            self.push_evicted_derived_preds(heap, pred, ctx);
        }
    }

    fn scan_evicted_forward(&mut self, heap: &RtHeap, ctx: &mut WaveCtx) -> Vec<ConeNodeId> {
        let mut evicted_propagating = Vec::new();
        for &(input_id, _) in &ctx.input_digests {
            for &dst in self.graph.succs(input_id) {
                ctx.evict_scan.push(dst);
            }
        }
        while let Some(node) = ctx.evict_scan.pop() {
            let idx = node.index();
            if self.evict_scan_stamp[idx] == ctx.stamp {
                continue;
            }
            self.evict_scan_stamp[idx] = ctx.stamp;
            if self.is_evicted(heap, node, ctx.stamp) {
                self.propagate_stamp[idx] = ctx.stamp;
                evicted_propagating.push(node);
                if self.queued_stamp[idx] != ctx.stamp {
                    self.queued_stamp[idx] = ctx.stamp;
                    let rank = self.graph.nodes()[idx].rank;
                    ctx.heap_q.push(Reverse((rank, node)));
                }
                self.push_evicted_derived_preds(heap, node, ctx);
            }
            for &succ in self.graph.succs(node) {
                ctx.evict_scan.push(succ);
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
            for &dst in self.graph.succs(src) {
                ctx.evict_scan.push(dst);
            }
        }
        while let Some(node) = ctx.evict_scan.pop() {
            let idx = node.index();
            if self.active_scan_stamp[idx] == ctx.stamp {
                continue;
            }
            self.active_scan_stamp[idx] = ctx.stamp;
            if !self.is_evicted(heap, node, ctx.stamp) {
                if self.queued_stamp[idx] == ctx.stamp {
                    self.push_evicted_derived_preds(heap, node, ctx);
                } else {
                    self.push_restorable_evicted_preds(heap, node, ctx, &mut missing_memo);
                }
            }
            for &succ in self.graph.succs(node) {
                ctx.evict_scan.push(succ);
            }
        }
    }

    fn push_evicted_derived_preds(&self, heap: &RtHeap, node: ConeNodeId, ctx: &mut WaveCtx) {
        for &pred in self.graph.preds(node) {
            if !self.graph.preds(pred).is_empty() && self.is_evicted(heap, pred, ctx.stamp) {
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
                && self.is_evicted(heap, pred, ctx.stamp)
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

    /// Returns `true` iff `id` was previously initialized, has no value staged
    /// in this wave, and is currently absent from `self.arena`.
    fn is_evicted(&self, heap: &RtHeap, id: ConeNodeId, stamp: u64) -> bool {
        self.initialized[id.index()] && self.is_missing_from_cache(heap, id, stamp)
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

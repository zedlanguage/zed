//! Amortized heartbeat retire queue (`design/05-01 §2.9(2)`).
//!
//! Defers transitive teardown of large dead roots onto the same zero-allocation
//! intrusive [`IntrusiveDropQueue`] chain used by eager iterative drop, draining
//! incrementally in bounded node quanta (`drain_quantum`) or under memory-budget
//! backpressure (`drain_until_under_budget` / `drain_for_limit_tracker`) while
//! keeping [`crate::RtStats`] accounting exact.

use std::alloc::Layout;
use std::ptr::NonNull;

mod heap_wiring;

use crate::heap::{RcHeader, RtError, RtHeap};
use crate::heap_raw::object_layout;
use crate::iter_drop::layout_on_cycle;
use crate::iter_drop_raw::{
    ChildSource, IndexedKind, IntrusiveDropQueue, dec_header_mut_raw, extract_child_source,
    read_indexed_child_word,
};
use crate::limits::LimitTracker;
use crate::owned::{OwnedWord, ReleaseError};
use crate::word::Word;

/// Maximum variable-length child slots scanned per quantum unit on a wide
/// [`ChildSource::Indexed`] container (`Tuple`, `Array`, `Record`, `Closure`,
/// `PVecNode`), bounding each `drain_quantum` step strictly to `O(1)` work
/// independent of container arity (`design/05-01 §2.9(2)`).
const INDEXED_SLOTS_PER_QUANTUM: usize = 32;

/// Zero-allocation inline resume cursor for a partially scanned wide indexed
/// container paused between [`RetireQueue::drain_quantum`] calls.
#[derive(Clone, Copy, Debug)]
struct ActiveIndexed {
    ptr: NonNull<RcHeader>,
    kind: IndexedKind,
    cursor: usize,
    len: usize,
    layout: Layout,
}

/// Outcome of submitting a value to [`RetireQueue::retire_word`] or
/// [`RetireQueue::retire_owned`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RetireEnqueueOutcome {
    /// Immediate scalar, immortal sentinel, or still-shared object (`rc` decremented, still live).
    StillLive,
    /// Strictly acyclic leaf object freed immediately without entering the retire queue.
    FreedAcyclicLeaf {
        /// Exact bytes reclaimed immediately from the leaf object.
        bytes: u64,
    },
    /// Cyclic/container object reached `rc == 0` and was linked onto the intrusive retire queue
    /// with zero heap allocation.
    Enqueued {
        /// Exact bytes of the enqueued root node (descendants are discovered lazily on drain).
        root_bytes: u64,
    },
}

/// Summary counters returned by a [`RetireQueue`] drain operation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DrainStats {
    /// Total heap objects freed during this drain call (retired roots plus dead leaf children).
    pub freed_objects: u64,
    /// Total heap bytes freed during this drain call.
    pub freed_bytes: u64,
    /// Acyclic leaf children freed directly during draining without entering the queue.
    pub acyclic_bypassed: u64,
    /// Cyclic/container child nodes linked onto the intrusive retire queue during draining.
    pub deferred_children: u64,
    /// Number of queued dead container nodes still pending on the retire queue after this call.
    pub remaining_queued: usize,
}

/// Outcome of [`RetireQueue::drop_with_quantum`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QuantumDropOutcome {
    /// Immediate outcome of decrementing the root word.
    pub enqueue: RetireEnqueueOutcome,
    /// Work performed within the inline node quantum.
    pub drained: DrainStats,
    /// `true` iff no dead nodes remain queued after this call.
    pub completed: bool,
}

/// Per-worker zero-allocation amortized retire queue backed by [`IntrusiveDropQueue`].
///
/// Deferred dead nodes remain counted in [`RtHeap::live_objects`] and
/// [`crate::RtStats::live_bytes`] until actually freed by a drain call so budget
/// backpressure and leak verification remain exact. Dropping an undrained queue
/// is strictly non-panicking (safe during unwinding); callers that want to
/// enforce zero pending dead nodes should call [`Self::drain_all`] and/or
/// consume the queue via [`Self::into_empty`].
#[derive(Debug, Default)]
pub struct RetireQueue {
    queue: IntrusiveDropQueue,
    active_indexed: Option<ActiveIndexed>,
    heap_id: Option<u64>,
    total_enqueued: u64,
    total_drained_objects: u64,
    total_drained_bytes: u64,
}

impl RetireQueue {
    /// Creates an empty retire queue (zero heap allocation).
    #[must_use]
    pub const fn new() -> Self {
        Self {
            queue: IntrusiveDropQueue::new(),
            active_indexed: None,
            heap_id: None,
            total_enqueued: 0,
            total_drained_objects: 0,
            total_drained_bytes: 0,
        }
    }

    /// Consumes this retire queue, returning `Ok(())` when fully drained or
    /// `Err(pending)` when `pending > 0` dead nodes remain undrained.
    pub const fn into_empty(self) -> Result<(), usize> {
        let pending = self.pending_queued();
        if pending == 0 { Ok(()) } else { Err(pending) }
    }

    /// Validates that any pending nodes in this retire queue belong to `heap`.
    pub(crate) fn check_heap(&self, heap: &RtHeap) -> Result<(), RtError> {
        if let Some(bound_id) = self.heap_id
            && heap.heap_id() != bound_id
        {
            return Err(RtError::RefCount {
                reason: "retire queue belongs to a different RtHeap",
            });
        }
        Ok(())
    }

    #[inline]
    fn clear_heap_if_empty(&mut self) {
        if self.is_empty() {
            self.heap_id = None;
        }
    }

    /// Returns `true` iff no dead nodes are currently pending on the retire queue.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.queue.is_empty() && self.active_indexed.is_none()
    }

    /// Returns the number of dead container nodes currently pending on the retire queue
    /// (including any partially scanned wide indexed container).
    #[must_use]
    pub const fn pending_queued(&self) -> usize {
        self.queue.len() + if self.active_indexed.is_some() { 1 } else { 0 }
    }

    /// Cumulative count of dead container nodes ever linked onto this retire queue.
    #[must_use]
    pub const fn total_enqueued(&self) -> u64 {
        self.total_enqueued
    }

    /// Cumulative count of heap objects freed by drain operations on this retire queue.
    #[must_use]
    pub const fn total_drained_objects(&self) -> u64 {
        self.total_drained_objects
    }

    /// Cumulative heap bytes freed by drain operations on this retire queue.
    #[must_use]
    pub const fn total_drained_bytes(&self) -> u64 {
        self.total_drained_bytes
    }

    /// Safely decrements a heap-bound [`OwnedWord`]; if its refcount reaches `0` and
    /// its layout is cyclic, links it onto this retire queue with zero heap allocation.
    pub fn retire_owned(
        &mut self,
        heap: &mut RtHeap,
        owned: OwnedWord,
    ) -> Result<RetireEnqueueOutcome, ReleaseError> {
        let word = match heap.check_owned(&owned) {
            Ok(w) => w,
            Err(error) => return Err(ReleaseError { owned, error }),
        };
        match self.retire_word_inner(heap, word) {
            Ok(outcome) => Ok(outcome),
            Err(error) => Err(ReleaseError { owned, error }),
        }
    }

    /// Decrements raw `word`; if its refcount reaches `0` and its layout is cyclic,
    /// links it onto this retire queue in `O(1)` with zero heap allocation.
    ///
    /// Acyclic leaf objects (`BigInt`, `RopeLeaf`, `BytesBuf`, `Range`) bypass the
    /// queue and are freed immediately.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live [`RcHeader`] allocated by
    /// `heap` with one owned reference count transferred to this call.
    #[expect(
        unsafe_code,
        reason = "public unsafe-contract raw-Word retire queue entrypoint matching RtHeap::dec_rc"
    )]
    pub unsafe fn retire_word(
        &mut self,
        heap: &mut RtHeap,
        word: Word,
    ) -> Result<RetireEnqueueOutcome, RtError> {
        self.retire_word_inner(heap, word)
    }

    /// Drops `word` eagerly up to `quantum_nodes` dead container nodes, leaving any
    /// remaining transitive descendants linked on this retire queue for later heartbeat
    /// or backpressure draining.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live [`RcHeader`] allocated by
    /// `heap` with one owned reference count transferred to this call.
    #[expect(
        unsafe_code,
        reason = "public unsafe-contract raw-Word bounded-quantum drop entrypoint"
    )]
    pub unsafe fn drop_with_quantum(
        &mut self,
        heap: &mut RtHeap,
        word: Word,
        quantum_nodes: usize,
    ) -> Result<QuantumDropOutcome, RtError> {
        let enqueue = self.retire_word_inner(heap, word)?;
        let drained =
            if matches!(enqueue, RetireEnqueueOutcome::Enqueued { .. }) && quantum_nodes > 0 {
                self.drain_quantum(heap, quantum_nodes)?
            } else {
                DrainStats {
                    remaining_queued: self.pending_queued(),
                    ..DrainStats::default()
                }
            };
        Ok(QuantumDropOutcome {
            enqueue,
            drained,
            completed: self.is_empty(),
        })
    }

    /// Drains at most `max_nodes` bounded work units from the retire queue in `O(1)`
    /// work per unit with zero heap allocation (scanning at most
    /// `INDEXED_SLOTS_PER_QUANTUM` child slots of any wide indexed container per unit).
    pub fn drain_quantum(
        &mut self,
        heap: &mut RtHeap,
        max_nodes: usize,
    ) -> Result<DrainStats, RtError> {
        self.check_heap(heap)?;
        let mut stats = DrainStats::default();
        let mut units = 0usize;
        while units < max_nodes && self.drain_next_unit(heap, &mut stats)? {
            units += 1;
        }
        stats.remaining_queued = self.pending_queued();
        Ok(stats)
    }

    /// Drains queued nodes under memory-budget backpressure until
    /// `heap.stats().live_bytes <= target_bytes` or the queue becomes empty.
    pub fn drain_until_under_budget(
        &mut self,
        heap: &mut RtHeap,
        target_bytes: u64,
    ) -> Result<DrainStats, RtError> {
        self.check_heap(heap)?;
        let mut stats = DrainStats::default();
        while heap.stats().live_bytes > target_bytes && self.drain_next_unit(heap, &mut stats)? {}
        stats.remaining_queued = self.pending_queued();
        Ok(stats)
    }

    /// Drains queued nodes under [`LimitTracker`] heap-budget backpressure (no-op when
    /// `max_heap_bytes` is `None` or already within budget).
    pub fn drain_for_limit_tracker(
        &mut self,
        heap: &mut RtHeap,
        limits: &LimitTracker,
    ) -> Result<DrainStats, RtError> {
        self.check_heap(heap)?;
        match limits.limits().max_heap_bytes {
            Some(cap) => self.drain_until_under_budget(heap, cap as u64),
            None => Ok(DrainStats {
                remaining_queued: self.pending_queued(),
                ..DrainStats::default()
            }),
        }
    }

    /// Drains one heartbeat step: prioritizes [`LimitTracker`] backpressure when live
    /// bytes exceed budget, otherwise drains `quantum_nodes` iff `pulse_fired` is true.
    pub fn drain_heartbeat_step(
        &mut self,
        heap: &mut RtHeap,
        limits: Option<&LimitTracker>,
        pulse_fired: bool,
        quantum_nodes: usize,
    ) -> Result<DrainStats, RtError> {
        self.check_heap(heap)?;
        if let Some(lim) = limits
            && let Some(cap) = lim.limits().max_heap_bytes
            && heap.stats().live_bytes > cap as u64
        {
            return self.drain_until_under_budget(heap, cap as u64);
        }
        if pulse_fired {
            return self.drain_quantum(heap, quantum_nodes);
        }
        Ok(DrainStats {
            remaining_queued: self.pending_queued(),
            ..DrainStats::default()
        })
    }

    /// Flushes every pending node and transitive descendant from this retire queue.
    pub fn drain_all(&mut self, heap: &mut RtHeap) -> Result<DrainStats, RtError> {
        self.check_heap(heap)?;
        let mut stats = DrainStats::default();
        while self.drain_next_unit(heap, &mut stats)? {}
        stats.remaining_queued = self.pending_queued();
        Ok(stats)
    }

    pub(crate) fn retire_word_inner(
        &mut self,
        heap: &mut RtHeap,
        word: Word,
    ) -> Result<RetireEnqueueOutcome, RtError> {
        self.check_heap(heap)?;
        if word.is_scalar() {
            return Ok(RetireEnqueueOutcome::StillLive);
        }
        let heap_id = heap.heap_id();
        if heap_id == 0 {
            return Err(RtError::RefCount {
                reason: "heap word does not belong to empty RtHeap",
            });
        }
        let ptr = RtHeap::ptr_of(word)?;
        let Some((tag, layout)) = dec_header_mut_raw(ptr)? else {
            return Ok(RetireEnqueueOutcome::StillLive);
        };
        let bytes = layout.size() as u64;
        if !layout_on_cycle(tag) {
            heap.free_dead_node_mut(ptr, layout);
            heap.record_direct_free(bytes);
            self.total_drained_objects += 1;
            self.total_drained_bytes += bytes;
            return Ok(RetireEnqueueOutcome::FreedAcyclicLeaf { bytes });
        }
        self.heap_id = Some(heap_id);
        self.queue.push_dead(ptr);
        self.total_enqueued += 1;
        Ok(RetireEnqueueOutcome::Enqueued { root_bytes: bytes })
    }

    fn drain_next_unit(
        &mut self,
        heap: &mut RtHeap,
        stats: &mut DrainStats,
    ) -> Result<bool, RtError> {
        if let Some(active) = self.active_indexed.take() {
            let res = self.step_active_indexed(heap, active, stats);
            self.clear_heap_if_empty();
            res?;
            return Ok(true);
        }
        let Some(ptr) = self.queue.pop_dead() else {
            return Ok(false);
        };
        let res = self.drain_popped_node(heap, ptr, stats);
        self.clear_heap_if_empty();
        res?;
        Ok(true)
    }

    fn drain_popped_node(
        &mut self,
        heap: &mut RtHeap,
        ptr: NonNull<RcHeader>,
        stats: &mut DrainStats,
    ) -> Result<(), RtError> {
        let tag = RtHeap::header_tag_raw(ptr);
        let cap = RtHeap::header_cap_raw(ptr);
        let layout = object_layout(tag, cap)?;
        let bytes = layout.size() as u64;
        match extract_child_source(ptr, tag) {
            ChildSource::Inline { words, len } => {
                if tag == crate::heap::ObjTag::AtomPayload {
                    heap.finalize_dead_resource_ptr(ptr);
                }
                heap.free_dead_node_mut(ptr, layout);
                heap.record_direct_free(bytes);
                stats.freed_objects += 1;
                stats.freed_bytes += bytes;
                self.total_drained_objects += 1;
                self.total_drained_bytes += bytes;
                for &w in &words[..len] {
                    self.visit_child_word(heap, w, stats)?;
                }
            }
            ChildSource::Indexed { kind, len } => {
                let active = ActiveIndexed {
                    ptr,
                    kind,
                    cursor: 0,
                    len,
                    layout,
                };
                self.step_active_indexed(heap, active, stats)?;
            }
        }
        Ok(())
    }

    fn step_active_indexed(
        &mut self,
        heap: &mut RtHeap,
        mut active: ActiveIndexed,
        stats: &mut DrainStats,
    ) -> Result<(), RtError> {
        let end = active
            .cursor
            .saturating_add(INDEXED_SLOTS_PER_QUANTUM)
            .min(active.len);
        for idx in active.cursor..end {
            let w = read_indexed_child_word(active.ptr, active.kind, idx);
            self.visit_child_word(heap, w, stats)?;
        }
        active.cursor = end;
        if active.cursor < active.len {
            self.active_indexed = Some(active);
        } else {
            let bytes = active.layout.size() as u64;
            heap.free_dead_node_mut(active.ptr, active.layout);
            heap.record_direct_free(bytes);
            stats.freed_objects += 1;
            stats.freed_bytes += bytes;
            self.total_drained_objects += 1;
            self.total_drained_bytes += bytes;
        }
        Ok(())
    }

    fn visit_child_word(
        &mut self,
        heap: &mut RtHeap,
        word: Word,
        stats: &mut DrainStats,
    ) -> Result<(), RtError> {
        let Some(child) = RtHeap::opt_ptr(word) else {
            return Ok(());
        };
        let Some((child_tag, child_layout)) = dec_header_mut_raw(child)? else {
            return Ok(());
        };
        if !layout_on_cycle(child_tag) {
            let bytes = child_layout.size() as u64;
            heap.free_dead_node_mut(child, child_layout);
            heap.record_direct_free(bytes);
            stats.freed_objects += 1;
            stats.freed_bytes += bytes;
            stats.acyclic_bypassed += 1;
            self.total_drained_objects += 1;
            self.total_drained_bytes += bytes;
        } else {
            self.queue.push_dead(child);
            stats.deferred_children += 1;
            self.total_enqueued += 1;
        }
        Ok(())
    }
}

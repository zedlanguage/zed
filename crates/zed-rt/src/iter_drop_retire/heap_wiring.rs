//! [`RtHeap`] integration for the amortized heartbeat [`RetireQueue`]
//! (`design/05-01 §2.9(2)`): bounded-quantum drop dispatch, heartbeat step draining,
//! and allocation-time budget backpressure relief.

#![forbid(unsafe_code)]

use crate::heap::{RtError, RtHeap};
use crate::iter_drop::DropTelemetry;
use crate::iter_drop_retire::{DrainStats, RetireEnqueueOutcome, RetireQueue};
use crate::limits::LimitTracker;
use crate::word::Word;

impl RtHeap {
    /// Configures the inline per-drop work quantum for amortized teardown.
    ///
    /// - `0` (default): eager iterative teardown (`dec_rc` frees the full dead subgraph
    ///   immediately, preserving exact `live_objects() == 0` right after drop).
    /// - `quantum > 0`: non-atomic drops reaching `rc == 0` enqueue cyclic roots onto
    ///   this heap's internal [`RetireQueue`] and drain at most `quantum` work units
    ///   inline, deferring remaining descendants to [`Self::retire_heartbeat_step`],
    ///   [`Self::retire_drain_all`], or allocation-time budget backpressure.
    #[inline]
    pub fn set_retire_quantum(&mut self, quantum: usize) {
        self.retire_quantum = quantum;
    }

    /// Returns the currently configured amortized retire quantum (`0` = eager teardown).
    #[inline]
    #[must_use]
    pub const fn retire_quantum(&self) -> usize {
        self.retire_quantum
    }

    /// Returns the number of dead container nodes currently pending on this heap's
    /// internal [`RetireQueue`].
    #[inline]
    #[must_use]
    pub const fn retire_pending(&self) -> usize {
        self.retire.pending_queued()
    }

    /// Executes one heartbeat drain step on this heap's internal [`RetireQueue`]:
    /// prioritizes [`LimitTracker`] backpressure when live bytes exceed budget,
    /// otherwise drains at most `quantum_nodes` work units iff `pulse_fired` is `true`.
    pub fn retire_heartbeat_step(
        &mut self,
        limits: Option<&LimitTracker>,
        pulse_fired: bool,
        quantum_nodes: usize,
    ) -> Result<DrainStats, RtError> {
        self.with_retire(|heap, rq| {
            rq.drain_heartbeat_step(heap, limits, pulse_fired, quantum_nodes)
        })
    }

    /// Flushes every pending dead node and transitive descendant from this heap's
    /// internal [`RetireQueue`].
    pub fn retire_drain_all(&mut self) -> Result<DrainStats, RtError> {
        self.with_retire(|heap, rq| rq.drain_all(heap))
    }

    /// Temporarily takes `self.retire` with zero heap allocation, executes `f`, and
    /// unconditionally restores `self.retire` before returning.
    #[inline]
    fn with_retire<T>(&mut self, f: impl FnOnce(&mut Self, &mut RetireQueue) -> T) -> T {
        let mut rq = std::mem::take(&mut self.retire);
        let out = f(self, &mut rq);
        self.retire = rq;
        out
    }

    /// Defers a non-atomic root `word` onto `self.retire` and drains at most
    /// `self.retire_quantum` work units inline, accumulating counts into `telemetry`.
    pub(crate) fn retire_drop_word(
        &mut self,
        word: Word,
        telemetry: &mut DropTelemetry,
    ) -> Result<(), RtError> {
        let quantum = self.retire_quantum;
        self.with_retire(|heap, rq| {
            match rq.retire_word_inner(heap, word)? {
                RetireEnqueueOutcome::StillLive => {}
                RetireEnqueueOutcome::FreedAcyclicLeaf { bytes } => {
                    telemetry.freed_objects += 1;
                    telemetry.freed_bytes += bytes;
                    telemetry.acyclic_bypassed += 1;
                }
                RetireEnqueueOutcome::Enqueued { .. } => {
                    telemetry.queued_nodes += 1;
                    let drained = rq.drain_quantum(heap, quantum)?;
                    telemetry.freed_objects += drained.freed_objects;
                    telemetry.freed_bytes += drained.freed_bytes;
                    telemetry.acyclic_bypassed += drained.acyclic_bypassed;
                    telemetry.queued_nodes += drained.deferred_children;
                }
            }
            Ok(())
        })
    }

    /// Verifies `max_live_bytes` and any attached [`crate::heap::budget::SharedMemBudget`]
    /// headroom for an incoming allocation of `bytes`, draining pending retired dead nodes
    /// under backpressure before failing with [`RtError::OutOfMemory`]. Returns current live bytes.
    pub(crate) fn budget_check_with_retire_relief(&mut self, bytes: usize) -> Result<u64, RtError> {
        let size_u64 = bytes as u64;
        let mut cur_live = self.current_live_bytes();
        if let Some(limit) = self.max_live_bytes
            && cur_live.saturating_add(size_u64) > limit
        {
            if !self.retire.is_empty() {
                let target = limit.saturating_sub(size_u64);
                self.with_retire(|heap, rq| rq.drain_until_under_budget(heap, target))?;
                cur_live = self.current_live_bytes();
            }
            if cur_live.saturating_add(size_u64) > limit {
                if let Some(sb) = &self.shared_budget
                    && size_u64 > sb.remaining()
                {
                    sb.mark_tripped();
                }
                return Err(RtError::OutOfMemory { bytes });
            }
        }
        if let Some(sb) = &self.shared_budget
            && !sb.try_debit(size_u64)
        {
            if !self.retire.is_empty() {
                self.with_retire(|heap, rq| rq.drain_all(heap))?;
                cur_live = self.current_live_bytes();
            }
            let retry_ok = self
                .shared_budget
                .as_ref()
                .is_none_or(|pool| pool.try_debit(size_u64));
            if !retry_ok {
                return Err(RtError::OutOfMemory { bytes });
            }
        }
        Ok(cur_live)
    }
}

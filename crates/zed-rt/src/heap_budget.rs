//! Lock-free atomic [`SharedMemBudget`] and RAII [`BudgetHold`] accounting across
//! concurrent `ParFork`, `DagSchedule`, `ParBool`, and `SpeculativeSelect` worker
//! heaps (`design/05-05 §3.5`).

#![forbid(unsafe_code)]

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use crate::heap::{RtError, RtHeap};
use crate::word::Word;

/// Lock-free hierarchical byte budget shared across concurrent child [`RtHeap`]s.
///
/// Every allocation on an attached lane heap atomically debits `used` (and any
/// ancestor `parent` pool via CAS), and every deallocation credits `used` back,
/// ensuring `N` parallel lanes can never collectively allocate `N * budget`.
#[derive(Debug)]
pub(crate) struct SharedMemBudget {
    limit: u64,
    used: AtomicU64,
    tripped: AtomicBool,
    parent: Option<Arc<SharedMemBudget>>,
}

impl SharedMemBudget {
    /// Creates a root shared memory budget capped at `limit` bytes.
    #[must_use]
    pub(crate) fn new(limit: u64) -> Arc<Self> {
        Arc::new(Self {
            limit,
            used: AtomicU64::new(0),
            tripped: AtomicBool::new(false),
            parent: None,
        })
    }

    /// Creates a child sub-budget capped at `limit` bytes that also debits `parent`.
    #[must_use]
    pub(crate) fn with_parent(limit: u64, parent: Arc<Self>) -> Arc<Self> {
        let clamped = limit.min(parent.limit);
        Arc::new(Self {
            limit: clamped,
            used: AtomicU64::new(0),
            tripped: AtomicBool::new(false),
            parent: Some(parent),
        })
    }

    /// Derives a shared budget pool from `heap`'s active shared pool or remaining headroom.
    #[must_use]
    pub(crate) fn from_heap(heap: &RtHeap) -> Option<Arc<Self>> {
        if let Some(existing) = heap.shared_budget.as_ref() {
            return Some(Arc::clone(existing));
        }
        heap.remaining_budget().map(|rem| Self::new(rem as u64))
    }

    /// Returns the configured byte ceiling of this pool.
    #[inline]
    #[must_use]
    pub(crate) const fn limit(&self) -> u64 {
        self.limit
    }

    /// Returns `true` if at least one `try_debit` failed against this pool.
    #[inline]
    #[must_use]
    pub(crate) fn tripped(&self) -> bool {
        self.tripped.load(Ordering::Acquire)
    }

    /// Marks this budget pool as tripped when a tighter local limit mirrors it.
    #[inline]
    pub(crate) fn mark_tripped(&self) {
        self.tripped.store(true, Ordering::Release);
    }

    /// Returns currently available byte headroom across this pool and its ancestors.
    #[must_use]
    pub(crate) fn remaining(&self) -> u64 {
        let own = self.limit.saturating_sub(self.used.load(Ordering::Acquire));
        match &self.parent {
            Some(p) => own.min(p.remaining()),
            None => own,
        }
    }

    /// Atomically debits `bytes` from this pool (and any ancestor), returning `false`
    /// and rolling back ancestor debits if `limit` would be exceeded.
    pub(crate) fn try_debit(&self, bytes: u64) -> bool {
        if bytes == 0 {
            return true;
        }
        if let Some(p) = &self.parent
            && !p.try_debit(bytes)
        {
            self.tripped.store(true, Ordering::Release);
            return false;
        }
        let mut cur = self.used.load(Ordering::Relaxed);
        loop {
            let Some(next) = cur.checked_add(bytes).filter(|&n| n <= self.limit) else {
                if let Some(p) = &self.parent {
                    p.credit(bytes);
                }
                self.tripped.store(true, Ordering::Release);
                return false;
            };
            match self
                .used
                .compare_exchange_weak(cur, next, Ordering::AcqRel, Ordering::Relaxed)
            {
                Ok(_) => return true,
                Err(actual) => cur = actual,
            }
        }
    }

    /// Atomically credits `bytes` back to this pool and any ancestor pool.
    pub(crate) fn credit(&self, bytes: u64) {
        if bytes == 0 {
            return;
        }
        let mut cur = self.used.load(Ordering::Relaxed);
        loop {
            let next = cur.saturating_sub(bytes);
            match self
                .used
                .compare_exchange_weak(cur, next, Ordering::AcqRel, Ordering::Relaxed)
            {
                Ok(_) => break,
                Err(actual) => cur = actual,
            }
        }
        if let Some(p) = &self.parent {
            p.credit(bytes);
        }
    }
}

/// RAII token preserving a byte reservation inside a [`SharedMemBudget`] while a
/// snapshotted cross-lane [`crate::cancel_group_clone::ClonedWord`] awaits join or
/// DAG postorder reclamation.
#[derive(Debug, Default)]
pub(crate) struct BudgetHold {
    budget: Option<Arc<SharedMemBudget>>,
    bytes: u64,
}

impl BudgetHold {
    /// Wraps `bytes` that are already debited in `budget` without re-debiting.
    #[inline]
    #[must_use]
    pub(crate) fn from_debited(budget: Option<Arc<SharedMemBudget>>, bytes: u64) -> Self {
        if bytes == 0 {
            return Self::default();
        }
        Self { budget, bytes }
    }
}

impl Drop for BudgetHold {
    fn drop(&mut self) {
        if let Some(sb) = self.budget.take() {
            sb.credit(self.bytes);
            self.bytes = 0;
        }
    }
}

impl RtHeap {
    /// Attaches a [`SharedMemBudget`] across parallel lane heaps, clamping
    /// `max_live_bytes` to the shared pool's limit.
    pub(crate) fn set_shared_budget(&mut self, shared: Arc<SharedMemBudget>) {
        let lim = shared.limit();
        self.max_live_bytes = Some(self.max_live_bytes.map_or(lim, |cur| cur.min(lim)));
        self.shared_budget = Some(shared);
    }

    /// Returns remaining byte headroom under `max_live_bytes` and any attached
    /// `SharedMemBudget`, or `None` when unbounded.
    #[must_use]
    pub fn remaining_budget(&self) -> Option<usize> {
        let live = self.current_live_bytes();
        let local_rem = self.max_live_bytes.map(|lim| lim.saturating_sub(live));
        let shared_rem = self.shared_budget.as_ref().map(|sb| sb.remaining());
        let eff = match (local_rem, shared_rem) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (Some(a), None) => Some(a),
            (None, Some(b)) => Some(b),
            (None, None) => None,
        };
        eff.map(|b| usize::try_from(b).unwrap_or(usize::MAX))
    }

    /// Checks whether a host-side temporary allocation of `bytes` fits within budget.
    pub fn check_budget(&self, bytes: usize) -> Result<(), RtError> {
        if let Some(rem) = self.remaining_budget()
            && bytes > rem
        {
            return Err(RtError::OutOfMemory { bytes });
        }
        Ok(())
    }

    #[inline]
    pub(crate) fn current_live_bytes(&self) -> u64 {
        self.stats
            .live_bytes
            .saturating_sub(self.atomic_freed_bytes.load(Ordering::Acquire))
    }

    /// Reserves `bytes` of host-side memory against `max_live_bytes` and any
    /// attached [`SharedMemBudget`].
    pub(crate) fn reserve_host_bytes(&mut self, bytes: usize) -> Result<(), RtError> {
        if bytes == 0 {
            return Ok(());
        }
        self.ensure_heap_id();
        let size_u64 = bytes as u64;
        let cur_live = self.budget_check_with_retire_relief(bytes)?;
        self.stats.live_bytes = self.stats.live_bytes.saturating_add(size_u64);
        self.stats.total_alloc_bytes = self.stats.total_alloc_bytes.saturating_add(size_u64);
        let new_live = cur_live.saturating_add(size_u64);
        if new_live > self.stats.peak_live_bytes {
            self.stats.peak_live_bytes = new_live;
        }
        Ok(())
    }

    /// Releases `bytes` previously reserved via [`Self::reserve_host_bytes`].
    pub(crate) fn release_host_bytes(&mut self, bytes: usize) {
        let size_u64 = bytes as u64;
        self.stats.live_bytes = self.stats.live_bytes.saturating_sub(size_u64);
        if let Some(sb) = &self.shared_budget {
            sb.credit(size_u64);
        }
    }

    /// Releases `word` from this lane heap while transferring its freed byte count
    /// atomically into a [`BudgetHold`] without any unguarded credit/re-debit window.
    pub(crate) fn hold_and_release_word(&mut self, word: Word) -> BudgetHold {
        let sb = self.shared_budget.take();
        let before = self.current_live_bytes();
        let _ = self.dec_rc_atomic_inner(word);
        let after = self.current_live_bytes();
        self.shared_budget = sb.clone();
        BudgetHold::from_debited(sb, before.saturating_sub(after))
    }

    /// Releases multiple words while transferring their combined freed byte count
    /// into a single [`BudgetHold`].
    pub(crate) fn hold_and_release_words(&mut self, words: Vec<Word>) -> BudgetHold {
        let sb = self.shared_budget.take();
        let before = self.current_live_bytes();
        for w in words {
            let _ = self.dec_rc_atomic_inner(w);
        }
        let after = self.current_live_bytes();
        self.shared_budget = sb.clone();
        BudgetHold::from_debited(sb, before.saturating_sub(after))
    }
}

#[cfg(test)]
#[path = "heap_budget_tests.rs"]
mod tests;

impl RtHeap {
    #[cold]
    #[inline(never)]
    pub(crate) fn inc_rc_slow(
        &mut self,
        ptr: std::ptr::NonNull<crate::heap::RcHeader>,
        raw: u64,
    ) -> Result<(), RtError> {
        if raw == crate::heap_atomic::RC_FRAME_IMMORTAL {
            return Ok(());
        }
        if crate::heap_atomic::rc_is_atomic(raw) {
            return self.inc_rc_atomic_ptr(ptr);
        }
        crate::heap_atomic::check_rc_live(raw, "incremented object with zero refcount")?;
        Err(RtError::RefCount {
            reason: "reference count overflowed u64::MAX",
        })
    }
}

#[cfg(test)]
mod fastpath_cov_tests {
    use super::*;
    use crate::heap::{ObjTag, RcHeader};

    #[test]
    fn fastpath_heap_budget_and_layout_errors() -> Result<(), RtError> {
        let shared = SharedMemBudget::new(4096);
        let mut lane = RtHeap::new();
        lane.set_shared_budget(Arc::clone(&shared));
        lane.set_retire_quantum(1);
        let a = lane.alloc_flat_i64(&[1, 2, 3, 4], 4)?;
        lane.dec_rc_inner(a)?;
        let atm = lane.alloc_flat_i64(&[5, 6], 2)?;
        lane.promote_rc_atomic_inner(atm)?;
        lane.dec_rc_atomic_inner(atm)?;
        let t1 = lane.alloc_tuple_inner(&[Word::int(0), Word::unit()])?;
        let t2 = lane.alloc_tuple_inner(&[Word::int(1), t1])?;
        lane.dec_rc_inner(t2)?;
        let mk_bad = || RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag: ObjTag::Tuple,
            aux: 0,
            flags: 0,
            len: 0,
            cap: u32::MAX,
            reserved: 0,
        };
        assert!(lane.alloc_raw(mk_bad()).is_err());
        assert!(
            lane.try_reuse_or_alloc(Word::unit(), mk_bad(), |_| {})
                .is_err()
        );
        drop(lane);
        assert_eq!(shared.remaining(), 4096);
        Ok(())
    }
}

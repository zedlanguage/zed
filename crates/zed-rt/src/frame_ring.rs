//! Guarded `k`-frame circular ring buffers and uniform `frames[-k]` / `frames[g]`
//! window storage backing generation loop retention modes (`design/03-04 §4.1–§4.6`).
//!
//! All code in this module and its submodules is 100% safe Rust layered over
//! [`RtHeap`]'s reference-counted primitives with strict RC conservation and
//! transactional OOM rollback (`live_objects() == 0` on clear/OOM).

use std::alloc::Layout;

use thiserror::Error;

use crate::heap::{RtError, RtHeap};
use crate::owned::OwnedWord;
use crate::word::Word;

mod release;

pub use crate::frame_ring_ops::FrameBank;
pub use release::{FrameBankReleaseError, FrameRingReleaseError};

const STACK_SLOT_FAST_CAP: usize = 8;

/// Physical retention strategy backing a [`FrameRing`] or one variable inside a [`FrameBank`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FrameRetention {
    /// Window `0`: overwrites the single live frame in place with `0` extra
    /// allocations per steady-state commit (`0` historical frames retained).
    InPlaceZero,
    /// Fixed circular buffer retaining the last `k >= 1` committed frames in `O(1)`.
    FixedRing(u32),
    /// Explicit `::frames with bound(n)` (`n >= 1`) retaining the last `n` frames
    /// while tracking `total_committed` and `window_start_gen`.
    BoundedHistory(u32),
    /// Growable full history bounded by [`RtHeap`] memory limits.
    FullHistory,
}

impl FrameRetention {
    /// Returns the finite retained frame capacity, or `None` for [`Self::FullHistory`].
    #[must_use]
    pub const fn window_cap(self) -> Option<usize> {
        match self {
            Self::InPlaceZero => Some(0),
            Self::FixedRing(k) | Self::BoundedHistory(k) => Some(k as usize),
            Self::FullHistory => None,
        }
    }
}

/// Errors returned by [`FrameRing`] and [`FrameBank`] operations.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum FrameRingError {
    /// Retention mode required a positive frame capacity (`>= 1`) but received `0`.
    #[error("invalid {mode} frame ring capacity {cap} (must be >= 1)")]
    InvalidCapacity {
        /// Retention mode label (`"FixedRing"` or `"BoundedHistory"`).
        mode: &'static str,
        /// Supplied invalid capacity.
        cap: u32,
    },
    /// Frame slot count did not match the ring's configured `slot_count`.
    #[error("frame slot count mismatch: expected {expected}, got {actual}")]
    SlotCountMismatch {
        /// Expected number of words per frame.
        expected: usize,
        /// Provided slice length.
        actual: usize,
    },
    /// Buffer byte size overflowed `usize`.
    #[error("frame ring buffer capacity overflowed usize")]
    CapacityOverflow,
    /// Safe scalar-only API received a heap-pointer [`Word`]; use [`OwnedWord`] instead.
    #[error("heap-pointer word requires OwnedWord API to uphold heap provenance")]
    HeapWordRequiresOwned,
    /// Value or ring belonged to a different [`RtHeap`] instance.
    #[error("frame ring heap ownership mismatch")]
    CrossHeapMismatch,
    /// Requested relative lookback, absolute generation, or slot index is out of bounds (`#outOfBounds`).
    #[error("frame access out of bounds ({reason})")]
    OutOfBounds {
        /// Human-readable reason for the bounds failure.
        reason: &'static str,
    },
    /// Underlying [`RtHeap`] allocation, memory-limit, or RC error.
    #[error("runtime heap error: {0}")]
    Rt(#[from] RtError),
}

/// Multi-slot generation frame ring buffer backing `InPlaceZero`, `FixedRing(k)`,
/// `BoundedHistory(n)`, and `FullHistory` with exact [`RtHeap`] RC conservation.
///
/// Every committed frame holds `slot_count` [`Word`]s (one per non-local
/// generation variable). Call [`Self::clear`] or [`Self::release_into`] to
/// release retained heap objects back to the owning [`RtHeap`].
#[derive(Debug)]
pub struct FrameRing {
    pub(crate) retention: FrameRetention,
    pub(crate) slot_count: usize,
    pub(crate) cap_frames: usize,
    pub(crate) heap_id: u64,
    /// Flat frame storage (`cap_frames * slot_count` for fixed/bounded rings,
    /// `slot_count` for `InPlaceZero`, growable for `FullHistory`).
    pub(crate) storage: Vec<Word>,
    /// Next ring write position in `0..cap_frames` for `FixedRing`/`BoundedHistory`.
    pub(crate) head: usize,
    /// Number of currently retained committed frames (`0` for `InPlaceZero`).
    pub(crate) retained: usize,
    /// Total committed steps (`sim::len`).
    pub(crate) total_committed: u64,
    /// Preloaded negative boundary sentinels stored in chronological order
    /// (`sentinels[len - d]` corresponds to frame `-d`, `1 <= d <= sentinel_count`).
    pub(crate) sentinels: Vec<Word>,
    pub(crate) sentinel_count: usize,
    /// Total host bytes currently reserved against the owning [`RtHeap`] budget
    /// (covering both `FullHistory` storage and preloaded `sentinels`).
    pub(crate) reserved_bytes: usize,
    /// Pre-reserved scratch buffer for wide (`> 8` slots) owned/ref pushes so
    /// steady-state commits perform zero heap allocations.
    pub(crate) scratch: Vec<Word>,
}

impl FrameRing {
    /// Creates an empty [`FrameRing`] for `retention` and `slot_count` words per frame.
    pub fn new(retention: FrameRetention, slot_count: usize) -> Result<Self, FrameRingError> {
        let cap_frames = match retention {
            FrameRetention::InPlaceZero => 0,
            FrameRetention::FixedRing(0) => {
                return Err(FrameRingError::InvalidCapacity {
                    mode: "FixedRing",
                    cap: 0,
                });
            }
            FrameRetention::BoundedHistory(0) => {
                return Err(FrameRingError::InvalidCapacity {
                    mode: "BoundedHistory",
                    cap: 0,
                });
            }
            FrameRetention::FixedRing(k) | FrameRetention::BoundedHistory(k) => k as usize,
            FrameRetention::FullHistory => 0,
        };
        let prealloc_frames = match retention {
            FrameRetention::InPlaceZero => 1,
            FrameRetention::FixedRing(_) | FrameRetention::BoundedHistory(_) => cap_frames,
            FrameRetention::FullHistory => 0,
        };
        let total_words = prealloc_frames
            .checked_mul(slot_count)
            .ok_or(FrameRingError::CapacityOverflow)?;
        let _ = Layout::array::<Word>(total_words).map_err(|_| FrameRingError::CapacityOverflow)?;
        let mut storage = Vec::new();
        storage
            .try_reserve_exact(total_words)
            .map_err(|_| FrameRingError::CapacityOverflow)?;
        storage.resize(total_words, Word::unit());
        let mut scratch = Vec::new();
        if slot_count > STACK_SLOT_FAST_CAP {
            let _ =
                Layout::array::<Word>(slot_count).map_err(|_| FrameRingError::CapacityOverflow)?;
            scratch
                .try_reserve_exact(slot_count)
                .map_err(|_| FrameRingError::CapacityOverflow)?;
        }
        Ok(Self {
            retention,
            slot_count,
            cap_frames,
            heap_id: 0,
            storage,
            head: 0,
            retained: 0,
            total_committed: 0,
            sentinels: Vec::new(),
            sentinel_count: 0,
            reserved_bytes: 0,
            scratch,
        })
    }

    /// Returns this ring's configured [`FrameRetention`] strategy.
    #[must_use]
    pub const fn retention(&self) -> FrameRetention {
        self.retention
    }

    /// Returns the number of [`Word`] slots per frame.
    #[must_use]
    pub const fn slot_count(&self) -> usize {
        self.slot_count
    }

    /// Returns the finite retained frame capacity, or `None` for [`FrameRetention::FullHistory`].
    #[must_use]
    pub const fn window_cap(&self) -> Option<usize> {
        self.retention.window_cap()
    }

    /// Returns the number of committed frames currently retained in the window.
    #[must_use]
    pub const fn retained_len(&self) -> usize {
        self.retained
    }

    /// Returns total committed steps (`sim::len`).
    #[must_use]
    pub const fn total_committed(&self) -> u64 {
        self.total_committed
    }

    /// Returns the earliest committed generation index still present in the retained window
    /// (`total_committed - retained_len`, equal to `dropped_count`).
    #[must_use]
    pub const fn window_start_gen(&self) -> u64 {
        self.total_committed.saturating_sub(self.retained as u64)
    }

    /// Returns the number of committed frames evicted from the retained window.
    #[must_use]
    pub const fn dropped_count(&self) -> u64 {
        self.window_start_gen()
    }

    /// Returns the number of preloaded negative boundary sentinel frames.
    #[must_use]
    pub const fn sentinel_count(&self) -> usize {
        self.sentinel_count
    }

    /// Commits one frame of owned values into the ring, retaining all heap words
    /// and evicting/releasing the oldest frame when at capacity.
    ///
    /// On error (slot mismatch, cross-heap mismatch, or OOM), the ring and heap
    /// remain unmodified with zero leaked references. Performs zero steady-state
    /// allocations across all slot counts (`<= 8` stack fast path, `> 8` reusable scratch).
    pub fn push_frame(
        &mut self,
        heap: &mut RtHeap,
        slots: &[OwnedWord],
    ) -> Result<(), FrameRingError> {
        self.check_slot_len(slots.len())?;
        self.with_checked_slots(heap, slots.iter(), Self::push_validated_words)
    }

    /// Commits one frame from borrowed [`OwnedWord`] references (`&[&OwnedWord]`,
    /// matching [`RtHeap::alloc_tuple_owned`]) without moving caller handles.
    ///
    /// Uses the zero-allocation stack fast path for `<= 8` slots and the reusable
    /// scratch buffer for wider frames.
    pub fn push_owned_refs(
        &mut self,
        heap: &mut RtHeap,
        slots: &[&OwnedWord],
    ) -> Result<(), FrameRingError> {
        self.check_slot_len(slots.len())?;
        self.with_checked_slots(heap, slots.iter().copied(), Self::push_validated_words)
    }

    /// Commits one frame of immediate scalar [`Word`]s with zero heap allocation
    /// in steady state for `InPlaceZero`, `FixedRing`, and `BoundedHistory`.
    ///
    /// Rejects any heap-pointer [`Word`] with [`FrameRingError::HeapWordRequiresOwned`].
    pub fn push_scalars(
        &mut self,
        heap: &mut RtHeap,
        slots: &[Word],
    ) -> Result<(), FrameRingError> {
        self.check_slot_len(slots.len())?;
        for &w in slots {
            if w.is_heap_ptr() {
                return Err(FrameRingError::HeapWordRequiresOwned);
            }
        }
        self.push_validated_words(heap, slots)
    }

    /// Preloads one negative boundary sentinel frame (`frames[-d]`) in chronological
    /// order (earliest negative index first, ending at `frames[-1]`) before step `0`.
    pub fn push_sentinel(
        &mut self,
        heap: &mut RtHeap,
        slots: &[OwnedWord],
    ) -> Result<(), FrameRingError> {
        self.check_slot_len(slots.len())?;
        self.with_checked_slots(heap, slots.iter(), Self::push_validated_sentinel)
    }

    fn with_checked_slots<'a, I, F>(
        &mut self,
        heap: &mut RtHeap,
        iter: I,
        commit: F,
    ) -> Result<(), FrameRingError>
    where
        I: ExactSizeIterator<Item = &'a OwnedWord>,
        F: FnOnce(&mut Self, &mut RtHeap, &[Word]) -> Result<(), FrameRingError>,
    {
        let len = iter.len();
        if len <= STACK_SLOT_FAST_CAP {
            let mut raw = [Word::unit(); STACK_SLOT_FAST_CAP];
            for (i, item) in iter.enumerate() {
                raw[i] = self.check_owned_for_ring(heap, item)?;
            }
            return commit(self, heap, &raw[..len]);
        }
        let mut scratch = std::mem::take(&mut self.scratch);
        scratch.clear();
        let res = (|| {
            for item in iter {
                scratch.push(self.check_owned_for_ring(heap, item)?);
            }
            commit(self, heap, &scratch)
        })();
        scratch.clear();
        self.scratch = scratch;
        res
    }

    /// Preloads one scalar-only negative boundary sentinel frame before step `0`.
    pub fn push_sentinel_scalars(
        &mut self,
        heap: &mut RtHeap,
        slots: &[Word],
    ) -> Result<(), FrameRingError> {
        self.check_slot_len(slots.len())?;
        for &w in slots {
            if w.is_heap_ptr() {
                return Err(FrameRingError::HeapWordRequiresOwned);
            }
        }
        self.push_validated_sentinel(heap, slots)
    }

    pub(crate) fn push_raw_words(
        &mut self,
        heap: &mut RtHeap,
        slots: &[Word],
    ) -> Result<(), FrameRingError> {
        self.check_slot_len(slots.len())?;
        for &w in slots {
            if w.is_heap_ptr() {
                heap.header_inner(w)?;
                self.check_word_heap_id(heap, w)?;
            }
        }
        self.push_validated_words(heap, slots)
    }

    pub(crate) fn push_raw_sentinel(
        &mut self,
        heap: &mut RtHeap,
        slots: &[Word],
    ) -> Result<(), FrameRingError> {
        self.check_slot_len(slots.len())?;
        for &w in slots {
            if w.is_heap_ptr() {
                heap.header_inner(w)?;
                self.check_word_heap_id(heap, w)?;
            }
        }
        self.push_validated_sentinel(heap, slots)
    }

    pub(crate) fn check_slot_len(&self, actual: usize) -> Result<(), FrameRingError> {
        if actual != self.slot_count {
            return Err(FrameRingError::SlotCountMismatch {
                expected: self.slot_count,
                actual,
            });
        }
        Ok(())
    }

    pub(crate) fn check_ring_heap(&self, heap: &RtHeap) -> Result<(), FrameRingError> {
        if self.heap_id != 0 && heap.heap_id() != self.heap_id {
            return Err(FrameRingError::CrossHeapMismatch);
        }
        Ok(())
    }

    pub(crate) fn check_owned_for_ring(
        &self,
        heap: &RtHeap,
        item: &OwnedWord,
    ) -> Result<Word, FrameRingError> {
        let w = heap.check_owned(item)?;
        self.check_word_heap_id(heap, w)?;
        Ok(w)
    }

    pub(crate) fn check_word_heap_id(
        &self,
        heap: &RtHeap,
        word: Word,
    ) -> Result<(), FrameRingError> {
        if word.is_heap_ptr() {
            let hid = heap.heap_id();
            if hid == 0 || (self.heap_id != 0 && self.heap_id != hid) {
                return Err(FrameRingError::CrossHeapMismatch);
            }
        }
        Ok(())
    }

    #[must_use]
    pub(crate) fn phys_index_for_rel(&self, rel_k: usize) -> usize {
        (self.head + self.cap_frames - rel_k) % self.cap_frames
    }
}

pub(crate) fn retain_slice_atomic(heap: &mut RtHeap, words: &[Word]) -> Result<(), FrameRingError> {
    for (idx, &w) in words.iter().enumerate() {
        if let Err(err) = heap.inc_rc_inner(w) {
            for &prev in &words[..idx] {
                heap.release_live(prev);
            }
            return Err(FrameRingError::Rt(err));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{FrameRetention, FrameRing};
    use crate::heap::RtHeap;

    #[test]
    fn push_raw_frame_and_sentinel_with_heap_word_and_ref_lookup() {
        let mut h = RtHeap::new();
        let b1 = h
            .alloc_bytes_owned(b"frame-ring-raw-heap-0123456789")
            .unwrap();
        let b2 = h
            .alloc_bytes_owned(b"frame-ring-raw-sent-0123456789")
            .unwrap();
        let mut r = FrameRing::new(FrameRetention::FixedRing(2), 1).unwrap();
        r.push_raw_words(&mut h, &[b1.as_raw_word()]).unwrap();
        r.push_raw_sentinel(&mut h, &[b2.as_raw_word()]).unwrap();
        assert!(r.get_relative_ref(&h, 1, 0).unwrap().word.is_heap_ptr());
        let mut z = FrameRing::new(FrameRetention::InPlaceZero, 1).unwrap();
        z.push_scalars(&mut h, &[crate::Word::int(42)]).unwrap();
        assert!(z.get_relative_slot(1, 0).is_err());
        assert!(r.get_relative_slot(0, 0).is_err());
        assert!(r.get_relative_slot(99, 0).is_err());
        let mut fh = FrameRing::new(FrameRetention::FullHistory, 1).unwrap();
        fh.push_scalars(&mut h, &[crate::Word::int(7)]).unwrap();
        assert!(fh.get_relative_slot(99, 0).is_err());
        assert_eq!(fh.get_relative_slot(1, 0).unwrap(), crate::Word::int(7));
        fh.release_into(&mut h).unwrap();
        z.release_into(&mut h).unwrap();
        let dead = h
            .alloc_bytes_owned(b"freed-word-for-rollback-0123456789")
            .unwrap();
        let stale = dead.as_raw_word();
        h.release(dead).unwrap();
        assert!(super::retain_slice_atomic(&mut h, &[b1.as_raw_word(), stale]).is_err());
        let mut bank = super::FrameBank::new(&[FrameRetention::FixedRing(2)]).unwrap();
        bank.push_step_raw_words(&mut h, &[b1.as_raw_word()])
            .unwrap();
        bank.release_into(&mut h).unwrap();
        let mut bank2 =
            super::FrameBank::new(&[FrameRetention::FixedRing(2), FrameRetention::FixedRing(2)])
                .unwrap();
        assert!(
            bank2
                .push_step_raw_words(&mut h, &[b1.as_raw_word(), stale])
                .is_err()
        );
        bank2.release_into(&mut h).unwrap();
        r.release_into(&mut h).unwrap();
        h.release(b2).unwrap();
        h.release(b1).unwrap();
        assert_eq!(h.live_objects(), 0);
    }
}

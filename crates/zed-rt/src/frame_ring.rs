//! Guarded `k`-frame circular ring buffers and uniform `frames[-k]` / `frames[g]`
//! window storage backing generation loop retention modes (`design/03-04 §4.1–§4.6`).
//!
//! All code in this module and its submodules is 100% safe Rust layered over
//! [`RtHeap`]'s reference-counted primitives with strict RC conservation and
//! transactional OOM rollback (`live_objects() == 0` on clear/OOM).

use std::mem::size_of;

use thiserror::Error;

use crate::heap::{RtError, RtHeap};
use crate::owned::OwnedWord;
use crate::word::Word;

pub use crate::frame_ring_ops::FrameBank;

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
            .filter(|&w| w.checked_mul(size_of::<Word>()).is_some())
            .ok_or(FrameRingError::CapacityOverflow)?;
        Ok(Self {
            retention,
            slot_count,
            cap_frames,
            heap_id: 0,
            storage: vec![Word::unit(); total_words],
            head: 0,
            retained: 0,
            total_committed: 0,
            sentinels: Vec::new(),
            sentinel_count: 0,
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
    /// remain unmodified with zero leaked references.
    pub fn push_frame(
        &mut self,
        heap: &mut RtHeap,
        slots: &[OwnedWord],
    ) -> Result<(), FrameRingError> {
        self.check_slot_len(slots.len())?;
        let mut raw = [Word::unit(); 8];
        if slots.len() <= raw.len() {
            for (i, item) in slots.iter().enumerate() {
                raw[i] = self.check_owned_for_ring(heap, item)?;
            }
            self.push_validated_words(heap, &raw[..slots.len()])
        } else {
            let mut buf = Vec::with_capacity(slots.len());
            for item in slots {
                buf.push(self.check_owned_for_ring(heap, item)?);
            }
            self.push_validated_words(heap, &buf)
        }
    }

    /// Commits one frame from borrowed [`OwnedWord`] references (`&[&OwnedWord]`,
    /// matching [`RtHeap::alloc_tuple_owned`]) without moving caller handles.
    pub fn push_owned_refs(
        &mut self,
        heap: &mut RtHeap,
        slots: &[&OwnedWord],
    ) -> Result<(), FrameRingError> {
        self.check_slot_len(slots.len())?;
        let mut raw = Vec::with_capacity(slots.len());
        for &item in slots {
            raw.push(self.check_owned_for_ring(heap, item)?);
        }
        self.push_validated_words(heap, &raw)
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
        let mut raw = Vec::with_capacity(slots.len());
        for item in slots {
            raw.push(self.check_owned_for_ring(heap, item)?);
        }
        self.push_validated_sentinel(heap, &raw)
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

    /// Releases every heap word retained by committed frames, live `InPlaceZero`
    /// storage, and negative sentinels, resetting the ring to empty.
    pub fn clear(&mut self, heap: &mut RtHeap) -> Result<(), FrameRingError> {
        self.check_ring_heap(heap)?;
        match self.retention {
            FrameRetention::InPlaceZero => {
                if self.total_committed > 0 {
                    for slot in &mut self.storage {
                        let old = *slot;
                        *slot = Word::unit();
                        heap.release_live(old);
                    }
                }
            }
            FrameRetention::FixedRing(_) | FrameRetention::BoundedHistory(_) => {
                for i in 0..self.retained {
                    let phys = self.phys_index_for_rel(i + 1);
                    let base = phys * self.slot_count;
                    for slot in &mut self.storage[base..base + self.slot_count] {
                        let old = *slot;
                        *slot = Word::unit();
                        heap.release_live(old);
                    }
                }
            }
            FrameRetention::FullHistory => {
                for w in self.storage.drain(..) {
                    heap.release_live(w);
                }
            }
        }
        for w in self.sentinels.drain(..) {
            heap.release_live(w);
        }
        self.head = 0;
        self.retained = 0;
        self.total_committed = 0;
        self.sentinel_count = 0;
        Ok(())
    }

    /// Consumes this ring and releases all retained heap objects into `heap`.
    pub fn release_into(mut self, heap: &mut RtHeap) -> Result<(), FrameRingError> {
        self.clear(heap)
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

    pub(crate) fn check_full_history_budget(&self, heap: &RtHeap) -> Result<(), FrameRingError> {
        if self.retention != FrameRetention::FullHistory || self.slot_count == 0 {
            return Ok(());
        }
        let next_bytes = self
            .retained
            .saturating_add(1)
            .saturating_mul(self.slot_count)
            .saturating_mul(size_of::<Word>());
        heap.check_budget(next_bytes)?;
        Ok(())
    }

    pub(crate) fn push_validated_words(
        &mut self,
        heap: &mut RtHeap,
        words: &[Word],
    ) -> Result<(), FrameRingError> {
        self.check_ring_heap(heap)?;
        self.check_full_history_budget(heap)?;
        retain_slice_atomic(heap, words)?;
        self.commit_retained_words(heap, words);
        Ok(())
    }

    pub(crate) fn commit_retained_words(&mut self, heap: &mut RtHeap, words: &[Word]) {
        self.record_heap_id(heap, words);
        match self.retention {
            FrameRetention::InPlaceZero => {
                let had_live = self.total_committed > 0;
                for (dst, &new_w) in self.storage.iter_mut().zip(words.iter()) {
                    let old_w = *dst;
                    *dst = new_w;
                    if had_live {
                        heap.release_live(old_w);
                    }
                }
                self.total_committed = self.total_committed.saturating_add(1);
            }
            FrameRetention::FixedRing(_) | FrameRetention::BoundedHistory(_) => {
                let phys = self.head;
                let base = phys * self.slot_count;
                let evicting = self.retained == self.cap_frames;
                for (dst, &new_w) in self.storage[base..base + self.slot_count]
                    .iter_mut()
                    .zip(words.iter())
                {
                    let old_w = *dst;
                    *dst = new_w;
                    if evicting {
                        heap.release_live(old_w);
                    }
                }
                self.head = (self.head + 1) % self.cap_frames;
                if !evicting {
                    self.retained += 1;
                }
                self.total_committed = self.total_committed.saturating_add(1);
            }
            FrameRetention::FullHistory => {
                self.storage.extend_from_slice(words);
                self.retained += 1;
                self.total_committed = self.total_committed.saturating_add(1);
            }
        }
    }

    fn push_validated_sentinel(
        &mut self,
        heap: &mut RtHeap,
        words: &[Word],
    ) -> Result<(), FrameRingError> {
        self.check_ring_heap(heap)?;
        let next_bytes = self
            .sentinels
            .len()
            .saturating_add(self.slot_count)
            .saturating_mul(size_of::<Word>());
        heap.check_budget(next_bytes)?;
        retain_slice_atomic(heap, words)?;
        self.record_heap_id(heap, words);
        self.sentinels.extend_from_slice(words);
        self.sentinel_count += 1;
        Ok(())
    }

    fn record_heap_id(&mut self, heap: &RtHeap, words: &[Word]) {
        if self.heap_id == 0 && words.iter().any(|w| w.is_heap_ptr()) {
            self.heap_id = heap.heap_id();
        }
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

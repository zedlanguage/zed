//! Recoverable consuming-release errors and unified host-byte budget
//! commit/clear helpers for [`FrameRing`] and [`FrameBank`].

use std::fmt;
use std::mem::size_of;

use crate::frame_ring::{
    FrameBank, FrameRetention, FrameRing, FrameRingError, retain_slice_atomic,
};
use crate::heap::RtHeap;
use crate::word::Word;

/// Failure returned by [`FrameRing::release_into`] that preserves the unmodified
/// [`FrameRing`] so callers can recover and release it on its true owning [`RtHeap`].
#[derive(Debug)]
pub struct FrameRingReleaseError {
    /// Unmodified ring returned back to the caller.
    pub ring: Box<FrameRing>,
    /// Underlying release error (such as [`FrameRingError::CrossHeapMismatch`]).
    pub error: FrameRingError,
}

impl FrameRingReleaseError {
    /// Splits this error into the recovered [`FrameRing`] and underlying [`FrameRingError`].
    #[must_use]
    pub fn into_parts(self) -> (FrameRing, FrameRingError) {
        (*self.ring, self.error)
    }
}

impl fmt::Display for FrameRingReleaseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.error, f)
    }
}

impl std::error::Error for FrameRingReleaseError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(&self.error)
    }
}

/// Failure returned by [`FrameBank::release_into`] that preserves the unmodified
/// [`FrameBank`] so callers can recover and release it on its true owning [`RtHeap`].
#[derive(Debug)]
pub struct FrameBankReleaseError {
    /// Unmodified bank returned back to the caller.
    pub bank: FrameBank,
    /// Underlying release error (such as [`FrameRingError::CrossHeapMismatch`]).
    pub error: FrameRingError,
}

impl FrameBankReleaseError {
    /// Splits this error into the recovered [`FrameBank`] and underlying [`FrameRingError`].
    #[must_use]
    pub fn into_parts(self) -> (FrameBank, FrameRingError) {
        (self.bank, self.error)
    }
}

impl fmt::Display for FrameBankReleaseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.error, f)
    }
}

impl std::error::Error for FrameBankReleaseError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(&self.error)
    }
}

impl FrameRing {
    /// Releases every heap word retained by committed frames, live `InPlaceZero`
    /// storage, and negative sentinels, crediting reserved host bytes back to
    /// `heap` and resetting the ring to empty.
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
        if self.reserved_bytes > 0 {
            heap.release_host_bytes(self.reserved_bytes);
            self.reserved_bytes = 0;
        }
        self.heap_id = 0;
        self.head = 0;
        self.retained = 0;
        self.total_committed = 0;
        self.sentinel_count = 0;
        Ok(())
    }

    /// Consumes this ring and releases all retained heap objects and reserved
    /// host bytes into `heap`. On error (such as [`FrameRingError::CrossHeapMismatch`]),
    /// returns the unmodified ring inside [`FrameRingReleaseError`] so the caller can
    /// recover and release it on its true owning heap.
    pub fn release_into(mut self, heap: &mut RtHeap) -> Result<(), FrameRingReleaseError> {
        match self.clear(heap) {
            Ok(()) => Ok(()),
            Err(error) => Err(FrameRingReleaseError {
                ring: Box::new(self),
                error,
            }),
        }
    }

    pub(crate) fn full_history_frame_bytes(&self) -> Result<usize, FrameRingError> {
        if self.retention != FrameRetention::FullHistory || self.slot_count == 0 {
            return Ok(0);
        }
        self.slot_count
            .checked_mul(size_of::<Word>())
            .ok_or(FrameRingError::CapacityOverflow)
    }

    fn reserve_and_retain(
        &mut self,
        heap: &mut RtHeap,
        words: &[Word],
        delta: usize,
        grow_storage: bool,
    ) -> Result<(), FrameRingError> {
        heap.reserve_host_bytes(delta)?;
        let vec_ok = if grow_storage {
            self.storage.try_reserve(words.len()).is_ok()
        } else {
            self.sentinels.try_reserve(words.len()).is_ok()
        };
        if !vec_ok {
            heap.release_host_bytes(delta);
            return Err(FrameRingError::CapacityOverflow);
        }
        if let Err(err) = retain_slice_atomic(heap, words) {
            heap.release_host_bytes(delta);
            return Err(err);
        }
        self.reserved_bytes = self.reserved_bytes.saturating_add(delta);
        if self.heap_id == 0 && delta > 0 {
            self.heap_id = heap.heap_id();
        }
        Ok(())
    }

    pub(crate) fn push_validated_words(
        &mut self,
        heap: &mut RtHeap,
        words: &[Word],
    ) -> Result<(), FrameRingError> {
        self.check_ring_heap(heap)?;
        let delta = self.full_history_frame_bytes()?;
        if self.retention == FrameRetention::FullHistory {
            self.reserve_and_retain(heap, words, delta, true)?;
        } else {
            retain_slice_atomic(heap, words)?;
        }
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

    pub(crate) fn push_validated_sentinel(
        &mut self,
        heap: &mut RtHeap,
        words: &[Word],
    ) -> Result<(), FrameRingError> {
        self.check_ring_heap(heap)?;
        let delta = self
            .slot_count
            .checked_mul(size_of::<Word>())
            .ok_or(FrameRingError::CapacityOverflow)?;
        self.reserve_and_retain(heap, words, delta, false)?;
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
}

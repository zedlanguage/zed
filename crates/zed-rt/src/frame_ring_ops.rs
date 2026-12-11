//! Uniform relative/absolute window indexing, ordered heap-array snapshots with
//! transactional OOM rollback, and multi-variable independent-retention
//! [`FrameBank`] operations backing [`crate::frame_ring`].

use std::marker::PhantomData;

use crate::frame_ring::{
    FrameBankReleaseError, FrameRetention, FrameRing, FrameRingError, retain_slice_atomic,
};
use crate::heap::RtHeap;
use crate::owned::{OwnedWord, WordRef};
use crate::word::{Word, builtin_atom};

impl FrameRing {
    /// Returns the raw [`Word`] slice for relative lookback `frames[-k]` (`1 <= k <= retained_len`).
    ///
    /// Returns [`FrameRingError::OutOfBounds`] whenever `k == 0`, `k > retained_len()`,
    /// or `k > window_cap()`.
    pub fn get_relative_frame(&self, k: u64) -> Result<&[Word], FrameRingError> {
        let idx = self.resolve_relative_base(k)?;
        Ok(&self.storage[idx..idx + self.slot_count])
    }

    /// Returns slot `slot` of relative lookback `frames[-k]` in `O(1)`.
    pub fn get_relative_slot(&self, k: u64, slot: usize) -> Result<Word, FrameRingError> {
        let frame = self.get_relative_frame(k)?;
        frame.get(slot).copied().ok_or(FrameRingError::OutOfBounds {
            reason: "frame slot index out of bounds",
        })
    }

    /// Returns a lifetime-bound [`WordRef`] for `frames[-k]` slot `slot`.
    pub fn get_relative_ref<'a>(
        &'a self,
        heap: &'a RtHeap,
        k: u64,
        slot: usize,
    ) -> Result<WordRef<'a>, FrameRingError> {
        self.check_ring_heap(heap)?;
        let w = self.get_relative_slot(k, slot)?;
        Ok(self.make_word_ref(heap, w))
    }

    /// Retains and returns an independent [`OwnedWord`] for `frames[-k]` slot `slot`.
    pub fn get_relative_owned(
        &self,
        heap: &mut RtHeap,
        k: u64,
        slot: usize,
    ) -> Result<OwnedWord, FrameRingError> {
        self.check_ring_heap(heap)?;
        let w = self.get_relative_slot(k, slot)?;
        retain_and_wrap(heap, w)
    }

    /// Returns `frames[-k]` slot `slot` or `#outOfBounds` bare atom when out of window.
    #[must_use]
    pub fn get_relative_or_oob(&self, k: u64, slot: usize) -> Word {
        self.get_relative_slot(k, slot)
            .unwrap_or_else(|_| Word::atom(builtin_atom::OUT_OF_BOUNDS))
    }

    /// Returns the raw [`Word`] slice for absolute generation `frames[gen_idx]`.
    ///
    /// Returns [`FrameRingError::OutOfBounds`] whenever `gen_idx < window_start_gen()`
    /// or `gen_idx >= total_committed()`.
    pub fn get_abs_frame(&self, gen_idx: u64) -> Result<&[Word], FrameRingError> {
        if gen_idx < self.window_start_gen() || gen_idx >= self.total_committed {
            return Err(FrameRingError::OutOfBounds {
                reason: "absolute generation index outside retained window",
            });
        }
        let rel_k = self.total_committed - gen_idx;
        self.get_relative_frame(rel_k)
    }

    /// Returns slot `slot` of absolute generation `frames[gen_idx]` in `O(1)`.
    pub fn get_abs_slot(&self, gen_idx: u64, slot: usize) -> Result<Word, FrameRingError> {
        let frame = self.get_abs_frame(gen_idx)?;
        frame.get(slot).copied().ok_or(FrameRingError::OutOfBounds {
            reason: "frame slot index out of bounds",
        })
    }

    /// Returns a lifetime-bound [`WordRef`] for `frames[gen_idx]` slot `slot`.
    pub fn get_abs_ref<'a>(
        &'a self,
        heap: &'a RtHeap,
        gen_idx: u64,
        slot: usize,
    ) -> Result<WordRef<'a>, FrameRingError> {
        self.check_ring_heap(heap)?;
        let w = self.get_abs_slot(gen_idx, slot)?;
        Ok(self.make_word_ref(heap, w))
    }

    /// Retains and returns an independent [`OwnedWord`] for `frames[gen_idx]` slot `slot`.
    pub fn get_abs_owned(
        &self,
        heap: &mut RtHeap,
        gen_idx: u64,
        slot: usize,
    ) -> Result<OwnedWord, FrameRingError> {
        self.check_ring_heap(heap)?;
        let w = self.get_abs_slot(gen_idx, slot)?;
        retain_and_wrap(heap, w)
    }

    /// Returns `frames[gen_idx]` slot `slot` or `#outOfBounds` bare atom when out of window.
    #[must_use]
    pub fn get_abs_or_oob(&self, gen_idx: u64, slot: usize) -> Word {
        self.get_abs_slot(gen_idx, slot)
            .unwrap_or_else(|_| Word::atom(builtin_atom::OUT_OF_BOUNDS))
    }

    /// Looks up distance `k >= 1` backwards from the current step, falling back to
    /// preloaded negative boundary sentinels `frames[-(k - total_committed)]` when
    /// `k > total_committed`.
    pub fn get_lookback_with_sentinels(&self, k: u64) -> Result<&[Word], FrameRingError> {
        if k == 0 {
            return Err(FrameRingError::OutOfBounds {
                reason: "lookback distance must be >= 1",
            });
        }
        if k <= self.total_committed {
            return self.get_relative_frame(k);
        }
        let neg_dist = k - self.total_committed;
        if neg_dist == 0 || neg_dist > self.sentinel_count as u64 {
            return Err(FrameRingError::OutOfBounds {
                reason: "lookback exceeds preloaded negative sentinels",
            });
        }
        let neg_usize = usize::try_from(neg_dist).unwrap_or(self.sentinel_count);
        let s_idx = self.sentinel_count - neg_usize;
        let base = s_idx * self.slot_count;
        Ok(&self.sentinels[base..base + self.slot_count])
    }

    /// Returns the most recently committed live frame (supporting [`FrameRetention::InPlaceZero`]
    /// as well as all historical modes), or [`FrameRingError::OutOfBounds`] when `total_committed == 0`.
    pub fn latest_frame(&self) -> Result<&[Word], FrameRingError> {
        if self.total_committed == 0 {
            return Err(FrameRingError::OutOfBounds {
                reason: "no committed frame available",
            });
        }
        match self.retention {
            FrameRetention::InPlaceZero => Ok(&self.storage[..self.slot_count]),
            _ => self.get_relative_frame(1),
        }
    }

    /// Returns slot `slot` of the most recently committed live frame.
    pub fn latest_slot(&self, slot: usize) -> Result<Word, FrameRingError> {
        let frame = self.latest_frame()?;
        frame.get(slot).copied().ok_or(FrameRingError::OutOfBounds {
            reason: "latest frame slot index out of bounds",
        })
    }

    /// Retains and returns an independent [`OwnedWord`] for slot `slot` of the latest live frame.
    pub fn latest_owned(
        &self,
        heap: &mut RtHeap,
        slot: usize,
    ) -> Result<OwnedWord, FrameRingError> {
        self.check_ring_heap(heap)?;
        let w = self.latest_slot(slot)?;
        retain_and_wrap(heap, w)
    }

    /// Materializes all currently retained committed frames in chronological order
    /// (`window_start_gen..total_committed`) as a heap `ObjTag::Array` of `ObjTag::Tuple`s.
    ///
    /// Guarantees full OOM rollback with zero leaked heap objects.
    pub fn snapshot_array(&self, heap: &mut RtHeap) -> Result<OwnedWord, FrameRingError> {
        self.slice_last_k(heap, self.retained)
    }

    /// Materializes the last `min(k, retained_len)` committed frames in chronological
    /// order as a heap `ObjTag::Array` of `ObjTag::Tuple`s, with full OOM rollback.
    pub fn slice_last_k(&self, heap: &mut RtHeap, k: usize) -> Result<OwnedWord, FrameRingError> {
        self.check_ring_heap(heap)?;
        let count = k.min(self.retained);
        if count == 0 {
            let empty = heap.alloc_array_inner(&[])?;
            return Ok(wrap_word(heap, empty));
        }
        let mut frame_tuples = Vec::with_capacity(count);
        for offset in (1..=count).rev() {
            let words = self.retained_frame_slice(offset);
            match heap.alloc_tuple_inner(words) {
                Ok(tup) => frame_tuples.push(tup),
                Err(err) => {
                    for prev in frame_tuples {
                        heap.release_live(prev);
                    }
                    return Err(FrameRingError::Rt(err));
                }
            }
        }
        let arr_res = heap.alloc_array_inner(&frame_tuples);
        for tup in frame_tuples {
            heap.release_live(tup);
        }
        let arr = arr_res?;
        Ok(wrap_word(heap, arr))
    }

    fn resolve_relative_base(&self, k: u64) -> Result<usize, FrameRingError> {
        if k == 0 {
            return Err(FrameRingError::OutOfBounds {
                reason: "relative lookback distance must be >= 1",
            });
        }
        let frame_idx = match self.retention {
            FrameRetention::InPlaceZero => {
                return Err(FrameRingError::OutOfBounds {
                    reason: "InPlaceZero retains zero historical frames",
                });
            }
            FrameRetention::FixedRing(cap) | FrameRetention::BoundedHistory(cap) => {
                if k > u64::from(cap) || k > self.retained as u64 {
                    return Err(FrameRingError::OutOfBounds {
                        reason: "relative lookback exceeds retained ring window",
                    });
                }
                self.phys_index_for_rel(usize::try_from(k).unwrap_or(0))
            }
            FrameRetention::FullHistory => {
                if k > self.retained as u64 {
                    return Err(FrameRingError::OutOfBounds {
                        reason: "relative lookback exceeds committed history",
                    });
                }
                self.retained - usize::try_from(k).unwrap_or(0)
            }
        };
        Ok(frame_idx * self.slot_count)
    }

    fn retained_frame_slice(&self, rel_k: usize) -> &[Word] {
        let frame_idx = match self.retention {
            FrameRetention::FixedRing(_) | FrameRetention::BoundedHistory(_) => {
                self.phys_index_for_rel(rel_k)
            }
            FrameRetention::FullHistory => self.retained - rel_k,
            FrameRetention::InPlaceZero => 0,
        };
        let base = frame_idx * self.slot_count;
        &self.storage[base..base + self.slot_count]
    }

    fn make_word_ref<'a>(&self, heap: &'a RtHeap, word: Word) -> WordRef<'a> {
        WordRef {
            word,
            heap_id: if word.is_heap_ptr() {
                heap.heap_id()
            } else {
                0
            },
            _heap: PhantomData,
        }
    }
}

/// Multi-variable generation frame store where each variable maintains its own
/// independent [`FrameRetention`] window (`design/03-04 §4.6`).
#[derive(Debug)]
pub struct FrameBank {
    vars: Vec<FrameRing>,
}

impl FrameBank {
    /// Creates a [`FrameBank`] with one independent 1-slot [`FrameRing`] per retention entry.
    pub fn new(retentions: &[FrameRetention]) -> Result<Self, FrameRingError> {
        let mut vars = Vec::with_capacity(retentions.len());
        for &ret in retentions {
            vars.push(FrameRing::new(ret, 1)?);
        }
        Ok(Self { vars })
    }

    /// Returns the number of tracked generation variables.
    #[must_use]
    pub fn var_count(&self) -> usize {
        self.vars.len()
    }

    /// Borrows the underlying [`FrameRing`] for variable `var_idx`.
    pub fn var_ring(&self, var_idx: usize) -> Result<&FrameRing, FrameRingError> {
        self.vars.get(var_idx).ok_or(FrameRingError::OutOfBounds {
            reason: "variable index out of bounds",
        })
    }

    /// Commits one step atomically across all variables (validating every variable's
    /// heap provenance and reserving unified `FullHistory` budget before mutating any ring).
    pub fn push_step(
        &mut self,
        heap: &mut RtHeap,
        values: &[OwnedWord],
    ) -> Result<(), FrameRingError> {
        if values.len() != self.vars.len() {
            return Err(FrameRingError::SlotCountMismatch {
                expected: self.vars.len(),
                actual: values.len(),
            });
        }
        let mut raw = Vec::with_capacity(values.len());
        for (ring, val) in self.vars.iter().zip(values.iter()) {
            ring.check_ring_heap(heap)?;
            raw.push(ring.check_owned_for_ring(heap, val)?);
        }
        let total_delta = self.reserve_combined_full_history_budget(heap)?;
        if let Err(err) = retain_slice_atomic(heap, &raw) {
            heap.release_host_bytes(total_delta);
            return Err(err);
        }
        self.commit_bank_words(heap, &raw);
        Ok(())
    }

    /// Commits one scalar-only step across all variables with zero steady-state allocations
    /// for fixed/bounded/in-place variables.
    pub fn push_step_scalars(
        &mut self,
        heap: &mut RtHeap,
        values: &[Word],
    ) -> Result<(), FrameRingError> {
        if values.len() != self.vars.len() {
            return Err(FrameRingError::SlotCountMismatch {
                expected: self.vars.len(),
                actual: values.len(),
            });
        }
        for (ring, &w) in self.vars.iter().zip(values.iter()) {
            ring.check_ring_heap(heap)?;
            if w.is_heap_ptr() {
                return Err(FrameRingError::HeapWordRequiresOwned);
            }
        }
        let _ = self.reserve_combined_full_history_budget(heap)?;
        self.commit_bank_words(heap, values);
        Ok(())
    }

    pub(crate) fn push_step_raw_words(
        &mut self,
        heap: &mut RtHeap,
        values: &[Word],
    ) -> Result<(), FrameRingError> {
        if values.len() != self.vars.len() {
            return Err(FrameRingError::SlotCountMismatch {
                expected: self.vars.len(),
                actual: values.len(),
            });
        }
        for (ring, &w) in self.vars.iter().zip(values.iter()) {
            ring.check_ring_heap(heap)?;
            if w.is_heap_ptr() {
                heap.header_inner(w)?;
                ring.check_word_heap_id(heap, w)?;
            }
        }
        let total_delta = self.reserve_combined_full_history_budget(heap)?;
        if let Err(err) = retain_slice_atomic(heap, values) {
            heap.release_host_bytes(total_delta);
            return Err(err);
        }
        self.commit_bank_words(heap, values);
        Ok(())
    }

    /// Reads relative lookback `frames[-k]` for variable `var_idx` in `O(1)`.
    pub fn get_var_relative(&self, var_idx: usize, k: u64) -> Result<Word, FrameRingError> {
        self.var_ring(var_idx)?.get_relative_slot(k, 0)
    }

    /// Reads absolute generation `frames[gen_idx]` for variable `var_idx` in `O(1)`.
    pub fn get_var_abs(&self, var_idx: usize, gen_idx: u64) -> Result<Word, FrameRingError> {
        self.var_ring(var_idx)?.get_abs_slot(gen_idx, 0)
    }

    /// Reads the latest committed value for variable `var_idx` in `O(1)`.
    pub fn get_var_latest(&self, var_idx: usize) -> Result<Word, FrameRingError> {
        self.var_ring(var_idx)?.latest_slot(0)
    }

    /// Materializes variable `var_idx`'s last `min(k, retained_len)` values as a flat `ObjTag::Array`.
    pub fn slice_var_last_k(
        &self,
        heap: &mut RtHeap,
        var_idx: usize,
        k: usize,
    ) -> Result<OwnedWord, FrameRingError> {
        let ring = self.var_ring(var_idx)?;
        ring.check_ring_heap(heap)?;
        let count = k.min(ring.retained_len());
        if count == 0 {
            let empty = heap.alloc_array_inner(&[])?;
            return Ok(wrap_word(heap, empty));
        }
        let mut items = Vec::with_capacity(count);
        for offset in (1..=count).rev() {
            items.push(ring.retained_frame_slice(offset)[0]);
        }
        let arr = heap.alloc_array_inner(&items)?;
        Ok(wrap_word(heap, arr))
    }

    /// Releases all heap objects and reserved host bytes held across every variable ring.
    ///
    /// Pre-validates every variable ring against `heap` before mutating so a
    /// [`FrameRingError::CrossHeapMismatch`] leaves the bank completely untouched.
    pub fn clear(&mut self, heap: &mut RtHeap) -> Result<(), FrameRingError> {
        for ring in &self.vars {
            ring.check_ring_heap(heap)?;
        }
        for ring in &mut self.vars {
            ring.clear(heap)?;
        }
        Ok(())
    }

    /// Consumes this bank and releases all retained heap objects and reserved host
    /// bytes into `heap`. On error (such as [`FrameRingError::CrossHeapMismatch`]),
    /// returns the unmodified bank inside [`FrameBankReleaseError`] so the caller
    /// can recover and release it on its true owning heap.
    pub fn release_into(mut self, heap: &mut RtHeap) -> Result<(), FrameBankReleaseError> {
        match self.clear(heap) {
            Ok(()) => Ok(()),
            Err(error) => Err(FrameBankReleaseError { bank: self, error }),
        }
    }

    fn reserve_combined_full_history_budget(
        &mut self,
        heap: &mut RtHeap,
    ) -> Result<usize, FrameRingError> {
        let mut total_delta = 0usize;
        for ring in &self.vars {
            let delta = ring.full_history_frame_bytes()?;
            total_delta = total_delta
                .checked_add(delta)
                .ok_or(FrameRingError::CapacityOverflow)?;
        }
        heap.reserve_host_bytes(total_delta)?;
        for ring in &mut self.vars {
            if ring.retention == FrameRetention::FullHistory && ring.storage.try_reserve(1).is_err()
            {
                heap.release_host_bytes(total_delta);
                return Err(FrameRingError::CapacityOverflow);
            }
        }
        Ok(total_delta)
    }

    fn commit_bank_words(&mut self, heap: &mut RtHeap, words: &[Word]) {
        let word_bytes = std::mem::size_of::<Word>();
        let hid = heap.heap_id();
        for (ring, &w) in self.vars.iter_mut().zip(words.iter()) {
            if ring.retention == FrameRetention::FullHistory {
                ring.reserved_bytes = ring.reserved_bytes.saturating_add(word_bytes);
                if ring.heap_id == 0 {
                    ring.heap_id = hid;
                }
            }
            ring.commit_retained_words(heap, &[w]);
        }
    }
}

fn retain_and_wrap(heap: &mut RtHeap, w: Word) -> Result<OwnedWord, FrameRingError> {
    heap.inc_rc_inner(w)?;
    Ok(wrap_word(heap, w))
}

fn wrap_word(heap: &RtHeap, w: Word) -> OwnedWord {
    if w.is_heap_ptr() {
        OwnedWord::heap_word(heap.heap_id(), w)
    } else {
        OwnedWord::scalar_unchecked(w)
    }
}

//! Perceus-aware mutation, slicing, and promotion for flat unboxed arrays
//! ([`crate::ObjTag::FlatI64`], [`crate::ObjTag::FlatF64`]).
//!
//! Ownership contracts mirror the persistent-vector API: `set`/`push`/`pop`/`promote`
//! consume one reference to `old` on `Ok` (leaving it untouched on `Err`) and retain a
//! stored heap `val`; `slice`/`concat` borrow their inputs and return fresh owners.
//!
//! - Unique (`rc == 1`, non-atomic, non-immortal) `set` / in-capacity `push` / `pop`
//!   mutate in place with zero allocation.
//! - Shared arrays are copied (copy-on-write) so updates never alias.
//! - A full unique `push` reallocates with amortized `2x` capacity growth.
//! - Storing a non-matching element promotes to a persistent vector.

use std::cmp::Ordering;
use std::ptr::NonNull;
use std::sync::atomic::AtomicU64;

use crate::flat_vec::{FLAT_PAYLOAD_OFFSET, FlatKind, FlatView, canon_f64_bits, grown_cap};
use crate::heap::{ObjTag, RcHeader, RtError, RtHeap};
use crate::heap_raw::len_to_u32;
use crate::word::Word;

/// Shared flat arrays longer than one PVec leaf (`32`) promote to persistent
/// `PVec` on copy-on-write mutation so repeated shared updates stay `O(log_32 n)`.
const FLAT_SHARED_PROMOTE_THRESHOLD: usize = 8;

impl RtHeap {
    /// Allocates a fresh flat array of `src.kind` copying `n` elements starting at
    /// `start` from the live flat array `src`, with capacity `max(cap, n)`.
    fn flat_clone_range(
        &mut self,
        src: FlatView,
        start: usize,
        n: usize,
        cap: usize,
    ) -> Result<NonNull<RcHeader>, RtError> {
        let eff_cap = cap.max(n);
        let fresh = self.alloc_raw(RcHeader {
            refcount: AtomicU64::new(1),
            tag: src.kind.obj_tag(),
            aux: 0,
            flags: 0,
            len: n as u32,
            cap: len_to_u32(eff_cap)?,
            reserved: 0,
        })?;
        if n > 0 {
            #[expect(
                unsafe_code,
                reason = "copying u64 flat payload between two distinct live allocations"
            )]
            // SAFETY: `src` is live with `start + n <= src.len` initialized slots; `fresh` is a
            // distinct exclusively owned allocation with `cap >= n` slots at offset 24.
            unsafe {
                let from = src
                    .ptr
                    .as_ptr()
                    .cast::<u8>()
                    .add(FLAT_PAYLOAD_OFFSET)
                    .cast::<u64>()
                    .add(start);
                let to = fresh
                    .as_ptr()
                    .cast::<u8>()
                    .add(FLAT_PAYLOAD_OFFSET)
                    .cast::<u64>();
                std::ptr::copy_nonoverlapping(from, to, n);
            }
        }
        Ok(fresh)
    }

    fn flat_is_unique(ptr: NonNull<RcHeader>) -> bool {
        Self::rc_load_raw(ptr) == 1
    }

    /// Promotes `old` (consumed on `Ok`) to a persistent vector after applying `edit`
    /// to its element words; `alloc_pvec` retains every heap element.
    fn flat_promote_with(
        &mut self,
        old: Word,
        v: FlatView,
        edit: impl FnOnce(&mut Vec<Word>),
    ) -> Result<Word, RtError> {
        let mut words: Vec<Word> = self
            .flat_bits_raw(v.ptr, v.len)
            .iter()
            .map(|&b| v.kind.word_of(b))
            .collect();
        edit(&mut words);
        let pv = self.alloc_pvec_inner(&words)?;
        self.release_live(old);
        Ok(pv)
    }

    /// Converts flat array `old` (consumed on `Ok`) into an equal persistent vector.
    pub(crate) fn flat_promote_inner(&mut self, old: Word) -> Result<Word, RtError> {
        let v = self.flat_view(old)?;
        self.flat_promote_with(old, v, |_| {})
    }

    /// Updates element `idx` of flat array `old` to `val`.
    ///
    /// Unique arrays are updated in place; shared arrays are copied; a non-matching
    /// `val` promotes to a persistent vector. Consumes `old` and retains `val` on `Ok`.
    pub(crate) fn flat_set_inner(
        &mut self,
        old: Word,
        idx: u64,
        val: Word,
    ) -> Result<Word, RtError> {
        let v = self.flat_view(old)?;
        let i = usize::try_from(idx).unwrap_or(usize::MAX);
        if i >= v.len {
            return Err(RtError::OutOfBounds {
                index: i,
                len: v.len,
            });
        }
        let Some(bits) = v.kind.bits_of(val) else {
            if !val.is_scalar() {
                self.header_inner(val)?;
            }
            if !Self::flat_is_unique(v.ptr)
                && v.len >= FLAT_SHARED_PROMOTE_THRESHOLD
                && v.len <= i32::MAX as usize
            {
                return self.flat_shared_set_lazy(old, v.len, i, val);
            }
            return self.flat_promote_with(old, v, |words| words[i] = val);
        };
        if Self::flat_is_unique(v.ptr) {
            self.flat_bits_mut_raw(v.ptr, v.len)[i] = bits;
            self.bump_reuse_count();
            return Ok(old);
        }
        if v.len >= FLAT_SHARED_PROMOTE_THRESHOLD && v.len <= i32::MAX as usize {
            return self.flat_shared_set_lazy(old, v.len, i, val);
        }
        let fresh = self.flat_clone_range(v, 0, v.len, v.len)?;
        self.flat_bits_mut_raw(fresh, v.len)[i] = bits;
        self.release_live(old);
        Ok(Self::word_from_ptr(fresh))
    }

    /// Appends `val` to flat array `old`.
    ///
    /// Unique arrays with spare capacity append in place; full or shared arrays
    /// reallocate with amortized `2x` growth; a non-matching `val` promotes to a
    /// persistent vector. Consumes `old` and retains `val` on `Ok`.
    pub(crate) fn flat_push_inner(&mut self, old: Word, val: Word) -> Result<Word, RtError> {
        let v = self.flat_view(old)?;
        let Some(bits) = v.kind.bits_of(val) else {
            if !val.is_scalar() {
                self.header_inner(val)?;
            }
            return self.flat_promote_with(old, v, |words| words.push(val));
        };
        let new_len = len_to_u32(v.len.saturating_add(1))?;
        let uniq = Self::flat_is_unique(v.ptr);
        if uniq && v.len < v.cap {
            Self::flat_write_bits_at(v.ptr, v.len, &[bits]);
            Self::flat_store_len_raw(v.ptr, new_len);
            self.bump_reuse_count();
            return Ok(old);
        }
        if !uniq && v.len >= FLAT_SHARED_PROMOTE_THRESHOLD {
            return self.flat_promote_with(old, v, |words| words.push(val));
        }
        let cap = grown_cap(v.len).min(u32::MAX as usize);
        let fresh = self.flat_clone_range(v, 0, v.len, cap)?;
        Self::flat_write_bits_at(fresh, v.len, &[bits]);
        Self::flat_store_len_raw(fresh, new_len);
        self.release_live(old);
        Ok(Self::word_from_ptr(fresh))
    }

    /// Starts a fresh growable flat array `[val]` (capacity `4`) when `val` is an inline
    /// `int` or `f64`; returns `Ok(None)` for any other element.
    pub(crate) fn flat_singleton_inner(&mut self, val: Word) -> Result<Option<Word>, RtError> {
        let Some(kind) = FlatKind::of_word(val) else {
            return Ok(None);
        };
        let bits = match kind {
            FlatKind::I64 => val.payload,
            FlatKind::F64 => canon_f64_bits(val.payload),
        };
        let ptr = self.flat_alloc_bits(kind, &[bits], grown_cap(0))?;
        Ok(Some(Self::word_from_ptr(ptr)))
    }

    /// Removes the last element of flat array `old`, returning `(new_array, last)`.
    ///
    /// Unique arrays shrink in place; shared arrays are copied. Consumes `old` on `Ok`.
    pub(crate) fn flat_pop_inner(&mut self, old: Word) -> Result<(Word, Word), RtError> {
        let v = self.flat_view(old)?;
        let Some(last_idx) = v.len.checked_sub(1) else {
            return Err(RtError::OutOfBounds { index: 0, len: 0 });
        };
        let last = v.kind.word_of(self.flat_bits_raw(v.ptr, v.len)[last_idx]);
        let new_len = last_idx as u32;
        if Self::flat_is_unique(v.ptr) {
            Self::flat_store_len_raw(v.ptr, new_len);
            self.bump_reuse_count();
            return Ok((old, last));
        }
        if v.len >= FLAT_SHARED_PROMOTE_THRESHOLD {
            let popped = self.flat_promote_with(old, v, |words| {
                words.pop();
            })?;
            return Ok((popped, last));
        }
        let fresh = self.flat_clone_range(v, 0, last_idx, last_idx)?;
        self.release_live(old);
        Ok((Self::word_from_ptr(fresh), last))
    }

    /// Allocates a flat array holding `word[start..end)` (borrowing `word`).
    pub(crate) fn flat_slice_inner(
        &mut self,
        word: Word,
        start: u64,
        end: u64,
    ) -> Result<Word, RtError> {
        let v = self.flat_view(word)?;
        let (s, e) = (
            usize::try_from(start).unwrap_or(usize::MAX),
            usize::try_from(end).unwrap_or(usize::MAX),
        );
        if s > e || e > v.len {
            return Err(RtError::OutOfBounds {
                index: e.max(s),
                len: v.len,
            });
        }
        if s == 0 && e == v.len {
            self.retain_live(word);
            return Ok(word);
        }
        let fresh = self.flat_clone_range(v, s, e - s, e - s)?;
        Ok(Self::word_from_ptr(fresh))
    }

    /// Concatenates two same-kind flat arrays into a fresh flat array (borrowing both);
    /// returns `Ok(None)` when either input is not flat or the kinds differ.
    pub(crate) fn flat_concat_inner(&mut self, a: Word, b: Word) -> Result<Option<Word>, RtError> {
        let (va, vb) = match (self.flat_view(a), self.flat_view(b)) {
            (Ok(va), Ok(vb)) if va.kind == vb.kind => (va, vb),
            _ => return Ok(None),
        };
        let total = va.len.saturating_add(vb.len);
        let total_u32 = len_to_u32(total)?;
        let fresh = self.flat_clone_range(va, 0, va.len, total)?;
        Self::flat_write_bits_at(fresh, va.len, self.flat_bits_raw(vb.ptr, vb.len));
        Self::flat_store_len_raw(fresh, total_u32);
        Ok(Some(Self::word_from_ptr(fresh)))
    }

    /// Appends borrowed `src` onto owned `dst` (same `FlatKind`), reusing `dst` in place when
    /// unique with spare capacity or growing geometrically; consumes `dst` on `Ok(Some(_))`.
    pub(crate) fn flat_extend_owned_inner(
        &mut self,
        dst: Word,
        src: Word,
    ) -> Result<Option<Word>, RtError> {
        let (va, vb) = match (self.flat_view(dst), self.flat_view(src)) {
            (Ok(va), Ok(vb)) if va.kind == vb.kind => (va, vb),
            _ => return Ok(None),
        };
        let total = va.len.saturating_add(vb.len);
        let (total_u32, uniq) = (len_to_u32(total)?, Self::flat_is_unique(va.ptr));
        if uniq && total <= va.cap {
            Self::flat_write_bits_at(va.ptr, va.len, self.flat_bits_raw(vb.ptr, vb.len));
            Self::flat_store_len_raw(va.ptr, total_u32);
            self.bump_reuse_count();
            return Ok(Some(dst));
        }
        let cap = if uniq {
            grown_cap(total.saturating_sub(1))
                .max(total)
                .min(u32::MAX as usize)
        } else {
            total
        };
        let fresh = self.flat_clone_range(va, 0, va.len, cap)?;
        Self::flat_write_bits_at(fresh, va.len, self.flat_bits_raw(vb.ptr, vb.len));
        Self::flat_store_len_raw(fresh, total_u32);
        self.release_live(dst);
        Ok(Some(Self::word_from_ptr(fresh)))
    }

    /// Reuses a uniquely owned flat array `old` in place when `items` is non-empty,
    /// homogeneously matches `old`'s [`FlatKind`], and fits in `old`'s capacity.
    ///
    /// Returns `Ok(Some(old))` on in-place reuse or `Ok(None)` without mutating `old`.
    pub(crate) fn flat_reuse_from_words_inner(
        &mut self,
        old: Word,
        items: &[Word],
    ) -> Result<Option<Word>, RtError> {
        let Ok(v) = self.flat_view(old) else {
            return Ok(None);
        };
        if items.is_empty() || items.len() > v.cap || !Self::flat_is_unique(v.ptr) {
            return Ok(None);
        }
        let mut bits = Vec::with_capacity(items.len());
        for &w in items {
            let Some(b) = v.kind.bits_of(w) else {
                return Ok(None);
            };
            bits.push(b);
        }
        Self::flat_write_bits_at(v.ptr, 0, &bits);
        Self::flat_store_len_raw(v.ptr, bits.len() as u32);
        self.bump_reuse_count();
        Ok(Some(old))
    }

    /// Visits every element of a flat array left-to-right with zero allocation.
    pub(crate) fn flat_for_each_inner(
        &self,
        word: Word,
        mut visit: impl FnMut(Word),
    ) -> Result<(), RtError> {
        let (kind, bits) = self.flat_bits_inner(word)?;
        for &b in bits {
            visit(kind.word_of(b));
        }
        Ok(())
    }

    /// Zero-allocation canonical comparison of two same-tag flat arrays (`FlatI64` or `FlatF64`).
    pub(crate) fn flat_cmp_same_ptr(
        &self,
        pa: NonNull<RcHeader>,
        pb: NonNull<RcHeader>,
        tag: ObjTag,
    ) -> Ordering {
        let sa = self.flat_bits_raw(pa, self.header_ref(pa).len as usize);
        let sb = self.flat_bits_raw(pb, self.header_ref(pb).len as usize);
        let is_f64 = tag == ObjTag::FlatF64;
        for (&a, &b) in sa.iter().zip(sb.iter()) {
            let ord = if is_f64 {
                f64::from_bits(a).total_cmp(&f64::from_bits(b))
            } else {
                a.cast_signed().cmp(&b.cast_signed())
            };
            if ord != Ordering::Equal {
                return ord;
            }
        }
        sa.len().cmp(&sb.len())
    }

    /// Allocates a flat array when `items` is non-empty and homogeneous `int`/`f64`,
    /// otherwise falls back to [`Self::alloc_array_inner`].
    pub(crate) fn array_any_new_inner(&mut self, items: &[Word]) -> Result<Word, RtError> {
        if let Some(flat) = self.alloc_flat_from_words_inner(items)? {
            return Ok(flat);
        }
        self.alloc_array_inner(items)
    }

    /// Allocates a length-`len` array filled with `init` (`FlatI64`/`FlatF64` for inline
    /// `int`/`f64`, otherwise `ObjTag::Array`).
    pub(crate) fn array_any_make_inner(&mut self, len: usize, init: Word) -> Result<Word, RtError> {
        if let Some(flat) = self.alloc_flat_filled(len, init)? {
            return Ok(flat);
        }
        if !init.is_scalar() {
            self.header_inner(init)?;
        }
        let items = vec![init; len];
        self.alloc_array_inner(&items)
    }

    /// Returns the element count of any sequence (`FlatI64`, `FlatF64`, `Array`, `PVec`, `PamSeq`).
    pub(crate) fn array_any_len_inner(&self, word: Word) -> Result<u64, RtError> {
        match self.header_inner(word)?.tag {
            ObjTag::FlatI64 | ObjTag::FlatF64 => self.flat_len_inner(word),
            ObjTag::Array => Ok(self.array_items_inner(word)?.len() as u64),
            ObjTag::PVecRoot => self.pvec_len_inner(word),
            ObjTag::PamSeq => self.pam_seq_len_inner(word),
            actual => Err(RtError::TagMismatch {
                expected: ObjTag::Array,
                actual,
            }),
        }
    }

    /// Reads element `idx` of any sequence (`FlatI64`, `FlatF64`, `Array`, `PVec`, `PamSeq`).
    pub(crate) fn array_any_get_inner(&self, word: Word, idx: usize) -> Result<Word, RtError> {
        match self.header_inner(word)?.tag {
            ObjTag::FlatI64 | ObjTag::FlatF64 => self.flat_get_inner(word, idx as u64),
            ObjTag::Array => self.array_get_inner(word, idx),
            ObjTag::PVecRoot => self.pvec_get_inner(word, idx as u64),
            ObjTag::PamSeq => self.pam_seq_get_inner(word, idx as u64),
            actual => Err(RtError::TagMismatch {
                expected: ObjTag::Array,
                actual,
            }),
        }
    }

    /// Updates element `idx` of a `FlatI64`, `FlatF64`, `Array`, or `PVec` with Perceus reuse.
    pub(crate) fn array_any_set_reuse_inner(
        &mut self,
        old: Word,
        idx: usize,
        val: Word,
    ) -> Result<Word, RtError> {
        match self.header_inner(old)?.tag {
            ObjTag::FlatI64 | ObjTag::FlatF64 => self.flat_set_inner(old, idx as u64, val),
            ObjTag::Array => self.array_set_or_reuse_inner(old, idx, val),
            ObjTag::PVecRoot => self.pvec_set_inner(old, idx as u64, val),
            actual => Err(RtError::TagMismatch {
                expected: ObjTag::Array,
                actual,
            }),
        }
    }

    /// Appends `val` to a `FlatI64`, `FlatF64`, `Array`, or `PVec` (promoting empty sequences
    /// to flat when `val` is inline `int`/`f64`).
    pub(crate) fn array_any_push_inner(&mut self, old: Word, val: Word) -> Result<Word, RtError> {
        match self.header_inner(old)?.tag {
            ObjTag::FlatI64 | ObjTag::FlatF64 => self.flat_push_inner(old, val),
            ObjTag::PVecRoot => {
                if self.pvec_len_inner(old)? == 0
                    && let Some(flat) = self.flat_singleton_inner(val)?
                {
                    self.release_live(old);
                    return Ok(flat);
                }
                self.pvec_push_inner(old, val)
            }
            ObjTag::Array => {
                let ptr = Self::ptr_of(old)?;
                let (len, cap) = {
                    let h = self.header_ref(ptr);
                    (h.len as usize, h.cap as usize)
                };
                if len == 0
                    && cap == 0
                    && let Some(flat) = self.flat_singleton_inner(val)?
                {
                    self.release_live(old);
                    return Ok(flat);
                }
                if self.is_unique_ptr(ptr) && len < cap && val != old {
                    if !val.is_scalar() {
                        self.header_inner(val)?;
                    }
                    self.retain_live(val);
                    Self::write_word_at(ptr, len, val);
                    self.set_header_len(ptr, (len + 1) as u32);
                    self.bump_reuse_count();
                    return Ok(old);
                }
                let copy = self.array_items_inner(old)?.to_vec();
                let pv = self.alloc_pvec_inner(&copy)?;
                match self.pvec_push_inner(pv, val) {
                    Ok(out) => {
                        self.release_live(old);
                        Ok(out)
                    }
                    Err(e) => {
                        self.release_live(pv);
                        Err(e)
                    }
                }
            }
            actual => Err(RtError::TagMismatch {
                expected: ObjTag::Array,
                actual,
            }),
        }
    }

    /// Slices `word[start..end)` for `FlatI64`, `FlatF64`, `Array`, or `PVec`.
    pub(crate) fn array_any_slice_inner(
        &mut self,
        word: Word,
        start: usize,
        end: usize,
    ) -> Result<Word, RtError> {
        match self.header_inner(word)?.tag {
            ObjTag::FlatI64 | ObjTag::FlatF64 => {
                self.flat_slice_inner(word, start as u64, end as u64)
            }
            ObjTag::Array => self.array_slice_inner(word, start, end),
            ObjTag::PVecRoot => self.pvec_slice_inner(word, start as u64, end as u64),
            actual => Err(RtError::TagMismatch {
                expected: ObjTag::Array,
                actual,
            }),
        }
    }
}

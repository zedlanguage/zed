//! Unsafe raw-[`Word`] public entry points on [`RtHeap`] for flat unboxed arrays
//! ([`crate::ObjTag::FlatI64`], [`crate::ObjTag::FlatF64`]).
//!
//! Like [`crate::heap_api`], dereferencing a raw heap-pointer [`Word`] requires the
//! caller to uphold liveness and heap-ownership preconditions.

use std::sync::atomic::AtomicU64;

use crate::flat_vec::{
    ARRAY_PREALLOC_FLAT_F64, ARRAY_PREALLOC_FLAT_I64, FlatKind, MAX_PREALLOC_CAP, canon_f64_bits,
    grown_cap,
};
use crate::heap::{ObjTag, RcHeader};
use crate::heap::{RtError, RtHeap};
use crate::heap_raw::{HEADER_SIZE, len_to_u32};
use crate::word::Word;

#[expect(
    unsafe_code,
    reason = "public unsafe-contract raw-Word RtHeap boundary for flat unboxed arrays"
)]
impl RtHeap {
    /// Returns the flat element kind of `word` (`None` for scalars and non-flat objects).
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    #[must_use]
    pub unsafe fn flat_kind(&self, word: Word) -> Option<FlatKind> {
        self.flat_kind_inner(word)
    }

    /// Returns the logical element count of a flat array.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn flat_len(&self, word: Word) -> Result<u64, RtError> {
        self.flat_len_inner(word)
    }

    /// Returns the allocated element capacity of a flat array.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn flat_capacity(&self, word: Word) -> Result<u64, RtError> {
        Ok(self.flat_view(word)?.cap as u64)
    }

    /// Reads element `idx` of a flat array as a scalar [`Word`].
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn flat_get(&self, word: Word, idx: u64) -> Result<Word, RtError> {
        self.flat_get_inner(word, idx)
    }

    /// Borrows the elements of a [`crate::ObjTag::FlatI64`] as a zero-copy `&[i64]`.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn flat_i64_slice(&self, word: Word) -> Result<&[i64], RtError> {
        self.flat_i64_slice_inner(word)
    }

    /// Borrows the elements of a [`crate::ObjTag::FlatF64`] as a zero-copy `&[f64]`.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn flat_f64_slice(&self, word: Word) -> Result<&[f64], RtError> {
        self.flat_f64_slice_inner(word)
    }

    /// Materializes every element of a flat array as scalar [`Word`]s.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn flat_to_words(&self, word: Word) -> Result<Vec<Word>, RtError> {
        self.flat_to_words_inner(word)
    }

    /// Allocates a flat array from `items` when non-empty and homogeneously inline
    /// `int` or `f64`; returns `Ok(None)` otherwise.
    ///
    /// # Safety
    /// Every heap word in `items` must be live and allocated by `self`.
    pub unsafe fn alloc_flat_from_words(
        &mut self,
        items: &[Word],
    ) -> Result<Option<Word>, RtError> {
        self.alloc_flat_from_words_inner(items)
    }

    /// Starts a growable flat array `[val]` when `val` is an inline `int` or `f64`.
    ///
    /// # Safety
    /// If `val.is_heap_ptr()`, `val` must point to a live object allocated by `self`.
    pub unsafe fn flat_singleton(&mut self, val: Word) -> Result<Option<Word>, RtError> {
        self.flat_singleton_inner(val)
    }

    /// Updates element `idx` (Perceus in place when unique, copy when shared, promotion to
    /// a persistent vector on element-kind mismatch).
    ///
    /// # Safety
    /// `old` (consumed on `Ok`) and `val` (retained on `Ok`) must be scalars or live
    /// objects owned by `self`.
    pub unsafe fn flat_set(&mut self, old: Word, idx: u64, val: Word) -> Result<Word, RtError> {
        self.flat_set_inner(old, idx, val)
    }

    /// Appends `val` (Perceus in place when unique with spare capacity, amortized `2x`
    /// growth otherwise, promotion to a persistent vector on element-kind mismatch).
    ///
    /// # Safety
    /// `old` (consumed on `Ok`) and `val` (retained on `Ok`) must be scalars or live
    /// objects owned by `self`.
    pub unsafe fn flat_push(&mut self, old: Word, val: Word) -> Result<Word, RtError> {
        self.flat_push_inner(old, val)
    }

    /// Removes the last element, returning `(new_array, last)`.
    ///
    /// # Safety
    /// `old` (consumed on `Ok`) must be a live object owned by `self`.
    pub unsafe fn flat_pop(&mut self, old: Word) -> Result<(Word, Word), RtError> {
        self.flat_pop_inner(old)
    }

    /// Allocates a flat array holding `word[start..end)`.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` (borrowed) must point to a live object allocated by `self`.
    pub unsafe fn flat_slice(&mut self, word: Word, start: u64, end: u64) -> Result<Word, RtError> {
        self.flat_slice_inner(word, start, end)
    }

    /// Concatenates two same-kind flat arrays (`Ok(None)` when not both flat of one kind).
    ///
    /// # Safety
    /// Heap words `a` and `b` (borrowed) must be live objects allocated by `self`.
    pub unsafe fn flat_concat(&mut self, a: Word, b: Word) -> Result<Option<Word>, RtError> {
        self.flat_concat_inner(a, b)
    }

    /// Appends borrowed flat array `src` onto owned flat array `dst` of the same kind,
    /// mutating `dst` in place when unique with spare capacity or growing geometrically.
    ///
    /// # Safety
    /// `dst` (consumed on `Ok(Some(_))`) and `src` (borrowed) must be live objects in `self`.
    pub unsafe fn flat_extend_owned(
        &mut self,
        dst: Word,
        src: Word,
    ) -> Result<Option<Word>, RtError> {
        self.flat_extend_owned_inner(dst, src)
    }

    /// Reuses a uniquely owned flat array `old` in place when `items` is non-empty,
    /// homogeneously matches `old`'s element kind, and fits within `old`'s capacity.
    ///
    /// # Safety
    /// `old` and every heap word in `items` must be live and owned by `self`.
    pub unsafe fn flat_reuse_from_words(
        &mut self,
        old: Word,
        items: &[Word],
    ) -> Result<Option<Word>, RtError> {
        self.flat_reuse_from_words_inner(old, items)
    }

    /// Converts flat array `old` into an equal persistent vector.
    ///
    /// # Safety
    /// `old` (consumed on `Ok`) must be a live object owned by `self`.
    pub unsafe fn flat_promote(&mut self, old: Word) -> Result<Word, RtError> {
        self.flat_promote_inner(old)
    }

    /// Allocates an empty (`len = 0`) array of `kind` (`0` = `FlatI64`, `1` = `FlatF64`,
    /// `2` = boxed `Array`) with budget-clamped capacity `requested_cap`.
    pub fn alloc_array_with_capacity(
        &mut self,
        kind: u8,
        requested_cap: usize,
    ) -> Result<Word, RtError> {
        self.alloc_array_with_capacity_inner(kind, requested_cap)
    }

    /// Pushes an owned `val` into a unique (`RC == 1`) preallocated [`crate::ObjTag::Array`]
    /// in place when `len < cap`, consuming `val` with zero allocation or RC traffic.
    ///
    /// Returns `Ok(Some(arr))` on in-place push, or `Ok(None)` when `arr` is not a
    /// unique `ObjTag::Array` with spare capacity (leaving `arr` and `val` untouched).
    ///
    /// # Safety
    /// `arr` and `val` must be live owned words belonging to `self`.
    pub unsafe fn array_push_owned_in_place(
        &mut self,
        arr: Word,
        val: Word,
    ) -> Result<Option<Word>, RtError> {
        let ptr = Self::ptr_of(arr)?;
        if Self::header_tag_raw(ptr) != crate::ObjTag::Array || !self.is_unique_ptr(ptr) {
            return Ok(None);
        }
        let len = Self::header_len_raw(ptr);
        let cap = Self::header_cap_raw(ptr);
        if len >= cap {
            return Ok(None);
        }
        if !val.is_scalar()
            && let Ok(vptr) = Self::ptr_of(val)
            && vptr == ptr
        {
            return Ok(None);
        }
        #[expect(
            unsafe_code,
            reason = "writing owned Word into unique ObjTag::Array spare slot (len < cap)"
        )]
        // SAFETY: `ptr` is a unique `ObjTag::Array` with `len < cap`; trailing payload is `[Word; cap]`.
        unsafe {
            let slot = ptr
                .as_ptr()
                .cast::<u8>()
                .add(crate::heap_raw::HEADER_SIZE)
                .cast::<Word>()
                .add(len as usize);
            slot.write(val);
            (*ptr.as_ptr()).len = len + 1;
        }
        self.bump_reuse_count();
        Ok(Some(arr))
    }
}

impl RtHeap {
    /// Clamps a speculative preallocation capacity `requested` to `MAX_PREALLOC_CAP` and at most
    /// half of the remaining heap memory budget so adversarial huge trip counts never trigger
    /// false OOM on loop entry.
    #[must_use]
    pub(crate) fn clamped_prealloc_cap(&self, elem_bytes: usize, requested: usize) -> usize {
        if requested == 0 {
            return 0;
        }
        let mut cap = requested.min(MAX_PREALLOC_CAP);
        if let Some(rem) = self.remaining_budget() {
            let Some(usable) = rem.checked_sub(HEADER_SIZE) else {
                return 0;
            };
            let denom = elem_bytes.saturating_mul(2).max(1);
            cap = cap.min(usable / denom);
        }
        cap
    }

    /// Allocates an empty (`len = 0`) array of `kind` (`0` = `FlatI64`, `1` = `FlatF64`,
    /// `2` = boxed `Array`) with budget-clamped capacity `cap` for loop-builder preallocation.
    pub(crate) fn alloc_array_with_capacity_inner(
        &mut self,
        kind: u8,
        requested_cap: usize,
    ) -> Result<Word, RtError> {
        let (tag, elem_bytes) = match kind {
            ARRAY_PREALLOC_FLAT_I64 => (ObjTag::FlatI64, std::mem::size_of::<u64>()),
            ARRAY_PREALLOC_FLAT_F64 => (ObjTag::FlatF64, std::mem::size_of::<u64>()),
            _ => (ObjTag::Array, std::mem::size_of::<Word>()),
        };
        let cap = self.clamped_prealloc_cap(elem_bytes, requested_cap);
        let cap_u32 = len_to_u32(cap)?;
        let ptr = self.alloc_raw(RcHeader {
            refcount: AtomicU64::new(1),
            tag,
            aux: 0,
            flags: 0,
            len: 0,
            cap: cap_u32,
            reserved: 0,
        })?;
        Ok(Self::word_from_ptr(ptr))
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
}

#[cfg(test)]
mod flat_extend_tests {
    use crate::{ARRAY_PREALLOC_FLAT_I64, RtHeap, Word};

    #[test]
    fn flat_extend_owned_in_place_grow_cow_empty_and_mismatch() {
        let mut heap = RtHeap::new();
        // 1. Unique in-place spare capacity (zero reallocation)
        let mut a = heap
            .alloc_array_with_capacity(ARRAY_PREALLOC_FLAT_I64, 8)
            .expect("a");
        a = heap.flat_push_inner(a, Word::int(1)).expect("p1");
        a = heap.flat_push_inner(a, Word::int(2)).expect("p2");
        let a_ptr = a.payload();
        let b = heap
            .alloc_flat_from_words_inner(&[Word::int(3), Word::int(4)])
            .expect("b")
            .expect("flat b");
        let ext = heap
            .flat_extend_owned_inner(a, b)
            .expect("ext")
            .expect("in-place");
        assert_eq!(ext.payload(), a_ptr);
        assert_eq!(heap.flat_len_inner(ext).expect("len"), 4);

        // 2. Empty rhs returns lhs untouched
        let empty = heap
            .alloc_array_with_capacity(ARRAY_PREALLOC_FLAT_I64, 0)
            .expect("empty");
        let ext2 = heap
            .flat_extend_owned_inner(ext, empty)
            .expect("e2")
            .expect("same");
        assert_eq!(ext2.payload(), a_ptr);

        // 3. Unique growth beyond cap
        let more = heap
            .alloc_flat_from_words_inner(&[
                Word::int(5),
                Word::int(6),
                Word::int(7),
                Word::int(8),
                Word::int(9),
                Word::int(10),
            ])
            .expect("more")
            .expect("flat more");
        let grown = heap
            .flat_extend_owned_inner(ext2, more)
            .expect("grow")
            .expect("grown");
        assert_eq!(heap.flat_len_inner(grown).expect("len"), 10);

        // 4. Shared lhs triggers COW allocation while preserving original
        heap.inc_rc_inner(grown).expect("dup");
        let rhs2 = heap
            .alloc_flat_from_words_inner(&[Word::int(11)])
            .expect("rhs2")
            .expect("flat rhs2");
        let cow = heap
            .flat_extend_owned_inner(grown, rhs2)
            .expect("cow")
            .expect("cow flat");
        assert_ne!(cow.payload(), grown.payload());
        assert_eq!(heap.flat_len_inner(cow).expect("len"), 11);
        assert_eq!(heap.flat_len_inner(grown).expect("orig len"), 10);

        // 5. Empty lhs grows into a fresh flat array preserving borrowed rhs
        let e_lhs = heap
            .alloc_array_with_capacity(ARRAY_PREALLOC_FLAT_I64, 0)
            .expect("e_lhs");
        let rhs3 = heap
            .alloc_flat_from_words_inner(&[Word::int(99)])
            .expect("rhs3")
            .expect("flat rhs3");
        let from_e = heap
            .flat_extend_owned_inner(e_lhs, rhs3)
            .expect("from_e")
            .expect("rhs");
        assert_eq!(heap.flat_len_inner(from_e).expect("len"), 1);

        // 6. Mismatched tags (FlatI64 vs FlatF64) bail out to None without leaking
        let f_rhs = heap
            .alloc_flat_from_words_inner(&[Word::f64(1.5)])
            .expect("f")
            .expect("flat f");
        assert_eq!(
            heap.flat_extend_owned_inner(from_e, f_rhs)
                .expect("mismatch"),
            None
        );

        for w in [b, empty, more, rhs2, rhs3, from_e, f_rhs, cow, grown] {
            heap.release_live(w);
        }
        assert_eq!(heap.live_objects(), 0);
    }

    #[test]
    #[expect(unsafe_code, reason = "unit test exercising array_push_owned_in_place")]
    fn array_push_owned_in_place_unique_full_shared_and_non_array() {
        let mut heap = RtHeap::new();
        let arr = heap
            .alloc_array_with_capacity(crate::ARRAY_PREALLOC_BOXED, 2)
            .expect("prealloc boxed");
        // SAFETY: scalar Words are valid live values owned by `heap`.
        let item0 = unsafe { heap.alloc_tuple(&[Word::int(7)]) }.expect("t0");
        // SAFETY: scalar Words are valid live values owned by `heap`.
        let item1 = unsafe { heap.alloc_tuple(&[Word::int(9)]) }.expect("t1");
        // SAFETY: scalar Words are valid live values owned by `heap`.
        let item2 = unsafe { heap.alloc_tuple(&[Word::int(11)]) }.expect("t2");

        // Unique with spare capacity: pushes in place and consumes owned value.
        // SAFETY: `arr` and `item0` are live owned words in `heap`.
        let r0 = unsafe { heap.array_push_owned_in_place(arr, item0) }.expect("r0");
        assert_eq!(r0, Some(arr));
        // SAFETY: `arr` and `item1` are live owned words in `heap`.
        let r1 = unsafe { heap.array_push_owned_in_place(arr, item1) }.expect("r1");
        assert_eq!(r1, Some(arr));
        // Full (len == cap): returns Ok(None) without consuming arr or item2.
        // SAFETY: `arr` and `item2` are live owned words in `heap`.
        let r2 = unsafe { heap.array_push_owned_in_place(arr, item2) }.expect("r2");
        assert_eq!(r2, None);

        // Shared (RC > 1): returns Ok(None) even when len < cap.
        let shared = heap
            .alloc_array_with_capacity(crate::ARRAY_PREALLOC_BOXED, 2)
            .expect("shared");
        heap.retain_live(shared);
        // SAFETY: `shared` and `item2` are live owned words in `heap`.
        let rs = unsafe { heap.array_push_owned_in_place(shared, item2) }.expect("rs");
        assert_eq!(rs, None);
        heap.release_live(shared);

        // Non-Array tag (FlatI64): returns Ok(None).
        let flat = heap
            .alloc_array_with_capacity(ARRAY_PREALLOC_FLAT_I64, 2)
            .expect("flat");
        // SAFETY: `flat` and scalar `Word::int(1)` are live owned words in `heap`.
        let rf = unsafe { heap.array_push_owned_in_place(flat, Word::int(1)) }.expect("rf");
        assert_eq!(rf, None);

        // Also exercise public flat_capacity and flat_concat wrappers.
        // SAFETY: `flat` is a live FlatI64 owned by `heap`.
        assert_eq!(unsafe { heap.flat_capacity(flat) }.expect("cap"), 2);
        let flat2 = heap
            .alloc_array_with_capacity(ARRAY_PREALLOC_FLAT_I64, 2)
            .expect("flat2");
        // SAFETY: `flat` and `flat2` are live FlatI64 arrays owned by `heap`.
        let cat = unsafe { heap.flat_concat(flat, flat2) }
            .expect("cat")
            .expect("flat cat");

        for w in [arr, shared, flat, flat2, cat, item2] {
            heap.release_live(w);
        }
        assert_eq!(heap.live_objects(), 0);
    }
}

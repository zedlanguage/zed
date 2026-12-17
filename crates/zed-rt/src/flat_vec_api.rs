//! Unsafe raw-[`Word`] public entry points on [`RtHeap`] for flat unboxed arrays
//! ([`crate::ObjTag::FlatI64`], [`crate::ObjTag::FlatF64`]).
//!
//! Like [`crate::heap_api`], dereferencing a raw heap-pointer [`Word`] requires the
//! caller to uphold liveness and heap-ownership preconditions.

use crate::flat_vec::FlatKind;
use crate::heap::{RtError, RtHeap};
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
}

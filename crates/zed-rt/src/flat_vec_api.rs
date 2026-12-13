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

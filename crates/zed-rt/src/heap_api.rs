//! Unsafe raw-[`Word`] public entry points on [`RtHeap`] for RC metadata,
//! objects, ropes, byte slices, and canonical comparisons.
//!
//! Because raw [`Word`] is `Copy` and carries no lifetime or heap identity,
//! dereferencing a heap-pointer [`Word`] requires the caller to uphold liveness
//! and heap-ownership preconditions. Safe Rust callers outside `zed-rt` should
//! prefer [`crate::OwnedWord`] and [`crate::WordRef`].

use std::cmp::Ordering;

use crate::bytes::BytesView;
use crate::heap::{RcHeader, RtError, RtHeap};
use crate::word::Word;

#[expect(
    unsafe_code,
    reason = "public unsafe-contract raw-Word RtHeap boundary preventing safe-Rust UAF and cross-heap UB"
)]
impl RtHeap {
    /// Reads the [`RcHeader`] of a live heap object.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live [`RcHeader`] allocated by `self`.
    pub unsafe fn header(&self, word: Word) -> Result<&RcHeader, RtError> {
        self.header_inner(word)
    }

    /// Returns `true` iff `word` is a live heap object whose exact reference count is 1.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live [`RcHeader`] allocated by `self`.
    #[must_use]
    pub unsafe fn is_unique(&self, word: Word) -> bool {
        self.is_unique_inner(word)
    }

    /// Returns the exact reference count of `word`, or `0` for immediate scalars.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live [`RcHeader`] allocated by `self`.
    pub unsafe fn refcount(&self, word: Word) -> Result<u64, RtError> {
        self.refcount_inner(word)
    }

    /// Increments the reference count of `word` (no-op for immediate scalars).
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live [`RcHeader`] allocated by `self`.
    pub unsafe fn inc_rc(&mut self, word: Word) -> Result<(), RtError> {
        self.inc_rc_inner(word)
    }

    /// Decrements the reference count of `word`, iteratively freeing any
    /// sub-structures whose refcount reaches zero using `O(1)` native stack space.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live [`RcHeader`] allocated by `self`
    /// with an owned reference count transferred to this call.
    pub unsafe fn dec_rc(&mut self, word: Word) -> Result<(), RtError> {
        self.dec_rc_inner(word)
    }

    /// Returns `true` iff `word` is a live heap object currently in atomic-RC mode.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live [`RcHeader`] allocated by `self`.
    pub unsafe fn is_atomic_rc(&self, word: Word) -> Result<bool, RtError> {
        self.is_atomic_rc_inner(word)
    }

    /// Transitively promotes `word` and all reachable heap descendants to atomic
    /// reference counting (`RC_ATOMIC_BIT`), disabling Perceus in-place reuse.
    /// Re-promoting an already-promoted object returns in `O(1)` with zero allocations.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live [`RcHeader`] allocated by `self`.
    pub unsafe fn promote_rc_atomic(&mut self, word: Word) -> Result<(), RtError> {
        self.promote_rc_atomic_inner(word)
    }

    /// Atomically increments the reference count of `word` (no-op for scalars).
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live [`RcHeader`] allocated by `self`.
    pub unsafe fn inc_rc_atomic(&self, word: Word) -> Result<(), RtError> {
        self.inc_rc_atomic_inner(word)
    }

    /// Atomically decrements the reference count of `word`, reclaiming subtrees
    /// whose count reaches zero after an `Acquire` fence (no-op for scalars).
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live [`RcHeader`] allocated by `self`
    /// with one owned reference count transferred to this call.
    pub unsafe fn dec_rc_atomic(&self, word: Word) -> Result<(), RtError> {
        self.dec_rc_atomic_inner(word)
    }

    /// Allocates an immutable fixed-length tuple retaining every element in `items`.
    ///
    /// # Safety
    /// Every heap-pointer [`Word`] in `items` must be live and owned by `self`.
    pub unsafe fn alloc_tuple(&mut self, items: &[Word]) -> Result<Word, RtError> {
        self.alloc_tuple_inner(items)
    }

    /// Allocates an immutable fixed-length tuple moving ownership of `items` directly.
    ///
    /// # Safety
    /// Every heap-pointer [`Word`] in `items` must be an owned reference belonging to `self`.
    pub unsafe fn alloc_tuple_moving(&mut self, items: &[Word]) -> Result<Word, RtError> {
        self.alloc_tuple_moving_inner(items)
    }

    /// Allocates a slab-backed 2-element `Tuple` taking ownership of `w0` and `w1` directly.
    ///
    /// # Safety
    /// Both `w0` and `w1` must be scalars or owned live heap pointers belonging to `self`.
    pub unsafe fn alloc_tuple_pair_owned(&mut self, w0: Word, w1: Word) -> Result<Word, RtError> {
        self.alloc_tuple_pair_owned_inner(w0, w1)
    }
    /// Allocates an immutable flat array retaining every element in `items`.
    ///
    /// # Safety
    /// Every heap-pointer [`Word`] in `items` must be live and owned by `self`.
    pub unsafe fn alloc_array(&mut self, items: &[Word]) -> Result<Word, RtError> {
        self.alloc_array_inner(items)
    }

    /// Returns the borrowed element slice of a `Tuple` object.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn tuple_items(&self, word: Word) -> Result<&[Word], RtError> {
        self.tuple_items_inner(word)
    }

    /// Returns the borrowed element slice of a flat `Array` object.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn array_items(&self, word: Word) -> Result<&[Word], RtError> {
        self.array_items_inner(word)
    }

    /// Returns element `idx` of a `Tuple` (unretained borrow).
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn tuple_get(&self, word: Word, idx: usize) -> Result<Word, RtError> {
        self.tuple_get_inner(word, idx)
    }

    /// Returns element `idx` of a flat `Array` (unretained borrow).
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn array_get(&self, word: Word, idx: usize) -> Result<Word, RtError> {
        self.array_get_inner(word, idx)
    }

    /// Updates tuple slot `idx` in place when unique (`rc == 1`), else copies.
    ///
    /// # Safety
    /// `old` (consumed) and `new_val` (borrowed) must be scalars or live objects owned by `self`.
    pub unsafe fn tuple_set_or_reuse(
        &mut self,
        old: Word,
        idx: usize,
        new_val: Word,
    ) -> Result<Word, RtError> {
        self.tuple_set_or_reuse_inner(old, idx, new_val)
    }

    /// Updates flat array slot `idx` in place when unique (`rc == 1`), else copies.
    ///
    /// # Safety
    /// `old` (consumed) and `new_val` (borrowed) must be scalars or live objects owned by `self`.
    pub unsafe fn array_set_or_reuse(
        &mut self,
        old: Word,
        idx: usize,
        new_val: Word,
    ) -> Result<Word, RtError> {
        self.array_set_or_reuse_inner(old, idx, new_val)
    }

    /// Allocates a new flat array slice `[start..end)` from `arr`.
    ///
    /// # Safety
    /// If `arr.is_heap_ptr()`, `arr` must point to a live object allocated by `self`.
    pub unsafe fn array_slice(
        &mut self,
        arr: Word,
        start: usize,
        end: usize,
    ) -> Result<Word, RtError> {
        self.array_slice_inner(arr, start, end)
    }

    /// Allocates a tagged atom carrying one retained payload [`Word`].
    ///
    /// # Safety
    /// If `payload.is_heap_ptr()`, `payload` must point to a live object allocated by `self`.
    pub unsafe fn alloc_atom_payload(
        &mut self,
        atom_id: u32,
        payload: Word,
    ) -> Result<Word, RtError> {
        self.alloc_atom_payload_inner(atom_id, payload)
    }

    /// Decodes an `AtomPayload` word into `(atom_id, borrowed_payload)`.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn atom_payload_parts(&self, word: Word) -> Result<(u32, Word), RtError> {
        self.atom_payload_parts_inner(word)
    }

    /// Reuses `old` in place when layout-compatible and unique, else allocates a fresh `AtomPayload`.
    ///
    /// # Safety
    /// `old` (consumed) and `payload` (borrowed) must be scalars or live objects owned by `self`.
    pub unsafe fn atom_payload_or_reuse(
        &mut self,
        old: Word,
        atom_id: u32,
        payload: Word,
    ) -> Result<Word, RtError> {
        self.atom_payload_or_reuse_inner(old, atom_id, payload)
    }

    /// Allocates a refcounted closure retaining every captured [`Word`].
    ///
    /// # Safety
    /// Every heap-pointer [`Word`] in `captures` must be live and owned by `self`.
    pub unsafe fn alloc_closure(
        &mut self,
        fn_ptr: usize,
        arity: u16,
        captures: &[Word],
    ) -> Result<Word, RtError> {
        self.alloc_closure_inner(fn_ptr, arity, captures)
    }

    /// Extracts `(fn_ptr, arity, borrowed_captures)` from a `Closure` word.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn closure_info(&self, word: Word) -> Result<(usize, u16, &[Word]), RtError> {
        self.closure_info_inner(word)
    }

    /// Extracts `(sign, limbs)` from a boxed `BigInt` word.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn bigint_parts(&self, word: Word) -> Result<(i8, &[u64]), RtError> {
        self.bigint_parts_inner(word)
    }

    /// Returns total UTF-8 byte length of a rope string.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn rope_byte_len(&self, word: Word) -> Result<u64, RtError> {
        self.rope_byte_len_inner(word)
    }

    /// Returns total Unicode scalar count of a rope string.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn rope_char_len(&self, word: Word) -> Result<u64, RtError> {
        self.rope_char_len_inner(word)
    }

    /// Returns the AVL tree height of a rope string.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn rope_height(&self, word: Word) -> Result<u8, RtError> {
        self.rope_height_inner(word)
    }

    /// Returns the UTF-8 byte at `byte_idx` inside a rope string.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn rope_byte_at(&self, word: Word, byte_idx: u64) -> Result<u8, RtError> {
        self.rope_byte_at_inner(word, byte_idx)
    }

    /// Returns the Unicode scalar at `char_idx` inside a rope string.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn rope_char_at(&self, word: Word, char_idx: u64) -> Result<char, RtError> {
        self.rope_char_at_inner(word, char_idx)
    }

    /// Visits every UTF-8 leaf chunk of a rope string in left-to-right order.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn rope_for_each_chunk(
        &self,
        word: Word,
        visit: impl FnMut(&str),
    ) -> Result<(), RtError> {
        self.rope_for_each_chunk_inner(word, visit)
    }

    /// Materializes a rope string into an owned Rust `String`.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn rope_to_string(&self, word: Word) -> Result<String, RtError> {
        self.rope_to_string_inner(word)
    }

    /// Concatenates two borrowed rope strings into a balanced AVL rope.
    ///
    /// # Safety
    /// `left` and `right` must be scalars or live objects allocated by `self`.
    pub unsafe fn rope_concat(&mut self, left: Word, right: Word) -> Result<Word, RtError> {
        self.rope_concat_inner(left, right)
    }

    /// Splits a borrowed rope string at UTF-8 char boundary `byte_idx`.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn rope_split_byte(
        &mut self,
        word: Word,
        byte_idx: u64,
    ) -> Result<(Word, Word), RtError> {
        self.rope_split_byte_inner(word, byte_idx)
    }

    /// Slices a borrowed rope string to UTF-8 byte interval `[start..end)`.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn rope_slice_bytes(
        &mut self,
        word: Word,
        start: u64,
        end: u64,
    ) -> Result<Word, RtError> {
        self.rope_slice_bytes_inner(word, start, end)
    }

    /// Maps a Unicode scalar offset `char_idx` (clamped to `char_len`) to its byte offset.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn rope_char_to_byte_offset(
        &self,
        word: Word,
        char_idx: u64,
    ) -> Result<u64, RtError> {
        self.rope_char_to_byte_offset_inner(word, char_idx)
    }

    /// Slices a borrowed rope string to clamped Unicode scalar interval `[start..end)`.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn rope_slice_chars(
        &mut self,
        word: Word,
        start: u64,
        end: u64,
    ) -> Result<Word, RtError> {
        self.rope_slice_chars_inner(word, start, end)
    }

    /// Materializes a borrowed rope string into an immutable `BytesSlice`.
    /// # Safety
    /// `word` must be scalar or live in `self`.
    pub unsafe fn rope_to_bytes(&mut self, word: Word) -> Result<Word, RtError> {
        self.rope_to_bytes_inner(word)
    }
    /// Validates a borrowed `BytesSlice` as strict UTF-8 and allocates a balanced rope.
    /// # Safety
    /// `word` must be scalar or live in `self`.
    pub unsafe fn bytes_to_rope(&mut self, word: Word) -> Result<Word, RtError> {
        self.bytes_to_rope_inner(word)
    }
    /// Returns the byte length of `word`.
    /// # Safety
    /// `word` must be scalar or live in `self`.
    pub unsafe fn bytes_len(&self, word: Word) -> Result<usize, RtError> {
        self.bytes_len_inner(word)
    }
    /// Borrows the byte view of `word`.
    /// # Safety
    /// `word` must be scalar or live in `self`.
    pub unsafe fn bytes_as_slice(&self, word: Word) -> Result<BytesView<'_>, RtError> {
        self.bytes_as_slice_inner(word)
    }
    /// Reads byte `idx` of `word`.
    /// # Safety
    /// `word` must be scalar or live in `self`.
    pub unsafe fn bytes_get(&self, word: Word, idx: usize) -> Result<u8, RtError> {
        self.bytes_get_inner(word, idx)
    }
    /// Reads LE `u32` at `off`.
    /// # Safety
    /// `word` must be scalar or live in `self`.
    pub unsafe fn bytes_get_u32_le(&self, word: Word, off: usize) -> Result<u32, RtError> {
        self.bytes_get_u32_le_inner(word, off)
    }
    /// Reads LE `u64` at `off`.
    /// # Safety
    /// `word` must be scalar or live in `self`.
    pub unsafe fn bytes_get_u64_le(&self, word: Word, off: usize) -> Result<u64, RtError> {
        self.bytes_get_u64_le_inner(word, off)
    }
    /// Slices `word[s..e]`.
    /// # Safety
    /// `word` must be scalar or live in `self`.
    pub unsafe fn bytes_slice(&mut self, word: Word, s: usize, e: usize) -> Result<Word, RtError> {
        self.bytes_slice_inner(word, s, e)
    }
    /// Slices `old[s..e]` reusing in place.
    /// # Safety
    /// `old` (consumed) must be scalar or live in `self`.
    pub unsafe fn bytes_slice_or_reuse(
        &mut self,
        o: Word,
        s: usize,
        e: usize,
    ) -> Result<Word, RtError> {
        self.bytes_slice_or_reuse_inner(o, s, e)
    }
    /// Concatenates borrowed `a` and `b`.
    /// # Safety
    /// `a` and `b` must be scalar or live in `self`.
    pub unsafe fn bytes_concat(&mut self, a: Word, b: Word) -> Result<Word, RtError> {
        self.bytes_concat_inner(a, b)
    }
    /// Pushes one byte to owned `old`.
    /// # Safety
    /// `old` (consumed on `Ok`) must be scalar or live in `self`.
    pub unsafe fn bytes_push_byte(&mut self, old: Word, byte: u8) -> Result<Word, RtError> {
        self.bytes_push_byte_inner(old, byte)
    }
    /// Pushes LE `u32` to owned `old`.
    /// # Safety
    /// `old` (consumed on `Ok`) must be scalar or live in `self`.
    pub unsafe fn bytes_push_u32_le(&mut self, old: Word, val: u32) -> Result<Word, RtError> {
        self.bytes_push_u32_le_inner(old, val)
    }
    /// Pushes LE `u64` to owned `old`.
    /// # Safety
    /// `old` (consumed on `Ok`) must be scalar or live in `self`.
    pub unsafe fn bytes_push_u64_le(&mut self, old: Word, val: u64) -> Result<Word, RtError> {
        self.bytes_push_u64_le_inner(old, val)
    }
    /// Compares `a` and `b` lexicographically.
    /// # Safety
    /// `a` and `b` must be scalar or live in `self`.
    pub unsafe fn bytes_cmp(&self, a: Word, b: Word) -> Result<Ordering, RtError> {
        self.bytes_cmp_inner(a, b)
    }
    /// Tests byte equality of `a` and `b`.
    /// # Safety
    /// `a` and `b` must be scalar or live in `self`.
    pub unsafe fn bytes_eq(&self, a: Word, b: Word) -> Result<bool, RtError> {
        self.bytes_eq_inner(a, b)
    }
    /// Returns backing `BytesBuf` word.
    /// # Safety
    /// `word` must be scalar or live in `self`.
    pub unsafe fn bytes_backing_word(&self, word: Word) -> Result<Word, RtError> {
        self.bytes_backing_word_inner(word)
    }

    /// Compares two arbitrary runtime [`Word`]s under Zed's canonical total key ordering.
    ///
    /// # Safety
    /// `a` and `b` must be scalars or live objects allocated by `self`.
    pub unsafe fn cmp_words(&self, a: Word, b: Word) -> Result<Ordering, RtError> {
        self.cmp_words_inner(a, b)
    }

    /// Returns `true` iff two [`Word`]s are canonically key-equivalent (`cmp_words == Equal`).
    ///
    /// # Safety
    /// `a` and `b` must be scalars or live objects allocated by `self`.
    pub unsafe fn words_eq(&self, a: Word, b: Word) -> Result<bool, RtError> {
        self.words_eq_inner(a, b)
    }
}

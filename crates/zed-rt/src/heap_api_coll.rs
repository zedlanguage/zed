//! Unsafe raw-[`Word`] public entry points on [`RtHeap`] for records,
//! persistent vectors, persistent maps, persistent sets, and ranges.
//!
//! Safe Rust callers outside `zed-rt` should prefer [`crate::OwnedWord`] and
//! [`crate::WordRef`].

use crate::heap::{RtError, RtHeap};
use crate::heap_coll::RangeBody;
use crate::heap_pam_diff::PMapDiffAtoms;
use crate::range::RangeIter;
use crate::record::RecordField;
use crate::word::Word;

#[expect(
    unsafe_code,
    reason = "public unsafe-contract raw-Word RtHeap collection boundary preventing safe-Rust UAF"
)]
impl RtHeap {
    /// Allocates a canonical sorted-field record retaining every field value.
    ///
    /// # Safety
    /// Every heap-pointer [`Word`] in `fields` must be live and owned by `self`.
    pub unsafe fn alloc_record(&mut self, fields: &[(u32, Word)]) -> Result<Word, RtError> {
        self.alloc_record_inner(fields)
    }

    /// Allocates a record reusing `old` in place when layout-compatible and unique.
    ///
    /// # Safety
    /// `old` (consumed) and every field value in `fields` must be scalars or live objects owned by `self`.
    pub unsafe fn record_alloc_or_reuse(
        &mut self,
        old: Word,
        fields: &[(u32, Word)],
    ) -> Result<Word, RtError> {
        self.record_alloc_or_reuse_inner(old, fields)
    }

    /// Returns the sorted borrowed `[RecordField]` slice of a `Record` word.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn record_fields(&self, word: Word) -> Result<&[RecordField], RtError> {
        self.record_fields_inner(word)
    }

    /// Looks up `field_id` in a `Record` word via binary search (unretained borrow).
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn record_get(&self, word: Word, field_id: u32) -> Result<Word, RtError> {
        self.record_get_inner(word, field_id)
    }

    /// Updates `field_id` in `old` in place when unique (`rc == 1`), else allocates a shallow copy.
    ///
    /// # Safety
    /// `old` (consumed) and `new_val` (borrowed) must be scalars or live objects owned by `self`.
    pub unsafe fn record_with_or_reuse(
        &mut self,
        old: Word,
        field_id: u32,
        new_val: Word,
    ) -> Result<Word, RtError> {
        self.record_with_or_reuse_inner(old, field_id, new_val)
    }

    /// Allocates a persistent radix-32 vector retaining every element in `items`.
    ///
    /// # Safety
    /// Every heap-pointer [`Word`] in `items` must be live and owned by `self`.
    pub unsafe fn alloc_pvec(&mut self, items: &[Word]) -> Result<Word, RtError> {
        self.alloc_pvec_inner(items)
    }

    /// Returns the element count of a `PVecRoot` word.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn pvec_len(&self, word: Word) -> Result<u64, RtError> {
        self.pvec_len_inner(word)
    }

    /// Returns element `idx` of a `PVecRoot` word (unretained borrow).
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn pvec_get(&self, word: Word, idx: u64) -> Result<Word, RtError> {
        self.pvec_get_inner(word, idx)
    }

    /// Updates element `idx` of `old` with Perceus in-place reuse when unique.
    ///
    /// # Safety
    /// `old` (consumed) and `val` (borrowed) must be scalars or live objects owned by `self`.
    pub unsafe fn pvec_set(&mut self, old: Word, idx: u64, val: Word) -> Result<Word, RtError> {
        self.pvec_set_inner(old, idx, val)
    }

    /// Visits every element of a `PVecRoot` word in index order.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn pvec_for_each(&self, word: Word, visit: impl FnMut(Word)) -> Result<(), RtError> {
        self.pvec_for_each_inner(word, visit)
    }

    /// Collects all borrowed element words of a `PVecRoot` into a `Vec`.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn pvec_to_vec(&self, word: Word) -> Result<Vec<Word>, RtError> {
        self.pvec_to_vec_inner(word)
    }

    /// Allocates a sub-vector covering `[start..end)` of `word`.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn pvec_slice(&mut self, word: Word, start: u64, end: u64) -> Result<Word, RtError> {
        self.pvec_slice_inner(word, start, end)
    }

    /// Appends `val` to `old` with Perceus in-place reuse when unique.
    ///
    /// # Safety
    /// `old` (consumed) and `val` (borrowed) must be scalars or live objects owned by `self`.
    pub unsafe fn pvec_push(&mut self, old: Word, val: Word) -> Result<Word, RtError> {
        self.pvec_push_inner(old, val)
    }

    /// Pops the last element from `old`, returning `(new_vec, owned_popped_elem)`.
    ///
    /// # Safety
    /// `old` (consumed) must be a scalar or live object allocated by `self`.
    pub unsafe fn pvec_pop(&mut self, old: Word) -> Result<(Word, Word), RtError> {
        self.pvec_pop_inner(old)
    }

    /// Allocates a persistent ordered map retaining all `(key, val)` pairs.
    ///
    /// # Safety
    /// Every heap-pointer [`Word`] in `entries` must be live and owned by `self`.
    pub unsafe fn alloc_pmap(&mut self, entries: &[(Word, Word)]) -> Result<Word, RtError> {
        self.alloc_pmap_inner(entries)
    }

    /// Returns the number of entries in a `PMap` word.
    ///
    /// # Safety
    /// If `map.is_heap_ptr()`, `map` must point to a live object allocated by `self`.
    pub unsafe fn pmap_len(&self, map: Word) -> Result<u64, RtError> {
        self.pmap_len_inner(map)
    }

    /// Looks up `key` in `map` (returning an unretained borrowed value on hit).
    ///
    /// # Safety
    /// `map` and `key` must be scalars or live objects allocated by `self`.
    pub unsafe fn pmap_get(&self, map: Word, key: Word) -> Result<Option<Word>, RtError> {
        self.pmap_get_inner(map, key)
    }

    /// Returns `true` iff `map` contains `key`.
    ///
    /// # Safety
    /// `map` and `key` must be scalars or live objects allocated by `self`.
    pub unsafe fn pmap_contains(&self, map: Word, key: Word) -> Result<bool, RtError> {
        self.pmap_contains_inner(map, key)
    }

    /// Returns the `rank`-th `(key, value)` entry of `map` in sorted key order.
    ///
    /// # Safety
    /// If `map.is_heap_ptr()`, `map` must point to a live object allocated by `self`.
    pub unsafe fn pmap_kth(&self, map: Word, rank: u64) -> Result<(Word, Word), RtError> {
        self.pmap_kth_inner(map, rank)
    }

    /// Collects all borrowed `(key, value)` pairs of `map` in canonical sorted order.
    ///
    /// # Safety
    /// If `map.is_heap_ptr()`, `map` must point to a live object allocated by `self`.
    pub unsafe fn pmap_entries(&self, map: Word) -> Result<Vec<(Word, Word)>, RtError> {
        self.pmap_entries_inner(map)
    }

    /// Inserts or updates `(key, val)` in `old` with Perceus in-place reuse when unique.
    ///
    /// # Safety
    /// `old` (consumed), `key` (borrowed), and `val` (borrowed) must be scalars or live objects
    /// owned by `self`.
    pub unsafe fn pmap_insert(&mut self, old: Word, key: Word, val: Word) -> Result<Word, RtError> {
        self.pmap_insert_inner(old, key, val)
    }

    /// Removes `key` from `old`, returning `(new_map, Option<owned_removed_val>)`.
    ///
    /// # Safety
    /// `old` (consumed) and `key` (borrowed) must be scalars or live objects owned by `self`.
    pub unsafe fn pmap_remove(
        &mut self,
        old: Word,
        key: Word,
    ) -> Result<(Word, Option<Word>), RtError> {
        self.pmap_remove_inner(old, key)
    }

    /// Computes right-biased union `a ∪ b` of two borrowed `PMap` words.
    ///
    /// # Safety
    /// `a` and `b` must be scalars or live objects allocated by `self`.
    pub unsafe fn pmap_union(&mut self, a: Word, b: Word) -> Result<Word, RtError> {
        self.pmap_union_inner(a, b)
    }

    /// Computes right-biased intersection `a ∩ b` of two borrowed `PMap` words.
    ///
    /// # Safety
    /// `a` and `b` must be scalars or live objects allocated by `self`.
    pub unsafe fn pmap_intersect(&mut self, a: Word, b: Word) -> Result<Word, RtError> {
        self.pmap_intersect_inner(a, b)
    }

    /// Computes set difference `a \ b` of two borrowed `PMap` words.
    ///
    /// # Safety
    /// `a` and `b` must be scalars or live objects allocated by `self`.
    pub unsafe fn pmap_diff(&mut self, a: Word, b: Word) -> Result<Word, RtError> {
        self.pmap_diff_inner(a, b)
    }

    /// Extracts a persistent `O(log n)` key-range slice from a borrowed `PMap`.
    ///
    /// # Safety
    /// `map`, `lo`, and any `hi_opt` word must be scalars or live objects allocated by `self`.
    pub unsafe fn pmap_slice_by_key(
        &mut self,
        map: Word,
        lo: Word,
        hi_opt: Option<Word>,
        inclusive_hi: bool,
    ) -> Result<Word, RtError> {
        self.pmap_slice_by_key_inner(map, lo, hi_opt, inclusive_hi)
    }

    /// Extracts a persistent `O(log n)` key-range slice from a borrowed `PSet`.
    ///
    /// # Safety
    /// `set`, `lo`, and any `hi_opt` word must be scalars or live objects allocated by `self`.
    pub unsafe fn pset_slice_by_key(
        &mut self,
        set: Word,
        lo: Word,
        hi_opt: Option<Word>,
        inclusive_hi: bool,
    ) -> Result<Word, RtError> {
        self.pset_slice_by_key_inner(set, lo, hi_opt, inclusive_hi)
    }

    /// Allocates a persistent ordered set retaining all elements in `items`.
    ///
    /// # Safety
    /// Every heap-pointer [`Word`] in `items` must be live and owned by `self`.
    pub unsafe fn alloc_pset(&mut self, items: &[Word]) -> Result<Word, RtError> {
        self.alloc_pset_inner(items)
    }

    /// Returns the cardinality of a `PSet` word.
    ///
    /// # Safety
    /// If `set.is_heap_ptr()`, `set` must point to a live object allocated by `self`.
    pub unsafe fn pset_len(&self, set: Word) -> Result<u64, RtError> {
        self.pset_len_inner(set)
    }

    /// Returns `true` iff `set` contains `item`.
    ///
    /// # Safety
    /// `set` and `item` must be scalars or live objects allocated by `self`.
    pub unsafe fn pset_contains(&self, set: Word, item: Word) -> Result<bool, RtError> {
        self.pset_contains_inner(set, item)
    }

    /// Returns the `rank`-th element of `set` in sorted order (unretained borrow).
    ///
    /// # Safety
    /// If `set.is_heap_ptr()`, `set` must point to a live object allocated by `self`.
    pub unsafe fn pset_kth(&self, set: Word, rank: u64) -> Result<Word, RtError> {
        self.pset_kth_inner(set, rank)
    }

    /// Collects all borrowed elements of `set` in canonical sorted order.
    ///
    /// # Safety
    /// If `set.is_heap_ptr()`, `set` must point to a live object allocated by `self`.
    pub unsafe fn pset_to_vec(&self, set: Word) -> Result<Vec<Word>, RtError> {
        self.pset_to_vec_inner(set)
    }

    /// Inserts `item` into `old` with Perceus in-place reuse when unique.
    ///
    /// # Safety
    /// `old` (consumed) and `item` (borrowed) must be scalars or live objects owned by `self`.
    pub unsafe fn pset_insert(&mut self, old: Word, item: Word) -> Result<Word, RtError> {
        self.pset_insert_inner(old, item)
    }

    /// Removes `item` from `old`, returning `(new_set, was_present)`.
    ///
    /// # Safety
    /// `old` (consumed) and `item` (borrowed) must be scalars or live objects owned by `self`.
    pub unsafe fn pset_remove(&mut self, old: Word, item: Word) -> Result<(Word, bool), RtError> {
        self.pset_remove_inner(old, item)
    }

    /// Computes union `a ∪ b` of two borrowed `PSet` words.
    ///
    /// # Safety
    /// `a` and `b` must be scalars or live objects allocated by `self`.
    pub unsafe fn pset_union(&mut self, a: Word, b: Word) -> Result<Word, RtError> {
        self.pset_union_inner(a, b)
    }

    /// Computes intersection `a ∩ b` of two borrowed `PSet` words.
    ///
    /// # Safety
    /// `a` and `b` must be scalars or live objects allocated by `self`.
    pub unsafe fn pset_intersect(&mut self, a: Word, b: Word) -> Result<Word, RtError> {
        self.pset_intersect_inner(a, b)
    }

    /// Computes difference `a \ b` of two borrowed `PSet` words.
    ///
    /// # Safety
    /// `a` and `b` must be scalars or live objects allocated by `self`.
    pub unsafe fn pset_diff(&mut self, a: Word, b: Word) -> Result<Word, RtError> {
        self.pset_diff_inner(a, b)
    }

    /// Reads the [`RangeBody`] descriptor of a `Range` word.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn range_body(&self, word: Word) -> Result<RangeBody, RtError> {
        self.range_body_inner(word)
    }

    /// Returns `true` iff `word` is an open-ended range (`start..`).
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn range_is_open(&self, word: Word) -> Result<bool, RtError> {
        self.range_is_open_inner(word)
    }

    /// Returns the exact finite element count of a `Range` word, or `None` if open-ended.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn range_len(&self, word: Word) -> Result<Option<u128>, RtError> {
        self.range_len_inner(word)
    }

    /// Returns the `idx`-th integer of a `Range` word.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn range_get(&self, word: Word, idx: u64) -> Result<i64, RtError> {
        self.range_get_inner(word, idx)
    }

    /// Returns `true` iff `value` is a member of the integer arithmetic progression `word`.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn range_contains(&self, word: Word, value: i64) -> Result<bool, RtError> {
        self.range_contains_inner(word, value)
    }

    /// Allocates a sliced sub-range covering ordinal indices `[sub_start..sub_end)` of `word`.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn range_slice(
        &mut self,
        word: Word,
        sub_start: u64,
        sub_end: Option<u64>,
    ) -> Result<Word, RtError> {
        self.range_slice_inner(word, sub_start, sub_end)
    }

    /// Returns a lazy constant-space [`RangeIter`] over `word`.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn range_iter(&self, word: Word) -> Result<RangeIter, RtError> {
        self.range_iter_inner(word)
    }

    /// Allocates a balanced `WB(3, 2)` persistent sequence (`ObjTag::PamSeq`) from `items`.
    ///
    /// # Safety
    /// Every heap-pointer [`Word`] in `items` must be live and owned by `self`.
    pub unsafe fn alloc_pam_seq(&mut self, items: &[Word]) -> Result<Word, RtError> {
        self.alloc_pam_seq_inner(items)
    }

    /// Returns the element count of a `PamSeq` word in `O(1)`.
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn pam_seq_len(&self, word: Word) -> Result<u64, RtError> {
        self.pam_seq_len_inner(word)
    }
    /// Reads element `idx` of a `PamSeq` word in `O(log n)` (unretained borrow).
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn pam_seq_get(&self, word: Word, idx: u64) -> Result<Word, RtError> {
        self.pam_seq_get_inner(word, idx)
    }
    /// Slices `[lo..hi)` from a borrowed `PamSeq` in `O(log n)` time and space.
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn pam_seq_slice(&mut self, word: Word, lo: u64, hi: u64) -> Result<Word, RtError> {
        self.pam_seq_slice_inner(word, lo, hi)
    }
    /// Concatenates two borrowed `PamSeq` values in `O(log(n + m))` time and space.
    /// # Safety
    /// `a` and `b` must be scalars or live objects owned by `self`.
    pub unsafe fn pam_seq_concat(&mut self, a: Word, b: Word) -> Result<Word, RtError> {
        self.pam_seq_concat_inner(a, b)
    }
    /// Computes the exact `i64` sum over `[lo..hi)` of a `PamSeq` in `O(log n)` time.
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn pam_seq_range_sum_i64(
        &self,
        word: Word,
        lo: u64,
        hi: u64,
    ) -> Result<Option<i64>, RtError> {
        self.pam_seq_range_sum_i64_inner(word, lo, hi)
    }
    /// Collects all borrowed element words of a `PamSeq` into a `Vec`.
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object allocated by `self`.
    pub unsafe fn pam_seq_to_vec(&self, word: Word) -> Result<Vec<Word>, RtError> {
        self.pam_seq_to_vec_inner(word)
    }
    /// Returns the internal root node word of a `PamSeq` for single-pass `O(log n)` descent.
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live `PamSeq` allocated by `self`.
    pub unsafe fn pam_seq_root(&self, word: Word) -> Result<Word, RtError> {
        self.pam_seq_root_inner(word)
    }
    /// Returns the `O(1)` non-atom carrier summary bitmask of a `PamSeq`
    /// (`1 = int`, `2 = f64`, `4 = internal payload`, `8 = other`; `0 = empty/all-atom`).
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live `PamSeq` allocated by `self`.
    pub unsafe fn pam_seq_carrier_mask(&self, word: Word) -> Result<u8, RtError> {
        self.pam_seq_carrier_mask_inner(word)
    }
    /// Returns the leftmost non-atom element word of a `PamSeq` in `O(log n)` time
    /// (`Ok(None)` in `O(1)` when empty or all-atom).
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live `PamSeq` allocated by `self`.
    pub unsafe fn pam_seq_first_non_atom(&self, word: Word) -> Result<Option<Word>, RtError> {
        self.pam_seq_first_non_atom_inner(word)
    }
    /// Inspects one `PamSeqNode` during single-pass `O(log n)` descent, returning
    /// `(val, left, right, left_subtree_len)`.
    /// # Safety
    /// `node` must be `Word::unit()` or a live `PamSeqNode` reachable from `self`.
    pub unsafe fn pam_seq_step(&self, node: Word) -> Option<(Word, Word, Word, u64)> {
        self.pam_seq_step_inner(node)
    }
    /// Computes persistent structural `diff` over two borrowed `PMap`s skipping shared
    /// subtrees in `O(1)` via physical pointer identity.
    /// # Safety
    /// `old_map` and `new_map` must be live `ObjTag::PMap` objects owned by `self`.
    pub unsafe fn pmap_struct_diff(
        &mut self,
        old_map: Word,
        new_map: Word,
        atoms: PMapDiffAtoms,
    ) -> Result<Word, RtError> {
        self.pmap_struct_diff_inner(old_map, new_map, atoms)
    }
}

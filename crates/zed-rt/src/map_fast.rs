//! Perceus-unique (`rc == 1`) open-addressed Robin-Hood hash-table fast path
//! (`ObjTag::FlatMap = 22`) for transient Zed `Map(K, V)` workloads.
//!
//! Delivers `O(1)` lookup, in-place update/insert, and backward-shift deletion
//! on uniquely owned maps while preserving 100% canonical deterministic key order
//! on iteration, comparison, and hashing, and transparently converting to
//! persistent AVL [`ObjTag::PMap`] whenever structural sharing (`rc > 1`) or
//! persistent tree algebra is required.

use std::ptr::NonNull;

use crate::heap::{ObjTag, RcHeader, RtError, RtHeap};
use crate::map_fast_hash::sort_kv_checked;
use crate::word::Word;

pub use crate::map_fast_hash::FlatMapSlot;
pub(crate) use crate::map_fast_hash::read_flat_map_child_word;

#[inline]
const fn probe_dist(idx: usize, hash: u64, mask: usize) -> usize {
    idx.wrapping_sub(hash as usize) & mask
}

fn next_flat_cap(min_entries: usize) -> Result<u32, RtError> {
    if min_entries == 0 {
        return Ok(0);
    }
    let need = min_entries
        .saturating_mul(10)
        .div_ceil(7)
        .max(8)
        .next_power_of_two();
    u32::try_from(need).map_err(|_| RtError::OutOfMemory { bytes: need })
}

/// Inserts a distinct `(hash, key, val)` into `slots` (guaranteed to have free space)
/// using Robin-Hood displacement.
pub(crate) fn robin_hood_place_new(
    slots: &mut [FlatMapSlot],
    mut cur_h: u64,
    mut cur_k: Word,
    mut cur_v: Word,
) {
    let mask = slots.len() - 1;
    let mut idx = (cur_h as usize) & mask;
    let mut cur_d = 0usize;
    loop {
        let slot = slots[idx];
        if slot.hash == 0 {
            slots[idx] = FlatMapSlot {
                hash: cur_h,
                key: cur_k,
                val: cur_v,
            };
            return;
        }
        let slot_d = probe_dist(idx, slot.hash, mask);
        if cur_d > slot_d {
            slots[idx] = FlatMapSlot {
                hash: cur_h,
                key: cur_k,
                val: cur_v,
            };
            cur_h = slot.hash;
            cur_k = slot.key;
            cur_v = slot.val;
            cur_d = slot_d;
        }
        idx = (idx + 1) & mask;
        cur_d += 1;
    }
}

/// Deletes occupied slot `found_idx` via Robin-Hood backward shift (zero tombstones).
fn robin_hood_backshift_delete(slots: &mut [FlatMapSlot], found_idx: usize) {
    let mask = slots.len() - 1;
    let mut hole = found_idx;
    loop {
        let next = (hole + 1) & mask;
        let next_slot = slots[next];
        if next_slot.hash == 0 || probe_dist(next, next_slot.hash, mask) == 0 {
            slots[hole] = FlatMapSlot::EMPTY;
            return;
        }
        slots[hole] = next_slot;
        hole = next;
    }
}

enum BuildAvlTask {
    Range { lo: usize, hi: usize },
    MakeNode { key: Word, val: Word },
}

impl RtHeap {
    fn flat_map_header(&self, word: Word) -> Result<(NonNull<RcHeader>, u32, u32), RtError> {
        let (ptr, hdr) = self.live_ptr_and_header(word)?;
        if hdr.tag != ObjTag::FlatMap {
            return Err(RtError::TagMismatch {
                expected: ObjTag::FlatMap,
                actual: hdr.tag,
            });
        }
        Ok((ptr, hdr.len, hdr.cap))
    }

    /// Allocates an empty open-addressed [`ObjTag::FlatMap`] with capacity `0`.
    pub fn alloc_flat_map_empty(&mut self) -> Result<Word, RtError> {
        self.alloc_flat_map_with_cap(0)
    }

    pub(crate) fn alloc_flat_map_with_cap(&mut self, cap: u32) -> Result<Word, RtError> {
        let ptr = self.alloc_raw(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag: ObjTag::FlatMap,
            aux: 0,
            flags: 0,
            len: 0,
            cap,
            reserved: 0,
        })?;
        Self::init_flat_map_slots_empty(ptr, cap as usize);
        Ok(Self::word_from_ptr(ptr))
    }

    /// Allocates an [`ObjTag::FlatMap`] pre-sized for `entries` (last value wins on duplicates).
    pub(crate) fn alloc_flat_map_inner(
        &mut self,
        entries: &[(Word, Word)],
    ) -> Result<Word, RtError> {
        let cap = next_flat_cap(entries.len())?;
        let mut map = self.alloc_flat_map_with_cap(cap)?;
        for &(k, v) in entries {
            match self.flat_map_insert_inner(map, k, v) {
                Ok(next) => map = next,
                Err(err) => {
                    self.release_live(map);
                    return Err(err);
                }
            }
        }
        Ok(map)
    }

    /// Returns the number of entries in an [`ObjTag::FlatMap`] in `O(1)`.
    pub(crate) fn flat_map_len_inner(&self, map: Word) -> Result<u64, RtError> {
        let (_, len, _) = self.flat_map_header(map)?;
        Ok(u64::from(len))
    }

    pub(crate) fn flat_map_probe_index(
        &self,
        ptr: NonNull<RcHeader>,
        cap: usize,
        key: Word,
        hash: u64,
    ) -> Option<usize> {
        if cap == 0 {
            return None;
        }
        let slots = self.flat_map_slots_raw(ptr, cap);
        let mask = cap - 1;
        let mut idx = (hash as usize) & mask;
        let mut dist = 0usize;
        loop {
            let slot = slots[idx];
            if slot.hash == 0 || dist > probe_dist(idx, slot.hash, mask) {
                return None;
            }
            if slot.hash == hash && self.keys_equal_fast(key, slot.key).unwrap_or(false) {
                return Some(idx);
            }
            idx = (idx + 1) & mask;
            dist += 1;
        }
    }

    /// Looks up `key` in an [`ObjTag::FlatMap`] in `O(1)` expected time.
    pub(crate) fn flat_map_get_inner(&self, map: Word, key: Word) -> Result<Option<Word>, RtError> {
        let (ptr, len, cap) = self.flat_map_header(map)?;
        let hash = self.fast_word_hash(key)?;
        if len == 0 {
            return Ok(None);
        }
        let Some(idx) = self.flat_map_probe_index(ptr, cap as usize, key, hash) else {
            return Ok(None);
        };
        Ok(Some(self.flat_map_slots_raw(ptr, cap as usize)[idx].val))
    }

    /// Inserts or updates `(key, val)` in an [`ObjTag::FlatMap`].
    ///
    /// Mutates in place (`O(1)` amortized, zero allocation on update or when load
    /// factor permits) when `old` is Perceus-unique (`rc == 1`); transparently
    /// converts to persistent AVL [`ObjTag::PMap`] when `old` is shared (`rc > 1`).
    pub(crate) fn flat_map_insert_inner(
        &mut self,
        old: Word,
        key: Word,
        val: Word,
    ) -> Result<Word, RtError> {
        let (ptr, len, cap) = self.flat_map_header(old)?;
        let hash = self.fast_word_hash(key)?;
        if !val.is_scalar() {
            self.header_inner(val)?;
        }
        // Retain key & val BEFORE inspecting uniqueness so self-insertion triggers conversion.
        self.retain_live(key);
        self.retain_live(val);
        if !self.is_unique_ptr(ptr) {
            return self.flat_map_insert_shared(old, key, val);
        }
        if let Some(found) = self.flat_map_probe_index(ptr, cap as usize, key, hash) {
            let old_val = {
                let slots = self.flat_map_slots_mut_raw(ptr, cap as usize);
                let prev = slots[found].val;
                slots[found].val = val;
                prev
            };
            self.bump_reuse_count();
            self.release_live(key);
            self.release_live(old_val);
            return Ok(old);
        }
        let next_len = len.saturating_add(1);
        if cap > 0 && (next_len as usize).saturating_mul(10) <= (cap as usize).saturating_mul(7) {
            let slots = self.flat_map_slots_mut_raw(ptr, cap as usize);
            robin_hood_place_new(slots, hash, key, val);
            self.set_header_len(ptr, next_len);
            self.bump_reuse_count();
            return Ok(old);
        }
        self.flat_map_grow_and_insert(old, ptr, len, cap, hash, key, val)
    }

    fn flat_map_insert_shared(&mut self, old: Word, key: Word, val: Word) -> Result<Word, RtError> {
        let pmap = match self.flat_map_to_pmap_inner(old) {
            Ok(p) => p,
            Err(err) => {
                self.release_live(key);
                self.release_live(val);
                return Err(err);
            }
        };
        let res = self.pmap_insert_inner(pmap, key, val);
        self.release_live(key);
        self.release_live(val);
        match res {
            Ok(out) => {
                self.release_live(old);
                Ok(out)
            }
            Err(err) => {
                self.release_live(pmap);
                Err(err)
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "internal grow helper moves uniquely owned FlatMap slots into doubled table"
    )]
    pub(crate) fn flat_map_grow_and_insert(
        &mut self,
        old: Word,
        old_ptr: NonNull<RcHeader>,
        old_len: u32,
        old_cap: u32,
        hash: u64,
        key: Word,
        val: Word,
    ) -> Result<Word, RtError> {
        let Some(new_cap) = (if old_cap == 0 {
            Some(8u32)
        } else {
            old_cap.checked_mul(2)
        }) else {
            self.release_live(key);
            self.release_live(val);
            return Err(RtError::OutOfMemory { bytes: usize::MAX });
        };
        let new_word = match self.alloc_flat_map_with_cap(new_cap) {
            Ok(w) => w,
            Err(err) => {
                self.release_live(key);
                self.release_live(val);
                return Err(err);
            }
        };
        let new_ptr = Self::ptr_of(new_word)?;
        for i in 0..(old_cap as usize) {
            let slot = {
                let old_slots = self.flat_map_slots_mut_raw(old_ptr, old_cap as usize);
                let s = old_slots[i];
                if s.hash != 0 {
                    old_slots[i] = FlatMapSlot::EMPTY;
                }
                s
            };
            if slot.hash != 0 {
                let new_slots = self.flat_map_slots_mut_raw(new_ptr, new_cap as usize);
                robin_hood_place_new(new_slots, slot.hash, slot.key, slot.val);
            }
        }
        let new_slots = self.flat_map_slots_mut_raw(new_ptr, new_cap as usize);
        robin_hood_place_new(new_slots, hash, key, val);
        self.set_header_len(new_ptr, old_len + 1);
        self.set_header_len(old_ptr, 0);
        self.release_live(old);
        Ok(new_word)
    }

    /// Removes `key` from an [`ObjTag::FlatMap`], returning `(new_map, removed_val)`.
    pub(crate) fn flat_map_remove_inner(
        &mut self,
        old: Word,
        key: Word,
    ) -> Result<(Word, Option<Word>), RtError> {
        let (ptr, len, cap) = self.flat_map_header(old)?;
        let hash = self.fast_word_hash(key)?;
        if len == 0 {
            return Ok((old, None));
        }
        let Some(found) = self.flat_map_probe_index(ptr, cap as usize, key, hash) else {
            return Ok((old, None));
        };
        if !self.is_unique_ptr(ptr) {
            let pmap = self.flat_map_to_pmap_inner(old)?;
            let res = self.pmap_remove_inner(pmap, key)?;
            self.release_live(old);
            return Ok(res);
        }
        let (removed_key, removed_val) = {
            let slots = self.flat_map_slots_mut_raw(ptr, cap as usize);
            let s = slots[found];
            robin_hood_backshift_delete(slots, found);
            (s.key, s.val)
        };
        self.set_header_len(ptr, len - 1);
        self.bump_reuse_count();
        self.release_live(removed_key);
        Ok((old, Some(removed_val)))
    }

    /// Collects all `(key, val)` pairs of an [`ObjTag::FlatMap`] sorted in Zed's
    /// canonical ascending key order (`O(N log N)` deterministic).
    pub(crate) fn flat_map_entries_sorted_inner(
        &self,
        map: Word,
    ) -> Result<Vec<(Word, Word)>, RtError> {
        let (ptr, len, cap) = self.flat_map_header(map)?;
        let mut out = Vec::with_capacity(len as usize);
        for slot in self.flat_map_slots_raw(ptr, cap as usize) {
            if slot.hash != 0 {
                out.push((slot.key, slot.val));
            }
        }
        sort_kv_checked(self, &mut out)?;
        Ok(out)
    }

    /// Converts an [`ObjTag::FlatMap`] (borrowed) into a strictly balanced persistent
    /// AVL [`ObjTag::PMap`] in `O(N log N)` (linear bottom-up tree construction after sort).
    pub(crate) fn flat_map_to_pmap_inner(&mut self, map: Word) -> Result<Word, RtError> {
        let entries = self.flat_map_entries_sorted_inner(map)?;
        if entries.is_empty() {
            return self.alloc_pmap_empty();
        }
        let mut tasks = vec![BuildAvlTask::Range {
            lo: 0,
            hi: entries.len(),
        }];
        let mut results: Vec<Word> = Vec::new();
        while let Some(task) = tasks.pop() {
            match task {
                BuildAvlTask::Range { lo, hi } => {
                    if lo >= hi {
                        results.push(Word::unit());
                    } else {
                        let mid = lo + (hi - lo) / 2;
                        let (k, v) = entries[mid];
                        tasks.push(BuildAvlTask::MakeNode { key: k, val: v });
                        tasks.push(BuildAvlTask::Range { lo: mid + 1, hi });
                        tasks.push(BuildAvlTask::Range { lo, hi: mid });
                    }
                }
                BuildAvlTask::MakeNode { key, val } => {
                    let right = results.pop().unwrap_or_else(Word::unit);
                    let left = results.pop().unwrap_or_else(Word::unit);
                    self.retain_live(key);
                    self.retain_live(val);
                    match self.alloc_pmap_node_owned(key, val, left, right) {
                        Ok(node) => results.push(node),
                        Err(err) => {
                            for w in results {
                                self.release_live(w);
                            }
                            return Err(err);
                        }
                    }
                }
            }
        }
        let root = results.pop().unwrap_or_else(Word::unit);
        self.alloc_tree_wrapper(ObjTag::PMap, root)
    }

    pub(crate) fn flat_map_kth_inner(&self, map: Word, rank: u64) -> Result<(Word, Word), RtError> {
        let entries = self.flat_map_entries_sorted_inner(map)?;
        let idx = usize::try_from(rank).unwrap_or(usize::MAX);
        entries.get(idx).copied().ok_or(RtError::OutOfBounds {
            index: idx,
            len: entries.len(),
        })
    }

    /// Returns `true` iff `word` is a live [`ObjTag::FlatMap`].
    #[inline]
    pub(crate) fn is_flat_map_word(&self, word: Word) -> bool {
        word.is_heap_ptr()
            && self
                .header_inner(word)
                .is_ok_and(|h| h.tag == ObjTag::FlatMap)
    }

    /// Allocates an open-addressed [`ObjTag::FlatMap`] retaining all `(key, val)` pairs.
    ///
    /// # Safety
    /// Every heap-pointer [`Word`] in `entries` must be live and owned by `self`.
    #[expect(
        unsafe_code,
        reason = "public unsafe-contract raw-Word RtHeap FlatMap constructor"
    )]
    pub unsafe fn alloc_flat_map(&mut self, entries: &[(Word, Word)]) -> Result<Word, RtError> {
        self.alloc_flat_map_inner(entries)
    }

    /// Materializes a borrowed [`ObjTag::FlatMap`] into a persistent AVL [`ObjTag::PMap`].
    ///
    /// # Safety
    /// If `map.is_heap_ptr()`, `map` must point to a live object allocated by `self`.
    #[expect(
        unsafe_code,
        reason = "public unsafe-contract raw-Word RtHeap FlatMap-to-PMap conversion"
    )]
    pub unsafe fn flat_map_to_pmap(&mut self, map: Word) -> Result<Word, RtError> {
        self.flat_map_to_pmap_inner(map)
    }
}

/// Byte size of one inline [`FlatMapSlot`] entry (`40` bytes).
pub const FLAT_MAP_SLOT_SIZE: usize = std::mem::size_of::<FlatMapSlot>();
/// Byte offset of `FlatMapSlot::hash` (`0`).
pub const FLAT_MAP_SLOT_HASH_OFF: usize = std::mem::offset_of!(FlatMapSlot, hash);
/// Byte offset of `FlatMapSlot::key` (`8`).
pub const FLAT_MAP_SLOT_KEY_OFF: usize = std::mem::offset_of!(FlatMapSlot, key);
/// Byte offset of `FlatMapSlot::val` (`24`).
pub const FLAT_MAP_SLOT_VAL_OFF: usize = std::mem::offset_of!(FlatMapSlot, val);
/// Byte offset of `RcHeader::len` (`12`) inside an [`ObjTag::FlatMap`] object.
pub const FLAT_MAP_HDR_LEN_OFF: usize = std::mem::offset_of!(RcHeader, len);
/// Byte offset of `RcHeader::cap` (`16`) inside an [`ObjTag::FlatMap`] object.
pub const FLAT_MAP_HDR_CAP_OFF: usize = std::mem::offset_of!(RcHeader, cap);
/// Byte offset of the first [`FlatMapSlot`] after [`RcHeader`] (`24`).
pub const FLAT_MAP_SLOTS_OFF: usize = std::mem::size_of::<RcHeader>();
/// Canonical 64-bit hash seed for `Int` keys (matches `map_fast_hash::H_INT`).
pub const FLAT_MAP_H_INT: u64 = 0xa409_3822_299f_31d0;
/// Canonical 64-bit hash seed for `SmallString`/`Rope` keys (matches `map_fast_hash::H_STR`).
pub const FLAT_MAP_H_STR: u64 = 0xbe54_66cf_34e9_0c6c;
/// Canonical 64-bit multiplicative mixer constant (matches `map_fast_hash::H_MUL`).
pub const FLAT_MAP_H_MUL: u64 = 0x9e37_79b9_7f4a_7c15;
/// Canonical 64-bit FNV-1a prime for byte streaming (matches `map_fast_hash`).
pub const FLAT_MAP_FNV_PRIME: u64 = 0x0100_0000_01b3;
/// Canonical SplitMix64 finalizer constants (matches `map_fast_hash::mix64`).
pub const FLAT_MAP_MIX1: u64 = 0xbf58_476d_1ce4_e5b9;
/// Second SplitMix64 finalizer multiplier.
pub const FLAT_MAP_MIX2: u64 = 0x94d0_49bb_1331_11eb;

const _: () = {
    assert!(FLAT_MAP_SLOT_SIZE == 40);
    assert!(FLAT_MAP_SLOT_HASH_OFF == 0);
    assert!(FLAT_MAP_SLOT_KEY_OFF == 8);
    assert!(FLAT_MAP_SLOT_VAL_OFF == 24);
    assert!(FLAT_MAP_HDR_LEN_OFF == 12);
    assert!(FLAT_MAP_HDR_CAP_OFF == 16);
    assert!(FLAT_MAP_SLOTS_OFF == 24);
};

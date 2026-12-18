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
pub(crate) use crate::map_fast_hash::robin_hood_place_new;
use crate::map_fast_hash::{
    probe_dist, robin_hood_backshift_delete, robin_hood_displace_from, select_kth_kv_checked,
    sort_kv_checked,
};
use crate::word::Word;

pub(crate) use crate::map_fast_hash::read_flat_map_child_word;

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
    #[cfg(test)]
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
    ) -> Result<Option<usize>, RtError> {
        if cap == 0 {
            return Ok(None);
        }
        let slots = self.flat_map_slots_raw(ptr, cap);
        let mask = cap - 1;
        let mut idx = (hash as usize) & mask;
        let mut dist = 0usize;
        loop {
            let slot = slots[idx];
            if slot.hash == 0 || dist > probe_dist(idx, slot.hash, mask) {
                return Ok(None);
            }
            if slot.hash == hash && self.keys_equal_fast(key, slot.key)? {
                return Ok(Some(idx));
            }
            idx = (idx + 1) & mask;
            dist += 1;
        }
    }

    /// Looks up `key` in a pre-validated [`ObjTag::FlatMap`] in `O(1)` expected time.
    #[inline]
    pub(crate) fn flat_map_get_ptr(
        &self,
        ptr: NonNull<RcHeader>,
        len: u32,
        cap: u32,
        key: Word,
    ) -> Result<Option<Word>, RtError> {
        let hash = self.fast_word_hash(key)?;
        if len == 0 {
            return Ok(None);
        }
        let slots = self.flat_map_slots_raw(ptr, cap as usize);
        let mask = (cap as usize) - 1;
        let mut idx = (hash as usize) & mask;
        let mut dist = 0usize;
        loop {
            let slot = slots[idx];
            if slot.hash == 0 || dist > probe_dist(idx, slot.hash, mask) {
                return Ok(None);
            }
            if slot.hash == hash && self.keys_equal_fast(key, slot.key)? {
                return Ok(Some(slot.val));
            }
            idx = (idx + 1) & mask;
            dist += 1;
        }
    }

    /// Looks up `key` in an [`ObjTag::FlatMap`] in `O(1)` expected time.
    #[cfg(test)]
    pub(crate) fn flat_map_get_inner(&self, map: Word, key: Word) -> Result<Option<Word>, RtError> {
        let (ptr, len, cap) = self.flat_map_header(map)?;
        self.flat_map_get_ptr(ptr, len, cap, key)
    }

    /// Inserts or updates `(key, val)` in a pre-validated [`ObjTag::FlatMap`].
    #[inline]
    pub(crate) fn flat_map_insert_ptr(
        &mut self,
        old: Word,
        ptr: NonNull<RcHeader>,
        len: u32,
        cap: u32,
        key: Word,
        val: Word,
    ) -> Result<Word, RtError> {
        let hash = self.fast_word_hash(key)?;
        if !val.is_scalar() {
            self.header_inner(val)?;
            self.retain_live(val);
        }
        if !key.is_scalar() {
            self.retain_live(key);
        }
        if !self.is_unique_ptr(ptr) {
            return self.flat_map_insert_shared(old, key, val);
        }
        if cap == 0 {
            return self.flat_map_grow_and_insert(old, ptr, len, cap, hash, key, val);
        }
        let cap_u = cap as usize;
        let mask = cap_u - 1;
        let mut idx = (hash as usize) & mask;
        let mut dist = 0usize;
        loop {
            let slot = self.flat_map_slots_raw(ptr, cap_u)[idx];
            if slot.hash == 0 || dist > probe_dist(idx, slot.hash, mask) {
                let next_len = len.saturating_add(1);
                if (next_len as usize).saturating_mul(10) <= cap_u.saturating_mul(7) {
                    let slots = self.flat_map_slots_mut_raw(ptr, cap_u);
                    robin_hood_displace_from(slots, idx, dist, hash, key, val);
                    self.set_header_len(ptr, next_len);
                    self.bump_reuse_count();
                    return Ok(old);
                }
                return self.flat_map_grow_and_insert(old, ptr, len, cap, hash, key, val);
            }
            if slot.hash == hash {
                let eq = match self.keys_equal_fast(key, slot.key) {
                    Ok(b) => b,
                    Err(err) => {
                        self.release_live(key);
                        self.release_live(val);
                        return Err(err);
                    }
                };
                if eq {
                    let old_val = slot.val;
                    self.flat_map_slots_mut_raw(ptr, cap_u)[idx].val = val;
                    self.bump_reuse_count();
                    if !key.is_scalar() {
                        self.release_live(key);
                    }
                    if !old_val.is_scalar() {
                        self.release_live(old_val);
                    }
                    return Ok(old);
                }
            }
            idx = (idx + 1) & mask;
            dist += 1;
        }
    }

    /// Inserts or updates `(key, val)` in an [`ObjTag::FlatMap`].
    pub(crate) fn flat_map_insert_inner(
        &mut self,
        old: Word,
        key: Word,
        val: Word,
    ) -> Result<Word, RtError> {
        let (ptr, len, cap) = self.flat_map_header(old)?;
        self.flat_map_insert_ptr(old, ptr, len, cap, key, val)
    }

    #[cold]
    #[inline(never)]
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
    #[cold]
    #[inline(never)]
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
        let Some(found) = self.flat_map_probe_index(ptr, cap as usize, key, hash)? else {
            return Ok((old, None));
        };
        if !self.is_unique_ptr(ptr) {
            let pmap = self.flat_map_to_pmap_inner(old)?;
            let res = match self.pmap_remove_inner(pmap, key) {
                Ok(r) => r,
                Err(err) => {
                    self.release_live(pmap);
                    return Err(err);
                }
            };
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
        let (ptr, len, cap) = self.flat_map_header(map)?;
        let total = len as usize;
        let idx = usize::try_from(rank).unwrap_or(usize::MAX);
        if idx >= total {
            return Err(RtError::OutOfBounds {
                index: idx,
                len: total,
            });
        }
        let mut entries = Vec::with_capacity(total);
        for slot in self.flat_map_slots_raw(ptr, cap as usize) {
            if slot.hash != 0 {
                entries.push((slot.key, slot.val));
            }
        }
        select_kth_kv_checked(self, &mut entries, idx)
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

pub use crate::map_fast_hash::{
    FLAT_MAP_FNV_PRIME, FLAT_MAP_H_INT, FLAT_MAP_H_MUL, FLAT_MAP_H_STR, FLAT_MAP_HDR_CAP_OFF,
    FLAT_MAP_HDR_LEN_OFF, FLAT_MAP_MIX1, FLAT_MAP_MIX2, FLAT_MAP_SLOT_HASH_OFF,
    FLAT_MAP_SLOT_KEY_OFF, FLAT_MAP_SLOT_SIZE, FLAT_MAP_SLOT_VAL_OFF, FLAT_MAP_SLOTS_OFF,
    FlatMapSlot,
};

#[cfg(test)]
#[path = "map_fast_tests.rs"]
mod tests;

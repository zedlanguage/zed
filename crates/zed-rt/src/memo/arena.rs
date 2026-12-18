//! Sequential-downgrade `@memoizationArena` (`design/05-05 §4.2(3)`).
//!
//! Uses a plain non-atomic power-of-two open-addressed index table paired with
//! an insertion-ordered dense entry slab holding exact linear [`OwnedWord`]
//! handles. Reclaims every retained value deterministically in a single
//! [`MemoArena::release_all`] call (`live_objects() == 0`).

use std::mem::size_of;
use std::sync::atomic::{Ordering, compiler_fence};

use crate::heap::RtHeap;
use crate::memo::{
    ArenaPolicy, FactAddr, FactHasher, MemoEntryMeta, MemoError, MemoLimits, MemoStats,
    scrub_u32_slice,
};
use crate::owned::{OwnedWord, WordRef};

pub(super) const SLOT_EMPTY: u32 = u32::MAX;
pub(super) const MIN_TABLE_CAP: usize = 8;

pub(super) struct MemoEntry {
    pub(super) fact_addr: FactAddr,
    pub(super) value_digest: FactAddr,
    pub(super) value: OwnedWord,
    pub(super) epoch: u64,
    pub(super) last_accessed_epoch: u64,
}

impl MemoEntry {
    pub(super) const fn empty() -> Self {
        Self {
            fact_addr: FactAddr::ZERO,
            value_digest: FactAddr::ZERO,
            value: OwnedWord::unit(),
            epoch: 0,
            last_accessed_epoch: 0,
        }
    }

    pub(super) const fn meta(&self) -> MemoEntryMeta {
        MemoEntryMeta {
            fact_addr: self.fact_addr,
            value_digest: self.value_digest,
            epoch: self.epoch,
            last_accessed_epoch: self.last_accessed_epoch,
        }
    }

    pub(super) fn scrub(&mut self) {
        self.fact_addr.scrub_in_place();
        self.value_digest.scrub_in_place();
        self.value = OwnedWord::unit();
        self.epoch = 0;
        self.last_accessed_epoch = 0;
        compiler_fence(Ordering::SeqCst);
        std::hint::black_box(&*self);
    }
}

/// Sequential `@memoizationArena` caching runtime [`OwnedWord`] values keyed by
/// 256-bit [`FactAddr`] digests with exact RC ownership, early-cutoff updates,
/// epoch eviction, budget limits, and optional `@cryptosafe` scrubbing.
pub struct MemoArena {
    pub(super) indices: Vec<u32>,
    pub(super) entries: Vec<MemoEntry>,
    pub(super) heap_id: u64,
    pub(super) limits: MemoLimits,
    pub(super) policy: ArenaPolicy,
    pub(super) stats: MemoStats,
}

impl Default for MemoArena {
    fn default() -> Self {
        Self::new()
    }
}

impl MemoArena {
    /// Creates an empty unbounded [`MemoArena`] under [`ArenaPolicy::Standard`].
    #[must_use]
    pub const fn new() -> Self {
        Self::with_config(MemoLimits::unbounded(), ArenaPolicy::Standard)
    }

    /// Creates an empty [`MemoArena`] with explicit [`MemoLimits`] and [`ArenaPolicy`].
    #[must_use]
    pub const fn with_config(limits: MemoLimits, policy: ArenaPolicy) -> Self {
        Self {
            indices: Vec::new(),
            entries: Vec::new(),
            heap_id: 0,
            limits,
            policy,
            stats: MemoStats {
                entries: 0,
                capacity: 0,
                hits: 0,
                misses: 0,
                inserts: 0,
                cutoff_hits: 0,
                cutoff_updates: 0,
                evictions: 0,
                bytes_used: 0,
                resizes: 0,
            },
        }
    }

    /// Returns the number of live cached entries.
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` iff no entries are currently cached.
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Returns the currently allocated open-addressed bucket capacity.
    #[inline]
    #[must_use]
    pub fn capacity(&self) -> usize {
        self.indices.len()
    }

    /// Returns the configured [`ArenaPolicy`].
    #[inline]
    #[must_use]
    pub const fn policy(&self) -> ArenaPolicy {
        self.policy
    }

    /// Returns the configured [`MemoLimits`].
    #[inline]
    #[must_use]
    pub const fn limits(&self) -> MemoLimits {
        self.limits
    }

    /// Returns a snapshot of deterministic arena telemetry counters.
    #[inline]
    #[must_use]
    pub const fn stats(&self) -> MemoStats {
        self.stats
    }

    /// Iterates cached entry metadata in deterministic insertion order.
    pub fn iter_meta(&self) -> impl ExactSizeIterator<Item = MemoEntryMeta> + '_ {
        self.entries.iter().map(MemoEntry::meta)
    }

    /// Zero-allocation read-only lookup borrowing the cached value on `heap`.
    #[inline]
    pub fn get_ref<'a>(
        &'a self,
        heap: &'a RtHeap,
        key: FactAddr,
    ) -> Result<Option<(WordRef<'a>, MemoEntryMeta)>, MemoError> {
        self.check_heap_binding(heap)?;
        let Some(entry_idx) = self.find_entry_idx(key) else {
            return Ok(None);
        };
        let entry = &self.entries[entry_idx];
        let wref = entry.value.as_ref(heap)?;
        Ok(Some((wref, entry.meta())))
    }

    /// Zero-allocation lookup updating hit/miss telemetry and `last_accessed_epoch`.
    #[inline]
    pub fn get_and_touch<'a>(
        &'a mut self,
        heap: &'a RtHeap,
        key: FactAddr,
        current_epoch: u64,
    ) -> Result<Option<(WordRef<'a>, MemoEntryMeta)>, MemoError> {
        self.check_heap_binding(heap)?;
        let Some(entry_idx) = self.find_entry_idx(key) else {
            self.stats.misses += 1;
            return Ok(None);
        };
        self.stats.hits += 1;
        let entry = &mut self.entries[entry_idx];
        if entry.last_accessed_epoch != current_epoch {
            entry.last_accessed_epoch = current_epoch;
        }
        let meta = entry.meta();
        let wref = entry.value.as_ref(heap)?;
        Ok(Some((wref, meta)))
    }

    /// Looks up `key` and retains an independent [`OwnedWord`] copy on `heap`.
    pub fn get_retained(
        &mut self,
        heap: &mut RtHeap,
        key: FactAddr,
        current_epoch: u64,
    ) -> Result<Option<(OwnedWord, MemoEntryMeta)>, MemoError> {
        self.check_heap_binding(heap)?;
        let Some(entry_idx) = self.find_entry_idx(key) else {
            self.stats.misses += 1;
            return Ok(None);
        };
        self.stats.hits += 1;
        let entry = &mut self.entries[entry_idx];
        entry.last_accessed_epoch = current_epoch;
        let meta = entry.meta();
        let retained = heap.retain_owned(&entry.value)?;
        Ok(Some((retained, meta)))
    }

    /// Inserts `value` under `key`, computing its canonical BLAKE3 value digest.
    ///
    /// Returns any replaced prior [`OwnedWord`] so the caller can release it;
    /// on failure returns `(value, err)` untouched so zero RC handles leak.
    pub fn insert(
        &mut self,
        heap: &RtHeap,
        key: FactAddr,
        value: OwnedWord,
        epoch: u64,
    ) -> Result<Option<OwnedWord>, (OwnedWord, MemoError)> {
        let val_digest = match value
            .as_ref(heap)
            .map_err(MemoError::Heap)
            .and_then(|r| FactHasher::hash_word(heap, r))
        {
            Ok(d) => d,
            Err(err) => return Err((value, err)),
        };
        self.insert_with_digest(heap, key, value, val_digest, epoch)
    }

    /// Inserts `value` paired with a caller-supplied canonical `value_digest`.
    pub fn insert_with_digest(
        &mut self,
        heap: &RtHeap,
        key: FactAddr,
        value: OwnedWord,
        value_digest: FactAddr,
        epoch: u64,
    ) -> Result<Option<OwnedWord>, (OwnedWord, MemoError)> {
        if let Err(err) = self.check_value_heap(heap, &value) {
            return Err((value, err));
        }
        if let Some(entry_idx) = self.find_entry_idx(key) {
            self.commit_heap_binding(heap, &value);
            let entry = &mut self.entries[entry_idx];
            let prev = std::mem::replace(&mut entry.value, value);
            entry.value_digest = value_digest;
            entry.epoch = epoch;
            entry.last_accessed_epoch = epoch;
            return Ok(Some(prev));
        }
        if let Err(err) = self.ensure_capacity_for_one() {
            return Err((value, err));
        }
        let idx = self.entries.len();
        let idx_u32 = match u32::try_from(idx) {
            Ok(v) if v < SLOT_EMPTY => v,
            _ => return Err((value, MemoError::CapacityOverflow)),
        };
        self.commit_heap_binding(heap, &value);
        self.push_entry(MemoEntry {
            fact_addr: key,
            value_digest,
            value,
            epoch,
            last_accessed_epoch: epoch,
        });
        self.insert_index_slot(key, idx_u32);
        self.stats.inserts += 1;
        self.sync_usage_stats();
        Ok(None)
    }

    /// Ensures `key` is cached, evaluating `compute(heap)` once on miss, and
    /// returns the entry's [`MemoEntryMeta`].
    ///
    /// Releases the exclusive `&mut RtHeap` borrow immediately on return so
    /// callers can inspect the cached value via [`Self::get_ref`] with zero
    /// extra RC traffic. On budget or hashing errors after `compute` succeeds,
    /// releases the newly computed [`OwnedWord`] on `heap` before returning `Err`.
    pub fn get_or_insert_with<F>(
        &mut self,
        heap: &mut RtHeap,
        key: FactAddr,
        epoch: u64,
        compute: F,
    ) -> Result<MemoEntryMeta, MemoError>
    where
        F: FnOnce(&mut RtHeap) -> Result<OwnedWord, MemoError>,
    {
        if let Some(meta) = self.try_touch_before_compute(heap, key, epoch)? {
            return Ok(meta);
        }
        let computed = compute(heap)?;
        self.finish_computed_insert(heap, key, computed, epoch)
    }

    fn try_touch_before_compute(
        &mut self,
        heap: &RtHeap,
        key: FactAddr,
        epoch: u64,
    ) -> Result<Option<MemoEntryMeta>, MemoError> {
        self.check_heap_binding(heap)?;
        if let Some(entry_idx) = self.find_entry_idx(key) {
            self.stats.hits += 1;
            let entry = &mut self.entries[entry_idx];
            entry.last_accessed_epoch = epoch;
            return Ok(Some(entry.meta()));
        }
        self.stats.misses += 1;
        Ok(None)
    }

    fn finish_computed_insert(
        &mut self,
        heap: &mut RtHeap,
        key: FactAddr,
        computed: OwnedWord,
        epoch: u64,
    ) -> Result<MemoEntryMeta, MemoError> {
        if let Err((owned, err)) = self.insert(heap, key, computed, epoch) {
            let _ = heap.release(owned);
            return Err(err);
        }
        Ok(self.entries[self.entries.len() - 1].meta())
    }

    #[inline]
    pub(super) fn check_heap_binding(&self, heap: &RtHeap) -> Result<(), MemoError> {
        if self.heap_id != 0 && self.heap_id != heap.heap_id() {
            return Err(MemoError::HeapMismatch);
        }
        Ok(())
    }

    pub(super) fn check_value_heap(
        &self,
        heap: &RtHeap,
        value: &OwnedWord,
    ) -> Result<(), MemoError> {
        heap.check_owned(value)?;
        self.check_heap_binding(heap)
    }

    pub(super) fn commit_heap_binding(&mut self, heap: &RtHeap, value: &OwnedWord) {
        if value.is_heap_ptr() && self.heap_id == 0 {
            self.heap_id = heap.heap_id();
        }
    }

    #[inline]
    pub(super) fn find_entry_idx(&self, key: FactAddr) -> Option<usize> {
        if self.indices.is_empty() {
            return None;
        }
        let mask = self.indices.len() - 1;
        let mut slot = (key.u64_prefix() as usize) & mask;
        loop {
            let raw = self.indices[slot];
            if raw == SLOT_EMPTY {
                return None;
            }
            let idx = raw as usize;
            if self.entries[idx].fact_addr == key {
                return Some(idx);
            }
            slot = (slot + 1) & mask;
        }
    }

    fn ensure_capacity_for_one(&mut self) -> Result<(), MemoError> {
        let next_entries = self.entries.len() + 1;
        if let Some(lim) = self.limits.max_entries
            && next_entries > lim
        {
            return Err(MemoError::EntryLimitExceeded { limit_entries: lim });
        }
        let cur_cap = self.indices.len();
        let need_grow = cur_cap == 0 || next_entries.saturating_mul(10) > cur_cap.saturating_mul(7);
        let target_cap = if !need_grow {
            cur_cap
        } else if cur_cap == 0 {
            MIN_TABLE_CAP
        } else {
            cur_cap.checked_mul(2).ok_or(MemoError::CapacityOverflow)?
        };
        let req_bytes = projected_bytes(target_cap, next_entries);
        if let Some(limit_bytes) = self.limits.max_bytes
            && req_bytes > limit_bytes
        {
            return Err(MemoError::BudgetExceeded {
                requested_bytes: req_bytes,
                limit_bytes,
            });
        }
        if need_grow {
            self.grow_indices(target_cap, cur_cap);
        }
        Ok(())
    }

    fn grow_indices(&mut self, target_cap: usize, cur_cap: usize) {
        let mut next_indices = vec![SLOT_EMPTY; target_cap];
        let mask = target_cap - 1;
        for (idx, entry) in self.entries.iter().enumerate() {
            let mut slot = (entry.fact_addr.u64_prefix() as usize) & mask;
            while next_indices[slot] != SLOT_EMPTY {
                slot = (slot + 1) & mask;
            }
            next_indices[slot] = idx as u32;
        }
        if self.policy == ArenaPolicy::CryptoWipeOnDrop {
            scrub_u32_slice(&mut self.indices);
        }
        self.indices = next_indices;
        if cur_cap > 0 {
            self.stats.resizes += 1;
        }
    }

    fn insert_index_slot(&mut self, key: FactAddr, entry_idx: u32) {
        let mask = self.indices.len() - 1;
        let mut slot = (key.u64_prefix() as usize) & mask;
        while self.indices[slot] != SLOT_EMPTY {
            slot = (slot + 1) & mask;
        }
        self.indices[slot] = entry_idx;
    }

    pub(super) fn rebuild_indices_in_place(&mut self) {
        if self.policy == ArenaPolicy::CryptoWipeOnDrop {
            scrub_u32_slice(&mut self.indices);
        }
        self.indices.fill(SLOT_EMPTY);
        let mask = self.indices.len() - 1;
        for (idx, entry) in self.entries.iter().enumerate() {
            let mut slot = (entry.fact_addr.u64_prefix() as usize) & mask;
            while self.indices[slot] != SLOT_EMPTY {
                slot = (slot + 1) & mask;
            }
            self.indices[slot] = idx as u32;
        }
    }

    pub(super) fn sync_usage_stats(&mut self) {
        self.stats.entries = self.entries.len();
        self.stats.capacity = self.indices.len();
        self.stats.bytes_used = projected_bytes(self.indices.len(), self.entries.len());
    }
}

fn projected_bytes(index_cap: usize, entry_count: usize) -> usize {
    index_cap
        .saturating_mul(size_of::<u32>())
        .saturating_add(entry_count.saturating_mul(size_of::<MemoEntry>()))
}

impl Drop for MemoArena {
    /// Non-panicking teardown (`RUST_STANDARDS.md`): scrubs metadata under
    /// [`ArenaPolicy::CryptoWipeOnDrop`] without panicking even if callers
    /// skipped [`MemoArena::release_all`].
    fn drop(&mut self) {
        if self.policy == ArenaPolicy::CryptoWipeOnDrop {
            for entry in &mut self.entries {
                entry.scrub();
            }
            scrub_u32_slice(&mut self.indices);
        }
    }
}

//! Early-cutoff updates, `@cryptosafe` slab growth/scrubbing, epoch eviction,
//! and single-point boundary teardown for [`MemoArena`] (`design/03-05 §5.4`,
//! `design/05-05 §4.2`).

use crate::heap::RtHeap;
use crate::memo::arena::{MIN_TABLE_CAP, MemoArena, MemoEntry};
use crate::memo::{ArenaPolicy, CutoffResult, FactAddr, FactHasher, MemoError, scrub_u32_slice};
use crate::owned::OwnedWord;

impl MemoArena {
    /// Pushes `entry`, scrubbing the old `Vec<MemoEntry>` backing slab in place
    /// before reallocation whenever [`ArenaPolicy::CryptoWipeOnDrop`] is active.
    pub(super) fn push_entry(&mut self, entry: MemoEntry) {
        if self.policy == ArenaPolicy::CryptoWipeOnDrop
            && self.entries.len() == self.entries.capacity()
        {
            let next_cap = self.entries.capacity().saturating_mul(2).max(MIN_TABLE_CAP);
            let mut next = Vec::with_capacity(next_cap);
            let mut old = std::mem::take(&mut self.entries);
            for slot in &mut old {
                let moved = std::mem::replace(slot, MemoEntry::empty());
                slot.scrub();
                next.push(moved);
            }
            self.entries = next;
        }
        self.entries.push(entry);
    }

    /// Adapton / BSalaC early-cutoff update (`design/03-05 §5.4`).
    ///
    /// - If `key` is already cached and `new_value` matches both canonical BLAKE3
    ///   digest and structural equality (`inspect_words_eq`), releases `new_value`
    ///   on `heap` immediately and returns [`CutoffResult::Unchanged`].
    /// - Otherwise installs `new_value`, releases any prior value on `heap`, and
    ///   returns [`CutoffResult::Updated`].
    /// - On error (closure, cross-heap mismatch, budget exceeded), returns
    ///   `(new_value, err)` untouched so zero [`OwnedWord`] handles ever leak.
    pub fn cutoff_update(
        &mut self,
        heap: &mut RtHeap,
        key: FactAddr,
        new_value: OwnedWord,
        new_epoch: u64,
    ) -> Result<CutoffResult, (OwnedWord, MemoError)> {
        let new_digest = match new_value
            .as_ref(heap)
            .map_err(MemoError::Heap)
            .and_then(|r| FactHasher::hash_word(heap, r))
        {
            Ok(d) => d,
            Err(err) => return Err((new_value, err)),
        };
        if let Err(err) = self.check_value_heap(heap, &new_value) {
            return Err((new_value, err));
        }
        if let Some(entry_idx) = self.find_entry_idx(key) {
            return self.cutoff_existing_entry(heap, entry_idx, new_value, new_digest, new_epoch);
        }
        self.insert_with_digest(heap, key, new_value, new_digest, new_epoch)?;
        self.stats.cutoff_updates += 1;
        Ok(CutoffResult::Updated {
            epoch: new_epoch,
            prev_digest: None,
            new_digest,
        })
    }

    fn cutoff_existing_entry(
        &mut self,
        heap: &mut RtHeap,
        entry_idx: usize,
        new_value: OwnedWord,
        new_digest: FactAddr,
        new_epoch: u64,
    ) -> Result<CutoffResult, (OwnedWord, MemoError)> {
        let equal = if self.entries[entry_idx].value_digest == new_digest {
            let eq_res = self.entries[entry_idx]
                .value
                .as_ref(heap)
                .and_then(|old_ref| {
                    let new_ref = new_value.as_ref(heap)?;
                    heap.inspect_words_eq(old_ref, new_ref)
                });
            match eq_res {
                Ok(eq) => eq,
                Err(err) => return Err((new_value, MemoError::Heap(err))),
            }
        } else {
            false
        };
        if equal {
            let _ = heap.release(new_value);
            let entry = &mut self.entries[entry_idx];
            entry.epoch = new_epoch;
            entry.last_accessed_epoch = new_epoch;
            self.stats.cutoff_hits += 1;
            return Ok(CutoffResult::Unchanged {
                epoch: new_epoch,
                value_digest: new_digest,
            });
        }
        self.commit_heap_binding(heap, &new_value);
        let entry = &mut self.entries[entry_idx];
        let prev_digest = Some(entry.value_digest);
        let old = std::mem::replace(&mut entry.value, new_value);
        entry.value_digest = new_digest;
        entry.epoch = new_epoch;
        entry.last_accessed_epoch = new_epoch;
        let _ = heap.release(old);
        self.stats.cutoff_updates += 1;
        Ok(CutoffResult::Updated {
            epoch: new_epoch,
            prev_digest,
            new_digest,
        })
    }

    /// Reclaims every entry with `last_accessed_epoch < min_epoch`, releasing
    /// evicted [`OwnedWord`] handles on `heap`, scrubbing the old entry slab in
    /// place under [`ArenaPolicy::CryptoWipeOnDrop`], and compacting indices.
    ///
    /// If reclaiming an entry fails mid-loop, every remaining unprocessed and
    /// retained entry is restored into `self.entries` and the hash index is
    /// rebuilt before returning `Err` so zero dangling index pointers remain.
    pub fn evict_older_than(
        &mut self,
        heap: &mut RtHeap,
        min_epoch: u64,
    ) -> Result<usize, MemoError> {
        self.check_heap_binding(heap)?;
        if self.entries.is_empty() {
            return Ok(0);
        }
        let mut kept = Vec::with_capacity(self.entries.len());
        let mut evicted = 0usize;
        let mut first_err: Option<MemoError> = None;
        let mut old_entries = std::mem::take(&mut self.entries);
        for slot in &mut old_entries {
            if first_err.is_none() && slot.last_accessed_epoch < min_epoch {
                match reclaim_entry_in_place(heap, slot, self.policy) {
                    Ok(()) => evicted += 1,
                    Err(err) => first_err = Some(err),
                }
            } else {
                let moved = std::mem::replace(slot, MemoEntry::empty());
                if self.policy == ArenaPolicy::CryptoWipeOnDrop {
                    slot.scrub();
                }
                kept.push(moved);
            }
        }
        self.entries = kept;
        if evicted > 0 || first_err.is_some() {
            self.rebuild_indices_in_place();
            self.stats.evictions += evicted as u64;
            if self.entries.is_empty() {
                self.heap_id = 0;
            }
            self.sync_usage_stats();
        }
        if let Some(err) = first_err {
            return Err(err);
        }
        Ok(evicted)
    }

    /// Deterministic single-point `@memoizationArena` teardown reclaiming every
    /// cached [`OwnedWord`] on `heap` (`live_objects() == 0` when no external
    /// handles remain) and scrubbing raw heap slabs in place under
    /// [`ArenaPolicy::CryptoWipeOnDrop`].
    ///
    /// If reclaiming an entry fails mid-loop, remaining un-reclaimed entries
    /// are restored and the hash index is rebuilt before returning `Err` so
    /// zero dangling index pointers remain and retries never double-release.
    pub fn release_all(&mut self, heap: &mut RtHeap) -> Result<usize, MemoError> {
        self.check_heap_binding(heap)?;
        let mut old = std::mem::take(&mut self.entries);
        let mut kept = Vec::new();
        let mut released = 0usize;
        let mut first_err: Option<MemoError> = None;
        for slot in &mut old {
            if first_err.is_none() {
                match reclaim_entry_in_place(heap, slot, self.policy) {
                    Ok(()) => released += 1,
                    Err(err) => first_err = Some(err),
                }
            } else {
                let moved = std::mem::replace(slot, MemoEntry::empty());
                if self.policy == ArenaPolicy::CryptoWipeOnDrop {
                    slot.scrub();
                }
                kept.push(moved);
            }
        }
        if let Some(err) = first_err {
            self.entries = kept;
            self.rebuild_indices_in_place();
            if self.entries.is_empty() {
                self.heap_id = 0;
            }
            self.sync_usage_stats();
            return Err(err);
        }
        if self.policy == ArenaPolicy::CryptoWipeOnDrop {
            scrub_u32_slice(&mut self.indices);
        }
        self.indices.clear();
        self.heap_id = 0;
        self.sync_usage_stats();
        Ok(released)
    }
}

fn reclaim_entry_in_place(
    heap: &mut RtHeap,
    entry: &mut MemoEntry,
    policy: ArenaPolicy,
) -> Result<(), MemoError> {
    let val = std::mem::replace(&mut entry.value, OwnedWord::unit());
    let res = match heap.release(val) {
        Ok(()) => Ok(()),
        Err(rel_err) => Err(MemoError::Heap(rel_err.error)),
    };
    if policy == ArenaPolicy::CryptoWipeOnDrop {
        entry.scrub();
    }
    res
}

//! CAS-based growing concurrent `@memoizationArena` (`ConcurrentHashGrow`,
//! `design/05-05 §4.2(3)`).
//!
//! 100% safe Rust (`#![forbid(unsafe_code)]`) using power-of-two atomic slot
//! levels stored in `[OnceLock<TableLevel>; MAX_LEVELS]` with a linearizable
//! 6-state cooperative migration protocol, atomic RC promotion via
//! [`PromotedWord`], mutex-free read probing (readers may spin briefly while a
//! slot is `SLOT_WRITING` or `SLOT_MIGRATING`; level initialization and
//! duplicate retirement use internal `Mutex`es), and single-point boundary
//! reclamation (`live_objects() == 0`).

use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Mutex, OnceLock};

use crate::heap::RtHeap;
use crate::memo::concurrent_grow::LevelInsert;
use crate::memo::concurrent_table::{
    AtomicSlot, BASE_LEVEL_CAP, ConcurrentHit, ConcurrentInsertOutcome, MAX_LEVELS, SLOT_EMPTY,
    SLOT_FROZEN_EMPTY, SLOT_MIGRATED, SLOT_MIGRATING, SLOT_PUBLISHED, SLOT_WRITING, TableLevel,
};
use crate::memo::{
    ArenaPolicy, FactAddr, MemoEntryMeta, MemoError, MemoLimits, MemoStats, PromotedWord,
};

/// Thread-safe CAS-based growing `@memoizationArena` (`ConcurrentHashGrow`).
///
/// Supports concurrent multi-worker [`Self::get`] and [`Self::insert`] across
/// threads (`&ConcurrentMemoArena` is `Sync`), cooperative resize migration,
/// transitive atomic RC promotion via [`PromotedWord`], budget limits, and
/// deterministic single-point boundary reclamation via [`Self::release_all`].
/// Readers take no mutex on the probe path, though a reader may spin briefly
/// while a concurrently targeted slot is being published or migrated; table
/// level allocation and retired-duplicate storage use internal `Mutex`es.
pub struct ConcurrentMemoArena {
    pub(super) levels: [OnceLock<TableLevel>; MAX_LEVELS],
    pub(super) init_lock: Mutex<()>,
    pub(super) active_level: AtomicUsize,
    pub(super) base_cap: usize,
    pub(super) entries: AtomicUsize,
    pub(super) bytes_used: AtomicUsize,
    heap_id: AtomicU64,
    hits: AtomicU64,
    misses: AtomicU64,
    inserts: AtomicU64,
    pub(super) resizes: AtomicU64,
    pub(super) limits: MemoLimits,
    policy: ArenaPolicy,
    pub(super) retired: Mutex<Vec<PromotedWord>>,
}

impl Default for ConcurrentMemoArena {
    fn default() -> Self {
        Self::new()
    }
}

impl ConcurrentMemoArena {
    /// Creates an unbounded [`ConcurrentMemoArena`] under [`ArenaPolicy::Standard`].
    #[must_use]
    pub fn new() -> Self {
        Self::with_config(MemoLimits::unbounded(), ArenaPolicy::Standard)
    }

    /// Creates a [`ConcurrentMemoArena`] with explicit [`MemoLimits`] and [`ArenaPolicy`].
    #[must_use]
    pub fn with_config(limits: MemoLimits, policy: ArenaPolicy) -> Self {
        Self::with_initial_capacity(BASE_LEVEL_CAP, limits, policy)
    }

    /// Creates a [`ConcurrentMemoArena`] starting at a power-of-two capacity (`>= 16`).
    #[must_use]
    pub fn with_initial_capacity(
        initial_cap: usize,
        limits: MemoLimits,
        policy: ArenaPolicy,
    ) -> Self {
        let base_cap = initial_cap
            .max(BASE_LEVEL_CAP)
            .checked_next_power_of_two()
            .unwrap_or(1usize << (usize::BITS - 1));
        Self {
            levels: std::array::from_fn(|_| OnceLock::new()),
            init_lock: Mutex::new(()),
            active_level: AtomicUsize::new(0),
            base_cap,
            entries: AtomicUsize::new(0),
            bytes_used: AtomicUsize::new(0),
            heap_id: AtomicU64::new(0),
            hits: AtomicU64::new(0),
            misses: AtomicU64::new(0),
            inserts: AtomicU64::new(0),
            resizes: AtomicU64::new(0),
            limits,
            policy,
            retired: Mutex::new(Vec::new()),
        }
    }

    /// Returns the size in bytes of a single atomic hash-table slot.
    #[must_use]
    pub const fn slot_bytes() -> usize {
        AtomicSlot::byte_size()
    }

    /// Returns the number of committed live entries.
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.load(Ordering::Acquire)
    }

    /// Returns `true` iff no entries are currently cached.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Returns the slot capacity of the active table level (`0` before first insert).
    #[must_use]
    pub fn capacity(&self) -> usize {
        let lvl = self.active_level.load(Ordering::Acquire);
        self.levels[lvl].get().map_or(0, TableLevel::cap)
    }

    /// Returns the configured [`ArenaPolicy`].
    #[must_use]
    pub const fn policy(&self) -> ArenaPolicy {
        self.policy
    }

    /// Returns the configured [`MemoLimits`].
    #[must_use]
    pub const fn limits(&self) -> MemoLimits {
        self.limits
    }

    /// Returns a snapshot of arena statistics.
    #[must_use]
    pub fn stats(&self) -> MemoStats {
        MemoStats {
            entries: self.len(),
            capacity: self.capacity(),
            hits: self.hits.load(Ordering::Relaxed),
            misses: self.misses.load(Ordering::Relaxed),
            inserts: self.inserts.load(Ordering::Relaxed),
            cutoff_hits: 0,
            cutoff_updates: 0,
            evictions: 0,
            bytes_used: self.bytes_used.load(Ordering::Acquire),
            resizes: self.resizes.load(Ordering::Relaxed),
        }
    }

    /// Zero-allocation CAS-synchronized lookup for `key`.
    ///
    /// Readers take no mutex but may spin briefly if the probed slot is
    /// currently being published.
    #[inline]
    #[must_use]
    pub fn get(&self, key: FactAddr) -> Option<ConcurrentHit<'_>> {
        self.probe_read(key, None)
    }

    /// Zero-allocation CAS-synchronized lookup monotonically advancing
    /// `last_accessed_epoch` via `fetch_max` on hit.
    ///
    /// Readers take no mutex but may spin briefly if the probed slot is
    /// currently being published or migrated.
    #[inline]
    #[must_use]
    pub fn get_and_touch(&self, key: FactAddr, current_epoch: u64) -> Option<ConcurrentHit<'_>> {
        self.probe_read(key, Some(current_epoch))
    }

    fn probe_read(&self, key: FactAddr, touch_epoch: Option<u64>) -> Option<ConcurrentHit<'_>> {
        let kl = key.to_u64_lanes();
        let mut lvl = self.active_level.load(Ordering::Acquire);
        'levels: loop {
            let Some(table) = self.levels[lvl].get() else {
                self.misses.fetch_add(1, Ordering::Relaxed);
                return None;
            };
            let mask = table.cap() - 1;
            let mut idx = (key.u64_prefix() as usize) & mask;
            let mut saw_frozen = false;
            for _ in 0..table.cap() {
                let slot = &table.slots[idx];
                let mut st = slot.state.load(Ordering::Acquire);
                while st == SLOT_WRITING {
                    std::hint::spin_loop();
                    st = slot.state.load(Ordering::Acquire);
                }
                if st == SLOT_EMPTY {
                    break;
                }
                if st == SLOT_FROZEN_EMPTY {
                    saw_frozen = true;
                    break;
                }
                if slot.key_matches(kl) {
                    if let Some(ep) = touch_epoch
                        && self.touch_or_forward(slot, st, ep, lvl)
                    {
                        lvl += 1;
                        continue 'levels;
                    }
                    self.hits.fetch_add(1, Ordering::Relaxed);
                    return Some(slot.read_hit());
                }
                if st >= SLOT_MIGRATING {
                    saw_frozen = true;
                }
                idx = (idx + 1) & mask;
            }
            let next_active = self.active_level.load(Ordering::Acquire);
            if next_active > lvl {
                lvl = next_active;
                continue 'levels;
            }
            if saw_frozen && lvl + 1 < MAX_LEVELS && self.levels[lvl + 1].get().is_some() {
                lvl += 1;
                continue 'levels;
            }
            self.misses.fetch_add(1, Ordering::Relaxed);
            return None;
        }
    }

    fn touch_or_forward(&self, slot: &AtomicSlot, mut st: u8, ep: u64, lvl: usize) -> bool {
        if st < SLOT_MIGRATING {
            if slot.last_access.load(Ordering::Acquire) >= ep {
                return false;
            }
            slot.last_access.fetch_max(ep, Ordering::SeqCst);
            st = slot.state.load(Ordering::SeqCst);
            if st < SLOT_MIGRATING {
                return false;
            }
        }
        while st == SLOT_MIGRATING {
            std::hint::spin_loop();
            st = slot.state.load(Ordering::SeqCst);
        }
        st == SLOT_MIGRATED && lvl + 1 < MAX_LEVELS && self.levels[lvl + 1].get().is_some()
    }

    /// CAS-based insertion with cooperative `ConcurrentHashGrow` migration.
    ///
    /// Returns [`ConcurrentInsertOutcome::AlreadyPresent`] with `rejected` on
    /// duplicate key race, or `Err((value, err))` on budget/heap failure so
    /// zero [`PromotedWord`] RC handles are ever leaked and empty arenas never
    /// poison their heap binding on failed first inserts.
    pub fn insert(
        &self,
        key: FactAddr,
        value: PromotedWord,
        value_digest: FactAddr,
        epoch: u64,
    ) -> Result<ConcurrentInsertOutcome<'_>, (PromotedWord, MemoError)> {
        if let Err(err) = self.check_heap_id_readonly(&value) {
            return Err((value, err));
        }
        let kl = key.to_u64_lanes();
        loop {
            let lvl = self.active_level.load(Ordering::Acquire);
            let table = match self.ensure_level_initialized(lvl) {
                Ok(t) => t,
                Err(err) => return Err((value, err)),
            };
            let load = self.entries.load(Ordering::Relaxed);
            if (load + 1).saturating_mul(10) > table.cap().saturating_mul(7) {
                match self.help_migrate(lvl, table) {
                    Ok(()) => continue,
                    Err(err) => {
                        if let Some(existing) = self.probe_level_only(table, key, kl) {
                            return Ok(ConcurrentInsertOutcome::AlreadyPresent {
                                existing,
                                rejected: value,
                            });
                        }
                        return Err((value, err));
                    }
                }
            }
            match self.try_insert_in_level(table, key, kl, &value, value_digest, epoch) {
                LevelInsert::Inserted => {
                    self.inserts.fetch_add(1, Ordering::Relaxed);
                    return Ok(ConcurrentInsertOutcome::Inserted);
                }
                LevelInsert::Duplicate(existing) => {
                    return Ok(ConcurrentInsertOutcome::AlreadyPresent {
                        existing,
                        rejected: value,
                    });
                }
                LevelInsert::NeedMigrate => {
                    if let Err(err) = self.help_migrate(lvl, table) {
                        return Err((value, err));
                    }
                }
                LevelInsert::Error(err) => return Err((value, err)),
            }
        }
    }

    /// Inserts `value`, stashing any losing duplicate-race handle into the
    /// arena's retired list so [`Self::release_all`] reclaims everything in one call.
    pub fn insert_or_retire(
        &self,
        key: FactAddr,
        value: PromotedWord,
        value_digest: FactAddr,
        epoch: u64,
    ) -> Result<ConcurrentHit<'_>, (PromotedWord, MemoError)> {
        let hit_new = ConcurrentHit::new(value.word, value_digest, epoch, epoch);
        match self.insert(key, value, value_digest, epoch)? {
            ConcurrentInsertOutcome::Inserted => Ok(hit_new),
            ConcurrentInsertOutcome::AlreadyPresent { existing, rejected } => {
                self.retire_duplicate(rejected)?;
                Ok(existing)
            }
        }
    }

    /// Hands a losing duplicate [`PromotedWord`] to the arena for automatic
    /// boundary reclamation during [`Self::release_all`].
    ///
    /// Fails closed with `Err((rejected, MemoError::HeapMismatch))` if `rejected`
    /// belongs to a different [`RtHeap`] than this arena.
    pub fn retire_duplicate(
        &self,
        rejected: PromotedWord,
    ) -> Result<(), (PromotedWord, MemoError)> {
        if let Err(err) = self.bind_or_check_heap_id(&rejected) {
            return Err((rejected, err));
        }
        if rejected.word.is_heap_ptr() {
            let mut guard = self
                .retired
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            guard.push(rejected);
        }
        Ok(())
    }

    /// Returns metadata for all committed entries sorted deterministically by [`FactAddr`].
    #[must_use]
    pub fn snapshot_meta(&self) -> Vec<MemoEntryMeta> {
        let lvl = self.active_level.load(Ordering::Acquire);
        let Some(table) = self.levels[lvl].get() else {
            return Vec::new();
        };
        let mut out = Vec::with_capacity(self.len());
        for slot in &table.slots {
            let st = slot.state.load(Ordering::Acquire);
            if st == SLOT_PUBLISHED || st == SLOT_MIGRATING || st == SLOT_MIGRATED {
                let hit = slot.read_hit();
                out.push(MemoEntryMeta {
                    fact_addr: slot.read_key(),
                    value_digest: hit.value_digest,
                    epoch: hit.epoch,
                    last_accessed_epoch: hit.last_accessed_epoch,
                });
            }
        }
        out.sort_unstable_by_key(|m| m.fact_addr);
        out
    }

    /// Deterministic single-point `@memoizationArena` teardown reclaiming every
    /// committed and retired [`PromotedWord`] on `heap` (`live_objects() == 0`).
    pub fn release_all(&mut self, heap: &mut RtHeap) -> Result<usize, MemoError> {
        let target_hid = heap.heap_id();
        let bound = self.heap_id.load(Ordering::Acquire);
        if bound != 0 && bound != target_hid {
            return Err(MemoError::HeapMismatch);
        }
        let retired_ref = self
            .retired
            .get_mut()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        for dup in retired_ref.iter() {
            if dup.word.is_heap_ptr() && dup.heap_id != target_hid {
                return Err(MemoError::HeapMismatch);
            }
        }
        let lvl = self.active_level.load(Ordering::Acquire);
        let mut released = 0usize;
        if let Some(table) = self.levels[lvl].get() {
            for slot in &table.slots {
                let st = slot.state.load(Ordering::Acquire);
                if st == SLOT_PUBLISHED || st == SLOT_MIGRATING || st == SLOT_MIGRATED {
                    let word = slot.read_hit().word;
                    slot.state.store(SLOT_EMPTY, Ordering::Release);
                    let cur = self.entries.load(Ordering::Relaxed);
                    self.entries.store(cur.saturating_sub(1), Ordering::Release);
                    heap.dec_rc_atomic_inner(word)?;
                    released += 1;
                }
            }
        }
        while let Some(dup) = retired_ref.pop() {
            heap.dec_rc_atomic_inner(dup.word)?;
        }
        if self.policy == ArenaPolicy::CryptoWipeOnDrop {
            self.scrub_all_levels();
        }
        self.levels = std::array::from_fn(|_| OnceLock::new());
        self.active_level.store(0, Ordering::Release);
        self.entries.store(0, Ordering::Release);
        self.bytes_used.store(0, Ordering::Release);
        self.heap_id.store(0, Ordering::Release);
        Ok(released)
    }

    fn check_heap_id_readonly(&self, value: &PromotedWord) -> Result<(), MemoError> {
        if !value.word.is_heap_ptr() {
            return Ok(());
        }
        let cur = self.heap_id.load(Ordering::Acquire);
        if cur != 0 && cur != value.heap_id {
            return Err(MemoError::HeapMismatch);
        }
        Ok(())
    }

    pub(super) fn bind_or_check_heap_id(&self, value: &PromotedWord) -> Result<(), MemoError> {
        if !value.word.is_heap_ptr() {
            return Ok(());
        }
        let cur = self.heap_id.load(Ordering::Acquire);
        if cur == value.heap_id {
            return Ok(());
        }
        if cur == 0 {
            match self.heap_id.compare_exchange(
                0,
                value.heap_id,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => return Ok(()),
                Err(existing) if existing == value.heap_id => return Ok(()),
                Err(_) => return Err(MemoError::HeapMismatch),
            }
        }
        Err(MemoError::HeapMismatch)
    }

    fn scrub_all_levels(&self) {
        for slot in &self.levels {
            if let Some(level) = slot.get() {
                level.scrub_all();
            }
        }
    }
}

impl Drop for ConcurrentMemoArena {
    /// Non-panicking teardown (`RUST_STANDARDS.md`): scrubs all initialized atomic
    /// slot levels under [`ArenaPolicy::CryptoWipeOnDrop`].
    fn drop(&mut self) {
        if self.policy == ArenaPolicy::CryptoWipeOnDrop {
            self.scrub_all_levels();
        }
    }
}

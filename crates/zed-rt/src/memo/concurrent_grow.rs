//! Cooperative `ConcurrentHashGrow` level initialization, budget reservation,
//! CAS-based slot insertion, and chunked migration for [`ConcurrentMemoArena`].

use std::sync::atomic::Ordering;

use crate::memo::concurrent::ConcurrentMemoArena;
use crate::memo::concurrent_table::{
    AtomicSlot, ConcurrentHit, MIGRATE_CHUNK, SLOT_EMPTY, SLOT_FROZEN_EMPTY, SLOT_PUBLISHED,
    SLOT_WRITING, TableLevel, migrate_single_slot,
};
use crate::memo::{FactAddr, MemoError, PromotedWord};

pub(super) enum LevelInsert<'a> {
    Inserted,
    Duplicate(ConcurrentHit<'a>),
    NeedMigrate,
    Error(MemoError),
}

impl ConcurrentMemoArena {
    pub(super) fn ensure_level_initialized(&self, lvl: usize) -> Result<&TableLevel, MemoError> {
        let Some(cell) = self.levels.get(lvl) else {
            return Err(MemoError::CapacityOverflow);
        };
        if let Some(t) = cell.get() {
            return Ok(t);
        }
        let _guard = self
            .init_lock
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if let Some(t) = cell.get() {
            return Ok(t);
        }
        let cap = self
            .base_cap
            .checked_mul(1usize << lvl)
            .ok_or(MemoError::CapacityOverflow)?;
        let level_bytes = cap
            .checked_mul(AtomicSlot::byte_size())
            .ok_or(MemoError::CapacityOverflow)?;
        self.reserve_bytes_locked(level_bytes)?;
        let _ = cell.set(TableLevel::new(cap));
        cell.get().ok_or(MemoError::CapacityOverflow)
    }

    fn reserve_bytes_locked(&self, add: usize) -> Result<(), MemoError> {
        let cur = self.bytes_used.load(Ordering::Acquire);
        let next = cur.checked_add(add).ok_or(MemoError::CapacityOverflow)?;
        if let Some(limit_bytes) = self.limits.max_bytes
            && next > limit_bytes
        {
            return Err(MemoError::BudgetExceeded {
                requested_bytes: next,
                limit_bytes,
            });
        }
        self.bytes_used.store(next, Ordering::Release);
        Ok(())
    }

    fn try_reserve_entry(&self) -> Result<(), MemoError> {
        let mut cur = self.entries.load(Ordering::Acquire);
        loop {
            if let Some(limit_entries) = self.limits.max_entries
                && cur >= limit_entries
            {
                return Err(MemoError::EntryLimitExceeded { limit_entries });
            }
            let next = cur.checked_add(1).ok_or(MemoError::CapacityOverflow)?;
            match self
                .entries
                .compare_exchange_weak(cur, next, Ordering::AcqRel, Ordering::Acquire)
            {
                Ok(_) => return Ok(()),
                Err(obs) => cur = obs,
            }
        }
    }

    pub(super) fn probe_level_only<'a>(
        &'a self,
        table: &'a TableLevel,
        key: FactAddr,
        kl: [u64; 4],
    ) -> Option<ConcurrentHit<'a>> {
        let mask = table.cap() - 1;
        let mut idx = (key.u64_prefix() as usize) & mask;
        for _ in 0..table.cap() {
            let slot = &table.slots[idx];
            let mut st = slot.state.load(Ordering::Acquire);
            while st == SLOT_WRITING {
                std::hint::spin_loop();
                st = slot.state.load(Ordering::Acquire);
            }
            if st == SLOT_EMPTY || st == SLOT_FROZEN_EMPTY {
                return None;
            }
            if slot.key_matches(kl) {
                return Some(slot.read_hit());
            }
            idx = (idx + 1) & mask;
        }
        None
    }

    pub(super) fn try_insert_in_level<'a>(
        &'a self,
        table: &'a TableLevel,
        key: FactAddr,
        kl: [u64; 4],
        value: &PromotedWord,
        value_digest: FactAddr,
        epoch: u64,
    ) -> LevelInsert<'a> {
        let mask = table.cap() - 1;
        let mut idx = (key.u64_prefix() as usize) & mask;
        for _ in 0..table.cap() {
            let slot = &table.slots[idx];
            loop {
                let st = slot.state.load(Ordering::Acquire);
                match st {
                    SLOT_EMPTY => {
                        if let Err(err) = self.try_reserve_entry() {
                            return LevelInsert::Error(err);
                        }
                        if slot
                            .state
                            .compare_exchange(
                                SLOT_EMPTY,
                                SLOT_WRITING,
                                Ordering::AcqRel,
                                Ordering::Acquire,
                            )
                            .is_ok()
                        {
                            if let Err(err) = self.bind_or_check_heap_id(value) {
                                slot.state.store(SLOT_EMPTY, Ordering::Release);
                                self.entries.fetch_sub(1, Ordering::AcqRel);
                                return LevelInsert::Error(err);
                            }
                            slot.write_entry(key, value.word, value_digest, epoch, epoch);
                            return LevelInsert::Inserted;
                        }
                        self.entries.fetch_sub(1, Ordering::AcqRel);
                    }
                    SLOT_WRITING => std::hint::spin_loop(),
                    SLOT_PUBLISHED => {
                        if slot.key_matches(kl) {
                            return LevelInsert::Duplicate(slot.read_hit());
                        }
                        break;
                    }
                    _ => return LevelInsert::NeedMigrate,
                }
            }
            idx = (idx + 1) & mask;
        }
        LevelInsert::NeedMigrate
    }

    pub(super) fn help_migrate(&self, lvl: usize, cur_lvl: &TableLevel) -> Result<(), MemoError> {
        let next_lvl = self.ensure_level_initialized(lvl + 1)?;
        let cap = cur_lvl.cap();
        loop {
            let start = cur_lvl
                .migrate_cursor
                .fetch_add(MIGRATE_CHUNK, Ordering::AcqRel);
            if start >= cap {
                break;
            }
            let end = (start + MIGRATE_CHUNK).min(cap);
            let mut done_here = 0usize;
            for i in start..end {
                migrate_single_slot(&cur_lvl.slots[i], next_lvl);
                done_here += 1;
            }
            cur_lvl.migrated_done.fetch_add(done_here, Ordering::AcqRel);
        }
        while cur_lvl.migrated_done.load(Ordering::Acquire) < cap {
            std::hint::spin_loop();
        }
        if self
            .active_level
            .compare_exchange(lvl, lvl + 1, Ordering::AcqRel, Ordering::Acquire)
            .is_ok()
        {
            self.resizes.fetch_add(1, Ordering::Relaxed);
        }
        Ok(())
    }
}

#[cfg(test)]
mod grow_cov_tests {
    use super::*;
    use crate::memo::{ArenaPolicy, MemoLimits};

    #[test]
    fn checked_add_overflow_paths_in_concurrent_grow() {
        let arena = ConcurrentMemoArena::with_initial_capacity(
            2,
            MemoLimits::default(),
            ArenaPolicy::default(),
        );
        assert_eq!(
            arena.ensure_level_initialized(0).map(TableLevel::cap),
            Ok(16)
        );
        assert_eq!(
            arena.ensure_level_initialized(1).map(TableLevel::cap),
            Ok(32)
        );
        assert!(arena.reserve_bytes_locked(0).is_ok());
        assert!(arena.try_reserve_entry().is_ok());
        arena.bytes_used.store(usize::MAX, Ordering::Release);
        assert!(matches!(
            arena.reserve_bytes_locked(1),
            Err(MemoError::CapacityOverflow)
        ));
        arena.entries.store(usize::MAX, Ordering::Release);
        assert!(matches!(
            arena.try_reserve_entry(),
            Err(MemoError::CapacityOverflow)
        ));
        assert!(matches!(
            arena.ensure_level_initialized(99),
            Err(MemoError::CapacityOverflow)
        ));
    }
}

//! CAS-based atomic slot table level and cooperative migration primitives for
//! [`super::ConcurrentMemoArena`] (`ConcurrentHashGrow`, `design/05-05 §4.2(3)`).

use std::marker::PhantomData;
use std::mem::size_of;
use std::sync::atomic::{AtomicU8, AtomicU64, AtomicUsize, Ordering, compiler_fence};

use crate::memo::concurrent::ConcurrentMemoArena;
use crate::memo::{FactAddr, PromotedWord};
use crate::word::Word;

pub(super) const MAX_LEVELS: usize = 24;
pub(super) const BASE_LEVEL_CAP: usize = 16;
pub(super) const MIGRATE_CHUNK: usize = 64;

pub(super) const SLOT_EMPTY: u8 = 0;
pub(super) const SLOT_WRITING: u8 = 1;
pub(super) const SLOT_PUBLISHED: u8 = 2;
pub(super) const SLOT_FROZEN_EMPTY: u8 = 3;
pub(super) const SLOT_MIGRATING: u8 = 4;
pub(super) const SLOT_MIGRATED: u8 = 5;

/// Read-only hit returned from [`super::ConcurrentMemoArena::get`],
/// [`super::ConcurrentMemoArena::get_and_touch`], and
/// [`super::ConcurrentMemoArena::insert_or_retire`].
///
/// Lifetime `'a` ties this handle to the borrowing [`ConcurrentMemoArena`] so
/// Rust's borrow checker forbids calling [`ConcurrentMemoArena::release_all`]
/// or dropping the arena while a returned hit is still live:
///
/// ```compile_fail
/// use zed_rt::{ConcurrentMemoArena, FactAddr, PromotedWord, RtHeap};
///
/// fn hit_cannot_outlive_release(
///     arena: &mut ConcurrentMemoArena,
///     heap: &mut RtHeap,
///     key: FactAddr,
///     val: PromotedWord,
/// ) {
///     let _ = arena.insert(key, val, key, 1);
///     let hit = arena.get(key);
///     let _ = arena.release_all(heap);
///     let _ = hit;
/// }
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConcurrentHit<'a> {
    /// Cached raw runtime [`Word`] (valid while the arena borrow `'a` lives).
    pub word: Word,
    /// Canonical BLAKE3 digest of the cached value.
    pub value_digest: FactAddr,
    /// Commit epoch of the cached entry.
    pub epoch: u64,
    /// Last access epoch observed on this entry.
    pub last_accessed_epoch: u64,
    _arena: PhantomData<&'a ConcurrentMemoArena>,
}

impl ConcurrentHit<'_> {
    #[inline]
    pub(super) const fn new(
        word: Word,
        value_digest: FactAddr,
        epoch: u64,
        last_accessed_epoch: u64,
    ) -> Self {
        Self {
            word,
            value_digest,
            epoch,
            last_accessed_epoch,
            _arena: PhantomData,
        }
    }
}

/// Outcome of a CAS-based [`super::ConcurrentMemoArena::insert`].
#[derive(Debug)]
pub enum ConcurrentInsertOutcome<'a> {
    /// This worker won the slot and transferred ownership of `PromotedWord` into the arena.
    Inserted,
    /// Another worker already published `key`; returns the existing entry plus
    /// the caller's losing [`PromotedWord`] so zero RC handles leak.
    AlreadyPresent {
        /// Existing published cache entry tied to the arena borrow `'a`.
        existing: ConcurrentHit<'a>,
        /// Uninserted handle returned back to caller for release or retirement.
        rejected: PromotedWord,
    },
}

pub(super) struct AtomicSlot {
    pub(super) state: AtomicU8,
    key: [AtomicU64; 4],
    word_tag: AtomicU64,
    word_payload: AtomicU64,
    val_digest: [AtomicU64; 4],
    epoch: AtomicU64,
    pub(super) last_access: AtomicU64,
}

impl AtomicSlot {
    pub(super) const fn byte_size() -> usize {
        size_of::<Self>()
    }

    fn new() -> Self {
        Self {
            state: AtomicU8::new(SLOT_EMPTY),
            key: [
                AtomicU64::new(0),
                AtomicU64::new(0),
                AtomicU64::new(0),
                AtomicU64::new(0),
            ],
            word_tag: AtomicU64::new(0),
            word_payload: AtomicU64::new(0),
            val_digest: [
                AtomicU64::new(0),
                AtomicU64::new(0),
                AtomicU64::new(0),
                AtomicU64::new(0),
            ],
            epoch: AtomicU64::new(0),
            last_access: AtomicU64::new(0),
        }
    }

    pub(super) fn write_entry(
        &self,
        key: FactAddr,
        word: Word,
        val_digest: FactAddr,
        epoch: u64,
        last_access: u64,
    ) {
        let kl = key.to_u64_lanes();
        let vl = val_digest.to_u64_lanes();
        for i in 0..4 {
            self.key[i].store(kl[i], Ordering::Relaxed);
            self.val_digest[i].store(vl[i], Ordering::Relaxed);
        }
        self.word_tag.store(word.tag, Ordering::Relaxed);
        self.word_payload.store(word.payload, Ordering::Relaxed);
        self.epoch.store(epoch, Ordering::Relaxed);
        self.last_access.store(last_access, Ordering::Relaxed);
        self.state.store(SLOT_PUBLISHED, Ordering::Release);
    }

    #[inline]
    pub(super) fn key_matches(&self, expected: [u64; 4]) -> bool {
        self.key[0].load(Ordering::Relaxed) == expected[0]
            && self.key[1].load(Ordering::Relaxed) == expected[1]
            && self.key[2].load(Ordering::Relaxed) == expected[2]
            && self.key[3].load(Ordering::Relaxed) == expected[3]
    }

    pub(super) fn read_key(&self) -> FactAddr {
        FactAddr::from_u64_lanes([
            self.key[0].load(Ordering::Relaxed),
            self.key[1].load(Ordering::Relaxed),
            self.key[2].load(Ordering::Relaxed),
            self.key[3].load(Ordering::Relaxed),
        ])
    }

    #[inline]
    pub(super) fn read_hit(&self) -> ConcurrentHit<'_> {
        let word = Word {
            tag: self.word_tag.load(Ordering::Relaxed),
            payload: self.word_payload.load(Ordering::Relaxed),
        };
        let value_digest = FactAddr::from_u64_lanes([
            self.val_digest[0].load(Ordering::Relaxed),
            self.val_digest[1].load(Ordering::Relaxed),
            self.val_digest[2].load(Ordering::Relaxed),
            self.val_digest[3].load(Ordering::Relaxed),
        ]);
        ConcurrentHit::new(
            word,
            value_digest,
            self.epoch.load(Ordering::Relaxed),
            self.last_access.load(Ordering::Acquire),
        )
    }

    fn scrub(&self) {
        for i in 0..4 {
            self.key[i].store(0, Ordering::SeqCst);
            self.val_digest[i].store(0, Ordering::SeqCst);
        }
        self.word_tag.store(0, Ordering::SeqCst);
        self.word_payload.store(0, Ordering::SeqCst);
        self.epoch.store(0, Ordering::SeqCst);
        self.last_access.store(0, Ordering::SeqCst);
        self.state.store(SLOT_EMPTY, Ordering::SeqCst);
    }
}

pub(super) struct TableLevel {
    pub(super) slots: Box<[AtomicSlot]>,
    pub(super) migrate_cursor: AtomicUsize,
    pub(super) migrated_done: AtomicUsize,
}

impl TableLevel {
    pub(super) fn new(cap: usize) -> Self {
        let mut slots = Vec::with_capacity(cap);
        for _ in 0..cap {
            slots.push(AtomicSlot::new());
        }
        Self {
            slots: slots.into_boxed_slice(),
            migrate_cursor: AtomicUsize::new(0),
            migrated_done: AtomicUsize::new(0),
        }
    }

    #[inline]
    pub(super) fn cap(&self) -> usize {
        self.slots.len()
    }

    pub(super) fn insert_migrated(&self, key: FactAddr, hit: ConcurrentHit<'_>) {
        let mask = self.cap() - 1;
        let kl = key.to_u64_lanes();
        let mut idx = (key.u64_prefix() as usize) & mask;
        loop {
            let slot = &self.slots[idx];
            let mut st = slot.state.load(Ordering::Acquire);
            while st == SLOT_WRITING {
                std::hint::spin_loop();
                st = slot.state.load(Ordering::Acquire);
            }
            if st == SLOT_EMPTY {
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
                    slot.write_entry(
                        key,
                        hit.word,
                        hit.value_digest,
                        hit.epoch,
                        hit.last_accessed_epoch,
                    );
                    return;
                }
                continue;
            }
            if slot.key_matches(kl) {
                return;
            }
            idx = (idx + 1) & mask;
        }
    }

    pub(super) fn scrub_all(&self) {
        for slot in &self.slots {
            slot.scrub();
        }
        compiler_fence(Ordering::SeqCst);
        std::hint::black_box(&*self.slots);
    }
}

pub(super) fn migrate_single_slot(slot: &AtomicSlot, next_lvl: &TableLevel) {
    loop {
        let st = slot.state.load(Ordering::Acquire);
        match st {
            SLOT_EMPTY => {
                if slot
                    .state
                    .compare_exchange(
                        SLOT_EMPTY,
                        SLOT_FROZEN_EMPTY,
                        Ordering::AcqRel,
                        Ordering::Acquire,
                    )
                    .is_ok()
                {
                    return;
                }
            }
            SLOT_WRITING | SLOT_MIGRATING => std::hint::spin_loop(),
            SLOT_PUBLISHED => {
                if slot
                    .state
                    .compare_exchange(
                        SLOT_PUBLISHED,
                        SLOT_MIGRATING,
                        Ordering::SeqCst,
                        Ordering::Acquire,
                    )
                    .is_ok()
                {
                    let key = slot.read_key();
                    let hit = slot.read_hit();
                    next_lvl.insert_migrated(key, hit);
                    slot.state.store(SLOT_MIGRATED, Ordering::Release);
                    return;
                }
            }
            _ => return,
        }
    }
}

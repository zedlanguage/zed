//! Deterministic white-box state-transition tests for [`ConcurrentMemoArena`]
//! (`ConcurrentHashGrow` 6-state slot machine) and internal hashing edge cases.

use std::sync::Barrier;
use std::sync::atomic::Ordering;
use std::time::Duration;

use crate::heap::RtHeap;
use crate::memo::concurrent::ConcurrentMemoArena;
use crate::memo::concurrent_grow::LevelInsert;
use crate::memo::concurrent_table::{SLOT_EMPTY, SLOT_MIGRATED, SLOT_MIGRATING, SLOT_WRITING};
use crate::memo::hasher::{FactDomain, FactHasher};
use crate::memo::{ArenaPolicy, FactAddr, MemoError, MemoLimits, PromotedWord};
use crate::word::{Word, tag};

fn key_for(n: u64) -> FactAddr {
    let mut h = FactHasher::new(FactDomain::FactAddr);
    h.write_u64(n);
    h.finish()
}

#[test]
fn whitebox_concurrent_contention_init_slot_and_migrate_races() {
    // 1. Concurrent same-key CAS races on level 0 (exercises SLOT_EMPTY->SLOT_WRITING loss,
    //    `entries.fetch_sub(1)`, `try_reserve_entry` CAS retry, and `ensure_level_initialized` race).
    let arena = ConcurrentMemoArena::with_initial_capacity(
        256,
        MemoLimits::unbounded(),
        ArenaPolicy::Standard,
    );
    let bar = Barrier::new(4);
    std::thread::scope(|s| {
        for tid in 0..4u64 {
            let a = &arena;
            let b = &bar;
            s.spawn(move || {
                b.wait();
                let _ = a.ensure_level_initialized(0);
                for i in 0..64u64 {
                    let k = key_for(i);
                    if let Ok(p) = PromotedWord::from_scalar(Word::int((tid * 100 + i) as i64)) {
                        let _ = a.insert_or_retire(k, p, k, 1);
                    }
                }
            });
        }
    });
    assert_eq!(arena.len(), 64);

    // 2. Concurrent cooperative `help_migrate` on a 256-slot table across 4 threads.
    if let Some(t0) = arena.levels[0].get() {
        let bar2 = Barrier::new(4);
        std::thread::scope(|s| {
            for _ in 0..4 {
                let a = &arena;
                let b = &bar2;
                s.spawn(move || {
                    b.wait();
                    assert!(a.help_migrate(0, t0).is_ok());
                });
            }
        });
    }
    assert_eq!(arena.capacity(), 512);
    assert_eq!(arena.len(), 64);
}

#[test]
fn whitebox_inplace_scrub_migrating_touch_and_cross_heap_slot_rollback() {
    // 1. D2: Verify FactAddr::scrub_in_place & MemoEntry::scrub zero fields directly in place.
    let mut addr = key_for(0xdead_beef);
    assert_ne!(addr, FactAddr::ZERO);
    addr.scrub_in_place();
    assert_eq!(addr, FactAddr::ZERO);

    let mut entry = crate::memo::arena::MemoEntry {
        fact_addr: key_for(11),
        value_digest: key_for(22),
        value: crate::owned::OwnedWord::int(33),
        epoch: 44,
        last_accessed_epoch: 55,
    };
    entry.scrub();
    assert_eq!(entry.fact_addr, FactAddr::ZERO);
    assert_eq!(entry.value_digest, FactAddr::ZERO);
    assert_eq!(entry.epoch, 0);
    assert_eq!(entry.last_accessed_epoch, 0);

    // 2. Optional Hardening 1: `get_and_touch` on a `SLOT_MIGRATING` slot spins until `SLOT_MIGRATED`
    //    and forwards the touch cleanly onto `levels[1]`.
    let arena = ConcurrentMemoArena::new();
    assert!(arena.get(key_for(700)).is_none());
    let k = key_for(700);
    if let Ok(p) = PromotedWord::from_scalar(Word::int(700)) {
        assert!(arena.insert(k, p, k, 1).is_ok());
    }
    if let (Some(t0), Ok(t1)) = (arena.levels[0].get(), arena.ensure_level_initialized(1)) {
        let idx = (k.u64_prefix() as usize) & (t0.cap() - 1);
        t1.insert_migrated(k, t0.slots[idx].read_hit());
        t0.slots[idx].state.store(SLOT_MIGRATING, Ordering::Release);
        std::thread::scope(|s| {
            s.spawn(|| {
                std::thread::sleep(Duration::from_millis(2));
                t0.slots[idx].state.store(SLOT_MIGRATED, Ordering::Release);
            });
            let hit = arena.get_and_touch(k, 999);
            assert!(hit.is_some());
            if let Some(h) = hit {
                assert_eq!(h.last_accessed_epoch, 999);
            }
        });
    }

    // 3. D4 + D1 defense-in-depth: concurrent cross-heap rollback inside `try_insert_in_level`
    //    restores `SLOT_EMPTY` and decrements `entries`, `EntryLimitExceeded` + `probe_level_only`
    //    miss on empty slot, and `release_all` rejects mismatched retired heap IDs without mutation.
    let mut heap_a = RtHeap::new();
    let mut heap_b = RtHeap::new();
    let mut c_arena = ConcurrentMemoArena::with_config(
        MemoLimits::unbounded().with_max_entries(1),
        ArenaPolicy::Standard,
    );
    if let (Ok(sa), Ok(sb)) = (
        heap_a.alloc_rope_str_owned("heap-a-promoted-str"),
        heap_b.alloc_rope_str_owned("heap-b-promoted-str"),
    ) && let (Ok(pa), Ok(pb)) = (
        PromotedWord::promote(&mut heap_a, sa),
        PromotedWord::promote(&mut heap_b, sb),
    ) {
        assert!(c_arena.insert(key_for(1), pa, key_for(1), 1).is_ok());
        // EntryLimitExceeded inside `try_insert_in_level` + empty-slot miss in `probe_level_only`.
        if let Some(t0) = c_arena.levels[0].get() {
            let k2 = key_for(2);
            assert!(
                c_arena
                    .probe_level_only(t0, k2, k2.to_u64_lanes())
                    .is_none()
            );
            if let Ok(ps) = PromotedWord::from_scalar(Word::int(2)) {
                let lim_err = c_arena.try_insert_in_level(t0, k2, k2.to_u64_lanes(), &ps, k2, 2);
                assert!(matches!(
                    lim_err,
                    LevelInsert::Error(MemoError::EntryLimitExceeded { limit_entries: 1 })
                ));
            }
        }
        // Unbounded CryptoWipeOnDrop arena for cross-heap slot rollback, `SLOT_WRITING` spin,
        // and full `release_all` coverage (bound mismatch, retired mismatch, valid retired release, scrub).
        let mut c2 = ConcurrentMemoArena::with_config(
            MemoLimits::unbounded(),
            ArenaPolicy::CryptoWipeOnDrop,
        );
        if let (Ok(sa2), Ok(sa3)) = (
            heap_a.alloc_rope_str_owned("heap-a2-promoted-str"),
            heap_a.alloc_rope_str_owned("heap-a3-retired-str"),
        ) && let (Ok(pa2), Ok(pa3)) = (
            PromotedWord::promote(&mut heap_a, sa2),
            PromotedWord::promote(&mut heap_a, sa3),
        ) {
            assert!(c2.insert(key_for(1), pa2, key_for(1), 1).is_ok());
            assert!(c2.retire_duplicate(pa3).is_ok());
            assert_eq!(c2.release_all(&mut heap_b), Err(MemoError::HeapMismatch));
            if let Some(t0) = c2.levels[0].get() {
                let k2 = key_for(2);
                let res = c2.try_insert_in_level(t0, k2, k2.to_u64_lanes(), &pb, k2, 2);
                assert!(matches!(res, LevelInsert::Error(MemoError::HeapMismatch)));
                assert_eq!(c2.len(), 1);
                // Deterministic SLOT_WRITING spin in `try_insert_in_level`.
                let idx2 = (k2.u64_prefix() as usize) & (t0.cap() - 1);
                t0.slots[idx2].state.store(SLOT_WRITING, Ordering::Release);
                if let Ok(ps2) = PromotedWord::from_scalar(Word::int(22)) {
                    std::thread::scope(|s| {
                        s.spawn(|| {
                            std::thread::sleep(Duration::from_millis(2));
                            t0.slots[idx2].state.store(SLOT_EMPTY, Ordering::Release);
                        });
                        let ins = c2.try_insert_in_level(t0, k2, k2.to_u64_lanes(), &ps2, k2, 2);
                        assert!(matches!(ins, LevelInsert::Inserted));
                    });
                }
            }
            // Defense-in-depth `release_all` check against mismatched `retired` entry.
            if let Ok(mut guard) = c2.retired.lock() {
                guard.push(pb);
            }
            assert_eq!(c2.release_all(&mut heap_a), Err(MemoError::HeapMismatch));
            let recovered_pb = c2.retired.get_mut().ok().and_then(Vec::pop);
            assert!(recovered_pb.is_some());
            if let Some(pb_back) = recovered_pb {
                assert!(pb_back.release(&mut heap_b).is_ok());
            }
            assert_eq!(c2.release_all(&mut heap_a), Ok(2));
        }
        assert_eq!(c_arena.release_all(&mut heap_a), Ok(1));
    }
    assert_eq!(heap_a.live_objects(), 0);
    assert_eq!(heap_b.live_objects(), 0);
}

#[test]
fn whitebox_l2_concurrent_release_all_error_retry() {
    let mut heap = RtHeap::new();
    let bad_word = Word {
        tag: tag::HEAP_PTR,
        payload: 0,
    };
    let mut c_arena =
        ConcurrentMemoArena::with_config(MemoLimits::unbounded(), ArenaPolicy::CryptoWipeOnDrop);
    if let (Ok(s1), Ok(s2), Ok(s3)) = (
        heap.alloc_rope_str_owned("c-slot-good"),
        heap.alloc_rope_str_owned("c-ret-good"),
        heap.alloc_rope_str_owned("c-slot-good-2"),
    ) && let (Ok(p1), Ok(p2), Ok(p3)) = (
        PromotedWord::promote(&mut heap, s1),
        PromotedWord::promote(&mut heap, s2),
        PromotedWord::promote(&mut heap, s3),
    ) {
        assert!(c_arena.insert(key_for(1), p1, key_for(1), 1).is_ok());
        assert!(c_arena.insert(key_for(2), p3, key_for(2), 1).is_ok());
        assert!(c_arena.retire_duplicate(p2).is_ok());
        if let Some(t0) = c_arena.levels[0].get() {
            let kb = key_for(99);
            let mut idxb = (kb.u64_prefix() as usize) & (t0.cap() - 1);
            while t0.slots[idxb].state.load(Ordering::Acquire) != SLOT_EMPTY {
                idxb = (idxb + 1) & (t0.cap() - 1);
            }
            t0.slots[idxb].write_entry(kb, bad_word, kb, 1, 1);
            c_arena.entries.fetch_add(1, Ordering::AcqRel);
        }
        if let Ok(mut guard) = c_arena.retired.lock() {
            guard.push(PromotedWord {
                word: bad_word,
                heap_id: heap.heap_id(),
            });
        }
        assert!(c_arena.release_all(&mut heap).is_err());
        assert!(c_arena.release_all(&mut heap).is_err());
        assert!(c_arena.release_all(&mut heap).is_ok());
        assert!(c_arena.is_empty());
    }
    assert_eq!(heap.live_objects(), 0);
}

#[test]
fn whitebox_l3_memo_arena_evict_and_release_error_recovery() {
    let mut heap = RtHeap::new();
    let bad_word = Word {
        tag: tag::HEAP_PTR,
        payload: 0,
    };
    let mut seq =
        crate::memo::MemoArena::with_config(MemoLimits::unbounded(), ArenaPolicy::CryptoWipeOnDrop);
    if let (Ok(v1), Ok(v2), Ok(v3)) = (
        heap.alloc_rope_str_owned("seq-keep"),
        heap.alloc_rope_str_owned("seq-after-bad"),
        heap.alloc_rope_str_owned("seq-evict-ok"),
    ) {
        assert!(seq.insert(&heap, key_for(10), v3, 1).is_ok());
        assert!(
            seq.insert(&heap, key_for(11), crate::owned::OwnedWord::int(0), 2)
                .is_ok()
        );
        assert!(seq.insert(&heap, key_for(12), v1, 100).is_ok());
        assert!(seq.insert(&heap, key_for(13), v2, 3).is_ok());
        seq.entries[1].value = crate::owned::OwnedWord {
            word: bad_word,
            heap_id: heap.heap_id(),
            _not_send_sync: std::marker::PhantomData,
        };
        assert!(seq.evict_older_than(&mut heap, 50).is_err());
        assert!(seq.get_ref(&heap, key_for(10)).ok().flatten().is_none());
        assert!(seq.get_ref(&heap, key_for(11)).ok().flatten().is_none());
        assert!(seq.get_ref(&heap, key_for(12)).ok().flatten().is_some());
        assert!(seq.get_ref(&heap, key_for(13)).ok().flatten().is_some());
        assert_eq!(seq.len(), 2);
        assert_eq!(seq.evict_older_than(&mut heap, 50), Ok(1));
        assert_eq!(seq.release_all(&mut heap), Ok(1));
    }
    let mut seq2 =
        crate::memo::MemoArena::with_config(MemoLimits::unbounded(), ArenaPolicy::CryptoWipeOnDrop);
    if let (Ok(u1), Ok(u2)) = (
        heap.alloc_rope_str_owned("r-ok-1"),
        heap.alloc_rope_str_owned("r-ok-2"),
    ) {
        assert!(seq2.insert(&heap, key_for(20), u1, 1).is_ok());
        assert!(
            seq2.insert(&heap, key_for(21), crate::owned::OwnedWord::int(0), 2)
                .is_ok()
        );
        assert!(seq2.insert(&heap, key_for(22), u2, 3).is_ok());
        seq2.entries[1].value = crate::owned::OwnedWord {
            word: bad_word,
            heap_id: heap.heap_id(),
            _not_send_sync: std::marker::PhantomData,
        };
        assert!(seq2.release_all(&mut heap).is_err());
        assert_eq!(seq2.len(), 1);
        assert!(seq2.get_ref(&heap, key_for(22)).ok().flatten().is_some());
        assert_eq!(seq2.release_all(&mut heap), Ok(1));
    }
    let mut seq3 = crate::memo::MemoArena::new();
    assert!(
        seq3.insert(&heap, key_for(30), crate::owned::OwnedWord::int(0), 1)
            .is_ok()
    );
    seq3.entries[0].value = crate::owned::OwnedWord {
        word: bad_word,
        heap_id: heap.heap_id(),
        _not_send_sync: std::marker::PhantomData,
    };
    assert!(seq3.release_all(&mut heap).is_err());
    assert!(seq3.is_empty());
    assert_eq!(heap.live_objects(), 0);
}

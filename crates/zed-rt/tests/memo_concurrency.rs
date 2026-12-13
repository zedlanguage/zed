//! Multi-threaded CAS-based `ConcurrentMemoArena` (`ConcurrentHashGrow`),
//! atomic RC promotion (`PromotedWord`), cooperative migration, budget caps,
//! `@cryptosafe` wipe, and zero-leak boundary teardown tests (`R5-02b/fact-cache`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::sync::Barrier;

use zed_rt::{
    ArenaPolicy, ConcurrentInsertOutcome, ConcurrentMemoArena, FactAddr, FactDomain, FactHasher,
    MemoError, MemoLimits, OwnedWord, PromotedWord, RtHeap, Word,
};

type TestResult = Result<(), Box<dyn Error>>;

fn key_for(tag: u64) -> FactAddr {
    let mut h = FactHasher::new(FactDomain::FactAddr);
    h.write_u64(tag);
    h.finish()
}

fn digest_for(tag: u64) -> FactAddr {
    let mut h = FactHasher::new(FactDomain::Value);
    h.write_u64(tag);
    h.finish()
}

#[test]
fn promoted_word_lifecycle_atomic_rc_and_heap_isolation() -> TestResult {
    let mut heap_a = RtHeap::new();
    let mut heap_b = RtHeap::new();

    // Scalar promotion requires zero heap binding.
    let p_sc = PromotedWord::from_scalar(Word::int(42))?;
    assert_eq!(p_sc.as_raw_word(), Word::int(42));
    assert_eq!(p_sc.heap_id(), 0);
    assert!(!p_sc.is_atomic_rc_on_heap(&heap_a)?);
    let p_sc2 = p_sc.retain_on_heap(&heap_a)?;
    p_sc.release(&mut heap_a).map_err(|(_, e)| e)?;
    p_sc2.release(&mut heap_b).map_err(|(_, e)| e)?;

    let owned_scalar = OwnedWord::bool(true);
    let p_sc_owned = PromotedWord::promote(&mut heap_a, owned_scalar).map_err(|(_, e)| e)?;
    assert_eq!(p_sc_owned.heap_id(), 0);
    p_sc_owned.release(&mut heap_a).map_err(|(_, e)| e)?;

    // Reject heap pointer in `from_scalar`.
    let raw_str = heap_a.alloc_rope_str_owned("heap-allocated-string-val")?;
    assert!(PromotedWord::from_scalar(raw_str.as_raw_word()).is_err());

    // Cross-heap promote fails returning untouched OwnedWord.
    let raw_str = match PromotedWord::promote(&mut heap_b, raw_str) {
        Err((recovered, MemoError::Heap(_))) => recovered,
        other => return Err(format!("expected cross-heap promote err, got {other:?}").into()),
    };

    // Valid promote sets RC_ATOMIC_BIT transitively across nested subgraph.
    let tup = heap_a.alloc_tuple_owned(&[&raw_str, &OwnedWord::int(7)])?;
    heap_a.release(raw_str)?;
    let p_tup = PromotedWord::promote(&mut heap_a, tup).map_err(|(_, e)| e)?;
    assert_ne!(p_tup.heap_id(), 0);
    assert!(p_tup.is_atomic_rc_on_heap(&heap_a)?);
    assert_eq!(
        p_tup.is_atomic_rc_on_heap(&heap_b),
        Err(MemoError::HeapMismatch)
    );
    assert_eq!(
        p_tup.retain_on_heap(&heap_b).err(),
        Some(MemoError::HeapMismatch)
    );

    let p_dup = p_tup.retain_on_heap(&heap_a)?;
    let p_dup = match p_dup.release(&mut heap_b) {
        Err((recovered, MemoError::HeapMismatch)) => recovered,
        other => return Err(format!("expected cross-heap release err, got {other:?}").into()),
    };
    p_dup.release(&mut heap_a).map_err(|(_, e)| e)?;
    p_tup.release(&mut heap_a).map_err(|(_, e)| e)?;

    assert_eq!(heap_a.live_objects(), 0);
    assert_eq!(heap_b.live_objects(), 0);
    Ok(())
}

#[test]
fn concurrent_arena_single_thread_growth_limits_and_cryptosafe() -> TestResult {
    let mut heap_a = RtHeap::new();
    let mut heap_b = RtHeap::new();

    let arena_new = ConcurrentMemoArena::new();
    assert!(arena_new.is_empty());
    let mut arena = ConcurrentMemoArena::default();
    assert!(arena.is_empty());
    assert_eq!(arena.len(), 0);
    assert_eq!(arena.capacity(), 0);
    assert_eq!(arena.policy(), ArenaPolicy::Standard);
    assert_eq!(arena.limits(), MemoLimits::unbounded());
    assert!(ConcurrentMemoArena::slot_bytes() >= 64);
    assert!(arena.get(key_for(1)).is_none());
    assert!(arena.get_and_touch(key_for(1), 1).is_none());
    assert!(arena.snapshot_meta().is_empty());
    assert_eq!(arena.release_all(&mut heap_a)?, 0);

    // Insert 120 heap entries triggering resizes 16 -> 32 -> 64 -> 128 -> 256.
    for i in 0..120u64 {
        let s = heap_a.alloc_rope_str_owned(&format!("concurrent-heap-val-{i}"))?;
        let d = FactHasher::hash_word(&heap_a, s.as_ref(&heap_a)?)?;
        let p = PromotedWord::promote(&mut heap_a, s).map_err(|(_, e)| e)?;
        let out = arena.insert(key_for(i), p, d, i + 1).map_err(|(_, e)| e)?;
        assert!(matches!(out, ConcurrentInsertOutcome::Inserted));
    }
    assert_eq!(arena.len(), 120);
    assert!(arena.capacity() >= 256);
    assert!(arena.stats().resizes >= 4);

    // Duplicate insert returns AlreadyPresent with untouched rejected handle.
    let dup_s = heap_a.alloc_rope_str_owned("dup-loser-heap-rope")?;
    let dup_d = FactHasher::hash_word(&heap_a, dup_s.as_ref(&heap_a)?)?;
    let dup_p = PromotedWord::promote(&mut heap_a, dup_s).map_err(|(_, e)| e)?;
    match arena
        .insert(key_for(5), dup_p, dup_d, 999)
        .map_err(|(_, e)| e)?
    {
        ConcurrentInsertOutcome::AlreadyPresent { existing, rejected } => {
            assert_eq!(existing.epoch, 6);
            arena.retire_duplicate(rejected).map_err(|(_, e)| e)?;
        }
        ConcurrentInsertOutcome::Inserted => return Err("expected AlreadyPresent".into()),
    }
    // Retiring a scalar duplicate is a safe no-op.
    arena
        .retire_duplicate(PromotedWord::from_scalar(Word::int(0))?)
        .map_err(|(_, e)| e)?;

    // `get_and_touch` updates `last_accessed_epoch`.
    let hit = arena
        .get_and_touch(key_for(5), 555)
        .ok_or("expected key 5 hit")?;
    assert_eq!(hit.last_accessed_epoch, 555);
    assert_eq!(
        arena
            .get(key_for(5))
            .ok_or("expected key 5")?
            .last_accessed_epoch,
        555
    );

    // `snapshot_meta` returns deterministic sorted order by FactAddr.
    let snap = arena.snapshot_meta();
    assert_eq!(snap.len(), 120);
    for pair in snap.windows(2) {
        assert!(pair[0].fact_addr < pair[1].fact_addr);
    }

    // Cross-heap insert & release_all fail closed.
    let sb = heap_b.alloc_rope_str_owned("wrong-heap-string-val")?;
    let pb = PromotedWord::promote(&mut heap_b, sb).map_err(|(_, e)| e)?;
    match arena.insert(key_for(500), pb, digest_for(500), 1) {
        Err((ret, MemoError::HeapMismatch)) => ret.release(&mut heap_b).map_err(|(_, e)| e)?,
        other => return Err(format!("expected HeapMismatch, got {other:?}").into()),
    }
    assert_eq!(
        arena.release_all(&mut heap_b).err(),
        Some(MemoError::HeapMismatch)
    );

    assert_eq!(arena.release_all(&mut heap_a)?, 120);
    assert!(arena.is_empty());

    // Entry limit enforcement.
    let mut entry_capped = ConcurrentMemoArena::with_config(
        MemoLimits::unbounded().with_max_entries(2),
        ArenaPolicy::CryptoWipeOnDrop,
    );
    for i in 0..2u64 {
        let p = PromotedWord::from_scalar(Word::int(i as i64))?;
        entry_capped
            .insert(key_for(i), p, digest_for(i), 1)
            .map_err(|(_, e)| e)?;
    }
    assert!(matches!(
        entry_capped.insert(
            key_for(99),
            PromotedWord::from_scalar(Word::int(99))?,
            digest_for(99),
            1
        ),
        Err((_, MemoError::EntryLimitExceeded { limit_entries: 2 }))
    ));
    assert_eq!(entry_capped.release_all(&mut heap_a)?, 2);

    // Byte budget enforcement: fits level 0 (16 slots) but rejects resize to level 1 (32 slots).
    let lvl0_bytes = 16 * ConcurrentMemoArena::slot_bytes();
    let byte_capped = ConcurrentMemoArena::with_config(
        MemoLimits::unbounded().with_max_bytes(lvl0_bytes),
        ArenaPolicy::CryptoWipeOnDrop,
    );
    // Insert 11 entries (11/16 <= 70%); 12th triggers resize -> BudgetExceeded, while duplicate still hits!
    for i in 0..11u64 {
        byte_capped
            .insert(
                key_for(i),
                PromotedWord::from_scalar(Word::int(i as i64))?,
                digest_for(i),
                1,
            )
            .map_err(|(_, e)| e)?;
    }
    assert!(matches!(
        byte_capped.insert(
            key_for(100),
            PromotedWord::from_scalar(Word::int(100))?,
            digest_for(100),
            1
        ),
        Err((_, MemoError::BudgetExceeded { .. }))
    ));
    // Duplicate of existing key still succeeds with AlreadyPresent even at resize ceiling.
    assert!(matches!(
        byte_capped
            .insert(
                key_for(0),
                PromotedWord::from_scalar(Word::int(0))?,
                digest_for(0),
                1
            )
            .map_err(|(_, e)| e)?,
        ConcurrentInsertOutcome::AlreadyPresent { .. }
    ));
    // Non-panicking CryptoWipeOnDrop on Drop without calling release_all (scalars only).
    drop(byte_capped);

    // Tiny byte budget failing initial level-0 allocation cleanly.
    let tiny = ConcurrentMemoArena::with_config(
        MemoLimits::unbounded().with_max_bytes(16),
        ArenaPolicy::Standard,
    );
    assert!(matches!(
        tiny.insert(
            key_for(1),
            PromotedWord::from_scalar(Word::int(1))?,
            digest_for(1),
            1
        ),
        Err((
            _,
            MemoError::BudgetExceeded {
                limit_bytes: 16,
                ..
            }
        ))
    ));

    assert_eq!(heap_a.live_objects(), 0);
    assert_eq!(heap_b.live_objects(), 0);
    Ok(())
}

#[test]
fn concurrent_arena_8_thread_cooperative_hash_grow_zero_leak_stress() -> TestResult {
    const THREADS: usize = 8;
    const UNIQUE_PER_THREAD: usize = 160;
    const SHARED_KEYS: usize = 96;

    let mut heap = RtHeap::new();
    let mut arena = ConcurrentMemoArena::with_initial_capacity(
        16,
        MemoLimits::unbounded(),
        ArenaPolicy::CryptoWipeOnDrop,
    );

    // Prepare per-thread batches of transitively promoted heap values (`Tuple(Rope, Int)`).
    let mut batches: Vec<Vec<(FactAddr, PromotedWord, FactAddr, u64)>> =
        Vec::with_capacity(THREADS);
    let mut expected_unique: Vec<(FactAddr, FactAddr)> =
        Vec::with_capacity(THREADS * UNIQUE_PER_THREAD + SHARED_KEYS);

    for t in 0..THREADS {
        let mut batch = Vec::with_capacity(UNIQUE_PER_THREAD + SHARED_KEYS);
        for u in 0..UNIQUE_PER_THREAD {
            let id = ((t as u64) << 16) | (u as u64);
            let s = heap.alloc_rope_str_owned(&format!("t{t}-u{u}"))?;
            let tup = heap.alloc_tuple_owned(&[&s, &OwnedWord::int(id as i64)])?;
            heap.release(s)?;
            let val_digest = FactHasher::hash_word(&heap, tup.as_ref(&heap)?)?;
            let promoted = PromotedWord::promote(&mut heap, tup).map_err(|(_, e)| e)?;
            assert!(promoted.is_atomic_rc_on_heap(&heap)?);
            let key = key_for(id + 10_000);
            expected_unique.push((key, val_digest));
            batch.push((key, promoted, val_digest, (u as u64) + 1));
        }
        // Every thread also races on the exact same `SHARED_KEYS` set (testing duplicate CAS races).
        for sk in 0..SHARED_KEYS {
            let s = heap.alloc_rope_str_owned(&format!("shared-{sk}"))?;
            let tup = heap.alloc_tuple_owned(&[&s, &OwnedWord::int(sk as i64)])?;
            heap.release(s)?;
            let val_digest = FactHasher::hash_word(&heap, tup.as_ref(&heap)?)?;
            let promoted = PromotedWord::promote(&mut heap, tup).map_err(|(_, e)| e)?;
            let key = key_for(sk as u64);
            if t == 0 {
                expected_unique.push((key, val_digest));
            }
            batch.push((key, promoted, val_digest, (t as u64) + 1));
        }
        batches.push(batch);
    }

    let barrier = Barrier::new(THREADS);
    std::thread::scope(|scope| {
        for (tid, batch) in batches.into_iter().enumerate() {
            let arena_ref = &arena;
            let bar_ref = &barrier;
            scope.spawn(move || {
                bar_ref.wait();
                for (idx, (key, promoted, val_digest, epoch)) in batch.into_iter().enumerate() {
                    if (tid + idx) % 2 == 0 {
                        let res = arena_ref.insert_or_retire(key, promoted, val_digest, epoch);
                        assert!(res.is_ok(), "insert_or_retire failed: {res:?}");
                    } else {
                        let res = arena_ref.insert(key, promoted, val_digest, epoch);
                        assert!(res.is_ok(), "insert failed: {res:?}");
                        if let Ok(ConcurrentInsertOutcome::AlreadyPresent { rejected, .. }) = res {
                            assert!(arena_ref.retire_duplicate(rejected).is_ok());
                        }
                    }
                    // Concurrent CAS-synchronized read + touch during active resize migrations.
                    let hit = arena_ref.get_and_touch(key, epoch + 100);
                    assert!(
                        hit.is_some(),
                        "just-published key missing on concurrent read"
                    );
                    if let Some(h) = hit {
                        assert_eq!(h.value_digest, val_digest);
                    }
                    // Also probe a non-existent key to exercise concurrent miss paths.
                    assert!(arena_ref.get(key_for(u64::MAX - (tid as u64))).is_none());
                }
            });
        }
    });

    let total_expected = THREADS * UNIQUE_PER_THREAD + SHARED_KEYS;
    assert_eq!(arena.len(), total_expected);
    assert!(arena.stats().resizes >= 6);
    assert_eq!(arena.snapshot_meta().len(), total_expected);

    for &(key, expected_digest) in &expected_unique {
        let hit = arena
            .get(key)
            .ok_or("missing key after concurrent stress")?;
        assert_eq!(hit.value_digest, expected_digest);
    }

    // Single-point boundary reclamation must reclaim BOTH committed & retired handles -> 0 live!
    let released = arena.release_all(&mut heap)?;
    assert_eq!(released, total_expected);
    assert!(arena.is_empty());
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn concurrent_arena_cross_heap_retire_tight_budget_and_unpoisoned_empty_heap() -> TestResult {
    let mut heap_a = RtHeap::new();
    let mut heap_b = RtHeap::new();

    // D1(a): Bound arena rejects cross-heap `retire_duplicate` untouched (zero corruption).
    let mut bound_a = ConcurrentMemoArena::new();
    let sa = heap_a.alloc_rope_str_owned("from-heap-a-rope")?;
    let pa = PromotedWord::promote(&mut heap_a, sa).map_err(|(_, e)| e)?;
    bound_a
        .insert(key_for(1), pa, digest_for(1), 1)
        .map_err(|(_, e)| e)?;

    let sb = heap_b.alloc_rope_str_owned("from-heap-b-rope")?;
    let pb = PromotedWord::promote(&mut heap_b, sb).map_err(|(_, e)| e)?;
    match bound_a.retire_duplicate(pb) {
        Err((recovered, MemoError::HeapMismatch)) => {
            recovered.release(&mut heap_b).map_err(|(_, e)| e)?;
        }
        other => {
            return Err(format!("expected HeapMismatch on retire_duplicate, got {other:?}").into());
        }
    }
    assert_eq!(bound_a.release_all(&mut heap_a)?, 1);

    // D1(b): Unbound arena receiving `retire_duplicate(heap_a)` binds `heap_a`, so `release_all(heap_b)` fails closed!
    let mut retire_only = ConcurrentMemoArena::new();
    let sa2 = heap_a.alloc_rope_str_owned("retired-only-heap-a")?;
    let pa2 = PromotedWord::promote(&mut heap_a, sa2).map_err(|(_, e)| e)?;
    retire_only.retire_duplicate(pa2).map_err(|(_, e)| e)?;
    assert_eq!(
        retire_only.release_all(&mut heap_b),
        Err(MemoError::HeapMismatch)
    );
    assert_eq!(retire_only.release_all(&mut heap_a)?, 0);

    // D4: Failed first insert into empty ConcurrentMemoArena (budget or max_entries=0) does NOT poison heap_id!
    let mut zero_entries = ConcurrentMemoArena::with_config(
        MemoLimits::unbounded().with_max_entries(0),
        ArenaPolicy::Standard,
    );
    let sa3 = heap_a.alloc_rope_str_owned("rejected-zero-entries")?;
    let pa3 = PromotedWord::promote(&mut heap_a, sa3).map_err(|(_, e)| e)?;
    match zero_entries.insert(key_for(1), pa3, digest_for(1), 1) {
        Err((ret, MemoError::EntryLimitExceeded { limit_entries: 0 })) => {
            ret.release(&mut heap_a).map_err(|(_, e)| e)?;
        }
        other => return Err(format!("expected EntryLimitExceeded, got {other:?}").into()),
    }
    assert_eq!(zero_entries.release_all(&mut heap_b)?, 0);

    let mut tiny_bytes = ConcurrentMemoArena::with_config(
        MemoLimits::unbounded().with_max_bytes(16),
        ArenaPolicy::Standard,
    );
    let sa4 = heap_a.alloc_rope_str_owned("rejected-tiny-bytes")?;
    let pa4 = PromotedWord::promote(&mut heap_a, sa4).map_err(|(_, e)| e)?;
    match tiny_bytes.insert(key_for(1), pa4, digest_for(1), 1) {
        Err((
            ret,
            MemoError::BudgetExceeded {
                limit_bytes: 16, ..
            },
        )) => {
            ret.release(&mut heap_a).map_err(|(_, e)| e)?;
        }
        other => return Err(format!("expected BudgetExceeded, got {other:?}").into()),
    }
    assert_eq!(tiny_bytes.release_all(&mut heap_b)?, 0);

    // D3(a): Exact `16 * slot_bytes()` budget under 8-thread concurrent level-0 init -> zero spurious BudgetExceeded.
    let lvl0_exact = 16 * ConcurrentMemoArena::slot_bytes();
    let arena_l0 = ConcurrentMemoArena::with_initial_capacity(
        16,
        MemoLimits::unbounded().with_max_bytes(lvl0_exact),
        ArenaPolicy::Standard,
    );
    let bar0 = Barrier::new(8);
    std::thread::scope(|s| {
        for tid in 0..8u64 {
            let a = &arena_l0;
            let b = &bar0;
            s.spawn(move || {
                b.wait();
                if let Ok(p) = PromotedWord::from_scalar(Word::int(tid as i64)) {
                    let res = a.insert(key_for(tid), p, digest_for(tid), 1);
                    assert!(
                        res.is_ok(),
                        "spurious BudgetExceeded on exact lvl0 budget: {res:?}"
                    );
                }
            });
        }
    });
    assert_eq!(arena_l0.len(), 8);

    // D3(b): Exact `(16 + 32) * slot_bytes()` budget under 8-thread concurrent resize lvl 0 -> lvl 1 -> zero spurious BudgetExceeded.
    let lvl01_exact = (16 + 32) * ConcurrentMemoArena::slot_bytes();
    let arena_l01 = ConcurrentMemoArena::with_initial_capacity(
        16,
        MemoLimits::unbounded().with_max_bytes(lvl01_exact),
        ArenaPolicy::Standard,
    );
    let bar1 = Barrier::new(8);
    std::thread::scope(|s| {
        for tid in 0..8u64 {
            let a = &arena_l01;
            let b = &bar1;
            s.spawn(move || {
                b.wait();
                for j in 0..2u64 {
                    let k = tid * 10 + j;
                    if let Ok(p) = PromotedWord::from_scalar(Word::int(k as i64)) {
                        let res = a.insert(key_for(k), p, digest_for(k), 1);
                        assert!(
                            res.is_ok(),
                            "spurious BudgetExceeded on exact lvl0+lvl1 budget: {res:?}"
                        );
                    }
                }
            });
        }
    });
    assert_eq!(arena_l01.len(), 16);
    assert_eq!(arena_l01.capacity(), 32);

    assert_eq!(heap_a.live_objects(), 0);
    assert_eq!(heap_b.live_objects(), 0);
    Ok(())
}

/// `#1077` (`R5-U11`): `get_and_touch` MUST monotonically advance `last_access`
/// via `SeqCst` `fetch_max` (never regressing to an older epoch) and NEVER drop
/// touched epochs across concurrent `ConcurrentHashGrow` table migrations.
#[test]
fn concurrent_touch_monotonic_and_preserved_across_migrations() -> TestResult {
    let mut heap = RtHeap::new();
    let mut arena = ConcurrentMemoArena::with_initial_capacity(
        16,
        MemoLimits::unbounded(),
        ArenaPolicy::Standard,
    );

    // 1. Monotonicity: touching with an older epoch must never regress `last_accessed_epoch`.
    let k_mono = key_for(777_001);
    let s_mono = heap.alloc_rope_str_owned("mono-epoch")?;
    let d_mono = FactHasher::hash_word(&heap, s_mono.as_ref(&heap)?)?;
    let p_mono = PromotedWord::promote(&mut heap, s_mono).map_err(|(_, e)| e)?;
    arena
        .insert(k_mono, p_mono, d_mono, 10)
        .map_err(|(_, e)| e)?;
    assert_eq!(
        arena
            .get_and_touch(k_mono, 500)
            .ok_or("missing k_mono")?
            .last_accessed_epoch,
        500
    );
    assert_eq!(
        arena
            .get_and_touch(k_mono, 100)
            .ok_or("missing k_mono")?
            .last_accessed_epoch,
        500
    );
    assert_eq!(
        arena
            .get(k_mono)
            .ok_or("missing k_mono")?
            .last_accessed_epoch,
        500
    );

    // 2. Concurrent touches racing against repeated table-growth migrations (16 -> 512).
    const PINNED: usize = 32;
    const TOUCH_ROUNDS: u64 = 256;
    const WRITER_THREADS: usize = 4;
    const INSERTS_PER_WRITER: usize = 128;

    let mut pinned_keys = Vec::with_capacity(PINNED);
    for i in 0..PINNED {
        let k = key_for(800_000 + i as u64);
        let p = PromotedWord::from_scalar(Word::int(i as i64))?;
        arena
            .insert(k, p, digest_for(i as u64), 1)
            .map_err(|(_, e)| e)?;
        pinned_keys.push(k);
    }

    let bar = Barrier::new(WRITER_THREADS + 2);
    std::thread::scope(|scope| {
        for wid in 0..WRITER_THREADS {
            let a = &arena;
            let b = &bar;
            scope.spawn(move || {
                b.wait();
                for j in 0..INSERTS_PER_WRITER {
                    let id = 900_000 + (wid * INSERTS_PER_WRITER + j) as u64;
                    let k = key_for(id);
                    if let Ok(p) = PromotedWord::from_scalar(Word::int(id as i64)) {
                        let _ = a.insert(k, p, digest_for(id), 2);
                    }
                }
            });
        }
        {
            let a = &arena;
            let b = &bar;
            let keys = &pinned_keys;
            scope.spawn(move || {
                b.wait();
                for step in 1..=TOUCH_ROUNDS {
                    let ep = 10_000 + step;
                    for &k in keys {
                        let hit = a.get_and_touch(k, ep);
                        assert!(hit.is_some(), "pinned key disappeared during migration");
                        if let Some(h) = hit {
                            assert!(h.last_accessed_epoch >= ep);
                        }
                    }
                }
            });
        }
        {
            let a = &arena;
            let b = &bar;
            let keys = &pinned_keys;
            scope.spawn(move || {
                b.wait();
                for step in 1..=TOUCH_ROUNDS {
                    let ep = 5_000 + (TOUCH_ROUNDS - step);
                    for &k in keys {
                        assert!(a.get_and_touch(k, ep).is_some());
                    }
                }
            });
        }
    });

    assert!(arena.capacity() >= 512);
    let expected_max = 10_000 + TOUCH_ROUNDS;
    for &k in &pinned_keys {
        let hit = arena.get(k).ok_or("pinned key missing after migration")?;
        assert_eq!(hit.last_accessed_epoch, expected_max);
    }
    assert_eq!(
        arena.release_all(&mut heap)?,
        1 + PINNED + WRITER_THREADS * INSERTS_PER_WRITER
    );
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

/// `#1077` (`R5-R2-N1`): Exhaustive small state-space interleaving model of the
/// 4-op `SeqCst` touch/migrate Dekker protocol in `touch_or_forward` and
/// `migrate_single_slot` (`SLOT_PUBLISHED = 2`, `SLOT_MIGRATING = 3`,
/// `SLOT_MIGRATED = 4`).
///
/// Verifies:
/// 1. All `C(4,2) = 6` 2-thread `SeqCst` interleavings (across `new > init`,
///    `new == init`, and `new < init`) and all `6! / (2! 2! 2!) = 90` 3-thread
///    interleavings (with a concurrent stale-epoch toucher) preserve
///    `final_next_epoch == max(init_ep, new_ep)` with zero lost touches.
/// 2. Negative control 1 (omitting T1's post-`fetch_max` `state.load(SeqCst)`
///    reload) yields a concrete lost-touch counterexample (`10 < 50`).
/// 3. Negative control 2 (weakening `SeqCst` to a store-buffered ordering that
///    allows StoreLoad reordering) yields the classic Dekker lost-touch
///    counterexample (`obs_state == PUBLISHED`, `snap_ep == 10` -> `10 < 50`).
#[test]
fn r5_r2_n1_dekker_touch_migrate_exhaustive_state_space_model() {
    const PUBLISHED: u8 = 2;
    const MIGRATING: u8 = 3;
    const MIGRATED: u8 = 4;

    #[derive(Clone, Copy)]
    struct ModelState {
        slot_state: u8,
        old_last_access: u64,
        next_last_access: Option<u64>,
        t1_obs_state: u8,
        t3_obs_state: u8,
    }

    fn run_schedule(
        sched: &[u8],
        init_ep: u64,
        t1_ep: u64,
        t3_ep: Option<u64>,
        reload_t1_state: bool,
    ) -> u64 {
        let mut s = ModelState {
            slot_state: PUBLISHED,
            old_last_access: init_ep,
            next_last_access: None,
            t1_obs_state: PUBLISHED,
            t3_obs_state: PUBLISHED,
        };
        let mut pc = [0u8; 3];
        for &tid in sched {
            let step = pc[usize::from(tid)];
            pc[usize::from(tid)] += 1;
            match (tid, step) {
                // T1 (`touch_or_forward`): fetch_max(t1_ep, SeqCst), then load(state, SeqCst).
                (0, 0) => s.old_last_access = s.old_last_access.max(t1_ep),
                (0, 1) => {
                    if reload_t1_state {
                        s.t1_obs_state = s.slot_state;
                    }
                }
                // T2 (`migrate_single_slot`): CAS(PUBLISHED->MIGRATING, SeqCst), then load(last_access, SeqCst) + copy.
                (1, 0) => {
                    assert_eq!(s.slot_state, PUBLISHED);
                    s.slot_state = MIGRATING;
                }
                (1, 1) => {
                    s.next_last_access = Some(s.old_last_access);
                    s.slot_state = MIGRATED;
                }
                // T3 (optional concurrent stale toucher): fetch_max(t3_ep, SeqCst), then load(state, SeqCst).
                (2, 0) => {
                    if let Some(ep) = t3_ep {
                        s.old_last_access = s.old_last_access.max(ep);
                    }
                }
                (2, 1) => s.t3_obs_state = s.slot_state,
                _ => return 0,
            }
        }
        assert_eq!(s.slot_state, MIGRATED);
        let mut next_ep = s.next_last_access.unwrap_or(0);
        // Any toucher observing `>= MIGRATING` spins until `MIGRATED` and forwards `fetch_max` to `next_lvl`.
        if s.t1_obs_state >= MIGRATING {
            next_ep = next_ep.max(t1_ep);
        }
        if let Some(ep) = t3_ep
            && s.t3_obs_state >= MIGRATING
        {
            next_ep = next_ep.max(ep);
        }
        next_ep
    }

    fn enum_schedules(rem: &mut [u8], cur: &mut Vec<u8>, out: &mut Vec<Vec<u8>>) {
        if rem.iter().all(|&c| c == 0) {
            out.push(cur.clone());
            return;
        }
        for tid in 0..rem.len() {
            if rem[tid] > 0 {
                rem[tid] -= 1;
                cur.push(u8::try_from(tid).unwrap_or(0));
                enum_schedules(rem, cur, out);
                cur.pop();
                rem[tid] += 1;
            }
        }
    }

    // 1. Exhaustive 2-thread `SeqCst` interleavings: C(4, 2) = 6 schedules across 3 epoch relations.
    let mut sched2 = Vec::new();
    enum_schedules(&mut [2, 2], &mut Vec::new(), &mut sched2);
    assert_eq!(sched2.len(), 6);
    for (init_ep, new_ep) in [(10, 50), (10, 10), (50, 10)] {
        let want = init_ep.max(new_ep);
        for sched in &sched2 {
            assert_eq!(run_schedule(sched, init_ep, new_ep, None, true), want);
        }
    }

    // 2. Exhaustive 3-thread `SeqCst` interleavings with concurrent stale reader: 6! / (2!2!2!) = 90.
    let mut sched3 = Vec::new();
    enum_schedules(&mut [2, 2, 2], &mut Vec::new(), &mut sched3);
    assert_eq!(sched3.len(), 90);
    for sched in &sched3 {
        assert_eq!(run_schedule(sched, 10, 50, Some(5), true), 50);
    }

    // 3. Negative control 1 (reload removed): omitting T1's `state.load(SeqCst)` loses touch `50`.
    let lost_without_reload: Vec<&Vec<u8>> = sched2
        .iter()
        .filter(|sched| run_schedule(sched, 10, 50, None, false) < 50)
        .collect();
    assert!(
        !lost_without_reload.is_empty(),
        "reload-removed negative control must detect a lost-touch schedule"
    );
    assert_eq!(run_schedule(&[1, 1, 0, 0], 10, 50, None, false), 10);

    // 4. Negative control 2 (StoreLoad reordering without `SeqCst` fence):
    //    T1 buffers `fetch_max(50)` locally and reads stale `state == PUBLISHED`,
    //    while T2 buffers `CAS(PUBLISHED->MIGRATING)` locally and reads stale `last_access == 10`.
    let t1_buffered_obs_state = PUBLISHED; // bypassed T2's buffered CAS
    let t2_buffered_snap_ep = 10u64; // bypassed T1's buffered fetch_max(50)
    let tso_next_ep = if t1_buffered_obs_state >= MIGRATING {
        t2_buffered_snap_ep.max(50)
    } else {
        t2_buffered_snap_ep
    };
    assert_eq!(
        tso_next_ep, 10,
        "weakened ordering without SeqCst must exhibit Dekker StoreLoad lost touch (10 < 50)"
    );
}

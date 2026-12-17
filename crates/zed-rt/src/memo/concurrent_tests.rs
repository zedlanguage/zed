//! Deterministic white-box state-transition tests for [`ConcurrentMemoArena`]
//! (`ConcurrentHashGrow` 6-state slot machine) and internal hashing edge cases.

use std::sync::atomic::Ordering;
use std::time::Duration;

use crate::heap::{ObjTag, RtError, RtHeap};
use crate::memo::concurrent::ConcurrentMemoArena;
use crate::memo::concurrent_grow::LevelInsert;
use crate::memo::concurrent_table::{
    ConcurrentHit, MAX_LEVELS, SLOT_EMPTY, SLOT_FROZEN_EMPTY, SLOT_MIGRATED, SLOT_MIGRATING,
    SLOT_PUBLISHED, SLOT_WRITING, migrate_single_slot,
};
use crate::memo::hasher::{FactDomain, FactHasher, hash_canonical_int, hash_scalar_word};
use crate::memo::word_hash::{
    hash_heap_word_dag, push_compound_heap_word, try_hash_leaf_heap_word,
};
use crate::memo::{ArenaPolicy, FactAddr, MemoError, MemoLimits, PromotedWord};
use crate::word::{Word, tag};

fn key_for(n: u64) -> FactAddr {
    let mut h = FactHasher::new(FactDomain::FactAddr);
    h.write_u64(n);
    h.finish()
}

#[test]
fn whitebox_mid_migration_probe_touch_and_need_migrate_paths() {
    let arena = ConcurrentMemoArena::with_initial_capacity(
        16,
        MemoLimits::unbounded(),
        ArenaPolicy::Standard,
    );
    let k0 = key_for(10);
    let k1 = key_for(20);
    let p0 = PromotedWord::from_scalar(Word::int(100)).ok();
    let p1 = PromotedWord::from_scalar(Word::int(200)).ok();
    assert!(p0.is_some() && p1.is_some());
    if let (Some(p0), Some(p1)) = (p0, p1) {
        assert!(arena.insert(k0, p0, k0, 1).is_ok());
        assert!(arena.insert(k1, p1, k1, 2).is_ok());
    }

    let lvl0 = arena.levels[0].get();
    let lvl1 = arena.ensure_level_initialized(1).ok();
    assert!(lvl0.is_some() && lvl1.is_some());
    if let (Some(t0), Some(t1)) = (lvl0, lvl1) {
        let mask0 = t0.cap() - 1;
        let idx0 = (k0.u64_prefix() as usize) & mask0;
        migrate_single_slot(&t0.slots[idx0], t1);
        assert_eq!(t0.slots[idx0].state.load(Ordering::Acquire), SLOT_MIGRATED);
        // Second call on already-migrated slot is an idempotent no-op.
        migrate_single_slot(&t0.slots[idx0], t1);
        // Duplicate insert_migrated of an already-present key is an idempotent no-op.
        t1.insert_migrated(k0, t0.slots[idx0].read_hit());

        // `get_and_touch` on a `SLOT_MIGRATED` slot forwards to `levels[1]`!
        let touched = arena.get_and_touch(k0, 77);
        assert!(touched.is_some());
        if let Some(hit) = touched {
            assert_eq!(hit.last_accessed_epoch, 77);
        }

        // Freeze every remaining empty slot in `levels[0]` so probes forward to `levels[1]`.
        for slot in &t0.slots {
            migrate_single_slot(slot, t1);
        }
        let k_only_l1 = key_for(999);
        t1.insert_migrated(
            k_only_l1,
            ConcurrentHit::new(Word::int(999), k_only_l1, 5, 5),
        );
        // With `active_level == 0`, probing `k_only_l1` sees frozen/migrated slots and hits `levels[1]`.
        let found = arena.get(k_only_l1);
        assert!(found.is_some());
        assert!(arena.get(key_for(888_888)).is_none());

        // `try_insert_in_level` on frozen `t0` returns `NeedMigrate`.
        if let Ok(p_extra) = PromotedWord::from_scalar(Word::int(3)) {
            let res = arena.try_insert_in_level(
                t0,
                key_for(30),
                key_for(30).to_u64_lanes(),
                &p_extra,
                key_for(30),
                3,
            );
            assert!(matches!(res, LevelInsert::NeedMigrate));
        }

        // Also simulate `SLOT_MIGRATING` seen during linear probe (non-matching key -> `saw_frozen = true`).
        t0.slots[idx0]
            .state
            .store(SLOT_MIGRATING, Ordering::Release);
        let k_collide = FactAddr::from_bytes(*k0.as_bytes());
        let mut alt_bytes = *k_collide.as_bytes();
        alt_bytes[31] ^= 0x01;
        let k_same_bucket = FactAddr::from_bytes(alt_bytes);
        assert!(arena.get(k_same_bucket).is_none());
        t0.slots[idx0].state.store(SLOT_MIGRATED, Ordering::Release);
    }

    // `ensure_level_initialized(MAX_LEVELS)` fails closed with `CapacityOverflow`.
    assert_eq!(
        arena.ensure_level_initialized(MAX_LEVELS).err(),
        Some(MemoError::CapacityOverflow)
    );
}

#[test]
fn whitebox_need_migrate_budget_error_and_full_level_probe() {
    let lvl0_bytes = 16 * ConcurrentMemoArena::slot_bytes();
    let arena = ConcurrentMemoArena::with_initial_capacity(
        16,
        MemoLimits::unbounded().with_max_bytes(lvl0_bytes),
        ArenaPolicy::Standard,
    );
    let k0 = key_for(1);
    if let Ok(p0) = PromotedWord::from_scalar(Word::int(1)) {
        assert!(arena.insert(k0, p0, k0, 1).is_ok());
    }
    if let Some(t0) = arena.levels[0].get() {
        // Freeze slot of `k1` while load is low (< 70%) so `try_insert_in_level` returns `NeedMigrate`
        // and `help_migrate` hits `BudgetExceeded` inside `insert`.
        let k1 = key_for(2);
        let idx1 = (k1.u64_prefix() as usize) & (t0.cap() - 1);
        t0.slots[idx1]
            .state
            .store(SLOT_FROZEN_EMPTY, Ordering::Release);
        if let Ok(p1) = PromotedWord::from_scalar(Word::int(2)) {
            let err = arena.insert(k1, p1, k1, 2);
            assert!(matches!(err, Err((_, MemoError::BudgetExceeded { .. }))));
        }

        // Fill all 16 slots of `t0` with distinct keys so `probe_level_only` and `try_insert_in_level`
        // complete full-table scan and return `None` / `NeedMigrate`.
        for (i, slot) in t0.slots.iter().enumerate() {
            let ki = key_for(500 + i as u64);
            slot.write_entry(ki, Word::int(i as i64), ki, 1, 1);
        }
        let missing = key_for(999_999);
        assert!(
            arena
                .probe_level_only(t0, missing, missing.to_u64_lanes())
                .is_none()
        );
        if let Ok(pm) = PromotedWord::from_scalar(Word::int(9)) {
            let ins =
                arena.try_insert_in_level(t0, missing, missing.to_u64_lanes(), &pm, missing, 1);
            assert!(matches!(ins, LevelInsert::NeedMigrate));
        }
    }
}

#[test]
fn whitebox_slot_writing_spin_wait_and_active_level_advance() {
    let arena = ConcurrentMemoArena::new();
    let k = key_for(42);
    if let Ok(p) = PromotedWord::from_scalar(Word::int(42)) {
        assert!(arena.insert(k, p, k, 1).is_ok());
    }
    let t0 = arena.levels[0].get();
    let t1 = arena.ensure_level_initialized(1).ok();
    assert!(t0.is_some() && t1.is_some());
    if let (Some(t0), Some(t1)) = (t0, t1) {
        let idx = (k.u64_prefix() as usize) & (t0.cap() - 1);
        // Set slot back to `SLOT_WRITING` briefly while another thread flips it to `SLOT_PUBLISHED`,
        // deterministically covering `SLOT_WRITING` spin loops in `probe_read`, `probe_level_only`,
        // `migrate_single_slot`, and `insert_migrated`.
        t0.slots[idx].state.store(SLOT_WRITING, Ordering::Release);
        std::thread::scope(|s| {
            s.spawn(|| {
                std::thread::sleep(Duration::from_millis(2));
                t0.slots[idx].state.store(SLOT_PUBLISHED, Ordering::Release);
            });
            assert!(arena.get(k).is_some());
        });

        t0.slots[idx].state.store(SLOT_WRITING, Ordering::Release);
        std::thread::scope(|s| {
            s.spawn(|| {
                std::thread::sleep(Duration::from_millis(2));
                t0.slots[idx].state.store(SLOT_PUBLISHED, Ordering::Release);
            });
            assert!(arena.probe_level_only(t0, k, k.to_u64_lanes()).is_some());
        });

        t0.slots[idx].state.store(SLOT_WRITING, Ordering::Release);
        std::thread::scope(|s| {
            s.spawn(|| {
                std::thread::sleep(Duration::from_millis(2));
                t0.slots[idx].state.store(SLOT_PUBLISHED, Ordering::Release);
            });
            migrate_single_slot(&t0.slots[idx], t1);
        });

        // Test `insert_migrated` spinning on `SLOT_WRITING` in destination level.
        let k2 = key_for(43);
        let idx2 = (k2.u64_prefix() as usize) & (t1.cap() - 1);
        t1.slots[idx2].state.store(SLOT_WRITING, Ordering::Release);
        std::thread::scope(|s| {
            s.spawn(|| {
                std::thread::sleep(Duration::from_millis(2));
                t1.slots[idx2].write_entry(k2, Word::int(43), k2, 1, 1);
            });
            t1.insert_migrated(k2, ConcurrentHit::new(Word::int(43), k2, 1, 1));
        });

        // Test `probe_read` observing `active_level` advance (`next_active > lvl`).
        let k3 = key_for(44);
        let idx3 = (k3.u64_prefix() as usize) & (t0.cap() - 1);
        t0.slots[idx3].state.store(SLOT_WRITING, Ordering::Release);
        t1.insert_migrated(k3, ConcurrentHit::new(Word::int(44), k3, 1, 1));
        std::thread::scope(|s| {
            s.spawn(|| {
                std::thread::sleep(Duration::from_millis(2));
                arena.active_level.store(1, Ordering::Release);
                t0.slots[idx3].state.store(SLOT_EMPTY, Ordering::Release);
            });
            assert!(arena.get(k3).is_some());
        });
    }
}

#[test]
fn whitebox_hash_canonical_int_trim_and_invalid_scalar_tag() {
    assert_eq!(
        hash_canonical_int(1, &[42, 0, 0]),
        hash_canonical_int(1, &[42])
    );
    assert_eq!(hash_canonical_int(1, &[0, 0]), hash_canonical_int(0, &[]));
    let bogus = Word {
        tag: 99,
        payload: 0,
    };
    assert!(hash_scalar_word(bogus).is_err());

    let mut heap = RtHeap::new();
    assert!(hash_heap_word_dag(&heap, bogus).is_err());
    let null_heap = Word {
        tag: tag::HEAP_PTR,
        payload: 0,
    };
    assert!(hash_heap_word_dag(&heap, null_heap).is_err());

    for leaf_tag in [
        ObjTag::BigInt,
        ObjTag::RopeLeaf,
        ObjTag::BytesBuf,
        ObjTag::Range,
    ] {
        assert!(try_hash_leaf_heap_word(&heap, null_heap, leaf_tag).is_err());
    }
    let mut stack = Vec::new();
    for compound_tag in [
        ObjTag::AtomPayload,
        ObjTag::Tuple,
        ObjTag::Array,
        ObjTag::PVecRoot,
        ObjTag::PamSeq,
        ObjTag::Record,
        ObjTag::PMap,
        ObjTag::PSet,
    ] {
        assert!(push_compound_heap_word(&heap, null_heap, 1, compound_tag, &mut stack).is_err());
    }
    let tag_err = push_compound_heap_word(&heap, bogus, 1, ObjTag::PVecNode, &mut stack);
    assert!(matches!(
        tag_err,
        Err(MemoError::Heap(RtError::TagMismatch {
            actual: ObjTag::PVecNode,
            ..
        }))
    ));

    // Exercise every happy-path ObjTag + PtrDigestTable grow/hit/miss in the same crate-hash unit test.
    let i1 = crate::owned::OwnedWord::int(11);
    let i2 = crate::owned::OwnedWord::int(22);
    if let (
        Ok(bi),
        Ok(s1),
        Ok(b1),
        Ok(r_empty),
        Ok(r_full),
        Ok(ap),
        Ok(arr),
        Ok(pvec),
        Ok(rec),
        Ok(pmap),
        Ok(pset),
        Ok(clo),
        Ok(pam_raw),
    ) = (
        heap.alloc_bigint_owned(1, &[11]),
        heap.alloc_rope_str_owned("memo-wb"),
        heap.alloc_bytes_owned(b"memo-wb"),
        heap.alloc_range_owned(5, 1, 1, false),
        heap.alloc_range_owned(1, 5, 1, false),
        heap.alloc_atom_payload_owned(3, &i1),
        heap.alloc_array_owned(&[&i1, &i2]),
        heap.alloc_pvec_owned(&[&i1, &i2]),
        heap.alloc_record_owned(&[(1, &i1), (2, &i2)]),
        heap.alloc_pmap_owned(&[(&i1, &i2)]),
        heap.alloc_pset_owned(&[&i1, &i2]),
        heap.alloc_closure_owned(0x10, 1, &[&i1]),
        heap.alloc_pam_seq_inner(&[Word::int(11), Word::int(22)]),
    ) {
        let mut nodes = Vec::new();
        for w in [
            bi.as_raw_word(),
            s1.as_raw_word(),
            b1.as_raw_word(),
            r_empty.as_raw_word(),
            r_full.as_raw_word(),
            ap.as_raw_word(),
            arr.as_raw_word(),
            pvec.as_raw_word(),
            rec.as_raw_word(),
            pmap.as_raw_word(),
            pset.as_raw_word(),
            pam_raw,
        ] {
            assert!(hash_heap_word_dag(&heap, w).is_ok());
        }
        assert_eq!(
            hash_heap_word_dag(&heap, clo.as_raw_word()),
            Err(MemoError::ClosureNotHashable)
        );
        // 24 distinct + shared tuple nodes to trigger PtrDigestTable grow, hit, and miss.
        for k in 0..24i64 {
            if let Ok(t) = heap.alloc_tuple_owned(&[&s1, &crate::owned::OwnedWord::int(k)]) {
                nodes.push(t);
            }
        }
        let refs: Vec<&crate::owned::OwnedWord> = nodes.iter().collect();
        if let Ok(root) = heap.alloc_tuple_owned(&refs) {
            assert!(hash_heap_word_dag(&heap, root.as_raw_word()).is_ok());
            let _ = heap.release(root);
        }
        for n in nodes {
            let _ = heap.release(n);
        }
        let _ = heap.dec_rc_inner(pam_raw);
        for owned in [
            bi, s1, b1, r_empty, r_full, ap, arr, pvec, rec, pmap, pset, clo,
        ] {
            let _ = heap.release(owned);
        }
    }
    assert_eq!(heap.live_objects(), 0);
}

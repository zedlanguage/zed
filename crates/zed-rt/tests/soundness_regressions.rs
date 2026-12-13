//! Soundness and strong-OOM-safety regression suite for `R3-01` Track A (`zed-rt`).
//!
//! Covers:
//! 1. Safe-Rust `cmp_words` on `ObjTag::BytesBuf` handles (`< 32` B and forged `HEAP_PTR` bytes).
//! 2. Zero-allocation Perceus LR/RL double rotations on uniquely owned `PMap`s.
//! 3. Strong OOM-safety (`old` strictly untouched & intact on every `Err(OutOfMemory)`)
//!    for `pmap_insert`, `pmap_remove`, `pset_insert`, and `pset_remove` on unique maps
//!    containing shared subtrees.
//! 4. C-ABI `zed_rt_pvec_pop` ownership preservation when 2-tuple allocation or pop OOMs.

use std::cmp::Ordering;

use zed_rt::abi::{
    zed_rt_ctx_free, zed_rt_ctx_new_with_limits, zed_rt_dec_rc, zed_rt_inc_rc, zed_rt_live_objects,
    zed_rt_pvec_empty, zed_rt_pvec_get, zed_rt_pvec_len, zed_rt_pvec_pop, zed_rt_pvec_push,
};
use zed_rt::{RtError, RtHeap, Word, builtin_atom, tag};

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn build_pmap(heap: &mut RtHeap, keys: &[i64]) -> Result<Word, RtError> {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut m = heap.alloc_pmap_empty()?;
        for &k in keys {
            m = heap.pmap_insert(m, Word::int(k), Word::int(k * 10))?;
        }
        Ok(m)
    }
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn assert_pmap_intact(heap: &RtHeap, map: Word, expected: &[(Word, Word)]) {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        assert_eq!(heap.pmap_len(map).ok(), Some(expected.len() as u64));
        assert_eq!(heap.pmap_entries(map).ok().as_deref(), Some(expected));
        for (rank, &pair) in expected.iter().enumerate() {
            assert_eq!(heap.pmap_kth(map, rank as u64).ok(), Some(pair));
        }
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn bytes_buf_word_cmp_no_ub_and_atom_antisymmetry() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();

        // 16-byte BytesBuf (< 32 bytes — would OOB read if misinterpreted as BytesSliceBody).
        let small16 = b"a0123456789abcde";
        let s1 = heap.alloc_bytes(small16).unwrap();
        let buf1 = heap.bytes_backing_word(s1).unwrap();

        // 32-byte BytesBuf starting with forged `tag::HEAP_PTR` + invalid pointer `0xDEAD_BEEF...`.
        let mut forged = [0u8; 32];
        forged[0..8].copy_from_slice(&tag::HEAP_PTR.to_ne_bytes());
        forged[8..16].copy_from_slice(&0xDEAD_BEEF_DEAD_BEEFu64.to_ne_bytes());
        forged[16..24].copy_from_slice(&0u64.to_ne_bytes());
        forged[24..32].copy_from_slice(&16u64.to_ne_bytes());
        let s_forged = heap.alloc_bytes(&forged).unwrap();
        let buf_forged = heap.bytes_backing_word(s_forged).unwrap();

        // Comparing BytesBuf vs BytesBuf and BytesBuf vs BytesSlice uses raw byte content safely.
        assert_eq!(
            heap.cmp_words(buf1, buf_forged).unwrap(),
            small16.as_slice().cmp(&forged)
        );
        assert_eq!(
            heap.cmp_words(buf_forged, buf1).unwrap(),
            forged.as_slice().cmp(small16)
        );
        assert_eq!(heap.cmp_words(buf1, s1).unwrap(), Ordering::Equal);
        assert_eq!(
            heap.cmp_words(buf_forged, s_forged).unwrap(),
            Ordering::Equal
        );

        // Bare atom antisymmetry even if upper 32 payload bits ever differ.
        let atom_clean = Word::atom(42);
        let atom_padded = Word::from_raw_parts(tag::ATOM, (1u64 << 40) | 42);
        assert_eq!(
            heap.cmp_words(atom_clean, atom_padded).unwrap(),
            Ordering::Equal
        );
        assert_eq!(
            heap.cmp_words(atom_padded, atom_clean).unwrap(),
            Ordering::Equal
        );

        heap.dec_rc(s1).unwrap();
        heap.dec_rc(s_forged).unwrap();
        assert_eq!(heap.live_objects(), 0);
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn pmap_unique_lr_and_rl_double_rotations_are_zero_alloc() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();

        // Minimal LR double rotation on unique PMap: [30, 10] + insert 20 -> strictly 1 alloc (leaf).
        let mut lr = build_pmap(&mut heap, &[30, 10]).unwrap();
        let allocs_before = heap.stats().total_allocs;
        lr = heap.pmap_insert(lr, Word::int(20), Word::int(200)).unwrap();
        assert_eq!(heap.stats().total_allocs - allocs_before, 1);
        assert_eq!(
            heap.pmap_entries(lr).unwrap(),
            vec![
                (Word::int(10), Word::int(100)),
                (Word::int(20), Word::int(200)),
                (Word::int(30), Word::int(300)),
            ]
        );

        // Minimal RL double rotation on unique PMap: [10, 30] + insert 20 -> strictly 1 alloc (leaf).
        let mut rl = build_pmap(&mut heap, &[10, 30]).unwrap();
        let allocs_before = heap.stats().total_allocs;
        rl = heap.pmap_insert(rl, Word::int(20), Word::int(200)).unwrap();
        assert_eq!(heap.stats().total_allocs - allocs_before, 1);
        assert_eq!(
            heap.pmap_entries(rl).unwrap(),
            vec![
                (Word::int(10), Word::int(100)),
                (Word::int(20), Word::int(200)),
                (Word::int(30), Word::int(300)),
            ]
        );

        // Deeper unique tree triggering LR and RL with non-empty inner subtrees -> still 1 alloc each.
        let mut deep_lr = build_pmap(&mut heap, &[50, 20, 70, 10, 30]).unwrap();
        let allocs_before = heap.stats().total_allocs;
        deep_lr = heap
            .pmap_insert(deep_lr, Word::int(25), Word::int(250))
            .unwrap();
        assert_eq!(heap.stats().total_allocs - allocs_before, 1);
        assert_eq!(heap.pmap_len(deep_lr).unwrap(), 6);

        let mut deep_rl = build_pmap(&mut heap, &[50, 20, 70, 60, 80]).unwrap();
        let allocs_before = heap.stats().total_allocs;
        deep_rl = heap
            .pmap_insert(deep_rl, Word::int(65), Word::int(650))
            .unwrap();
        assert_eq!(heap.stats().total_allocs - allocs_before, 1);
        assert_eq!(heap.pmap_len(deep_rl).unwrap(), 6);

        for w in [lr, rl, deep_lr, deep_rl] {
            heap.dec_rc(w).unwrap();
        }
        assert_eq!(heap.live_objects(), 0);
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn pmap_and_pset_strong_oom_safety_unique_with_shared_subtrees() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let keys: Vec<i64> = (1..=15).collect();

        // Helper: sweeps budgets above setup peak and verifies on EVERY OOM that `uniq`
        // remains 100% bit-identical (`len`, `entries`, `kth`) and all refs free to 0 leaks.
        type SetupFn = fn(&mut RtHeap, &[i64]) -> Result<(Word, Word), RtError>;
        let verify_remove_strong_oom = |setup_fn: SetupFn, rem_key: i64| {
            let base_bytes = {
                let mut probe = RtHeap::new();
                let (snap, uniq) = setup_fn(&mut probe, &keys).expect("probe setup");
                let b = probe.stats().live_bytes.max(probe.stats().peak_live_bytes);
                probe.dec_rc(uniq).expect("probe free uniq");
                probe.dec_rc(snap).expect("probe free snap");
                assert_eq!(probe.live_objects(), 0);
                b
            };
            let mut oom_hits = 0usize;
            for step in 0..=40u64 {
                let mut h = RtHeap::with_memory_limit(base_bytes + step * 16);
                let (snap, uniq) = setup_fn(&mut h, &keys).expect("sweep setup");
                let expected = h.pmap_entries(uniq).expect("pre snapshot");
                let pre_objs = h.live_objects();
                match h.pmap_remove(uniq, Word::int(rem_key)) {
                    Ok((next, removed)) => {
                        if let Some(rv) = removed {
                            h.dec_rc(rv).expect("free removed");
                        }
                        assert_eq!(h.pmap_len(next).expect("len"), expected.len() as u64 - 1);
                        h.dec_rc(next).expect("free next");
                    }
                    Err(err) => {
                        assert!(matches!(err, RtError::OutOfMemory { .. }));
                        oom_hits += 1;
                        assert_eq!(h.live_objects(), pre_objs);
                        assert_pmap_intact(&h, uniq, &expected);
                        h.dec_rc(uniq).expect("free intact uniq");
                    }
                }
                h.dec_rc(snap).expect("free snap");
                assert_eq!(h.live_objects(), 0);
            }
            assert!(oom_hits > 0);
        };

        // Case A: Unique root (8) + unique right (12) + shared left (4) & shared inner (10).
        // Removing 8 exercises `is_pop_min_zero_alloc` = false (shared `10` on left spine).
        verify_remove_strong_oom(
            |h, ks| {
                let snap = build_pmap(h, ks)?;
                h.inc_rc(snap)?;
                let uniq = h.pmap_insert(snap, Word::int(14), Word::int(1400))?;
                Ok((snap, uniq))
            },
            8,
        );

        // Case B: Unique path (8 -> 4 -> 2 -> 1), shared off-path sibling (12, 6, 3).
        // Removing 1 exercises `compute_remove_safe_prefix` stopping at shared sibling.
        verify_remove_strong_oom(
            |h, ks| {
                let snap = build_pmap(h, ks)?;
                h.inc_rc(snap)?;
                let uniq = h.pmap_insert(snap, Word::int(1), Word::int(1000))?;
                Ok((snap, uniq))
            },
            1,
        );

        // Case C: Unique sibling (`12`) whose inner grandchild (`10 = 12.left`) is shared (`rc == 2`),
        // plus unique path `8 -> 4 -> 2 -> 1`! Removing 1 exercises `is_rot_sibling_unique`
        // rejecting shared inner grandchild `10` while `12` itself is unique.
        verify_remove_strong_oom(
            |h, ks| {
                let snap = build_pmap(h, ks)?;
                h.inc_rc(snap)?;
                let u1 = h.pmap_insert(snap, Word::int(14), Word::int(1400))?;
                let u2 = h.pmap_insert(u1, Word::int(1), Word::int(1000))?;
                Ok((snap, u2))
            },
            1,
        );

        // Case D: Unique root (8), unique right (12) & unique left-spine (10 -> 9),
        // but `12.right` (14) is SHARED -> `is_pop_min_zero_alloc` rejects shared `b.right`!
        verify_remove_strong_oom(
            |h, ks| {
                let snap = build_pmap(h, ks)?;
                h.inc_rc(snap)?;
                let u1 = h.pmap_insert(snap, Word::int(9), Word::int(9000))?;
                Ok((snap, u1))
            },
            8,
        );

        // Case E: Unique `PMap` with shared subtrees under `pmap_insert` OOM sweep -> strictly intact.
        let base_bytes = {
            let mut probe = RtHeap::new();
            let snap = build_pmap(&mut probe, &keys).unwrap();
            probe.inc_rc(snap).unwrap();
            let uniq = probe
                .pmap_insert(snap, Word::int(1), Word::int(99))
                .unwrap();
            let b = probe.stats().live_bytes.max(probe.stats().peak_live_bytes);
            probe.dec_rc(uniq).unwrap();
            probe.dec_rc(snap).unwrap();
            b
        };
        let mut insert_ooms = 0usize;
        for step in 0..=40u64 {
            let mut h = RtHeap::with_memory_limit(base_bytes + step * 16);
            let snap = build_pmap(&mut h, &keys).unwrap();
            h.inc_rc(snap).unwrap();
            let uniq = h.pmap_insert(snap, Word::int(1), Word::int(99)).unwrap();
            let expected = h.pmap_entries(uniq).unwrap();
            let pre_objs = h.live_objects();
            // Insert into shared right subtree (`13` -> new key `100` under shared `12 -> 14 -> 15`).
            match h.pmap_insert(uniq, Word::int(100), Word::int(1000)) {
                Ok(next) => {
                    assert_eq!(h.pmap_len(next).unwrap(), 16);
                    h.dec_rc(next).unwrap();
                }
                Err(err) => {
                    assert!(matches!(err, RtError::OutOfMemory { .. }));
                    insert_ooms += 1;
                    assert_eq!(h.live_objects(), pre_objs);
                    assert_pmap_intact(&h, uniq, &expected);
                    h.dec_rc(uniq).unwrap();
                }
            }
            h.dec_rc(snap).unwrap();
            assert_eq!(h.live_objects(), 0);
        }
        assert!(insert_ooms > 0);
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercising extern C ABI zed_rt_pvec_pop OOM contract"
)]
fn c_abi_pvec_pop_preallocates_tuple_and_preserves_old_on_oom() {
    // Measure exact live bytes of a 3-element unique PVec (`PVecRoot` 72 B + `PVecNode` 536 B = 608 B).
    // SAFETY: `probe` exclusively owns `v` throughout this block.
    let base_bytes = unsafe {
        let mut probe = RtHeap::new();
        let mut v = probe.alloc_pvec_empty().unwrap();
        for x in [10, 20, 30] {
            v = probe.pvec_push(v, Word::int(x)).unwrap();
        }
        let b = probe.stats().live_bytes;
        probe.dec_rc(v).unwrap();
        b
    };

    // 1. Exact budget where `pvec_pop(v)` itself needs 0 B (unique tail) but the 56 B 2-tuple OOMs.
    let ctx = zed_rt_ctx_new_with_limits(0, 0, (base_bytes + 32) as usize, 0);
    // SAFETY: `ctx` is freshly created and exclusively owned by this test.
    unsafe {
        let mut v = zed_rt_pvec_empty(ctx);
        for x in [10, 20, 30] {
            v = zed_rt_pvec_push(ctx, v, Word::int(x));
            assert!(v.is_heap_ptr());
        }
        let popped = zed_rt_pvec_pop(ctx, v);
        assert_eq!(popped, Word::atom(builtin_atom::ALLOC_FAILED));
        // `v` MUST still be live, untouched, and unconsumed!
        assert_eq!(zed_rt_pvec_len(ctx, v), 3);
        assert_eq!(zed_rt_pvec_get(ctx, v, 0), Word::int(10));
        assert_eq!(zed_rt_pvec_get(ctx, v, 2), Word::int(30));
        zed_rt_dec_rc(ctx, v);
        assert_eq!(zed_rt_live_objects(ctx), 0);
        zed_rt_ctx_free(ctx);
    }

    // 2. Budget where 56 B 2-tuple succeeds, but shared `pvec_pop` tail clone (536 B) OOMs.
    let ctx2 = zed_rt_ctx_new_with_limits(0, 0, (base_bytes + 64) as usize, 0);
    // SAFETY: `ctx2` is freshly created and exclusively owned by this test.
    unsafe {
        let mut v = zed_rt_pvec_empty(ctx2);
        for x in [10, 20, 30] {
            v = zed_rt_pvec_push(ctx2, v, Word::int(x));
        }
        zed_rt_inc_rc(ctx2, v);
        let popped = zed_rt_pvec_pop(ctx2, v);
        assert_eq!(popped, Word::atom(builtin_atom::ALLOC_FAILED));
        // Both references to `v` remain live and intact; pre-allocated empty tuple was freed.
        assert_eq!(zed_rt_pvec_len(ctx2, v), 3);
        zed_rt_dec_rc(ctx2, v);
        zed_rt_dec_rc(ctx2, v);
        assert_eq!(zed_rt_live_objects(ctx2), 0);
        zed_rt_ctx_free(ctx2);
    }
}

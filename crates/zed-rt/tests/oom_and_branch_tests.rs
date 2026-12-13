//! Targeted branch-coverage and exact-budget OOM leak-safety verification across
//! `pvec`, `pmap`, `pset`, `bytes`, `range`, and `word_cmp`.

use std::cmp::Ordering;

use zed_rt::{RtError, RtHeap, Word};

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn build_pvec(heap: &mut RtHeap, n: i64) -> Result<Word, RtError> {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut v = heap.alloc_pvec_empty()?;
        for i in 0..n {
            v = heap.pvec_push(v, Word::int(i))?;
        }
        Ok(v)
    }
}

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
fn sweep_oom<S, Setup, Op, Cleanup>(
    max_delta: u64,
    step: u64,
    mut setup: Setup,
    mut op: Op,
    mut cleanup: Cleanup,
) -> Result<usize, RtError>
where
    Setup: FnMut(&mut RtHeap) -> Result<S, RtError>,
    Op: FnMut(&mut RtHeap, &S) -> Result<Word, RtError>,
    Cleanup: FnMut(&mut RtHeap, S) -> Result<(), RtError>,
{
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let base_bytes = {
            let mut probe = RtHeap::new();
            let st = setup(&mut probe)?;
            let b = probe.stats().live_bytes.max(probe.stats().peak_live_bytes);
            cleanup(&mut probe, st)?;
            assert_eq!(probe.live_objects(), 0);
            b
        };
        let mut oom_hits = 0usize;
        let mut delta = 0u64;
        while delta <= max_delta {
            let mut h = RtHeap::with_memory_limit(base_bytes + delta);
            let st = setup(&mut h)?;
            let pre_objs = h.live_objects();
            match op(&mut h, &st) {
                Ok(w) => {
                    h.dec_rc(w)?;
                    assert_eq!(h.live_objects(), pre_objs);
                }
                Err(err) => {
                    assert!(matches!(err, RtError::OutOfMemory { .. }));
                    oom_hits += 1;
                    assert_eq!(h.live_objects(), pre_objs);
                }
            }
            cleanup(&mut h, st)?;
            assert_eq!(h.live_objects(), 0);
            delta += step;
        }
        Ok(oom_hits)
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn pvec_partial_unique_shared_trie_and_oom_sweep() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();

        // 1. Unique root with shared non-full tail (`pvec_push_in_tail` unique-root / shared-tail).
        let v33 = build_pvec(&mut heap, 33).unwrap();
        heap.inc_rc(v33).unwrap();
        let v33_u = heap.pvec_set(v33, 0, Word::int(999)).unwrap();
        let v34 = heap.pvec_push(v33_u, Word::int(777)).unwrap();
        assert_eq!(heap.pvec_get(v34, 0).unwrap(), Word::int(999));
        assert_eq!(heap.pvec_get(v34, 33).unwrap(), Word::int(777));
        assert_eq!(heap.pvec_len(v33).unwrap(), 33);
        heap.dec_rc(v33).unwrap();
        heap.dec_rc(v34).unwrap();

        // 2. Depth-2 (`shift = 10`, `len = 1088`) fully-shared push + partially-unique push/pop.
        let v1088 = build_pvec(&mut heap, 1088).unwrap();
        heap.inc_rc(v1088).unwrap();
        let shared_pushed = heap.pvec_push(v1088, Word::int(8888)).unwrap();
        assert_eq!(heap.pvec_len(shared_pushed).unwrap(), 1089);
        assert_eq!(heap.pvec_get(shared_pushed, 1088).unwrap(), Word::int(8888));

        // Make root unique while child 1 (indices 1024..1056) remains shared.
        heap.inc_rc(v1088).unwrap();
        let partial_u = heap.pvec_set(v1088, 0, Word::int(-1)).unwrap();
        let partial_pushed = heap.pvec_push(partial_u, Word::int(4242)).unwrap();
        assert_eq!(heap.pvec_get(partial_pushed, 0).unwrap(), Word::int(-1));
        assert_eq!(
            heap.pvec_get(partial_pushed, 1088).unwrap(),
            Word::int(4242)
        );

        // Partial-unique pop at depth-2 (len 1089 -> 1088): root unique, child 1 shared.
        heap.inc_rc(shared_pushed).unwrap();
        let partial_pop_src = heap.pvec_set(shared_pushed, 0, Word::int(-2)).unwrap();
        let (partial_popped, popped_val) = heap.pvec_pop(partial_pop_src).unwrap();
        assert_eq!(popped_val, Word::int(8888));
        assert_eq!(heap.pvec_len(partial_popped).unwrap(), 1088);

        // Partial-unique pop where child 1 collapses completely (`len = 1057` -> `1056`, shift drops).
        let v1057 = build_pvec(&mut heap, 1057).unwrap();
        heap.inc_rc(v1057).unwrap();
        let collapse_src = heap.pvec_set(v1057, 0, Word::int(-3)).unwrap();
        let (collapsed, c_val) = heap.pvec_pop(collapse_src).unwrap();
        assert_eq!(c_val, Word::int(1056));
        assert_eq!(heap.pvec_len(collapsed).unwrap(), 1056);

        for w in [
            v1088,
            shared_pushed,
            partial_pushed,
            partial_popped,
            v1057,
            collapsed,
        ] {
            heap.dec_rc(w).unwrap();
        }
        assert_eq!(heap.live_objects(), 0);

        // Exact-budget OOM sweeps on shared depth-2 push, root-grow push, and shared pops.
        for n in [1088i64, 1056] {
            assert!(
                sweep_oom(
                    1024,
                    32,
                    |h| build_pvec(h, n),
                    |h, &v| {
                        h.inc_rc(v)?;
                        match h.pvec_push(v, Word::int(1)) {
                            Ok(w) => Ok(w),
                            Err(e) => {
                                h.dec_rc(v)?;
                                Err(e)
                            }
                        }
                    },
                    |h, v| h.dec_rc(v),
                )
                .unwrap()
                    > 0
            );
        }
        for n in [1i64, 33, 1089] {
            assert!(
                sweep_oom(
                    1024,
                    32,
                    |h| build_pvec(h, n),
                    |h, &v| {
                        h.inc_rc(v)?;
                        match h.pvec_pop(v) {
                            Ok((w, p)) => {
                                h.dec_rc(p)?;
                                Ok(w)
                            }
                            Err(e) => {
                                h.dec_rc(v)?;
                                Err(e)
                            }
                        }
                    },
                    |h, v| h.dec_rc(v),
                )
                .unwrap()
                    > 0
            );
        }
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "test exercises unsafe raw-Word RtHeap PMap APIs"
)]
fn pmap_rotations_partial_unique_and_ops_oom_sweep() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();

        // 1. Verify persistence when updating/removing the ROOT key of a shared map (`depth == 0`)
        //    AND trigger `pmap.rs` early-return when `unique_prefix >= 2`, `size_delta == 0`.
        let keys: Vec<i64> = (1..=15).collect();
        let m15 = build_pmap(&mut heap, &keys).unwrap();
        heap.inc_rc(m15).unwrap();
        let m15_root_upd = heap.pmap_insert(m15, Word::int(8), Word::int(888)).unwrap();
        assert_eq!(
            heap.pmap_get(m15, Word::int(8)).unwrap(),
            Some(Word::int(80))
        );
        assert_eq!(
            heap.pmap_get(m15_root_upd, Word::int(8)).unwrap(),
            Some(Word::int(888))
        );
        heap.dec_rc(m15_root_upd).unwrap();
        heap.inc_rc(m15).unwrap();
        let (m15_root_rem, r8) = heap.pmap_remove(m15, Word::int(8)).unwrap();
        assert_eq!(r8, Some(Word::int(80)));
        assert_eq!(
            heap.pmap_get(m15, Word::int(8)).unwrap(),
            Some(Word::int(80))
        );
        assert_eq!(heap.pmap_get(m15_root_rem, Word::int(8)).unwrap(), None);
        heap.dec_rc(m15_root_rem).unwrap();

        heap.inc_rc(m15).unwrap();
        let m15_u = heap.pmap_insert(m15, Word::int(1), Word::int(111)).unwrap();
        let m15_u2 = heap
            .pmap_insert(m15_u, Word::int(3), Word::int(333))
            .unwrap();
        assert_eq!(
            heap.pmap_get(m15_u2, Word::int(3)).unwrap(),
            Some(Word::int(333))
        );
        assert_eq!(
            heap.pmap_get(m15, Word::int(3)).unwrap(),
            Some(Word::int(30))
        );

        // 2. Trigger `avl_pop_min` with `can_reuse == true` hitting a shared node on left spine.
        heap.inc_rc(m15).unwrap();
        let m_pop_src = heap
            .pmap_insert(m15, Word::int(14), Word::int(1400))
            .unwrap();
        let (m_pop_done, rem8) = heap.pmap_remove(m_pop_src, Word::int(8)).unwrap();
        assert_eq!(rem8, Some(Word::int(80)));
        assert_eq!(heap.pmap_len(m_pop_done).unwrap(), 14);
        for w in [m15, m15_u2, m_pop_done] {
            heap.dec_rc(w).unwrap();
        }
        assert_eq!(heap.live_objects(), 0);

        // Same setup under exact-budget OOM so `avl_pop_min` fails mid-spine with `can_reuse && d > 0`.
        assert!(
            sweep_oom(
                512,
                16,
                |h| {
                    let base = build_pmap(h, &keys)?;
                    Ok(base)
                },
                |h, &base| {
                    h.inc_rc(base)?;
                    let uniq = match h.pmap_insert(base, Word::int(14), Word::int(1400)) {
                        Ok(w) => w,
                        Err(e) => {
                            h.dec_rc(base)?;
                            return Err(e);
                        }
                    };
                    match h.pmap_remove(uniq, Word::int(8)) {
                        Ok((w, v)) => {
                            if let Some(rv) = v {
                                h.dec_rc(rv)?;
                            }
                            Ok(w)
                        }
                        Err(e) => {
                            h.dec_rc(uniq)?;
                            Err(e)
                        }
                    }
                },
                |h, base| h.dec_rc(base),
            )
            .unwrap()
                > 0
        );

        // 3. Shared LL, RR, LR, RL rotations under exact-budget OOM sweep.
        let rot_cases: [(&[i64], i64); 4] = [
            (&[30, 20], 10), // LL -> rotate_right
            (&[10, 20], 30), // RR -> rotate_left
            (&[30, 10], 20), // LR -> rotate_left + rotate_right
            (&[10, 30], 20), // RL -> rotate_right + rotate_left
        ];
        for (init, ins) in rot_cases {
            assert!(
                sweep_oom(
                    512,
                    16,
                    |h| build_pmap(h, init),
                    |h, &base| {
                        h.inc_rc(base)?;
                        match h.pmap_insert(base, Word::int(ins), Word::int(ins)) {
                            Ok(w) => Ok(w),
                            Err(e) => {
                                h.dec_rc(base)?;
                                Err(e)
                            }
                        }
                    },
                    |h, base| h.dec_rc(base),
                )
                .unwrap()
                    > 0
            );
        }

        // 4. Shared 2-child remove + tall-vs-small union/intersect/diff under exact-budget OOM.
        assert!(
            sweep_oom(
                512,
                16,
                |h| build_pmap(h, &keys),
                |h, &base| {
                    h.inc_rc(base)?;
                    match h.pmap_remove(base, Word::int(8)) {
                        Ok((w, v)) => {
                            if let Some(rv) = v {
                                h.dec_rc(rv)?;
                            }
                            Ok(w)
                        }
                        Err(e) => {
                            h.dec_rc(base)?;
                            Err(e)
                        }
                    }
                },
                |h, base| h.dec_rc(base),
            )
            .unwrap()
                > 0
        );
        let lo_keys: Vec<i64> = (0..40).collect();
        let hi_keys: Vec<i64> = (100..140).collect();
        let mid_keys = [5, 20, 50, 120];
        type CombineFn = unsafe fn(&mut RtHeap, Word, Word) -> Result<Word, RtError>;
        let combine_cases: [(&[i64], &[i64], CombineFn); 4] = [
            (&lo_keys, &mid_keys, RtHeap::pmap_union),
            (&mid_keys, &hi_keys, RtHeap::pmap_union),
            (&lo_keys, &mid_keys, RtHeap::pmap_intersect),
            (&lo_keys, &mid_keys, RtHeap::pmap_diff),
        ];
        for (ka, kb, op) in combine_cases {
            assert!(
                sweep_oom(
                    1024,
                    32,
                    |h| Ok((build_pmap(h, ka)?, build_pmap(h, kb)?)),
                    |h, &(a, b)| op(h, a, b),
                    |h, (a, b)| {
                        h.dec_rc(a)?;
                        h.dec_rc(b)
                    },
                )
                .unwrap()
                    > 0
            );
        }
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn bytes_range_pset_and_word_cmp_edge_paths() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let bad = Word::int(7);
        let b1 = heap.alloc_bytes(b"hello").unwrap();
        let b2 = heap.alloc_bytes(b"world").unwrap();

        // Bytes wrong-tag paths.
        assert!(heap.bytes_len(bad).is_err());
        assert!(heap.bytes_get(bad, 0).is_err());
        assert!(heap.bytes_slice(bad, 0, 0).is_err());
        assert!(heap.bytes_slice_or_reuse(bad, 0, 0).is_err());
        assert!(heap.bytes_concat(bad, b1).is_err());
        assert!(heap.bytes_concat(b1, bad).is_err());
        assert!(heap.bytes_cmp(bad, b1).is_err());
        assert!(heap.bytes_cmp(b1, bad).is_err());
        assert!(heap.bytes_eq(bad, b1).is_err());
        assert!(heap.bytes_eq(b1, bad).is_err());
        assert!(heap.bytes_backing_word(bad).is_err());

        // Range wrong-tag, inclusive `v > end`, fused `RangeIter`, open-slice overflow.
        let r_inc = heap.alloc_range(0, 10, 2, true).unwrap();
        assert!(!heap.range_contains(r_inc, 12).unwrap());
        let mut fin_it = heap.range_iter(r_inc).unwrap();
        assert_eq!(fin_it.by_ref().count(), 6);
        assert_eq!(fin_it.remaining(), Some(0));
        assert_eq!(fin_it.next(), None);
        let r_open_hi = heap.alloc_range_open(i64::MAX - 1, 1).unwrap();
        let mut open_it = heap.range_iter(r_open_hi).unwrap();
        assert_eq!(open_it.remaining(), None);
        assert_eq!(open_it.next(), Some(i64::MAX - 1));
        assert_eq!(open_it.next(), Some(i64::MAX));
        assert_eq!(open_it.next(), None);
        assert_eq!(open_it.next(), None);
        assert!(heap.range_slice(r_open_hi, 10, None).is_err());
        assert!(heap.range_slice(r_open_hi, 10, Some(20)).is_err());
        assert!(heap.range_slice(r_open_hi, 0, Some(10)).is_err());
        assert!(heap.range_is_open(bad).is_err());
        assert!(heap.range_len(bad).is_err());
        assert!(heap.range_get(bad, 0).is_err());
        assert!(heap.range_contains(bad, 0).is_err());
        assert!(heap.range_slice(bad, 0, Some(1)).is_err());
        assert!(heap.range_iter(bad).is_err());

        // PSet / PMap / PVec wrong-tag paths.
        let s1 = heap.alloc_pset(&[Word::int(1), Word::int(2)]).unwrap();
        assert!(heap.pset_len(bad).is_err());
        assert!(heap.pset_contains(bad, Word::int(1)).is_err());
        assert!(heap.pset_kth(bad, 0).is_err());
        assert!(heap.pset_kth(s1, 9).is_err());
        assert!(heap.pset_to_vec(bad).is_err());
        assert!(heap.pset_union(s1, bad).is_err());
        assert!(heap.pset_intersect(bad, s1).is_err());
        assert!(heap.pset_diff(s1, bad).is_err());
        assert!(heap.pmap_kth(bad, 0).is_err());
        assert!(heap.pmap_entries(bad).is_err());
        assert!(heap.pvec_get(bad, 0).is_err());
        assert!(heap.pvec_for_each(bad, |_| {}).is_err());
        assert!(heap.pvec_to_vec(bad).is_err());
        assert!(heap.pvec_slice(bad, 0, 0).is_err());

        // Rope edge comparisons (empty vs non-empty, empty leaf inside concat).
        let r_empty = heap.alloc_rope_str("").unwrap();
        let r_a = heap.alloc_rope_str("a").unwrap();
        let r_concat = heap.rope_concat(r_empty, r_a).unwrap();
        assert_eq!(heap.cmp_words(r_empty, r_a).unwrap(), Ordering::Less);
        assert_eq!(heap.cmp_words(r_a, r_empty).unwrap(), Ordering::Greater);
        assert_eq!(heap.cmp_words(r_concat, r_a).unwrap(), Ordering::Equal);

        for w in [b1, b2, r_inc, r_open_hi, s1, r_empty, r_a, r_concat] {
            heap.dec_rc(w).unwrap();
        }
        assert_eq!(heap.live_objects(), 0);

        // Bytes & Range OOM sweeps.
        assert!(
            sweep_oom(
                320,
                16,
                |h| Ok((
                    h.alloc_bytes(b"hello-0123456789")?,
                    h.alloc_bytes(b"world-0123456789")?,
                )),
                |h, &(a, b)| h.bytes_concat(a, b),
                |h, (a, b)| {
                    h.dec_rc(a)?;
                    h.dec_rc(b)
                },
            )
            .unwrap()
                > 0
        );
        assert!(
            sweep_oom(
                256,
                16,
                |h| h.alloc_bytes(b"hello-world-0123456789abcdef"),
                |h, &a| {
                    h.inc_rc(a)?;
                    match h.bytes_slice_or_reuse(a, 1, 20) {
                        Ok(w) => Ok(w),
                        Err(e) => {
                            h.dec_rc(a)?;
                            Err(e)
                        }
                    }
                },
                |h, a| h.dec_rc(a),
            )
            .unwrap()
                > 0
        );
        assert!(
            sweep_oom(
                128,
                16,
                |_| Ok(()),
                |h, ()| h.alloc_range(0, 5, 1, false),
                |_, ()| Ok(()),
            )
            .unwrap()
                > 0
        );
    }
}

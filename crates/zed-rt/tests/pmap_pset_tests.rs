//! Comprehensive tests for canonical persistent ordered `Map(K, V)` and `Set(T)`,
//! canonical structural ordering (IEEE `totalOrder`, unified `i64`/`BigInt`, ropes,
//! bytes, tuples, records, nested collections), Perceus in-place reuse, set/map
//! algebra (`union`/`intersect`/`diff`), 10k-deep iterative drop, and OOM cleanup.

use std::cmp::Ordering;

use zed_rt::{ObjTag, RtError, RtHeap, Word};

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn pmap_canonical_order_independent_of_insertion_history() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let n = 300i64;
        let asc: Vec<i64> = (0..n).collect();
        let desc: Vec<i64> = (0..n).rev().collect();
        let mut shuf = asc.clone();
        // Deterministic LCG permutation.
        let mut seed = 0x517c_c1b7_2722_0a95u64;
        for i in (1..shuf.len()).rev() {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            let j = (seed as usize) % (i + 1);
            shuf.swap(i, j);
        }

        let build = |h: &mut RtHeap, order: &[i64]| -> Word {
            let mut m = h.alloc_pmap_empty().unwrap();
            for &k in order {
                m = h
                    .pmap_insert(m, Word::int(k), Word::int(k * 3 + 1))
                    .unwrap();
            }
            m
        };

        let m_asc = build(&mut heap, &asc);
        let m_desc = build(&mut heap, &desc);
        let m_shuf = build(&mut heap, &shuf);

        assert_eq!(heap.pmap_len(m_asc).unwrap(), n as u64);
        assert_eq!(
            heap.pmap_entries(m_asc).unwrap(),
            heap.pmap_entries(m_desc).unwrap()
        );
        assert_eq!(
            heap.pmap_entries(m_asc).unwrap(),
            heap.pmap_entries(m_shuf).unwrap()
        );
        assert!(heap.words_eq(m_asc, m_desc).unwrap());
        assert!(heap.words_eq(m_asc, m_shuf).unwrap());

        for rank in 0..n as u64 {
            let (k, v) = heap.pmap_kth(m_shuf, rank).unwrap();
            assert_eq!(k, Word::int(rank as i64));
            assert_eq!(v, Word::int((rank as i64) * 3 + 1));
        }
        assert!(matches!(
            heap.pmap_kth(m_shuf, n as u64),
            Err(RtError::OutOfBounds { .. })
        ));

        for w in [m_asc, m_desc, m_shuf] {
            heap.dec_rc(w).unwrap();
        }
        assert_eq!(heap.live_objects(), 0);
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn word_cmp_covers_ieee_total_order_bigint_and_all_structural_carriers() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let f_neg_inf = Word::f64(f64::NEG_INFINITY);
        let f_neg_zero = Word::f64(-0.0);
        let f_pos_zero = Word::f64(0.0);
        let f_pos_inf = Word::f64(f64::INFINITY);
        let f_nan = Word::f64(f64::NAN);

        // IEEE totalOrder: -Inf < -0.0 < +0.0 < +Inf < canonical NaN.
        let floats = [
            f_neg_inf,
            Word::f64(-1.5),
            f_neg_zero,
            f_pos_zero,
            Word::f64(2.5),
            f_pos_inf,
            f_nan,
        ];
        let mut fset = heap.alloc_pset_empty().unwrap();
        for &f in floats.iter().rev() {
            fset = heap.pset_insert(fset, f).unwrap();
        }
        assert_eq!(heap.pset_to_vec(fset).unwrap(), floats);

        // Unified i64 + BigInt ordering.
        let neg_big = heap.alloc_bigint(-1, &[0, 1]).unwrap(); // -2^64
        let pos_big = heap.alloc_bigint(1, &[0, 1]).unwrap(); // +2^64
        let big_zero = heap.alloc_bigint(0, &[]).unwrap();
        let big_five = heap.alloc_bigint(1, &[5]).unwrap();
        assert_eq!(
            heap.cmp_words(neg_big, Word::int(i64::MIN)).unwrap(),
            Ordering::Less
        );
        assert_eq!(
            heap.cmp_words(Word::int(i64::MAX), pos_big).unwrap(),
            Ordering::Less
        );
        assert_eq!(
            heap.cmp_words(Word::int(0), big_zero).unwrap(),
            Ordering::Equal
        );
        assert_eq!(
            heap.cmp_words(Word::int(5), big_five).unwrap(),
            Ordering::Equal
        );
        assert_eq!(
            heap.cmp_words(big_five, Word::int(6)).unwrap(),
            Ordering::Less
        );

        // Ropes (including concatenated multi-chunk ropes) compare in UTF-8 byte order.
        let r_a = heap.alloc_rope_str("alp").unwrap();
        let r_b = heap.alloc_rope_str("ha").unwrap();
        let r_alpha = heap.rope_concat(r_a, r_b).unwrap();
        let r_alpha_flat = heap.alloc_rope_str("alpha").unwrap();
        let r_beta = heap.alloc_rope_str("beta").unwrap();
        assert_eq!(
            heap.cmp_words(r_alpha, r_alpha_flat).unwrap(),
            Ordering::Equal
        );
        assert_eq!(heap.cmp_words(r_alpha, r_beta).unwrap(), Ordering::Less);

        // Bytes, Atoms, Tuples, Arrays, PVecs, Records, PMaps, PSets, Ranges, Closures.
        let b1 = heap.alloc_bytes(b"\x01\x02").unwrap();
        let b2 = heap.alloc_bytes(b"\x01\x03").unwrap();
        assert_eq!(heap.cmp_words(b1, b2).unwrap(), Ordering::Less);

        let ap1 = heap.alloc_atom_payload(4, Word::int(1)).unwrap();
        let ap2 = heap.alloc_atom_payload(4, Word::int(2)).unwrap();
        assert_eq!(heap.cmp_words(Word::atom(4), ap1).unwrap(), Ordering::Less);
        assert_eq!(heap.cmp_words(ap1, ap2).unwrap(), Ordering::Less);

        let t1 = heap.alloc_tuple(&[Word::int(1), Word::int(2)]).unwrap();
        let t2 = heap.alloc_tuple(&[Word::int(1), Word::int(3)]).unwrap();
        assert_eq!(heap.cmp_words(t1, t2).unwrap(), Ordering::Less);

        let arr = heap.alloc_array(&[Word::int(1), Word::int(2)]).unwrap();
        let pv = heap.alloc_pvec(&[Word::int(1), Word::int(2)]).unwrap();
        assert_eq!(heap.cmp_words(arr, pv).unwrap(), Ordering::Equal);

        let rec1 = heap
            .alloc_record(&[(1, Word::int(10)), (2, Word::int(20))])
            .unwrap();
        let rec2 = heap
            .alloc_record(&[(1, Word::int(10)), (2, Word::int(21))])
            .unwrap();
        assert_eq!(heap.cmp_words(rec1, rec2).unwrap(), Ordering::Less);

        let rng1 = heap.alloc_range(0, 10, 1, false).unwrap();
        let rng2 = heap.alloc_range(0, 11, 1, false).unwrap();
        assert_eq!(heap.cmp_words(rng1, rng2).unwrap(), Ordering::Less);

        let cl1 = heap.alloc_closure(0x100, 1, &[Word::int(1)]).unwrap();
        let cl2 = heap.alloc_closure(0x100, 1, &[Word::int(2)]).unwrap();
        // Closures are forbidden from canonical ordering (S5-14 / design/03-02 §2.3).
        assert!(matches!(
            heap.cmp_words(cl1, cl2),
            Err(RtError::TagMismatch {
                actual: ObjTag::Closure,
                ..
            })
        ));

        // Cross-type rank ordering is transitive and total.
        assert_eq!(
            heap.cmp_words(Word::unit(), Word::bool(false)).unwrap(),
            Ordering::Less
        );
        assert_eq!(
            heap.cmp_words(Word::bool(true), Word::int(-99)).unwrap(),
            Ordering::Less
        );
        assert_eq!(
            heap.cmp_words(Word::int(99), f_neg_inf).unwrap(),
            Ordering::Less
        );

        for w in [
            fset,
            neg_big,
            pos_big,
            big_zero,
            big_five,
            r_a,
            r_b,
            r_alpha,
            r_alpha_flat,
            r_beta,
            b1,
            b2,
            ap1,
            ap2,
            t1,
            t2,
            arr,
            pv,
            rec1,
            rec2,
            rng1,
            rng2,
            cl1,
            cl2,
        ] {
            heap.dec_rc(w).unwrap();
        }
        assert_eq!(heap.live_objects(), 0);
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn pmap_perceus_reuse_shared_persistence_and_remove_all_cases() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let mut m = heap.alloc_pmap_empty().unwrap();
        for i in 0..400i64 {
            m = heap.pmap_insert(m, Word::int(i), Word::int(i)).unwrap();
        }
        // Updating existing keys in a uniquely owned PMap allocates ZERO heap objects.
        let allocs_before = heap.stats().total_allocs;
        let reuses_before = heap.stats().total_reuses;
        for i in 0..400i64 {
            m = heap
                .pmap_insert(m, Word::int(i), Word::int(i * 100))
                .unwrap();
        }
        assert_eq!(heap.stats().total_allocs, allocs_before);
        assert_eq!(heap.stats().total_reuses, reuses_before + 400);

        // Shared snapshot persistence across insert and remove.
        heap.inc_rc(m).unwrap();
        let snap = m;
        let mut m2 = heap.pmap_insert(m, Word::int(50), Word::int(-50)).unwrap();
        m2 = heap
            .pmap_insert(m2, Word::int(999), Word::int(999))
            .unwrap();
        // Removing absent key performs zero allocations.
        let allocs_absent = heap.stats().total_allocs;
        let (m2_same, none_val) = heap.pmap_remove(m2, Word::int(-12345)).unwrap();
        assert!(none_val.is_none());
        assert_eq!(heap.stats().total_allocs, allocs_absent);
        m2 = m2_same;

        // Remove every key from `m2` in non-trivial interleaved order (covers 0, 1, and 2-child cases).
        for i in (0..400i64).step_by(2).chain((1..400i64).step_by(2)) {
            let (next, removed) = heap.pmap_remove(m2, Word::int(i)).unwrap();
            let expected = if i == 50 { -50 } else { i * 100 };
            assert_eq!(removed, Some(Word::int(expected)));
            m2 = next;
        }
        assert_eq!(heap.pmap_len(m2).unwrap(), 1);
        assert_eq!(
            heap.pmap_get(m2, Word::int(999)).unwrap(),
            Some(Word::int(999))
        );

        // Shared remove on `snap` leaves `snap` untouched!
        heap.inc_rc(snap).unwrap();
        let (snap_minus, rem_val) = heap.pmap_remove(snap, Word::int(200)).unwrap();
        assert_eq!(rem_val, Some(Word::int(20_000)));
        assert_eq!(heap.pmap_len(snap).unwrap(), 400);
        assert_eq!(
            heap.pmap_get(snap, Word::int(50)).unwrap(),
            Some(Word::int(5_000))
        );
        assert_eq!(
            heap.pmap_get(snap, Word::int(200)).unwrap(),
            Some(Word::int(20_000))
        );
        assert_eq!(heap.pmap_len(snap_minus).unwrap(), 399);
        assert!(!heap.pmap_contains(snap_minus, Word::int(200)).unwrap());

        // Self-insertion into unique PMap must copy instead of creating a cycle.
        let single = heap.alloc_pmap(&[(Word::int(1), Word::int(10))]).unwrap();
        let self_map = heap.pmap_insert(single, Word::int(2), single).unwrap();
        assert_eq!(heap.pmap_len(self_map).unwrap(), 2);

        for w in [m2, snap, snap_minus, self_map] {
            heap.dec_rc(w).unwrap();
        }
        assert_eq!(heap.live_objects(), 0);
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn pmap_and_pset_union_intersect_diff_and_10k_deep_drop() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let mut a = heap.alloc_pmap_empty().unwrap();
        let mut b = heap.alloc_pmap_empty().unwrap();
        for i in 0..200i64 {
            a = heap.pmap_insert(a, Word::int(i), Word::int(i)).unwrap();
        }
        for i in 100..300i64 {
            b = heap
                .pmap_insert(b, Word::int(i), Word::int(i + 1000))
                .unwrap();
        }

        let u = heap.pmap_union(a, b).unwrap();
        assert_eq!(heap.pmap_len(u).unwrap(), 300);
        assert_eq!(
            heap.pmap_get(u, Word::int(50)).unwrap(),
            Some(Word::int(50))
        );
        // Right operand wins on overlap.
        assert_eq!(
            heap.pmap_get(u, Word::int(150)).unwrap(),
            Some(Word::int(1150))
        );
        assert_eq!(
            heap.pmap_get(u, Word::int(250)).unwrap(),
            Some(Word::int(1250))
        );

        let inter = heap.pmap_intersect(a, b).unwrap();
        assert_eq!(heap.pmap_len(inter).unwrap(), 100);
        // Left operand's value retained on intersection.
        assert_eq!(
            heap.pmap_get(inter, Word::int(150)).unwrap(),
            Some(Word::int(150))
        );
        assert_eq!(heap.pmap_get(inter, Word::int(50)).unwrap(), None);

        let diff = heap.pmap_diff(a, b).unwrap();
        assert_eq!(heap.pmap_len(diff).unwrap(), 100);
        assert_eq!(
            heap.pmap_get(diff, Word::int(99)).unwrap(),
            Some(Word::int(99))
        );
        assert_eq!(heap.pmap_get(diff, Word::int(100)).unwrap(), None);

        // Same-tree and empty fast-paths.
        let u_self = heap.pmap_union(a, a).unwrap();
        let i_self = heap.pmap_intersect(a, a).unwrap();
        let d_self = heap.pmap_diff(a, a).unwrap();
        assert!(heap.words_eq(u_self, a).unwrap());
        assert!(heap.words_eq(i_self, a).unwrap());
        assert_eq!(heap.pmap_len(d_self).unwrap(), 0);

        // PSet algebra + kth + remove.
        let s1_items: Vec<Word> = (0..60).map(Word::int).collect();
        let s2_items: Vec<Word> = (30..90).map(Word::int).collect();
        let s1 = heap.alloc_pset(&s1_items).unwrap();
        let s2 = heap.alloc_pset(&s2_items).unwrap();
        let su = heap.pset_union(s1, s2).unwrap();
        let si = heap.pset_intersect(s1, s2).unwrap();
        let sd = heap.pset_diff(s1, s2).unwrap();
        assert_eq!(heap.pset_len(su).unwrap(), 90);
        assert_eq!(heap.pset_len(si).unwrap(), 30);
        assert_eq!(heap.pset_len(sd).unwrap(), 30);
        assert_eq!(heap.pset_kth(si, 0).unwrap(), Word::int(30));
        assert_eq!(heap.pset_kth(si, 29).unwrap(), Word::int(59));
        let (sd2, existed) = heap.pset_remove(sd, Word::int(10)).unwrap();
        assert!(existed);
        assert!(!heap.pset_contains(sd2, Word::int(10)).unwrap());

        for w in [
            a, b, u, inter, diff, u_self, i_self, d_self, s1, s2, su, si, sd2,
        ] {
            heap.dec_rc(w).unwrap();
        }
        assert_eq!(heap.live_objects(), 0);

        // 10,000-deep nested PMap drops iteratively without stack overflow.
        let mut deep = heap.alloc_pmap_empty().unwrap();
        for i in 0..10_000i64 {
            let next = heap.alloc_pmap(&[(Word::int(i), deep)]).unwrap();
            heap.dec_rc(deep).unwrap();
            deep = next;
        }
        heap.dec_rc(deep).unwrap();
        assert_eq!(heap.live_objects(), 0);
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn pmap_errors_and_oom_cleanup_zero_leaks() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let s = heap.alloc_pset_empty().unwrap();
        assert!(matches!(
            heap.pmap_len(s),
            Err(RtError::TagMismatch {
                expected: ObjTag::PMap,
                actual: ObjTag::PSet
            })
        ));
        heap.dec_rc(s).unwrap();
        assert_eq!(heap.live_objects(), 0);

        let (mut ins_oom, mut ins_ok, mut bulk_oom, mut bulk_ok, mut rem_oom, mut rem_ok) =
            (0usize, 0usize, 0usize, 0usize, 0usize, 0usize);
        for limit in (0..=24_000u64).step_by(384) {
            let mut h = RtHeap::with_memory_limit(limit);
            let Ok(mut m) = h.alloc_pmap_empty() else {
                assert_eq!(h.live_objects(), 0);
                continue;
            };
            let mut snaps = Vec::new();
            for i in 0..60i64 {
                if i == 20 || i == 40 {
                    h.inc_rc(m).unwrap();
                    snaps.push(m);
                }
                let Ok(k) = h.alloc_rope_str(&format!("k{i:03}")) else {
                    break;
                };
                match h.pmap_insert(m, k, Word::int(i)) {
                    Ok(next) => {
                        ins_ok += 1;
                        h.dec_rc(k).unwrap();
                        m = next;
                    }
                    Err(err) => {
                        assert!(matches!(err, RtError::OutOfMemory { .. }));
                        ins_oom += 1;
                        h.dec_rc(k).unwrap();
                        break;
                    }
                }
            }
            if let Some(&first_snap) = snaps.first() {
                for res in [
                    h.pmap_union(m, first_snap),
                    h.pmap_intersect(m, first_snap),
                    h.pmap_diff(m, first_snap),
                ] {
                    match res {
                        Ok(w) => {
                            bulk_ok += 1;
                            h.dec_rc(w).unwrap();
                        }
                        Err(err) => {
                            assert!(matches!(err, RtError::OutOfMemory { .. }));
                            bulk_oom += 1;
                        }
                    }
                }
            }
            for i in (0..60i64).step_by(3) {
                let Ok(k) = h.alloc_rope_str(&format!("k{i:03}")) else {
                    break;
                };
                match h.pmap_remove(m, k) {
                    Ok((next, rem)) => {
                        rem_ok += 1;
                        if let Some(v) = rem {
                            h.dec_rc(v).unwrap();
                        }
                        h.dec_rc(k).unwrap();
                        m = next;
                    }
                    Err(err) => {
                        assert!(matches!(err, RtError::OutOfMemory { .. }));
                        rem_oom += 1;
                        h.dec_rc(k).unwrap();
                        break;
                    }
                }
            }
            h.dec_rc(m).unwrap();
            for snap in snaps {
                h.dec_rc(snap).unwrap();
            }
            assert_eq!(
                h.live_objects(),
                0,
                "leaked objects under OOM limit {limit}"
            );
        }
        assert!(ins_oom > 0 && ins_ok > 0);
        assert!(bulk_oom > 0 && bulk_ok > 0);
        assert!(rem_oom > 0 && rem_ok > 0);
    }
}

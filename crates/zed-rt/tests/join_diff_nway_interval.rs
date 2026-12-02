//! Tests for pointer-identity structural `diff`, N-way Veldhuizen Leapfrog
//! Join (`PamTree` & `Seq`), multi-attribute Leapfrog Triejoin (triangle/star),
//! and `MaxEnd`-augmented interval overlap & range-algebra joins.

use std::collections::BTreeSet;
use std::error::Error;

use zed_rt::join::{
    DiffEntry, DiffMode, IntervalKey, IntervalTree, OverlapKind, PamCursor, SeqCursor,
    TrieJoinError, TrieRelation, apply_diff, canonical_half_open_ranges, diff,
    interval_overlap_join, intervals_overlap, leapfrog_intersect_seq, leapfrog_join_pam,
    leapfrog_triejoin, query_overlaps, range_algebra_difference, range_algebra_intersect,
    range_algebra_union, trees_equal_by,
};
use zed_rt::{OrderTag, PamBudget, PamError, PamTree, Seq, SeqError, SizeOnly, StdOrd};

type TestResult = Result<(), Box<dyn Error>>;

#[test]
fn diff_all_modes_roundtrip_and_pointer_identity_skip() -> TestResult {
    let mut budget = PamBudget::new();
    let base_entries: Vec<(i64, i64)> = (0..1024).map(|i| (i, i * 10)).collect();
    let old = PamTree::from_sorted_budgeted(base_entries, &mut Some(&mut budget))?;

    // 1. Identical shared snapshot: 100% O(1) pointer-identity skip, 0 comparisons.
    let same = old.share()?;
    let (delta_same, st_same) = diff(&old, &same, DiffMode::Symmetric)?;
    assert!(delta_same.is_empty());
    assert_eq!(st_same.skipped_subtrees, 1);
    assert_eq!(st_same.skipped_entries, 1024);
    assert_eq!(st_same.compared_entries, 0);

    let (eq, st_eq) = trees_equal_by(&old, &same, &StdOrd, |a, b| a == b)?;
    assert!(eq);
    assert_eq!(st_eq.skipped_entries, 1024);

    // 2. Single persistent edit on 1024-node tree skips almost the entire tree.
    let edited = old
        .share()?
        .insert(500, 9999)?
        .remove(&100)?
        .0
        .insert(2000, 42)?;
    let (delta, st) = diff(&old, &edited, DiffMode::Symmetric)?;
    assert_eq!(delta.check_invariants(), Ok(()));
    assert!(
        st.skipped_entries > 950,
        "expected >950 skipped entries via shared pointers, got {}",
        st.skipped_entries
    );
    assert_eq!(delta.len(), 3);
    assert_eq!(delta.lookup(&100), Some(&DiffEntry::Removed(1000)));
    assert_eq!(
        delta.lookup(&500),
        Some(&DiffEntry::Changed {
            old: 5000,
            new: 9999
        })
    );
    assert_eq!(delta.lookup(&2000), Some(&DiffEntry::Added(42)));

    // Round-trip law: apply_diff(old, diff(old, edited)) == edited.
    let rebuilt = apply_diff(&old, &delta)?;
    assert_eq!(rebuilt.check_invariants(), Ok(()));
    let (rebuilt_eq, _) = trees_equal_by(&rebuilt, &edited, &StdOrd, |a, b| a == b)?;
    assert!(rebuilt_eq);

    // Asymmetric modes.
    let (left_only, _) = diff(&old, &edited, DiffMode::LeftOnly)?;
    assert_eq!(
        left_only
            .iter()
            .map(|(&k, v)| (k, v.clone()))
            .collect::<Vec<_>>(),
        vec![(100, DiffEntry::Removed(1000))]
    );
    let (right_only, _) = diff(&old, &edited, DiffMode::RightOnly)?;
    assert_eq!(
        right_only
            .iter()
            .map(|(&k, v)| (k, v.clone()))
            .collect::<Vec<_>>(),
        vec![(2000, DiffEntry::Added(42))]
    );
    let (upserts, _) = diff(&old, &edited, DiffMode::AddedOrChanged)?;
    assert_eq!(upserts.len(), 2);
    assert_eq!(upserts.lookup(&2000), Some(&DiffEntry::Added(42)));
    assert_eq!(
        upserts.lookup(&500),
        Some(&DiffEntry::Changed {
            old: 5000,
            new: 9999
        })
    );

    // Empty / one-sided + unequal length trees_equal_by.
    let empty = PamTree::<i64, i64>::new();
    assert!(!trees_equal_by(&old, &empty, &StdOrd, |a, b| a == b)?.0);
    let single = PamTree::singleton(7, 70)?;
    let (d_add, _) = diff(&empty, &single, DiffMode::Symmetric)?;
    assert_eq!(d_add.lookup(&7), Some(&DiffEntry::Added(70)));
    let (d_add_lo, _) = diff(&empty, &single, DiffMode::LeftOnly)?;
    assert!(d_add_lo.is_empty());
    let (d_rm, _) = diff(&single, &empty, DiffMode::Symmetric)?;
    assert_eq!(d_rm.lookup(&7), Some(&DiffEntry::Removed(70)));
    let (d_rm_ro, _) = diff(&single, &empty, DiffMode::RightOnly)?;
    assert!(d_rm_ro.is_empty());
    let (d_ee, _) = diff(&empty, &empty, DiffMode::Symmetric)?;
    assert!(d_ee.is_empty());

    drop(rebuilt);
    drop(edited);
    same.drop_budgeted(&mut budget);
    old.drop_budgeted(&mut budget);
    assert_eq!(budget.stats().live_nodes, 0);
    Ok(())
}

#[test]
fn leapfrog_pam_and_seq_cursors_and_nway_joins() -> TestResult {
    let t0 = PamTree::<i64, i64>::from_sorted((0..100usize).map(|i| ((i as i64) * 2, i as i64)))?;
    let t1 =
        PamTree::<i64, i64>::from_sorted((0..100usize).map(|i| ((i as i64) * 3, (i as i64) * 10)))?;
    let t2 = PamTree::<i64, i64>::from_sorted(
        (0..100usize).map(|i| ((i as i64) * 5, (i as i64) * 100)),
    )?;

    // Exercise PamCursor finger-search seek_by edge cases.
    let mut cur = PamCursor::new(&t0);
    assert!(!cur.at_end());
    assert_eq!(cur.current(), Some((&0, &0)));
    cur.seek_by(&StdOrd, &0)?;
    assert_eq!(cur.current(), Some((&0, &0)));
    cur.seek_by(&StdOrd, &15)?;
    assert_eq!(cur.current(), Some((&16, &8)));
    cur.seek_by(&StdOrd, &100)?;
    assert_eq!(cur.current(), Some((&100, &50)));
    cur.seek_by(&StdOrd, &9999)?;
    assert!(cur.at_end());
    assert_eq!(cur.current(), None);
    cur.next_entry();
    cur.seek_by(&StdOrd, &10000)?;

    // 3-way Leapfrog PAM join: multiples of lcm(2, 3, 5) = 30 up to 198.
    let joined = leapfrog_join_pam(&[&t2, &t0, &t1], |_, vs| (*vs[0], *vs[1], *vs[2]))?;
    assert_eq!(joined.check_invariants(), Ok(()));
    let expected: Vec<(i64, (i64, i64, i64))> = [0, 30, 60, 90, 120, 150, 180]
        .into_iter()
        .map(|k| (k, ((k / 5) * 100, k / 2, (k / 3) * 10)))
        .collect();
    assert_eq!(
        joined.iter().map(|(&k, &v)| (k, v)).collect::<Vec<_>>(),
        expected
    );

    let empty_pam = PamTree::<i64, i64>::new();
    assert!(leapfrog_join_pam::<i64, i64, SizeOnly, i64>(&[], |_, _| 0)?.is_empty());
    assert!(leapfrog_join_pam(&[&t0, &empty_pam], |_, _| 0)?.is_empty());

    // SeqCursor & leapfrog_intersect_seq (including duplicates and order rejection).
    let s0 = Seq::<i64>::from_vec_checked(vec![1, 2, 2, 4, 6, 6, 10], OrderTag::Ascending)?;
    let s1 = Seq::<i64>::from_vec_checked(vec![2, 3, 6, 6, 10, 12], OrderTag::Ascending)?;
    let s2 = Seq::<i64>::from_vec_checked(vec![0, 2, 6, 10, 15], OrderTag::StrictlyAscending)?;
    let bad = Seq::<i64>::from_vec(vec![3, 1, 2])?;

    assert!(matches!(
        SeqCursor::new(&bad),
        Err(SeqError::IncompatibleOrder { .. })
    ));
    assert!(matches!(
        leapfrog_intersect_seq(&[&s0, &bad]),
        Err(SeqError::IncompatibleOrder { .. })
    ));

    let mut scur = SeqCursor::new(&s0)?;
    scur.seek_by(&StdOrd, &2)?;
    assert_eq!(scur.current(), Some(&2));
    scur.next_elem();
    assert_eq!(scur.current(), Some(&2));
    scur.seek_by(&StdOrd, &99)?;
    assert_eq!(scur.current(), None);
    scur.next_elem();
    scur.seek_by(&StdOrd, &100)?;

    let inter = leapfrog_intersect_seq(&[&s2, &s0, &s1])?;
    assert_eq!(inter.order(), OrderTag::StrictlyAscending);
    assert_eq!(inter.to_vec(), vec![2, 6, 10]);

    let empty_seq = Seq::<i64>::new_with_order(OrderTag::Ascending);
    assert!(leapfrog_intersect_seq(&[&s0, &empty_seq])?.is_empty());
    assert!(leapfrog_intersect_seq::<i64, SizeOnly>(&[])?.is_empty());

    // Descending-order singletons exercise O(k log k) cursor sort on worst-case order.
    let singletons: Vec<PamTree<i64, i64>> = (0..64i64)
        .rev()
        .map(|k| PamTree::singleton(k, k))
        .collect::<Result<_, _>>()?;
    let sing_refs: Vec<&PamTree<i64, i64>> = singletons.iter().collect();
    assert!(leapfrog_join_pam(&sing_refs, |_, _| 0i64)?.is_empty());

    let shared_trees: Vec<PamTree<i64, i64>> = (0..32i64)
        .rev()
        .map(|i| PamTree::from_sorted([(i, i), (1000, i)]))
        .collect::<Result<_, _>>()?;
    let shared_refs: Vec<&PamTree<i64, i64>> = shared_trees.iter().collect();
    let common = leapfrog_join_pam(&shared_refs, |_, vs| vs.iter().copied().sum::<i64>())?;
    assert_eq!(
        common.iter().map(|(&k, &v)| (k, v)).collect::<Vec<_>>(),
        vec![(1000, (0..32i64).sum())]
    );

    // Shuffled odd-run-count trees exercise multi-run bottom-up mergesort + trailing run carry.
    let shuffled_keys: [i64; 11] = [7, 2, 9, 1, 5, 8, 3, 6, 0, 10, 4];
    let shuf_trees: Vec<PamTree<i64, i64>> = shuffled_keys
        .into_iter()
        .map(|k| PamTree::from_sorted([(k, k), (500, k)]))
        .collect::<Result<_, _>>()?;
    let shuf_refs: Vec<&PamTree<i64, i64>> = shuf_trees.iter().collect();
    let shuf_common = leapfrog_join_pam(&shuf_refs, |_, vs| vs.iter().copied().sum::<i64>())?;
    assert_eq!(
        shuf_common
            .iter()
            .map(|(&k, &v)| (k, v))
            .collect::<Vec<_>>(),
        vec![(500, (0..11i64).sum())]
    );

    // Fallible comparator error propagation in both PamTree and Seq leapfrog cursor sorts.
    struct ErrOnKey(i64);
    impl zed_rt::PamOrder<i64> for ErrOnKey {
        fn cmp_keys(&self, a: &i64, b: &i64) -> Result<std::cmp::Ordering, PamError> {
            if *a == self.0 || *b == self.0 {
                return Err(PamError::KeyCompare(zed_rt::RtError::NotHeapPtr { tag: 0 }));
            }
            Ok(a.cmp(b))
        }
    }
    let bad_pam_res: Result<PamTree<i64, i64, SizeOnly>, PamError> =
        zed_rt::join::leapfrog_join_pam_by_budgeted(
            &sing_refs[..8],
            &ErrOnKey(60),
            |_, _| 0i64,
            &mut None,
        );
    assert!(matches!(bad_pam_res, Err(PamError::KeyCompare(_))));

    let seq_sings: Vec<Seq<i64>> = (0..16i64)
        .rev()
        .map(|k| Seq::from_vec_checked(vec![k], OrderTag::StrictlyAscending))
        .collect::<Result<_, _>>()?;
    let seq_refs: Vec<&Seq<i64>> = seq_sings.iter().collect();
    assert!(leapfrog_intersect_seq(&seq_refs)?.is_empty());
    let bad_seq_res =
        zed_rt::join::leapfrog_intersect_seq_by_budgeted(&seq_refs, &ErrOnKey(10), &mut None);
    assert!(matches!(
        bad_seq_res,
        Err(SeqError::Pam(PamError::KeyCompare(_)))
    ));
    Ok(())
}

#[test]
fn leapfrog_triejoin_solves_triangle_and_star_queries_and_rejects_bad_schemas() -> TestResult {
    let edges_ab = vec![
        vec![1, 2],
        vec![1, 3],
        vec![2, 3],
        vec![2, 4],
        vec![3, 4],
        vec![4, 1],
    ];
    let edges_bc = vec![vec![2, 3], vec![2, 5], vec![3, 4], vec![3, 1], vec![4, 5]];
    let edges_ac = vec![vec![1, 3], vec![1, 4], vec![2, 4], vec![2, 5], vec![3, 5]];
    let r = TrieRelation::from_tuples(vec![0, 1], edges_ab.clone())?;
    let s = TrieRelation::from_tuples(vec![1, 2], edges_bc.clone())?;
    let t = TrieRelation::from_tuples(vec![0, 2], edges_ac.clone())?;
    assert_eq!(r.vars(), &[0, 1]);
    assert_eq!(r.len(), 6);
    assert!(!r.is_empty());

    let got = leapfrog_triejoin(3, &[&r, &s, &t])?;
    let mut expected = Vec::new();
    for a in 1..=5 {
        for b in 1..=5 {
            for c in 1..=5 {
                if edges_ab.contains(&vec![a, b])
                    && edges_bc.contains(&vec![b, c])
                    && edges_ac.contains(&vec![a, c])
                {
                    expected.push(vec![a, b, c]);
                }
            }
        }
    }
    assert_eq!(got, expected);
    assert_eq!(
        got,
        vec![
            vec![1, 2, 3],
            vec![1, 3, 4],
            vec![2, 3, 4],
            vec![2, 4, 5],
            vec![3, 4, 5],
        ]
    );

    let empty_rel = TrieRelation::<i64>::from_tuples(vec![0, 2], vec![])?;
    assert!(leapfrog_triejoin(3, &[&r, &s, &empty_rel])?.is_empty());

    assert_eq!(
        TrieRelation::<i64>::from_tuples(vec![], vec![]).err(),
        Some(TrieJoinError::InvalidSchema)
    );
    assert_eq!(
        TrieRelation::<i64>::from_tuples(vec![1, 0], vec![]).err(),
        Some(TrieJoinError::InvalidSchema)
    );
    assert_eq!(
        TrieRelation::<i64>::from_tuples(vec![0, 1], vec![vec![1]]).err(),
        Some(TrieJoinError::ArityMismatch {
            expected: 2,
            found: 1,
        })
    );
    assert_eq!(
        leapfrog_triejoin::<i64>(0, &[&r]).err(),
        Some(TrieJoinError::UncoveredVariable { var: 0 })
    );
    assert_eq!(
        leapfrog_triejoin(4, &[&r, &s, &t]).err(),
        Some(TrieJoinError::UncoveredVariable { var: 3 })
    );
    assert_eq!(
        leapfrog_triejoin(2, &[&r, &s]).err(),
        Some(TrieJoinError::InvalidSchema)
    );
    Ok(())
}

#[test]
fn interval_overlap_join_and_range_algebra_match_oracle() -> TestResult {
    let left_raw = vec![(0i64, 5), (4, 10), (12, 15), (20, 25), (30, 30)];
    let right_raw = vec![(3i64, 4), (5, 8), (15, 22), (26, 29), (30, 35)];

    let build_iv = |raw: &[(i64, i64)]| -> Result<IntervalTree<i64, usize>, PamError> {
        let mut entries: Vec<(IntervalKey<i64>, usize)> = raw
            .iter()
            .enumerate()
            .map(|(i, &(lo, hi))| (IntervalKey::new(lo, hi, i as u64), i))
            .collect();
        entries.sort_by(|a, b| a.0.cmp(&b.0));
        PamTree::from_sorted(entries)
    };
    let lt = build_iv(&left_raw)?;
    let rt = build_iv(&right_raw)?;
    assert_eq!(lt.check_invariants(), Ok(()));
    assert_eq!(rt.check_invariants(), Ok(()));

    for kind in [OverlapKind::Closed, OverlapKind::HalfOpen] {
        let got = interval_overlap_join(&lt, &rt, kind);
        let mut expected = Vec::new();
        for (li, &(l1, h1)) in left_raw.iter().enumerate() {
            for (ri, &(l2, h2)) in right_raw.iter().enumerate() {
                if intervals_overlap(&l1, &h1, &l2, &h2, kind) {
                    expected.push((li, ri, l1.max(l2), h1.min(h2)));
                }
            }
        }
        let got_summary: Vec<(usize, usize, i64, i64)> = got
            .iter()
            .map(|m| (m.left_val, m.right_val, m.overlap_lo, m.overlap_hi))
            .collect();
        assert_eq!(got_summary, expected, "sweep mismatch for {kind:?}");

        let mut hits = Vec::new();
        query_overlaps(&lt, &10, &5, kind, &mut hits);
        assert!(hits.is_empty());
        query_overlaps(&lt, &5, &12, kind, &mut hits);
        let hit_ids: Vec<usize> = hits.iter().map(|(_, v)| **v).collect();
        let exp_ids: Vec<usize> = left_raw
            .iter()
            .enumerate()
            .filter(|(_, (lo, hi))| intervals_overlap(lo, hi, &5, &12, kind))
            .map(|(i, _)| i)
            .collect();
        assert_eq!(hit_ids, exp_ids);
    }

    let dense_raw: Vec<(i64, i64)> = (0..100).map(|i| (i * 10, i * 10 + 6)).collect();
    let sparse_raw = vec![(55i64, 72), (500, 505)];
    let dense = build_iv(&dense_raw)?;
    let sparse = build_iv(&sparse_raw)?;
    let lr = interval_overlap_join(&sparse, &dense, OverlapKind::HalfOpen);
    let rl = interval_overlap_join(&dense, &sparse, OverlapKind::HalfOpen);
    assert_eq!(lr.len(), rl.len());
    assert_eq!(lr.len(), 4);
    assert!(
        interval_overlap_join(
            &IntervalTree::<i64, usize>::new(),
            &dense,
            OverlapKind::Closed
        )
        .is_empty()
    );

    let a_spans = [(0i64, 10), (8, 15), (20, 30), (40, 40), (50, 45)];
    let b_spans = [(5i64, 12), (14, 25), (28, 35), (40, 45)];
    let ra = canonical_half_open_ranges(&a_spans, &mut None)?;
    let rb = canonical_half_open_ranges(&b_spans, &mut None)?;
    let ri = range_algebra_intersect(&ra, &rb, &mut None)?;
    let ru = range_algebra_union(&ra, &rb, &mut None)?;
    let rd = range_algebra_difference(&ra, &rb, &mut None)?;

    let to_pts = |t: &IntervalTree<i64, ()>| -> BTreeSet<i64> {
        t.iter().flat_map(|(k, _)| k.lo..k.hi).collect()
    };
    let pa = to_pts(&ra);
    let pb = to_pts(&rb);
    assert_eq!(to_pts(&ri), &pa & &pb);
    assert_eq!(to_pts(&ru), &pa | &pb);
    assert_eq!(to_pts(&rd), &pa - &pb);

    // Exhaustive canonical `(left_key, right_key)` order & expiry-shape oracle across
    // comparable sizes, `nl * 16 < nr`, and `nr * 16 < nl` (pruned sweep path).
    let mixed_left: Vec<(i64, i64)> = (0..40i64)
        .map(|i| {
            if i % 5 == 0 {
                (i * 3, i * 3 + 50) // long-lived spanning interval
            } else if i % 7 == 0 {
                (i * 3, i * 3) // point / degenerate half-open interval
            } else {
                (i * 3, i * 3 + 4) // short interval
            }
        })
        .collect();
    let mixed_right: Vec<(i64, i64)> = (0..36i64)
        .map(|i| {
            if i % 4 == 0 {
                (i * 3 + 1, i * 3 + 40) // long-lived right interval outliving short ones
            } else if i % 9 == 0 {
                (i * 3 + 2, i * 3 + 2) // point interval
            } else {
                (i * 3 + 1, i * 3 + 5) // short expiring right interval
            }
        })
        .collect();
    let ml = build_iv(&mixed_left)?;
    let mr = build_iv(&mixed_right)?;
    let huge_left_raw: Vec<(i64, i64)> = (0..120i64)
        .map(|i| (i * 4, i * 4 + if i % 6 == 0 { 25 } else { 3 }))
        .collect();
    let tiny_right_raw: Vec<(i64, i64)> =
        vec![(10, 45), (11, 14), (200, 260), (200, 200), (450, 490)];
    let hl = build_iv(&huge_left_raw)?;
    let tr = build_iv(&tiny_right_raw)?;

    for (name, lt_case, rt_case) in [
        ("comparable", &ml, &mr),
        ("pruned_right_small", &hl, &tr),
        ("pruned_left_small", &tr, &hl),
    ] {
        for kind in [OverlapKind::Closed, OverlapKind::HalfOpen] {
            let got = interval_overlap_join(lt_case, rt_case, kind);
            let mut expected = Vec::new();
            for (lk, lv) in lt_case.iter() {
                for (rk, rv) in rt_case.iter() {
                    if intervals_overlap(&lk.lo, &lk.hi, &rk.lo, &rk.hi, kind) {
                        expected.push((
                            lk.clone(),
                            *lv,
                            rk.clone(),
                            *rv,
                            lk.lo.max(rk.lo),
                            lk.hi.min(rk.hi),
                        ));
                    }
                }
            }
            let got_tuples: Vec<_> = got
                .into_iter()
                .map(|m| {
                    (
                        m.left_key,
                        m.left_val,
                        m.right_key,
                        m.right_val,
                        m.overlap_lo,
                        m.overlap_hi,
                    )
                })
                .collect();
            assert_eq!(
                got_tuples, expected,
                "canonical order mismatch in {name} ({kind:?})"
            );
        }
    }
    Ok(())
}

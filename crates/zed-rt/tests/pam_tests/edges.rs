//! Targeted edge-case, shared-rotation, partial-unique-prefix, and OOM tests
//! ensuring full branch coverage and zero-leak safety across all PAM internals.

use std::cmp::Ordering;

use zed_rt::{
    AugMonoid, ExactF64Acc, ExactF64Sum, Join3Policy, JoinRegion, MinMax, PairMonoid, PamBudget,
    PamError, PamOrder, PamTree, RtError, SizeOnly, StdOrd, SumI64,
};

struct FailOn999;

impl PamOrder<i64> for FailOn999 {
    fn cmp_keys(&self, a: &i64, b: &i64) -> Result<Ordering, PamError> {
        if *a == 999 || *b == 999 {
            return Err(PamError::KeyCompare(RtError::NotHeapPtr { tag: 0 }));
        }
        Ok(a.cmp(b))
    }
}

fn node_size_bytes() -> Result<u64, PamError> {
    let mut b = PamBudget::new();
    let t: PamTree<i64, i64, SumI64> = PamTree::singleton_budgeted(0, 0, &mut Some(&mut b))?;
    let sz = b.stats().live_bytes;
    t.drop_budgeted(&mut b);
    Ok(sz)
}

#[test]
fn monoid_identities_public_join_split_and_invariant_error() {
    // Exercise SizeOnly, MinMax, PairMonoid, and ExactF64Sum identity & combine edge arms.
    assert_eq!(<SizeOnly as AugMonoid<i64, i64>>::identity(), ());
    assert_eq!(<MinMax as AugMonoid<i64, i64>>::identity(), None);
    assert_eq!(
        <MinMax as AugMonoid<i64, i64>>::combine(&None, &Some((1, 5))),
        Some((1, 5))
    );
    assert_eq!(
        <MinMax as AugMonoid<i64, i64>>::combine(&Some((1, 5)), &None),
        Some((1, 5))
    );
    assert_eq!(
        <PairMonoid<SumI64, MinMax> as AugMonoid<i64, i64>>::identity(),
        (0, None)
    );
    let empty_f: PamTree<i64, f64, ExactF64Sum> = PamTree::new();
    assert_eq!(empty_f.summary(), ExactF64Acc::identity());

    // ExactF64Acc: same-limb sticky bit (1.0 + 2^-53 + 2^-55) & borrow carry break.
    let a = ExactF64Acc::from_f64(1.0);
    let b = ExactF64Acc::from_f64(2.0_f64.powi(-53));
    let c = ExactF64Acc::from_f64(2.0_f64.powi(-55));
    let sticky = a.combine(&b).combine(&c);
    assert_eq!(sticky.to_f64(), 1.0 + 2.0_f64.powi(-52));
    // Negative value whose borrow stops before top limb
    let big_pos = ExactF64Acc::from_f64(1e20);
    let tiny_neg = ExactF64Acc::from_f64(-1.0);
    assert_eq!(big_pos.combine(&tiny_neg).to_f64(), 1e20 - 1.0);

    // Public PamTree::join, PamTree::join2, PamTree::split, PamTree::range on empty + non-empty
    let empty: PamTree<i64, i64, SumI64> = PamTree::new();
    assert!(empty.range(&1, &5).unwrap().is_empty());
    let (el, ev, er) = empty.split(&5).unwrap();
    assert!(el.is_empty() && ev.is_none() && er.is_empty());

    let left: PamTree<i64, i64, SumI64> = PamTree::from_sorted([(1, 10), (2, 20)]).unwrap();
    let right: PamTree<i64, i64, SumI64> = PamTree::from_sorted([(4, 40), (5, 50)]).unwrap();
    let joined = PamTree::join(left, 3, 30, right).unwrap();
    assert_eq!(joined.summary(), 150);
    let (sl, sv, sr) = joined.split(&3).unwrap();
    assert_eq!(sv, Some(30));
    let joined2 = PamTree::join2(sl, sr).unwrap();
    assert_eq!(joined2.len(), 4);
    assert_eq!(joined2.summary(), 120);

    // Out-of-order from_sorted is rejected; check_invariants_by catches wrong comparator.
    assert_eq!(
        PamTree::<i64, i64, SumI64>::from_sorted([(5, 1), (2, 2)]).err(),
        Some(PamError::UnsortedInput)
    );
    struct RevOrd;
    impl PamOrder<i64> for RevOrd {
        fn cmp_keys(&self, a: &i64, b: &i64) -> Result<Ordering, PamError> {
            Ok(b.cmp(a))
        }
    }
    let asc: PamTree<i64, i64, SumI64> = PamTree::from_sorted([(1, 1), (2, 2)]).unwrap();
    assert!(asc.check_invariants_by(&RevOrd).is_err());

    // 2-node tree with empty left child exercises map_reduce `(None, Some(r))` branch.
    let right_only: PamTree<i64, i64, SumI64> =
        PamTree::new().insert(1, 10).unwrap().insert(2, 20).unwrap();
    assert_eq!(right_only.map_reduce(|_, &v| v, 0, |x, y| x + y), 30);
}

#[test]
fn shared_double_rotations_and_oom_sweep_both_directions() {
    let sz = node_size_bytes().unwrap();

    // Build left-heavy child `L` (size 5: LL size 1, LR size 3 -> w(LR)=4 >= 2*w(LL)=4)
    // and pair with R of size 1 (`w(L)=6 <= 3*w(R)=6`). Sharing `L` and removing R forces
    // an inner left rotation on SHARED `L` followed by right rotation!
    for extra in 0..5u64 {
        let mut b = PamBudget::with_limit((7 + extra) * sz);
        let ll: PamTree<i64, i64, SumI64> =
            PamTree::singleton_budgeted(1, 1, &mut Some(&mut b)).unwrap();
        let lr: PamTree<i64, i64, SumI64> =
            PamTree::from_sorted_budgeted([(3, 3), (4, 4), (5, 5)], &mut Some(&mut b)).unwrap();
        let l = PamTree::join_budgeted(ll, 2, 2, lr, &mut Some(&mut b)).unwrap();
        let l_snap = l.share().unwrap(); // L is now shared (rc == 2)!
        let r = PamTree::singleton_budgeted(7, 7, &mut Some(&mut b)).unwrap();
        let r_hold = r.share().unwrap(); // Keep R alive so removing 7 keeps live_nodes == 7!
        let root = PamTree::join_budgeted(l, 6, 6, r, &mut Some(&mut b)).unwrap();
        assert_eq!(root.check_invariants(), Ok(()));

        if let Ok((after, removed)) = root.remove_budgeted(&7, &mut b) {
            assert_eq!(removed, Some(7));
            assert_eq!(after.check_invariants(), Ok(()));
            assert_eq!(after.len(), 6);
            after.drop_budgeted(&mut b);
        }
        assert_eq!(l_snap.len(), 5);
        assert_eq!(l_snap.check_invariants(), Ok(()));
        r_hold.drop_budgeted(&mut b);
        l_snap.drop_budgeted(&mut b);
        assert_eq!(b.stats().live_nodes, 0);
    }

    // Mirror image: right-heavy shared child `R` (size 5: RL size 3, RR size 1 -> w(RL)=4 >= 2*w(RR)=4).
    // Removing L forces inner right rotation on SHARED `R` followed by left rotation!
    for extra in 0..5u64 {
        let mut b = PamBudget::with_limit((7 + extra) * sz);
        let rl: PamTree<i64, i64, SumI64> =
            PamTree::from_sorted_budgeted([(3, 3), (4, 4), (5, 5)], &mut Some(&mut b)).unwrap();
        let rr: PamTree<i64, i64, SumI64> =
            PamTree::singleton_budgeted(7, 7, &mut Some(&mut b)).unwrap();
        let r = PamTree::join_budgeted(rl, 6, 6, rr, &mut Some(&mut b)).unwrap();
        let r_snap = r.share().unwrap(); // R is now shared (rc == 2)!
        let l = PamTree::singleton_budgeted(1, 1, &mut Some(&mut b)).unwrap();
        let l_hold = l.share().unwrap(); // Keep L alive so removing 1 keeps live_nodes == 7!
        let root = PamTree::join_budgeted(l, 2, 2, r, &mut Some(&mut b)).unwrap();
        assert_eq!(root.check_invariants(), Ok(()));

        if let Ok((after, removed)) = root.remove_budgeted(&1, &mut b) {
            assert_eq!(removed, Some(1));
            assert_eq!(after.check_invariants(), Ok(()));
            assert_eq!(after.len(), 6);
            after.drop_budgeted(&mut b);
        }
        assert_eq!(r_snap.len(), 5);
        assert_eq!(r_snap.check_invariants(), Ok(()));
        l_hold.drop_budgeted(&mut b);
        r_snap.drop_budgeted(&mut b);
        assert_eq!(b.stats().live_nodes, 0);
    }

    // Wrap the shared-double-rotation tree under one MORE unique parent (`u > 0` / `d > 0`)
    // and trigger OOM inside `rebuild_mutate_path` (`remove`) and `rebuild_join_unique_prefix`!
    for extra in 0..4u64 {
        let mut b = PamBudget::with_limit((13 + extra) * sz);
        let ll: PamTree<i64, i64, SumI64> =
            PamTree::singleton_budgeted(1, 1, &mut Some(&mut b)).unwrap();
        let lr: PamTree<i64, i64, SumI64> =
            PamTree::from_sorted_budgeted([(3, 3), (4, 4), (5, 5)], &mut Some(&mut b)).unwrap();
        let l = PamTree::join_budgeted(ll, 2, 2, lr, &mut Some(&mut b)).unwrap();
        let l_snap = l.share().unwrap();
        let r = PamTree::singleton_budgeted(7, 7, &mut Some(&mut b)).unwrap();
        let sub = PamTree::join_budgeted(l, 6, 6, r, &mut Some(&mut b)).unwrap();
        let top_r: PamTree<i64, i64, SumI64> = PamTree::from_sorted_budgeted(
            [(20, 20), (21, 21), (22, 22), (23, 23), (24, 24)],
            &mut Some(&mut b),
        )
        .unwrap();
        let top = PamTree::join_budgeted(sub, 10, 10, top_r, &mut Some(&mut b)).unwrap();
        if let Ok((after, _)) = top.remove_budgeted(&7, &mut b) {
            after.drop_budgeted(&mut b);
        }
        l_snap.drop_budgeted(&mut b);
        assert_eq!(b.stats().live_nodes, 0);
    }
}

#[test]
fn partial_unique_prefix_updates_removals_splits_and_oom() {
    let sz = node_size_bytes().unwrap();

    // 1. OOM inside `from_sorted_budgeted` at leaf (1) and combine (2..6)
    for limit in 0..6u64 {
        let mut b = PamBudget::with_limit(limit * sz);
        let res: Result<PamTree<i64, i64, SumI64>, _> = PamTree::from_sorted_budgeted(
            (0..8usize).map(|i| (i as i64, i as i64)),
            &mut Some(&mut b),
        );
        assert!(matches!(res, Err(PamError::OutOfMemory { .. })));
        assert_eq!(b.stats().live_nodes, 0);
    }

    // 2. Partial-unique-prefix update (`unique_prefix > 0`, `rebalance == false`),
    //    unique-prefix split into shared suffix + FailOn999 + OOM during rejoin,
    //    unique-target 2-child remove with OOM in pop_min, and shared-target left-only remove!
    for extra in 0..10u64 {
        let mut b = PamBudget::with_limit((15 + extra) * sz);
        let left: PamTree<i64, i64, SumI64> =
            PamTree::from_sorted_budgeted([(1, 1), (2, 2), (3, 3)], &mut Some(&mut b)).unwrap();
        let right: PamTree<i64, i64, SumI64> = PamTree::from_sorted_budgeted(
            [(10, 10), (11, 11), (12, 12), (13, 13)],
            &mut Some(&mut b),
        )
        .unwrap();
        let right_snap = right.share().unwrap(); // right is shared, root will be unique!
        let tree = PamTree::join_budgeted(left, 5, 5, right, &mut Some(&mut b)).unwrap();

        // Update existing key `11` inside shared right child (unique root -> shared child!)
        if let Ok(updated) = tree.insert_budgeted(11, 110, &mut b) {
            assert_eq!(updated.lookup(&11), Some(&110));
            assert_eq!(updated.check_invariants(), Ok(()));
            // Split unique-root tree at key `12` (walks unique prefix, then shared suffix!)
            if let Ok((sl, sv, sr)) = updated.split_by_budgeted(&StdOrd, &12, &mut Some(&mut b)) {
                assert_eq!(sv, Some(12));
                assert_eq!(sl.check_invariants(), Ok(()));
                assert_eq!(sr.check_invariants(), Ok(()));
                sl.drop_budgeted(&mut b);
                sr.drop_budgeted(&mut b);
            }
        }
        right_snap.drop_budgeted(&mut b);
        assert_eq!(b.stats().live_nodes, 0);
    }

    // 3. Unique-root split hitting OOM during unique rejoin (with both left & right frames!)
    for extra in 0..4u64 {
        let mut b = PamBudget::with_limit((9 + extra) * sz);
        let t: PamTree<i64, i64, SumI64> = PamTree::from_sorted_budgeted(
            (0..9usize).map(|i| (i as i64, i as i64)),
            &mut Some(&mut b),
        )
        .unwrap();
        if let Ok((l, _, r)) = t.split_by_budgeted(&StdOrd, &5, &mut Some(&mut b)) {
            l.drop_budgeted(&mut b);
            r.drop_budgeted(&mut b);
        }
        assert_eq!(b.stats().live_nodes, 0);
    }

    // Unique-root split hitting FailOn999 AFTER pushing frames to both left_owned and right_owned
    let mut b = PamBudget::new();
    let left_s: PamTree<i64, i64, SumI64> =
        PamTree::from_sorted_budgeted([(1, 1), (2, 2)], &mut Some(&mut b)).unwrap();
    let right_s: PamTree<i64, i64, SumI64> =
        PamTree::from_sorted_budgeted([(10, 10), (20, 20), (30, 30)], &mut Some(&mut b)).unwrap();
    let right_hold = right_s.share().unwrap();
    let partial = PamTree::join_budgeted(left_s, 5, 5, right_s, &mut Some(&mut b)).unwrap();
    // Search for 999 -> goes right (pushes 5 to left_owned!), then hits shared right_s & fails!
    assert!(matches!(
        partial.split_by_budgeted(&FailOn999, &999, &mut Some(&mut b)),
        Err(PamError::KeyCompare(_))
    ));
    right_hold.drop_budgeted(&mut b);
    assert_eq!(b.stats().live_nodes, 0);

    // 4. Shared target with left-child only (`right.is_none()`), AND shared 2-child root remove (with OOM!)
    let shared_left_only: PamTree<i64, i64, SumI64> =
        PamTree::new().insert(2, 20).unwrap().insert(1, 10).unwrap();
    let hold = shared_left_only.share().unwrap();
    let (after_rem, v) = shared_left_only.remove(&2).unwrap();
    assert_eq!(v, Some(20));
    assert_eq!(after_rem.len(), 1);
    assert_eq!(hold.len(), 2);

    // Shared 2-child root remove with tight OOM sweep (`remove_shared_target` 2-child + OOM!)
    for extra in 0..5u64 {
        let mut sb = PamBudget::with_limit((7 + extra) * sz);
        let t: PamTree<i64, i64, SumI64> = PamTree::from_sorted_budgeted(
            (0..7usize).map(|i| (i as i64, i as i64 * 10)),
            &mut Some(&mut sb),
        )
        .unwrap();
        let snap = t.share().unwrap();
        if let Ok((after, rv)) = t.remove_budgeted(&3, &mut sb) {
            assert_eq!(rv, Some(30));
            assert_eq!(after.len(), 6);
            assert_eq!(after.check_invariants(), Ok(()));
            after.drop_budgeted(&mut sb);
        }
        snap.drop_budgeted(&mut sb);
        assert_eq!(sb.stats().live_nodes, 0);
    }

    // Unique 2-child target whose right child is shared, hitting OOM in pop_min (`5 + extra`)
    for extra in 0..4u64 {
        let mut ob = PamBudget::with_limit((5 + extra) * sz);
        let l: PamTree<i64, i64, SumI64> =
            PamTree::singleton_budgeted(1, 1, &mut Some(&mut ob)).unwrap();
        let r: PamTree<i64, i64, SumI64> =
            PamTree::from_sorted_budgeted([(3, 3), (4, 4), (5, 5)], &mut Some(&mut ob)).unwrap();
        let r_hold = r.share().unwrap();
        let root = PamTree::join_budgeted(l, 2, 2, r, &mut Some(&mut ob)).unwrap();
        if let Ok((after, rv)) = root.remove_budgeted(&2, &mut ob) {
            assert_eq!(rv, Some(2));
            after.drop_budgeted(&mut ob);
        }
        r_hold.drop_budgeted(&mut ob);
        assert_eq!(ob.stats().live_nodes, 0);
    }

    // Also unique 2-child non-root target (`depth > 0`) hitting OOM inside `pop_min_owned`
    for extra in 0..4u64 {
        let mut ob = PamBudget::with_limit((7 + extra) * sz);
        let l: PamTree<i64, i64, SumI64> =
            PamTree::singleton_budgeted(1, 1, &mut Some(&mut ob)).unwrap();
        let r: PamTree<i64, i64, SumI64> =
            PamTree::from_sorted_budgeted([(3, 3), (4, 4), (5, 5)], &mut Some(&mut ob)).unwrap();
        let r_hold = r.share().unwrap();
        let sub = PamTree::join_budgeted(l, 2, 2, r, &mut Some(&mut ob)).unwrap();
        let top_r = PamTree::singleton_budgeted(10, 10, &mut Some(&mut ob)).unwrap();
        let top = PamTree::join_budgeted(sub, 8, 8, top_r, &mut Some(&mut ob)).unwrap();
        if let Ok((after, rv)) = top.remove_budgeted(&2, &mut ob) {
            assert_eq!(rv, Some(2));
            after.drop_budgeted(&mut ob);
        }
        r_hold.drop_budgeted(&mut ob);
        assert_eq!(ob.stats().live_nodes, 0);
    }

    // 5. OOM inside join2_owned pop_min (`6 + extra`) & unique-prefix join rebalance
    for extra in 0..4u64 {
        let mut jb = PamBudget::with_limit((6 + extra) * sz);
        let l: PamTree<i64, i64, SumI64> =
            PamTree::from_sorted_budgeted([(1, 1), (2, 2)], &mut Some(&mut jb)).unwrap();
        let r: PamTree<i64, i64, SumI64> =
            PamTree::from_sorted_budgeted([(4, 4), (5, 5), (6, 6), (7, 7)], &mut Some(&mut jb))
                .unwrap();
        let r_hold = r.share().unwrap();
        if let Ok(j) = PamTree::join2_budgeted(l, r, &mut Some(&mut jb)) {
            j.drop_budgeted(&mut jb);
        }
        r_hold.drop_budgeted(&mut jb);
        assert_eq!(jb.stats().live_nodes, 0);
    }
}

#[test]
fn join3_assert_empty_in_both_split_orientations() {
    // Non-empty `a` and `b` where `|a| > |b|` triggers `step_join3_split_a` RightOnly failure,
    // and `|a| < |b|` triggers `step_join3_split_b` LeftOnly failure!
    let big: PamTree<i64, i64, SumI64> =
        PamTree::from_sorted([(1, 1), (2, 2), (3, 3), (4, 4), (5, 5)]).unwrap();
    let small_extra: PamTree<i64, i64, SumI64> = PamTree::from_sorted([(2, 20), (99, 99)]).unwrap();

    // `|a| > |b|` AND `|a| < |b|` both have keys in LeftOnly AND RightOnly:
    // canonical priority (`LeftOnly < Both < RightOnly`, S5-17) reports LeftOnly deterministically!
    let err_r: Result<PamTree<i64, i64, SizeOnly>, _> = PamTree::join3(
        &big,
        &small_extra,
        Join3Policy::zip(),
        |_, x| *x,
        |_, x, y| x + y,
        |_, y| *y,
    );
    assert_eq!(
        err_r.err(),
        Some(PamError::RegionNotEmpty {
            region: JoinRegion::LeftOnly
        })
    );

    // When ONLY RightOnly is non-empty, `zip` reports RightOnly cleanly.
    let subset: PamTree<i64, i64, SumI64> = PamTree::from_sorted([(2, 20)]).unwrap();
    let err_only_r: Result<PamTree<i64, i64, SizeOnly>, _> = PamTree::join3(
        &subset,
        &small_extra,
        Join3Policy::zip(),
        |_, x| *x,
        |_, x, y| x + y,
        |_, y| *y,
    );
    assert_eq!(
        err_only_r.err(),
        Some(PamError::RegionNotEmpty {
            region: JoinRegion::RightOnly
        })
    );

    // `|a| < |b|`: pivot 99 from a is not in b -> LeftOnly AssertEmpty inside step_join3_split_b!
    let err_l: Result<PamTree<i64, i64, SizeOnly>, _> = PamTree::join3(
        &small_extra,
        &big,
        Join3Policy::zip(),
        |_, x| *x,
        |_, x, y| x + y,
        |_, y| *y,
    );
    assert_eq!(
        err_l.err(),
        Some(PamError::RegionNotEmpty {
            region: JoinRegion::LeftOnly
        })
    );

    // Comparator error propagation through range_summary, prefix_summary, range_canonical_f64_sum
    let big_f: PamTree<i64, f64, SizeOnly> =
        PamTree::from_sorted([(1, 1.0), (2, 2.0), (3, 3.0), (5, 5.0)]).unwrap();
    assert!(big.range_summary_by(&FailOn999, &999, &5).is_err());
    assert!(big.range_summary_by(&FailOn999, &1, &999).is_err());
    assert!(big.prefix_summary_by(&FailOn999, &999).is_err());
    assert!(
        big_f
            .range_canonical_f64_sum_by(&FailOn999, &999, &5, |_, &v| v)
            .is_err()
    );
    assert!(
        big_f
            .range_canonical_f64_sum_by(&FailOn999, &1, &999, |_, &v| v)
            .is_err()
    );

    // Comparator error propagation through interior tree comparisons (lo/hi themselves are valid!)
    struct FailOn777;
    impl PamOrder<i64> for FailOn777 {
        fn cmp_keys(&self, a: &i64, b: &i64) -> Result<Ordering, PamError> {
            if *a == 777 || *b == 777 {
                return Err(PamError::KeyCompare(RtError::NotHeapPtr { tag: 0 }));
            }
            Ok(a.cmp(b))
        }
    }
    // 777 at root (hits LCA lo check & range_canonical_f64 lo check)
    let t_root_777: PamTree<i64, f64, SizeOnly> =
        PamTree::from_sorted([(1, 1.0), (777, 2.0), (900, 3.0)]).unwrap();
    assert!(t_root_777.range_summary_by(&FailOn777, &0, &1000).is_err());
    assert!(
        t_root_777
            .range_canonical_f64_sum_by(&FailOn777, &0, &1000, |_, &v| v)
            .is_err()
    );
    // 777 at left/right children of LCA 500 (hits suffix_from_lo, prefix_to_hi, & range_canonical hi)
    let t_left_777: PamTree<i64, f64, SizeOnly> =
        PamTree::from_sorted([(100, 1.0), (777, 2.0), (800, 3.0)]).unwrap();
    let t_lca_left =
        PamTree::join(t_left_777, 850, 4.0, PamTree::singleton(900, 5.0).unwrap()).unwrap();
    assert!(t_lca_left.range_summary_by(&FailOn777, &0, &950).is_err());
    let t_right_777: PamTree<i64, f64, SizeOnly> =
        PamTree::from_sorted([(600, 1.0), (777, 2.0), (800, 3.0)]).unwrap();
    let t_lca_right =
        PamTree::join(PamTree::singleton(100, 0.5).unwrap(), 500, 4.0, t_right_777).unwrap();
    assert!(t_lca_right.range_summary_by(&FailOn777, &0, &950).is_err());
    assert!(
        t_lca_right
            .range_canonical_f64_sum_by(&FailOn777, &0, &950, |_, &v| v)
            .is_err()
    );
    // Also trigger `ord.cmp_keys(&n.key, hi)?` inside LCA loop by failing only on hi check:
    struct FailWhenKeyIs500AndCmpWith950;
    impl PamOrder<i64> for FailWhenKeyIs500AndCmpWith950 {
        fn cmp_keys(&self, a: &i64, b: &i64) -> Result<Ordering, PamError> {
            if *a == 500 && *b == 950 {
                return Err(PamError::KeyCompare(RtError::NotHeapPtr { tag: 0 }));
            }
            Ok(a.cmp(b))
        }
    }
    assert!(
        t_lca_right
            .range_summary_by(&FailWhenKeyIs500AndCmpWith950, &0, &950)
            .is_err()
    );

    struct FailOn15;
    impl PamOrder<i64> for FailOn15 {
        fn cmp_keys(&self, a: &i64, b: &i64) -> Result<Ordering, PamError> {
            if *a == 15 || *b == 15 {
                return Err(PamError::KeyCompare(RtError::NotHeapPtr { tag: 0 }));
            }
            Ok(a.cmp(b))
        }
    }
    let mut b_err = PamBudget::new();
    let s_inner: PamTree<i64, i64, SumI64> =
        PamTree::from_sorted_budgeted([(14, 14), (15, 15), (16, 16)], &mut Some(&mut b_err))
            .unwrap();
    let s_inner_hold = s_inner.share().unwrap();
    let l1 = PamTree::singleton_budgeted(1, 1, &mut Some(&mut b_err)).unwrap();
    let left_b = PamTree::join_budgeted(l1, 5, 5, s_inner, &mut Some(&mut b_err)).unwrap();
    let r30 = PamTree::singleton_budgeted(30, 30, &mut Some(&mut b_err)).unwrap();
    let top_b = PamTree::join_budgeted(left_b, 20, 20, r30, &mut Some(&mut b_err)).unwrap();
    assert!(
        top_b
            .split_by_budgeted(&FailOn15, &15, &mut Some(&mut b_err))
            .is_err()
    );
    s_inner_hold.drop_budgeted(&mut b_err);
    assert_eq!(b_err.stats().live_nodes, 0);
}

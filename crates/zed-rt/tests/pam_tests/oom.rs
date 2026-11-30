//! Exhaustive deterministic OOM budget sweeps proving zero leaks across every
//! allocating PAM primitive and bulk operation.

use zed_rt::{Join3Policy, PamBudget, PamError, PamTree, SizeOnly, StdOrd, SumI64};

fn node_size_bytes() -> Result<u64, PamError> {
    let mut probe = PamBudget::new();
    let one: PamTree<i64, i64, SumI64> = PamTree::singleton_budgeted(0, 0, &mut Some(&mut probe))?;
    let sz = probe.stats().live_bytes;
    one.drop_budgeted(&mut probe);
    assert_eq!(probe.stats().live_nodes, 0);
    assert_eq!(probe.memory_limit(), None);
    Ok(sz)
}

#[test]
fn oom_budget_failure_is_leak_free_across_all_ops() {
    let node_bytes = node_size_bytes().unwrap();

    // Zero-byte budget rejects singleton immediately with zero leaks.
    let mut zero_b = PamBudget::with_limit(0);
    assert_eq!(zero_b.memory_limit(), Some(0));
    assert!(matches!(
        PamTree::<i64, i64, SizeOnly>::singleton_budgeted(1, 1, &mut Some(&mut zero_b)),
        Err(PamError::OutOfMemory { .. })
    ));
    assert_eq!(zero_b.stats().live_nodes, 0);

    // Sweep tight limits across overlapping trees of both size orientations.
    for extra_nodes in 0..16u64 {
        let mut b = PamBudget::with_limit((18 + extra_nodes) * node_bytes);
        let a: PamTree<i64, i64, SumI64> = PamTree::from_sorted_budgeted(
            (0..10usize).map(|k| (k as i64, k as i64)),
            &mut Some(&mut b),
        )
        .unwrap();
        let c: PamTree<i64, i64, SumI64> = PamTree::from_sorted_budgeted(
            (5..13usize).map(|k| (k as i64, k as i64 * 2)),
            &mut Some(&mut b),
        )
        .unwrap();

        if let Ok(t) = a.share().unwrap().insert_budgeted(5, 99, &mut b) {
            t.drop_budgeted(&mut b);
        }
        if let Ok(t) = a.share().unwrap().insert_budgeted(50, 99, &mut b) {
            t.drop_budgeted(&mut b);
        }
        if let Ok((t, _)) = a.share().unwrap().remove_budgeted(&4, &mut b) {
            t.drop_budgeted(&mut b);
        }
        if let Ok((l, _, r)) = a
            .share()
            .unwrap()
            .split_by_budgeted(&StdOrd, &6, &mut Some(&mut b))
        {
            l.drop_budgeted(&mut b);
            r.drop_budgeted(&mut b);
        }
        if let Ok(t) = a.range_by_budgeted(&StdOrd, &2, &8, &mut Some(&mut b)) {
            t.drop_budgeted(&mut b);
        }
        if let Ok(t) =
            PamTree::union_with_by_budgeted(&a, &c, &StdOrd, |_, x, y| x + y, &mut Some(&mut b))
        {
            t.drop_budgeted(&mut b);
        }
        if let Ok(t) = PamTree::<i64, i64, SumI64>::intersect_with_by_budgeted::<
            i64,
            SumI64,
            i64,
            SumI64,
            _,
        >(&a, &c, &StdOrd, |_, x, y| x + y, &mut Some(&mut b))
        {
            t.drop_budgeted(&mut b);
        }
        if let Ok(t) = PamTree::<i64, i64, SumI64>::intersect_with_by_budgeted::<
            i64,
            SumI64,
            i64,
            SumI64,
            _,
        >(&c, &a, &StdOrd, |_, x, y| x + y, &mut Some(&mut b))
        {
            t.drop_budgeted(&mut b);
        }
        if let Ok(t) = PamTree::difference_by_budgeted(&a, &c, &StdOrd, &mut Some(&mut b)) {
            t.drop_budgeted(&mut b);
        }
        if let Ok(t) = PamTree::sym_diff_by_budgeted(&a, &c, &StdOrd, &mut Some(&mut b)) {
            t.drop_budgeted(&mut b);
        }
        for (lhs, rhs) in [(&a, &c), (&c, &a)] {
            if let Ok(t) =
                PamTree::<i64, i64, SumI64>::join3_by_budgeted::<i64, SumI64, i64, SumI64, _>(
                    lhs,
                    rhs,
                    &StdOrd,
                    Join3Policy::outer_join(),
                    |_, x| *x,
                    |_, x, y| x + y,
                    |_, y| *y,
                    &mut Some(&mut b),
                )
            {
                t.drop_budgeted(&mut b);
            }
        }
        if let Ok(t) = a.filter_budgeted(|k, _| k % 2 == 0, &mut Some(&mut b)) {
            t.drop_budgeted(&mut b);
        }
        if let Ok(t) = a.map_values_budgeted::<i64, SumI64>(|_, v| v * 2, &mut Some(&mut b)) {
            t.drop_budgeted(&mut b);
        }
        if let Ok(t) = a.prefix_scan_budgeted::<SizeOnly>(true, &mut Some(&mut b)) {
            t.drop_budgeted(&mut b);
        }

        a.drop_budgeted(&mut b);
        c.drop_budgeted(&mut b);
        assert_eq!(b.stats().live_nodes, 0);
        assert_eq!(b.stats().live_bytes, 0);
    }
}

#[test]
fn oom_inside_unique_prefix_split_and_join_rebalance() {
    let sz = node_size_bytes().unwrap();

    // Unique-prefix split OOM inside BOTH left_owned and right_owned rejoin loops.
    for extra in 0..8u64 {
        let mut b = PamBudget::with_limit((30 + extra) * sz);
        let ll: PamTree<i64, i64, SumI64> = PamTree::from_sorted_budgeted(
            (0..12usize).map(|i| (i as i64, i as i64)),
            &mut Some(&mut b),
        )
        .unwrap();
        let lr: PamTree<i64, i64, SumI64> = PamTree::from_sorted_budgeted(
            (14..18usize).map(|i| (i as i64, i as i64)),
            &mut Some(&mut b),
        )
        .unwrap();
        let rr: PamTree<i64, i64, SumI64> = PamTree::from_sorted_budgeted(
            (20..32usize).map(|i| (i as i64, i as i64)),
            &mut Some(&mut b),
        )
        .unwrap();
        let hold_ll = ll.share().unwrap();
        let hold_lr = lr.share().unwrap();
        let hold_rr = rr.share().unwrap();
        let left_branch = PamTree::join_budgeted(ll, 13, 13, lr, &mut Some(&mut b)).unwrap();
        let top = PamTree::join_budgeted(left_branch, 19, 19, rr, &mut Some(&mut b)).unwrap();
        if let Ok((sl, _, sr)) = top.split_by_budgeted(&StdOrd, &15, &mut Some(&mut b)) {
            sl.drop_budgeted(&mut b);
            sr.drop_budgeted(&mut b);
        }
        hold_ll.drop_budgeted(&mut b);
        hold_lr.drop_budgeted(&mut b);
        hold_rr.drop_budgeted(&mut b);
        assert_eq!(b.stats().live_nodes, 0);
    }

    // Unique-prefix join OOM inside `rebuild_join_unique_prefix` (d > 0).
    for extra in 0..5u64 {
        let mut b = PamBudget::with_limit((13 + extra) * sz);
        let ll: PamTree<i64, i64, SumI64> = PamTree::from_sorted_budgeted(
            [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5)],
            &mut Some(&mut b),
        )
        .unwrap();
        let ll_hold = ll.share().unwrap();
        let lr: PamTree<i64, i64, SumI64> =
            PamTree::from_sorted_budgeted([(7, 7), (8, 8), (9, 9), (10, 10)], &mut Some(&mut b))
                .unwrap();
        let lr_hold = lr.share().unwrap();
        let mid = PamTree::join_budgeted(ll, 6, 6, lr, &mut Some(&mut b)).unwrap();
        let top_l = PamTree::from_sorted_budgeted([(-2, -2), (-1, -1)], &mut Some(&mut b)).unwrap();
        let top = PamTree::join_budgeted(top_l, 0, 0, mid, &mut Some(&mut b)).unwrap();
        if let Ok(joined) = PamTree::join_budgeted(top, 50, 50, PamTree::new(), &mut Some(&mut b)) {
            joined.drop_budgeted(&mut b);
        }
        ll_hold.drop_budgeted(&mut b);
        lr_hold.drop_budgeted(&mut b);
        assert_eq!(b.stats().live_nodes, 0);
    }
}

//! Exhaustive deterministic OOM budget sweeps proving zero leaks, invariant
//! preservation, and genuine OOM+success transitions across every allocating
//! PAM primitive and bulk operation.

use zed_rt::{AugMonoid, Join3Policy, PamBudget, PamError, PamTree, SizeOnly, StdOrd, SumI64};

fn node_size_bytes() -> Result<u64, PamError> {
    let mut probe = PamBudget::new();
    let one: PamTree<i64, i64, SumI64> = PamTree::singleton_budgeted(0, 0, &mut Some(&mut probe))?;
    let sz = probe.stats().live_bytes;
    one.drop_budgeted(&mut probe);
    assert_eq!(probe.stats().live_nodes, 0);
    assert_eq!(probe.memory_limit(), None);
    Ok(sz)
}

#[derive(Default)]
struct OomCounts {
    oom: usize,
    ok: usize,
}

impl OomCounts {
    fn record_tree<V, M: AugMonoid<i64, V>>(
        &mut self,
        res: Result<PamTree<i64, V, M>, PamError>,
        expected_len: u64,
        b: &mut PamBudget,
    ) where
        M::Summary: PartialEq,
    {
        match res {
            Ok(t) => {
                assert_eq!(t.check_invariants(), Ok(()));
                assert_eq!(t.len(), expected_len);
                t.drop_budgeted(b);
                self.ok += 1;
            }
            Err(err) => {
                assert!(matches!(err, PamError::OutOfMemory { .. }));
                self.oom += 1;
            }
        }
    }

    fn assert_both(&self, label: &str) {
        assert!(
            self.oom > 0 && self.ok > 0,
            "OOM sweep `{label}` must observe BOTH OutOfMemory and Ok (oom={}, ok={})",
            self.oom,
            self.ok
        );
    }
}

#[test]
fn oom_budget_failure_is_leak_free_across_all_ops() -> Result<(), PamError> {
    let node_bytes = node_size_bytes()?;

    // Zero-byte budget rejects singleton immediately with zero leaks.
    let mut zero_b = PamBudget::with_limit(0);
    assert_eq!(zero_b.memory_limit(), Some(0));
    assert!(matches!(
        PamTree::<i64, i64, SizeOnly>::singleton_budgeted(1, 1, &mut Some(&mut zero_b)),
        Err(PamError::OutOfMemory { .. })
    ));
    assert_eq!(zero_b.stats().live_nodes, 0);

    let mut c_ins_hit = OomCounts::default();
    let mut c_ins_miss = OomCounts::default();
    let mut c_remove = OomCounts::default();
    let mut c_split = OomCounts::default();
    let mut c_range = OomCounts::default();
    let mut c_union = OomCounts::default();
    let mut c_inter_ac = OomCounts::default();
    let mut c_inter_ca = OomCounts::default();
    let mut c_diff = OomCounts::default();
    let mut c_sym = OomCounts::default();
    let mut c_join3_ac = OomCounts::default();
    let mut c_join3_ca = OomCounts::default();
    let mut c_filter = OomCounts::default();
    let mut c_map = OomCounts::default();
    let mut c_scan = OomCounts::default();

    // Sweep tight limits across overlapping trees of both size orientations.
    for extra_nodes in 0..24u64 {
        let mut b = PamBudget::with_limit((18 + extra_nodes) * node_bytes);
        let a: PamTree<i64, i64, SumI64> = PamTree::from_sorted_budgeted(
            (0..10usize).map(|k| (k as i64, k as i64)),
            &mut Some(&mut b),
        )?;
        let c: PamTree<i64, i64, SumI64> = PamTree::from_sorted_budgeted(
            (5..13usize).map(|k| (k as i64, k as i64 * 2)),
            &mut Some(&mut b),
        )?;

        c_ins_hit.record_tree(a.share()?.insert_budgeted(5, 99, &mut b), 10, &mut b);
        c_ins_miss.record_tree(a.share()?.insert_budgeted(50, 99, &mut b), 11, &mut b);
        match a.share()?.remove_budgeted(&4, &mut b) {
            Ok((t, removed)) => {
                assert_eq!(removed, Some(4));
                assert_eq!(t.check_invariants(), Ok(()));
                assert_eq!(t.len(), 9);
                t.drop_budgeted(&mut b);
                c_remove.ok += 1;
            }
            Err(err) => {
                assert!(matches!(err, PamError::OutOfMemory { .. }));
                c_remove.oom += 1;
            }
        }
        match a.share()?.split_by_budgeted(&StdOrd, &6, &mut Some(&mut b)) {
            Ok((l, found, r)) => {
                assert_eq!(found, Some(6));
                assert_eq!(l.check_invariants(), Ok(()));
                assert_eq!(r.check_invariants(), Ok(()));
                assert_eq!(l.len() + r.len(), 9);
                l.drop_budgeted(&mut b);
                r.drop_budgeted(&mut b);
                c_split.ok += 1;
            }
            Err(err) => {
                assert!(matches!(err, PamError::OutOfMemory { .. }));
                c_split.oom += 1;
            }
        }
        c_range.record_tree(
            a.range_by_budgeted(&StdOrd, &2, &8, &mut Some(&mut b)),
            7,
            &mut b,
        );
        c_union.record_tree(
            PamTree::union_with_by_budgeted(&a, &c, &StdOrd, |_, x, y| x + y, &mut Some(&mut b)),
            13,
            &mut b,
        );
        c_inter_ac.record_tree(
            PamTree::<i64, i64, SumI64>::intersect_with_by_budgeted::<i64, SumI64, i64, SumI64, _>(
                &a,
                &c,
                &StdOrd,
                |_, x, y| x + y,
                &mut Some(&mut b),
            ),
            5,
            &mut b,
        );
        c_inter_ca.record_tree(
            PamTree::<i64, i64, SumI64>::intersect_with_by_budgeted::<i64, SumI64, i64, SumI64, _>(
                &c,
                &a,
                &StdOrd,
                |_, x, y| x + y,
                &mut Some(&mut b),
            ),
            5,
            &mut b,
        );
        c_diff.record_tree(
            PamTree::difference_by_budgeted(&a, &c, &StdOrd, &mut Some(&mut b)),
            5,
            &mut b,
        );
        c_sym.record_tree(
            PamTree::sym_diff_by_budgeted(&a, &c, &StdOrd, &mut Some(&mut b)),
            8,
            &mut b,
        );
        for (lhs, rhs, counts) in [(&a, &c, &mut c_join3_ac), (&c, &a, &mut c_join3_ca)] {
            counts.record_tree(
                PamTree::<i64, i64, SumI64>::join3_by_budgeted::<i64, SumI64, i64, SumI64, _>(
                    lhs,
                    rhs,
                    &StdOrd,
                    Join3Policy::outer_join(),
                    |_, x| *x,
                    |_, x, y| x + y,
                    |_, y| *y,
                    &mut Some(&mut b),
                ),
                13,
                &mut b,
            );
        }
        c_filter.record_tree(
            a.filter_budgeted(|k, _| k % 2 == 0, &mut Some(&mut b)),
            5,
            &mut b,
        );
        c_map.record_tree(
            a.map_values_budgeted::<i64, SumI64>(|_, v| v * 2, &mut Some(&mut b)),
            10,
            &mut b,
        );
        c_scan.record_tree(
            a.prefix_scan_budgeted::<SizeOnly>(true, &mut Some(&mut b)),
            10,
            &mut b,
        );

        a.drop_budgeted(&mut b);
        c.drop_budgeted(&mut b);
        assert_eq!(b.stats().live_nodes, 0);
        assert_eq!(b.stats().live_bytes, 0);
    }

    for (label, c) in [
        ("insert_hit", &c_ins_hit),
        ("insert_miss", &c_ins_miss),
        ("remove", &c_remove),
        ("split", &c_split),
        ("range", &c_range),
        ("union", &c_union),
        ("intersect_ac", &c_inter_ac),
        ("intersect_ca", &c_inter_ca),
        ("difference", &c_diff),
        ("sym_diff", &c_sym),
        ("join3_ac", &c_join3_ac),
        ("join3_ca", &c_join3_ca),
        ("filter", &c_filter),
        ("map_values", &c_map),
        ("prefix_scan", &c_scan),
    ] {
        c.assert_both(label);
    }
    Ok(())
}

#[test]
fn oom_inside_unique_prefix_split_and_join_rebalance() -> Result<(), PamError> {
    let sz = node_size_bytes()?;

    // Unique-prefix split OOM inside BOTH left_owned and right_owned rejoin loops.
    let mut c_split = OomCounts::default();
    for extra in 0..12u64 {
        let mut b = PamBudget::with_limit((30 + extra) * sz);
        let ll: PamTree<i64, i64, SumI64> = PamTree::from_sorted_budgeted(
            (0..12usize).map(|i| (i as i64, i as i64)),
            &mut Some(&mut b),
        )?;
        let lr: PamTree<i64, i64, SumI64> = PamTree::from_sorted_budgeted(
            (14..18usize).map(|i| (i as i64, i as i64)),
            &mut Some(&mut b),
        )?;
        let rr: PamTree<i64, i64, SumI64> = PamTree::from_sorted_budgeted(
            (20..32usize).map(|i| (i as i64, i as i64)),
            &mut Some(&mut b),
        )?;
        let hold_ll = ll.share()?;
        let hold_lr = lr.share()?;
        let hold_rr = rr.share()?;
        let left_branch = PamTree::join_budgeted(ll, 13, 13, lr, &mut Some(&mut b))?;
        let top = PamTree::join_budgeted(left_branch, 19, 19, rr, &mut Some(&mut b))?;
        match top.split_by_budgeted(&StdOrd, &15, &mut Some(&mut b)) {
            Ok((sl, found, sr)) => {
                assert_eq!(found, Some(15));
                assert_eq!(sl.check_invariants(), Ok(()));
                assert_eq!(sr.check_invariants(), Ok(()));
                assert_eq!(sl.len() + sr.len(), 29);
                sl.drop_budgeted(&mut b);
                sr.drop_budgeted(&mut b);
                c_split.ok += 1;
            }
            Err(err) => {
                assert!(matches!(err, PamError::OutOfMemory { .. }));
                c_split.oom += 1;
            }
        }
        hold_ll.drop_budgeted(&mut b);
        hold_lr.drop_budgeted(&mut b);
        hold_rr.drop_budgeted(&mut b);
        assert_eq!(b.stats().live_nodes, 0);
    }
    c_split.assert_both("unique_prefix_split");

    // Unique-prefix join OOM inside `rebuild_join_unique_prefix` (d > 0).
    let mut c_join = OomCounts::default();
    for extra in 0..8u64 {
        let mut b = PamBudget::with_limit((13 + extra) * sz);
        let ll: PamTree<i64, i64, SumI64> = PamTree::from_sorted_budgeted(
            [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5)],
            &mut Some(&mut b),
        )?;
        let ll_hold = ll.share()?;
        let lr: PamTree<i64, i64, SumI64> =
            PamTree::from_sorted_budgeted([(7, 7), (8, 8), (9, 9), (10, 10)], &mut Some(&mut b))?;
        let lr_hold = lr.share()?;
        let mid = PamTree::join_budgeted(ll, 6, 6, lr, &mut Some(&mut b))?;
        let top_l = PamTree::from_sorted_budgeted([(-2, -2), (-1, -1)], &mut Some(&mut b))?;
        let top = PamTree::join_budgeted(top_l, 0, 0, mid, &mut Some(&mut b))?;
        c_join.record_tree(
            PamTree::join_budgeted(top, 50, 50, PamTree::new(), &mut Some(&mut b)),
            14,
            &mut b,
        );
        ll_hold.drop_budgeted(&mut b);
        lr_hold.drop_budgeted(&mut b);
        assert_eq!(b.stats().live_nodes, 0);
    }
    c_join.assert_both("unique_prefix_join");
    Ok(())
}

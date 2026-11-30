//! Tests for PAM bulk set/relational ops (`from_sorted`, `union_with`,
//! `intersect_with`, `difference`, `sym_diff`, `join3`, `filter`, `map_values`,
//! `map_reduce`, and `prefix_scan`).

use std::collections::BTreeMap;

use zed_rt::{AugMonoid, Join3Policy, JoinRegion, MinMax, PamError, PamTree, SizeOnly, SumI64};

fn to_vec<K: Copy, V: Copy, M: AugMonoid<K, V>>(t: &PamTree<K, V, M>) -> Vec<(K, V)> {
    t.iter().map(|(&k, &v)| (k, v)).collect()
}

#[test]
fn from_sorted_and_bulk_set_algebra_parity() {
    let empty: PamTree<i64, i64, SumI64> = PamTree::from_sorted(std::iter::empty()).unwrap();
    assert!(empty.is_empty());

    type PairCase = (Vec<(i64, i64)>, Vec<(i64, i64)>);
    // Sweep empty, identical, disjoint, and skewed (|a| >> |b| & |a| << |b|).
    let cases: &[PairCase] = &[
        (vec![], vec![]),
        (vec![], (0..20).map(|i| (i, i * 3)).collect()),
        ((0..20).map(|i| (i, i * 2)).collect(), vec![]),
        (
            (0..30).map(|i| (i, i + 1)).collect(),
            (0..30).map(|i| (i, i + 100)).collect(),
        ),
        (
            (0..40).map(|i| (i * 2, i)).collect(),
            (0..40).map(|i| (i * 2 + 1, i * 10)).collect(),
        ),
        (
            (0..200).map(|i| (i, i)).collect(),
            vec![(5, 50), (50, 500), (150, 1500), (250, 2500)],
        ),
        (
            vec![(5, 50), (50, 500), (150, 1500), (250, 2500)],
            (0..200).map(|i| (i, i)).collect(),
        ),
        (
            (0..90).map(|i| (i * 3, i + 5)).collect(),
            (20..120).map(|i| (i * 2, i * 7)).collect(),
        ),
    ];

    for (av, bv) in cases {
        let a: PamTree<i64, i64, SumI64> = PamTree::from_sorted(av.iter().copied()).unwrap();
        let b: PamTree<i64, i64, SumI64> = PamTree::from_sorted(bv.iter().copied()).unwrap();
        assert_eq!(a.check_invariants(), Ok(()));
        assert_eq!(b.check_invariants(), Ok(()));

        let ma: BTreeMap<i64, i64> = av.iter().copied().collect();
        let mb: BTreeMap<i64, i64> = bv.iter().copied().collect();

        // Union (non-idempotent sum combiner!)
        let u = PamTree::union_with(&a, &b, |_, x, y| x + y).unwrap();
        assert_eq!(u.check_invariants(), Ok(()));
        let mut exp_u = ma.clone();
        for (&k, &v) in &mb {
            *exp_u.entry(k).or_insert(0) += v;
        }
        assert_eq!(to_vec(&u), exp_u.into_iter().collect::<Vec<_>>());

        // Self-union must apply non-idempotent combiner (doubles values!).
        let u_self = PamTree::union_with(&a, &a, |_, x, y| x + y).unwrap();
        assert_eq!(u_self.summary(), a.summary() * 2);

        // Heterogeneous intersect_with -> (i64, i64) with SizeOnly
        let inter: PamTree<i64, (i64, i64), SizeOnly> =
            PamTree::intersect_with(&a, &b, |_, x, y| (*x, *y)).unwrap();
        assert_eq!(inter.check_invariants(), Ok(()));
        let exp_inter: Vec<(i64, (i64, i64))> = ma
            .iter()
            .filter_map(|(&k, &va)| mb.get(&k).map(|&vb| (k, (va, vb))))
            .collect();
        assert_eq!(to_vec(&inter), exp_inter);

        // Difference a \ b
        let diff = PamTree::difference(&a, &b).unwrap();
        assert_eq!(diff.check_invariants(), Ok(()));
        let exp_diff: Vec<(i64, i64)> = ma
            .iter()
            .filter(|(k, _)| !mb.contains_key(k))
            .map(|(&k, &v)| (k, v))
            .collect();
        assert_eq!(to_vec(&diff), exp_diff);

        // Symmetric difference a Δ b (and a Δ a == empty)
        let sym = PamTree::sym_diff(&a, &b).unwrap();
        assert_eq!(sym.check_invariants(), Ok(()));
        let mut exp_sym = BTreeMap::new();
        for (&k, &v) in &ma {
            if !mb.contains_key(&k) {
                exp_sym.insert(k, v);
            }
        }
        for (&k, &v) in &mb {
            if !ma.contains_key(&k) {
                exp_sym.insert(k, v);
            }
        }
        assert_eq!(to_vec(&sym), exp_sym.into_iter().collect::<Vec<_>>());
        let sym_self = PamTree::sym_diff(&a, &a).unwrap();
        assert!(sym_self.is_empty());
    }
}

#[test]
fn join3_covers_all_named_relational_policies() {
    let a: PamTree<i64, i64, SumI64> =
        PamTree::from_sorted([(1, 10), (2, 20), (3, 30), (5, 50)]).unwrap();
    let b: PamTree<i64, i64, SumI64> =
        PamTree::from_sorted([(2, 200), (3, 300), (4, 400), (6, 600), (7, 700), (8, 800)]).unwrap();
    let b_same_keys: PamTree<i64, i64, SumI64> =
        PamTree::from_sorted([(1, 100), (2, 200), (3, 300), (5, 500)]).unwrap();
    let b_disjoint: PamTree<i64, i64, SumI64> = PamTree::from_sorted([(4, 400), (6, 600)]).unwrap();

    let inner: PamTree<i64, (i64, i64), SizeOnly> = PamTree::join3(
        &a,
        &b,
        Join3Policy::inner_join(),
        |_, _| (0, 0),
        |_, x, y| (*x, *y),
        |_, _| (0, 0),
    )
    .unwrap();
    assert_eq!(to_vec(&inner), vec![(2, (20, 200)), (3, (30, 300))]);

    let lj: PamTree<i64, (i64, Option<i64>), SizeOnly> = PamTree::join3(
        &a,
        &b,
        Join3Policy::left_join(),
        |_, x| (*x, None),
        |_, x, y| (*x, Some(*y)),
        |_, _| (0, None),
    )
    .unwrap();
    assert_eq!(
        to_vec(&lj),
        vec![
            (1, (10, None)),
            (2, (20, Some(200))),
            (3, (30, Some(300))),
            (5, (50, None)),
        ]
    );

    let rj: PamTree<i64, (Option<i64>, i64), SizeOnly> = PamTree::join3(
        &a,
        &b,
        Join3Policy::right_join(),
        |_, _| (None, 0),
        |_, x, y| (Some(*x), *y),
        |_, y| (None, *y),
    )
    .unwrap();
    assert_eq!(rj.len(), 6);
    assert_eq!(rj.lookup(&2), Some(&(Some(20), 200)));
    assert_eq!(rj.lookup(&8), Some(&(None, 800)));

    let oj: PamTree<i64, i64, SumI64> = PamTree::join3(
        &a,
        &b,
        Join3Policy::outer_join(),
        |_, x| *x,
        |_, x, y| x + y,
        |_, y| *y,
    )
    .unwrap();
    assert_eq!(oj.len(), 8);
    assert_eq!(oj.summary(), a.summary() + b.summary());

    let laj: PamTree<i64, i64, SizeOnly> = PamTree::join3(
        &a,
        &b,
        Join3Policy::left_anti_join(),
        |_, x| *x,
        |_, _, _| 0,
        |_, _| 0,
    )
    .unwrap();
    assert_eq!(to_vec(&laj), vec![(1, 10), (5, 50)]);

    let raj: PamTree<i64, i64, SizeOnly> = PamTree::join3(
        &a,
        &b,
        Join3Policy::right_anti_join(),
        |_, _| 0,
        |_, _, _| 0,
        |_, y| *y,
    )
    .unwrap();
    assert_eq!(to_vec(&raj), vec![(4, 400), (6, 600), (7, 700), (8, 800)]);

    let sd: PamTree<i64, i64, SizeOnly> = PamTree::join3(
        &a,
        &b,
        Join3Policy::symmetric_diff(),
        |_, x| *x,
        |_, _, _| 0,
        |_, y| -*y,
    )
    .unwrap();
    assert_eq!(
        to_vec(&sd),
        vec![(1, 10), (4, -400), (5, 50), (6, -600), (7, -700), (8, -800)]
    );

    let zipped: PamTree<i64, (i64, i64), SizeOnly> = PamTree::join3(
        &a,
        &b_same_keys,
        Join3Policy::zip(),
        |_, _| (0, 0),
        |_, x, y| (*x, *y),
        |_, _| (0, 0),
    )
    .unwrap();
    assert_eq!(zipped.len(), 4);

    let err_left: Result<PamTree<i64, i64, SizeOnly>, _> = PamTree::join3(
        &a,
        &PamTree::<i64, i64, SumI64>::new(),
        Join3Policy::zip(),
        |_, x| *x,
        |_, x, y| x + y,
        |_, y| *y,
    );
    assert_eq!(
        err_left.err(),
        Some(PamError::RegionNotEmpty {
            region: JoinRegion::LeftOnly
        })
    );
    let err_right: Result<PamTree<i64, i64, SizeOnly>, _> = PamTree::join3(
        &PamTree::<i64, i64, SumI64>::new(),
        &b,
        Join3Policy::zip(),
        |_, x| *x,
        |_, x, y| x + y,
        |_, y| *y,
    );
    assert_eq!(
        err_right.err(),
        Some(PamError::RegionNotEmpty {
            region: JoinRegion::RightOnly
        })
    );

    let disj: PamTree<i64, i64, SumI64> = PamTree::join3(
        &a,
        &b_disjoint,
        Join3Policy::disjoint_union(),
        |_, x| *x,
        |_, x, y| x + y,
        |_, y| *y,
    )
    .unwrap();
    assert_eq!(disj.len(), 6);
    assert_eq!(disj.summary(), a.summary() + b_disjoint.summary());

    for (lhs, rhs) in [(&a, &b), (&b, &a)] {
        let err_both: Result<PamTree<i64, i64, SizeOnly>, _> = PamTree::join3(
            lhs,
            rhs,
            Join3Policy::disjoint_union(),
            |_, x| *x,
            |_, x, y| x + y,
            |_, y| *y,
        );
        assert_eq!(
            err_both.err(),
            Some(PamError::RegionNotEmpty {
                region: JoinRegion::Both
            })
        );
    }

    let empty_a: PamTree<i64, i64, SizeOnly> = PamTree::new();
    let empty_j: PamTree<i64, i64, SizeOnly> = PamTree::join3(
        &empty_a,
        &empty_a,
        Join3Policy::outer_join(),
        |_, x| *x,
        |_, x, y| x + y,
        |_, y| *y,
    )
    .unwrap();
    assert!(empty_j.is_empty());
}

#[test]
fn filter_map_values_map_reduce_and_prefix_scan_parity() {
    let empty: PamTree<i64, i64, SumI64> = PamTree::new();
    assert!(empty.filter(|_, _| true).unwrap().is_empty());
    assert!(
        empty
            .map_values::<i64, SumI64>(|_, v| *v)
            .unwrap()
            .is_empty()
    );
    assert_eq!(empty.map_reduce(|_, v| *v, 42, |a, b| a + b), 42);
    assert!(
        empty
            .prefix_scan_inclusive::<SizeOnly>()
            .unwrap()
            .is_empty()
    );
    assert!(
        empty
            .prefix_scan_exclusive::<SizeOnly>()
            .unwrap()
            .is_empty()
    );

    let tree: PamTree<i64, i64, SumI64> =
        PamTree::from_sorted((0..120usize).map(|k| (k as i64, (k as i64 % 13) - 6))).unwrap();
    let filtered = tree.filter(|k, v| k % 3 == 0 || *v > 2).unwrap();
    assert_eq!(filtered.check_invariants(), Ok(()));
    let exp_filt: Vec<(i64, i64)> = (0..120i64)
        .map(|k| (k, (k % 13) - 6))
        .filter(|(k, v)| k % 3 == 0 || *v > 2)
        .collect();
    assert_eq!(to_vec(&filtered), exp_filt);

    let mapped: PamTree<i64, i64, MinMax> = tree.map_values(|k, v| k + v * 2).unwrap();
    assert_eq!(mapped.check_invariants(), Ok(()));
    let reduced = mapped.map_reduce(|_, &v| i128::from(v), 0i128, |a, b| a + b);
    let brute_reduced: i128 = (0..120i64)
        .map(|k| i128::from(k + ((k % 13) - 6) * 2))
        .sum();
    assert_eq!(reduced, brute_reduced);
    assert_eq!(
        mapped.summary(),
        Some((
            mapped.iter().map(|(_, &v)| v).min().unwrap(),
            mapped.iter().map(|(_, &v)| v).max().unwrap()
        ))
    );

    let incl: PamTree<i64, i128, SizeOnly> = tree.prefix_scan_inclusive().unwrap();
    let excl: PamTree<i64, i128, SizeOnly> = tree.prefix_scan_exclusive().unwrap();
    assert_eq!(incl.check_invariants(), Ok(()));
    assert_eq!(excl.check_invariants(), Ok(()));
    let mut running = 0i128;
    for (k, v) in tree.iter() {
        assert_eq!(excl.lookup(k), Some(&running));
        running += i128::from(*v);
        assert_eq!(incl.lookup(k), Some(&running));
    }
}

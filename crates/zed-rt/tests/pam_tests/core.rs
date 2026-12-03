//! Exhaustive unit tests for core PAM (`PamTree`) primitives, `WB(3, 2)` balance
//! invariants, Perceus `rc == 1` in-place reuse, persistence, `WordOrder`,
//! non-commutative `range_summary`/`prefix_summary`, and OOM leak-freedom.

use std::collections::BTreeMap;

use zed_rt::{
    AsF64, AsI64, AugMonoid, CheckedExactF64Sum, CheckedSumI64, ExactF64Sum, MinMax,
    NumericWordError, PairMonoid, PamBudget, PamError, PamTree, RtHeap, SumI64, TryAsF64, TryAsI64,
    Word, WordOrder, is_wb_balanced,
};

/// Non-commutative associative monoid over affine maps `f(x) = a * x + b`
/// (`combine(f, g) = g ∘ f`, i.e., apply left then right).
#[derive(Clone, Copy, Debug)]
struct AffineMonoid;

impl AugMonoid<i64, (i64, i64)> for AffineMonoid {
    type Summary = (i64, i64);

    fn identity() -> (i64, i64) {
        (1, 0)
    }

    fn from_entry(_key: &i64, val: &(i64, i64)) -> (i64, i64) {
        *val
    }

    fn combine(left: &(i64, i64), right: &(i64, i64)) -> (i64, i64) {
        // g(f(x)) = r.0 * (l.0 * x + l.1) + r.1
        (
            right.0.wrapping_mul(left.0),
            right.0.wrapping_mul(left.1).wrapping_add(right.1),
        )
    }
}

fn check_matches_btree<M>(tree: &PamTree<i64, i64, M>, expected: &BTreeMap<i64, i64>)
where
    M: AugMonoid<i64, i64>,
    M::Summary: PartialEq + std::fmt::Debug,
{
    assert_eq!(tree.check_invariants(), Ok(()));
    assert_eq!(tree.len(), expected.len() as u64);
    assert_eq!(tree.is_empty(), expected.is_empty());
    let actual: Vec<(i64, i64)> = tree.iter().map(|(&k, &v)| (k, v)).collect();
    let exp_vec: Vec<(i64, i64)> = expected.iter().map(|(&k, &v)| (k, v)).collect();
    assert_eq!(actual, exp_vec);
}

#[test]
fn empty_singleton_and_basic_queries() {
    let empty: PamTree<i64, i64, SumI64> = PamTree::default();
    assert!(empty.is_empty());
    assert_eq!(empty.len(), 0);
    assert_eq!(empty.root_refcount(), 0);
    assert!(empty.is_unique());
    assert_eq!(empty.summary(), 0);
    assert_eq!(empty.lookup(&42), None);
    assert_eq!(empty.rank(&42), 0);
    assert_eq!(empty.range_summary(&0, &10), 0);
    assert_eq!(empty.prefix_summary(&10), 0);
    assert_eq!(empty.nth(0), Err(PamError::OutOfBounds { rank: 0, len: 0 }));
    assert_eq!(empty.check_invariants(), Ok(()));
    let (empty_after, removed) = empty.remove(&1).unwrap();
    assert!(empty_after.is_empty());
    assert_eq!(removed, None);

    let single: PamTree<i64, i64, SumI64> = PamTree::singleton(10, 77).unwrap();
    assert_eq!(single.len(), 1);
    assert_eq!(single.root_refcount(), 1);
    assert!(single.is_unique());
    assert_eq!(single.summary(), 77);
    assert_eq!(single.lookup(&10), Some(&77));
    assert_eq!(single.lookup(&9), None);
    assert_eq!(single.nth(0), Ok((&10, &77)));
    assert_eq!(
        single.nth(1),
        Err(PamError::OutOfBounds { rank: 1, len: 1 })
    );
    assert_eq!(single.rank(&9), 0);
    assert_eq!(single.rank(&10), 0);
    assert_eq!(single.rank(&11), 1);
    assert_eq!(single.check_invariants(), Ok(()));
    assert!(is_wb_balanced(0, 0));
    assert!(is_wb_balanced(2, 0));
    assert!(!is_wb_balanced(3, 0));
}

#[test]
fn insert_update_remove_wb_invariants_all_orders() {
    // Ascending, descending, and PRNG mixed insert/update/remove checking WB(3, 2) at every step.
    let mut tree: PamTree<i64, i64, PairMonoid<SumI64, MinMax>> = PamTree::new();
    let mut ref_map = BTreeMap::new();
    for k in 0..160i64 {
        let v = k * 3 - 50;
        tree = tree.insert(k, v).unwrap();
        ref_map.insert(k, v);
        assert_eq!(tree.check_invariants(), Ok(()));
    }
    check_matches_btree(&tree, &ref_map);

    // Descending inserts below 0
    for k in (-120..0i64).rev() {
        let v = k * -2 + 7;
        tree = tree.insert(k, v).unwrap();
        ref_map.insert(k, v);
        assert_eq!(tree.check_invariants(), Ok(()));
    }
    check_matches_btree(&tree, &ref_map);

    // Pseudo-random updates & removals including absent keys and 2-child nodes.
    let mut seed = 0x1234_5678_9abc_def0u64;
    for step in 0..400 {
        seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
        let k = ((seed >> 20) % 320) as i64 - 140;
        if step % 3 == 0 {
            let v = (step as i64) * 11 - 999;
            tree = tree.insert(k, v).unwrap();
            ref_map.insert(k, v);
        } else {
            let (next, got) = tree.remove(&k).unwrap();
            tree = next;
            let exp = ref_map.remove(&k);
            assert_eq!(got, exp);
        }
        assert_eq!(tree.check_invariants(), Ok(()));
    }
    check_matches_btree(&tree, &ref_map);

    // Verify nth and rank across every entry and gap.
    for (idx, (&k, &v)) in ref_map.iter().enumerate() {
        assert_eq!(tree.nth(idx as u64), Ok((&k, &v)));
        assert_eq!(tree.rank(&k), idx as u64);
        assert_eq!(tree.lookup(&k), Some(&v));
    }
    assert_eq!(tree.rank(&10_000), ref_map.len() as u64);

    // Drain remaining keys completely to empty.
    let keys: Vec<i64> = ref_map.keys().copied().collect();
    for k in keys {
        let (next, got) = tree.remove(&k).unwrap();
        tree = next;
        assert_eq!(got, ref_map.remove(&k));
        assert_eq!(tree.check_invariants(), Ok(()));
    }
    assert!(tree.is_empty());
}

#[test]
fn perceus_unique_reuse_and_shared_persistence() {
    let mut budget = PamBudget::new();
    let mut tree: PamTree<i64, i64, SumI64> = PamTree::new();
    for k in 0..128i64 {
        tree = tree.insert_budgeted(k, k * 10, &mut budget).unwrap();
    }
    assert_eq!(budget.stats().live_nodes, 128);
    assert_eq!(tree.summary(), (0..128i128).map(|k| k * 10).sum());

    // Updating all 128 existing keys on a uniquely owned tree performs ZERO allocations.
    let allocs_before = budget.stats().total_allocs;
    let reuses_before = budget.stats().total_reuses;
    for k in 0..128i64 {
        tree = tree.insert_budgeted(k, k * 20 + 1, &mut budget).unwrap();
    }
    assert_eq!(budget.stats().total_allocs, allocs_before);
    assert!(budget.stats().total_reuses > reuses_before);
    assert_eq!(tree.check_invariants(), Ok(()));
    assert_eq!(tree.summary(), (0..128i128).map(|k| k * 20 + 1).sum());

    // Unique removals (including 2-child nodes!) perform ZERO allocations.
    let allocs_before_rem = budget.stats().total_allocs;
    for k in (0..128i64).step_by(2) {
        let (next, removed) = tree.remove_budgeted(&k, &mut budget).unwrap();
        tree = next;
        assert_eq!(removed, Some(k * 20 + 1));
        assert_eq!(tree.check_invariants(), Ok(()));
    }
    assert_eq!(budget.stats().total_allocs, allocs_before_rem);
    assert_eq!(tree.len(), 64);

    // Share snapshot (`rc == 2`), mutate one copy, verify original is untouched!
    let snap = tree.share().unwrap();
    assert_eq!(snap.root_refcount(), 2);
    assert!(!snap.is_unique());
    let snap_entries: Vec<(i64, i64)> = snap.iter().map(|(&k, &v)| (k, v)).collect();
    let snap_sum = snap.summary();

    let mut mutated = tree;
    for k in 0..64i64 {
        mutated = mutated.insert_budgeted(k, -k, &mut budget).unwrap();
    }
    for k in (1..128i64).step_by(4) {
        let (next, _) = mutated.remove_budgeted(&k, &mut budget).unwrap();
        mutated = next;
    }
    assert_eq!(mutated.check_invariants(), Ok(()));
    assert_eq!(snap.check_invariants(), Ok(()));
    assert_eq!(
        snap.iter().map(|(&k, &v)| (k, v)).collect::<Vec<_>>(),
        snap_entries
    );
    assert_eq!(snap.summary(), snap_sum);

    mutated.drop_budgeted(&mut budget);
    snap.drop_budgeted(&mut budget);
    assert_eq!(budget.stats().live_nodes, 0);
    assert_eq!(budget.stats().live_bytes, 0);
    assert!(budget.stats().peak_live_bytes > 0);
}

#[test]
fn join_join2_and_split_unique_and_shared() {
    let mut budget = PamBudget::new();
    // Skewed left-heavy and right-heavy joins (both unique and shared)
    for (left_n, right_n) in [
        (0, 0),
        (0, 25),
        (25, 0),
        (120, 1),
        (1, 120),
        (80, 7),
        (7, 80),
    ] {
        let left: PamTree<i64, i64, SumI64> = PamTree::from_sorted_budgeted(
            (0..left_n as usize).map(|k| (k as i64, k as i64)),
            &mut Some(&mut budget),
        )
        .unwrap();
        let right: PamTree<i64, i64, SumI64> = PamTree::from_sorted_budgeted(
            (0..right_n as usize).map(|i| {
                let k = left_n + 1 + i as i64;
                (k, k)
            }),
            &mut Some(&mut budget),
        )
        .unwrap();
        let left_snap = left.share().unwrap();
        let right_snap = right.share().unwrap();

        let joined_shared =
            PamTree::join_budgeted(left, left_n, left_n, right, &mut Some(&mut budget)).unwrap();
        assert_eq!(joined_shared.check_invariants(), Ok(()));
        assert_eq!(joined_shared.len(), (left_n + 1 + right_n) as u64);

        // Unique join (only snap holds the trees now -> rc == 1)
        let joined_unique = PamTree::join_budgeted(
            left_snap,
            left_n,
            left_n,
            right_snap,
            &mut Some(&mut budget),
        )
        .unwrap();
        assert_eq!(joined_unique.check_invariants(), Ok(()));
        assert_eq!(joined_unique.summary(), joined_shared.summary());

        // Split both shared and unique trees at multiple pivots.
        let shared_copy = joined_shared.share().unwrap();
        for pivot in [
            -5,
            0,
            left_n / 2,
            left_n,
            left_n + right_n,
            left_n + right_n + 5,
        ] {
            let (sl, sv, sr) = shared_copy
                .share()
                .unwrap()
                .split_by_budgeted(&zed_rt::StdOrd, &pivot, &mut Some(&mut budget))
                .unwrap();
            assert_eq!(sl.check_invariants(), Ok(()));
            assert_eq!(sr.check_invariants(), Ok(()));
            let merged = match sv {
                Some(v) => {
                    PamTree::join_budgeted(sl, pivot, v, sr, &mut Some(&mut budget)).unwrap()
                }
                None => PamTree::join2_budgeted(sl, sr, &mut Some(&mut budget)).unwrap(),
            };
            assert_eq!(merged.check_invariants(), Ok(()));
            assert_eq!(merged.len(), joined_shared.len());
            assert_eq!(merged.summary(), joined_shared.summary());
            merged.drop_budgeted(&mut budget);
        }

        // Owned unique split + join2 round-trip
        let (ul, uv, ur) = joined_unique
            .split_by_budgeted(&zed_rt::StdOrd, &left_n, &mut Some(&mut budget))
            .unwrap();
        assert_eq!(uv, Some(left_n));
        let j2 = PamTree::join2_budgeted(ul, ur, &mut Some(&mut budget)).unwrap();
        assert_eq!(j2.check_invariants(), Ok(()));
        assert_eq!(j2.len(), (left_n + right_n) as u64);
        j2.drop_budgeted(&mut budget);
        shared_copy.drop_budgeted(&mut budget);
        joined_shared.drop_budgeted(&mut budget);
    }
    assert_eq!(budget.stats().live_nodes, 0);
    assert_eq!(budget.stats().live_bytes, 0);
}

#[test]
fn range_and_noncommutative_summary_parity() {
    // Non-commutative AffineMonoid verifies exact left-to-right range & prefix summary!
    let entries: Vec<(i64, (i64, i64))> = (0..40i64)
        .map(|i| (i * 3, ((i % 5) + 1, (i % 7) - 3)))
        .collect();
    let mut tree: PamTree<i64, (i64, i64), AffineMonoid> = PamTree::new();
    // Insert in scrambled order so WB shape is non-trivial.
    for step in 0..entries.len() {
        let idx = (step * 17) % entries.len();
        let (k, v) = entries[idx];
        tree = tree.insert(k, v).unwrap();
    }
    assert_eq!(tree.check_invariants(), Ok(()));

    // Empty / inverted range
    assert_eq!(tree.range(&50, &10).unwrap().len(), 0);
    assert_eq!(tree.range_summary(&50, &10), AffineMonoid::identity());

    for lo in (-3..=120i64).step_by(7) {
        let mut brute_pref = AffineMonoid::identity();
        for &(k, v) in &entries {
            if k <= lo {
                brute_pref = AffineMonoid::combine(&brute_pref, &v);
            }
        }
        assert_eq!(tree.prefix_summary(&lo), brute_pref);

        for hi in (lo..=120i64).step_by(11) {
            let mut brute = AffineMonoid::identity();
            let mut brute_entries = Vec::new();
            for &(k, v) in &entries {
                if k >= lo && k <= hi {
                    brute = AffineMonoid::combine(&brute, &v);
                    brute_entries.push((k, v));
                }
            }
            assert_eq!(tree.range_summary(&lo, &hi), brute);
            let sub = tree.range(&lo, &hi).unwrap();
            assert_eq!(sub.check_invariants(), Ok(()));
            let sub_vec: Vec<(i64, (i64, i64))> = sub.iter().map(|(&k, &v)| (k, v)).collect();
            assert_eq!(sub_vec, brute_entries);
            assert_eq!(sub.summary(), brute);
        }
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn word_order_canonical_zed_keys_and_error_propagation() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let s_alpha = heap.alloc_rope_str("alpha").unwrap();
        let s_beta = heap.alloc_rope_str("beta").unwrap();
        let big_pos = heap.alloc_bigint(1, &[0, 1]).unwrap();
        let tup = heap.alloc_tuple(&[Word::int(1), Word::int(2)]).unwrap();
        let ord = WordOrder::new(&heap);

        let keys = [
            Word::unit(),
            Word::bool(false),
            Word::bool(true),
            Word::int(-10),
            Word::int(42),
            big_pos,
            Word::f64(-0.0),
            Word::f64(0.0),
            Word::f64(1.5),
            Word::f64(f64::NAN),
            Word::atom(3),
            s_alpha,
            s_beta,
            tup,
        ];

        let mut tree: PamTree<Word, Word, CheckedSumI64> = PamTree::new();
        assert_eq!(tree.summary(), Ok(0));
        for (idx, &k) in keys.iter().enumerate().rev() {
            tree = tree.insert_by(&ord, k, Word::int(idx as i64 + 1)).unwrap();
        }
        assert_eq!(tree.check_invariants_by(&ord), Ok(()));
        assert_eq!(tree.len(), keys.len() as u64);
        assert_eq!(tree.summary(), Ok((1..=keys.len() as i128).sum()));
        assert_eq!(
            tree.lookup_by(&ord, &s_alpha).unwrap(),
            Some(&Word::int(12))
        );
        assert_eq!(tree.rank_by(&ord, &big_pos).unwrap(), 5);
        assert_eq!(
            tree.range_summary_by(&ord, &Word::int(-10), &big_pos)
                .unwrap(),
            Ok(4 + 5 + 6)
        );
        assert_eq!(
            tree.prefix_summary_by(&ord, &Word::bool(true)).unwrap(),
            Ok(1 + 2 + 3)
        );
        let sub = tree.range_by(&ord, &Word::int(-10), &s_alpha).unwrap();
        assert_eq!(sub.len(), 9);
        assert_eq!(sub.check_invariants_by(&ord), Ok(()));

        // CheckedSumI64 rejects non-integer Word values deterministically (leftmost error wins).
        let bad_int = tree
            .share()
            .unwrap()
            .insert_by(&ord, Word::atom(99), Word::unit())
            .unwrap()
            .insert_by(&ord, Word::atom(100), Word::bool(true))
            .unwrap();
        let int_err = bad_int
            .summary()
            .expect_err("non-integer Word must not coerce to 0");
        assert_eq!(
            int_err,
            NumericWordError {
                expected: "int",
                actual_tag: Word::unit().tag(),
            }
        );
        assert!(int_err.to_string().contains("int"));
        assert_eq!(
            bad_int
                .range_summary_by(&ord, &Word::int(-10), &big_pos)
                .unwrap(),
            Ok(4 + 5 + 6)
        );
        drop(bad_int);

        // Verify typed AsI64 / AsF64 and fallible TryAsI64 / TryAsF64 conversions.
        assert_eq!(7i32.as_i64(), 7);
        assert_eq!(7i32.try_as_i64(), Ok(7));
        assert_eq!(9i64.try_as_i64(), Ok(9));
        assert_eq!(Word::int(9).try_as_i64(), Ok(9));
        assert!(Word::unit().try_as_i64().is_err());
        assert!(Word::f64(1.0).try_as_i64().is_err());
        assert_eq!(2.5f64.as_f64_val().to_bits(), 2.5f64.to_bits());
        assert_eq!(2.5f64.try_as_f64().unwrap().to_bits(), 2.5f64.to_bits());
        assert_eq!(
            Word::f64(2.5).try_as_f64().unwrap().to_bits(),
            2.5f64.to_bits()
        );
        assert!(Word::unit().try_as_f64().is_err());
        assert!(Word::int(1).try_as_f64().is_err());

        // CheckedExactF64Sum over Word values accepts f64 Words and rejects non-f64 Words.
        let mut ftree: PamTree<Word, Word, CheckedExactF64Sum> = PamTree::new();
        assert_eq!(
            ftree.summary().unwrap().to_f64().to_bits(),
            (-0.0f64).to_bits()
        );
        ftree = ftree.insert_by(&ord, s_alpha, Word::f64(1.25)).unwrap();
        ftree = ftree.insert_by(&ord, s_beta, Word::f64(2.75)).unwrap();
        assert_eq!(ftree.summary().unwrap().to_f64(), 4.0);
        let bad_f64 = ftree
            .share()
            .unwrap()
            .insert_by(&ord, Word::atom(99), Word::unit())
            .unwrap()
            .insert_by(&ord, Word::atom(100), Word::bool(false))
            .unwrap();
        let f64_err = bad_f64
            .summary()
            .expect_err("non-f64 Word must not coerce to -0.0");
        assert_eq!(
            f64_err,
            NumericWordError {
                expected: "f64",
                actual_tag: Word::unit().tag(),
            }
        );
        assert!(f64_err.to_string().contains("f64"));
        drop(bad_f64);

        // ExactF64Sum still works directly on typed f64 values.
        let typed_f64: PamTree<i64, f64, ExactF64Sum> =
            PamTree::from_sorted([(1, 1.25), (2, 2.75)]).unwrap();
        assert_eq!(typed_f64.summary().to_f64(), 4.0);

        // Comparator error propagation through `PamOrder` (cleanly without leaks).
        struct FailOn999;
        impl zed_rt::PamOrder<i64> for FailOn999 {
            fn cmp_keys(&self, a: &i64, b: &i64) -> Result<std::cmp::Ordering, PamError> {
                if *a == 999 || *b == 999 {
                    return Err(PamError::KeyCompare(zed_rt::RtError::NotHeapPtr { tag: 0 }));
                }
                Ok(a.cmp(b))
            }
        }
        let small: PamTree<i64, i64, SumI64> = PamTree::from_sorted([(1, 10), (2, 20)]).unwrap();
        assert!(matches!(
            small.lookup_by(&FailOn999, &999),
            Err(PamError::KeyCompare(_))
        ));
        assert!(matches!(
            small.share().unwrap().insert_by(&FailOn999, 999, 1),
            Err(PamError::KeyCompare(_))
        ));
        assert!(matches!(
            small.share().unwrap().remove_by(&FailOn999, &999),
            Err(PamError::KeyCompare(_))
        ));
        assert!(matches!(
            small.share().unwrap().split_by(&FailOn999, &999),
            Err(PamError::KeyCompare(_))
        ));
        let (tree_after_rem, removed) = tree.remove_by(&ord, &s_alpha).unwrap();
        assert_eq!(removed, Some(Word::int(12)));
        assert_eq!(tree_after_rem.len(), keys.len() as u64 - 1);
        drop(tree_after_rem);
        drop(sub);
        drop(ftree);
        for w in [s_alpha, s_beta, big_pos, tup] {
            heap.dec_rc(w).unwrap();
        }
        assert_eq!(heap.live_objects(), 0);
    }
}

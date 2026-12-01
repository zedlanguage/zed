//! Targeted edge-case, comparator-error, OOM-rollback, and unwind-safety tests
//! covering every error and cleanup path across `seq*.rs`.

use std::cmp::Ordering;
use std::ops::Bound;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicUsize, Ordering as AtomicOrd};

use zed_rt::{
    AugMonoid, OrderTag, PamBudget, PamError, PamOrder, RtError, Seq, SeqError, SortStrategy,
    StdOrd, SumI64,
};

struct FailAtVal(i64);

impl PamOrder<i64> for FailAtVal {
    fn cmp_keys(&self, a: &i64, b: &i64) -> Result<Ordering, PamError> {
        if *a == self.0 || *b == self.0 {
            return Err(PamError::KeyCompare(RtError::NotHeapPtr { tag: 0 }));
        }
        Ok(a.cmp(b))
    }
}

struct PanicOnClone {
    id: i64,
    remaining: &'static AtomicUsize,
}

impl Clone for PanicOnClone {
    fn clone(&self) -> Self {
        let prev = self.remaining.fetch_sub(1, AtomicOrd::SeqCst);
        assert!(prev > 0, "simulated Clone panic");
        Self {
            id: self.id,
            remaining: self.remaining,
        }
    }
}

#[test]
fn seq_ops_filter_non_element_order_and_oom_paths() {
    let mut budget = PamBudget::new();
    // Unbudgeted filter
    let base: Seq<i64> =
        Seq::from_vec_checked(vec![1, 2, 3, 4, 5], OrderTag::StrictlyAscending).unwrap();
    let odds = base.filter(|v| v % 2 == 1).unwrap();
    assert_eq!(odds.to_vec(), vec![1, 3, 5]);
    assert_eq!(odds.order(), OrderTag::StrictlyAscending);

    // push_front_by_budgeted on empty preserves order tag
    let empty_asc: Seq<i64> = Seq::new_with_order(OrderTag::StrictlyAscending);
    let one = empty_asc
        .push_front_by_budgeted(10, &StdOrd, &mut Some(&mut budget))
        .unwrap();
    assert_eq!(one.order(), OrderTag::StrictlyAscending);
    one.drop_budgeted(&mut budget);

    // push_back_by_budgeted / push_front_by_budgeted on non-element-ordered -> Unordered
    let unord = Seq::<i64>::from_vec_budgeted(vec![5, 2], &mut Some(&mut budget)).unwrap();
    let pb = unord
        .push_back_by_budgeted(9, &StdOrd, &mut Some(&mut budget))
        .unwrap();
    assert_eq!(pb.order(), OrderTag::Unordered);
    let pf = pb
        .push_front_by_budgeted(1, &StdOrd, &mut Some(&mut budget))
        .unwrap();
    assert_eq!(pf.order(), OrderTag::Unordered);
    assert_eq!(pf.to_vec(), vec![1, 5, 2, 9]);

    // concat_checked_by_budgeted when one side is non-element-ordered -> Unordered
    let asc = Seq::<i64>::from_vec_checked_by_budgeted(
        vec![10, 20],
        OrderTag::StrictlyAscending,
        &StdOrd,
        &mut Some(&mut budget),
    )
    .unwrap();
    let cat = Seq::concat_checked_by_budgeted(pf, asc, &StdOrd, &mut Some(&mut budget)).unwrap();
    assert_eq!(cat.order(), OrderTag::Unordered);
    assert_eq!(cat.to_vec(), vec![1, 5, 2, 9, 10, 20]);
    cat.drop_budgeted(&mut budget);
    assert_eq!(budget.stats().live_nodes, 0);

    // OOM on push_back_budgeted, push_front_budgeted, concat_budgeted, filter_budgeted
    for cap in 0..=16u64 {
        let mut b = PamBudget::with_limit(cap * 96);
        let Ok(s) = Seq::<i64>::from_vec_budgeted(vec![1, 2, 3, 4], &mut Some(&mut b)) else {
            assert_eq!(b.stats().live_nodes, 0);
            continue;
        };
        if let Ok(f) = s.filter_budgeted(|v| v % 2 == 0, &mut Some(&mut b)) {
            f.drop_budgeted(&mut b);
        }
        if let Ok(a) = s.share().unwrap().push_back_budgeted(5, &mut Some(&mut b)) {
            a.drop_budgeted(&mut b);
        }
        if let Ok(a) = s.share().unwrap().push_front_budgeted(0, &mut Some(&mut b)) {
            a.drop_budgeted(&mut b);
        }
        if let Ok(c) =
            Seq::concat_budgeted(s.share().unwrap(), s.share().unwrap(), &mut Some(&mut b))
        {
            c.drop_budgeted(&mut b);
        }
        s.drop_budgeted(&mut b);
        assert_eq!(b.stats().live_nodes, 0);
    }
}

#[test]
fn seq_bounds_owned_success_and_comparator_errors() {
    let mut budget = PamBudget::new();
    let asc: Seq<i64, SumI64> = Seq::from_vec_checked_by_budgeted(
        vec![10, 20, 30, 40, 50],
        OrderTag::StrictlyAscending,
        &StdOrd,
        &mut Some(&mut budget),
    )
    .unwrap();
    // Successful owned into_slice_by_bounds_by_budgeted
    let owned_sl = asc
        .share()
        .unwrap()
        .into_slice_by_bounds_by_budgeted(
            &StdOrd,
            Bound::Included(&20),
            Bound::Excluded(&50),
            &mut Some(&mut budget),
        )
        .unwrap();
    assert_eq!(owned_sl.to_vec(), vec![20, 30, 40]);
    owned_sl.drop_budgeted(&mut budget);

    // Comparator errors in lower_bound_by, upper_bound_by, slice_by_bounds_by (asc & desc)
    let bad_ord = FailAtVal(30);
    assert!(asc.lower_bound_by(&bad_ord, &30).is_err());
    assert!(asc.upper_bound_by(&bad_ord, &30).is_err());
    assert!(
        asc.slice_by_bounds_by(&bad_ord, Bound::Included(&30), Bound::Unbounded)
            .is_err()
    );
    assert!(
        asc.slice_by_bounds_by(&bad_ord, Bound::Unbounded, Bound::Included(&30))
            .is_err()
    );

    let desc = asc
        .share()
        .unwrap()
        .reverse_budgeted(&mut Some(&mut budget))
        .unwrap();
    assert!(desc.lower_bound_by(&bad_ord, &30).is_err());
    assert!(desc.upper_bound_by(&bad_ord, &30).is_err());
    assert!(
        desc.slice_by_bounds_by(&bad_ord, Bound::Unbounded, Bound::Included(&30))
            .is_err()
    );
    assert!(
        desc.slice_by_bounds_by(&bad_ord, Bound::Included(&30), Bound::Unbounded)
            .is_err()
    );

    // Comparator error in owned into_slice_by_key_bounds_budgeted cleans up budget!
    let key_tag = OrderTag::KeyOrdered {
        key_id: 55,
        ascending: true,
        strict: true,
    };
    let keyed = Seq::<i64>::from_vec_with_trusted_order_budgeted(
        vec![1, 2, 3, 4, 5],
        key_tag,
        &mut Some(&mut budget),
    )
    .unwrap();
    let err = keyed.into_slice_by_key_bounds_budgeted(
        55,
        Bound::Included(&3),
        Bound::Included(&4),
        |_, _| {
            Err(SeqError::Pam(PamError::KeyCompare(RtError::NotHeapPtr {
                tag: 0,
            })))
        },
        &mut Some(&mut budget),
    );
    assert!(err.is_err());

    desc.drop_budgeted(&mut budget);
    asc.drop_budgeted(&mut budget);
    assert_eq!(budget.stats().live_nodes, 0);
}

#[test]
fn seq_slice_unique_exact_cuts_and_owned_oom_rollback() {
    // Exhaustive unique cuts across size 15 hit `rem == 0` with non-empty right child
    for cut in 0..=16u64 {
        let mut budget = PamBudget::new();
        let seq: Seq<i64, SumI64> =
            Seq::from_vec_budgeted((0..15).collect(), &mut Some(&mut budget)).unwrap();
        let taken = seq.into_take_budgeted(cut, &mut Some(&mut budget)).unwrap();
        let expected: Vec<i64> = (0..(cut.min(15) as i64)).collect();
        assert_eq!(taken.to_vec(), expected);
        assert_eq!(taken.check_invariants(), Ok(()));
        taken.drop_budgeted(&mut budget);
        assert_eq!(budget.stats().live_nodes, 0);

        let seq2: Seq<i64, SumI64> =
            Seq::from_vec_budgeted((0..15).collect(), &mut Some(&mut budget)).unwrap();
        let dropped = seq2
            .into_drop_prefix_budgeted(cut, &mut Some(&mut budget))
            .unwrap();
        let exp_d: Vec<i64> = ((cut.min(15) as i64)..15).collect();
        assert_eq!(dropped.to_vec(), exp_d);
        assert_eq!(dropped.check_invariants(), Ok(()));
        dropped.drop_budgeted(&mut budget);
        assert_eq!(budget.stats().live_nodes, 0);

        let seq3: Seq<i64, SumI64> =
            Seq::from_vec_budgeted((0..15).collect(), &mut Some(&mut budget)).unwrap();
        let (l, r) = seq3
            .into_split_at_budgeted(cut, &mut Some(&mut budget))
            .unwrap();
        assert_eq!(l.to_vec(), expected);
        assert_eq!(r.to_vec(), exp_d);
        l.drop_budgeted(&mut budget);
        r.drop_budgeted(&mut budget);
        assert_eq!(budget.stats().live_nodes, 0);
    }

    // Tight OOM rollback on owned unique split/take/drop/chunk_by (hits RankSplitGuard & ChunkSplitGuard Drop!)
    let vals: Vec<i64> = (0..64).collect();
    for cap in 0..=85u64 {
        let mut b = PamBudget::with_limit(cap * 96);
        if let Ok(s) = Seq::<i64, SumI64>::from_vec_budgeted(vals.clone(), &mut Some(&mut b)) {
            if let Ok((l, r)) = s.into_split_at_budgeted(19, &mut Some(&mut b)) {
                l.drop_budgeted(&mut b);
                r.drop_budgeted(&mut b);
            }
            assert_eq!(b.stats().live_nodes, 0);
        }
        let mut b2 = PamBudget::with_limit(cap * 96);
        if let Ok(s) = Seq::<i64, SumI64>::from_vec_budgeted(vals.clone(), &mut Some(&mut b2)) {
            if let Ok(chunks) = s.into_chunk_by_budgeted(|v| v / 2, &mut Some(&mut b2)) {
                for c in chunks {
                    c.drop_budgeted(&mut b2);
                }
            }
            assert_eq!(b2.stats().live_nodes, 0);
        }
    }
}

#[test]
fn seq_sort_all_strategies_errors_and_unwind_safety() {
    let mut budget = PamBudget::new();

    // 1. sort_by_key_report ReverseStrict (0 allocations, 0 key_fn calls!)
    let strict_key_desc: Seq<i64> = Seq::from_vec_with_trusted_order_budgeted(
        vec![50, 40, 30, 20, 10],
        OrderTag::KeyOrdered {
            key_id: 33,
            ascending: false,
            strict: true,
        },
        &mut Some(&mut budget),
    )
    .unwrap();
    let allocs_before = budget.stats().total_allocs;
    let mut calls = 0usize;
    let (rev_k, strat) = strict_key_desc
        .sort_by_key_report(
            33,
            true,
            |v| {
                calls += 1;
                *v
            },
            &mut Some(&mut budget),
        )
        .unwrap();
    assert_eq!(strat, SortStrategy::ReverseStrict);
    assert_eq!(calls, 0);
    assert_eq!(budget.stats().total_allocs, allocs_before);
    assert_eq!(rev_k.to_vec(), vec![10, 20, 30, 40, 50]);
    rev_k.drop_budgeted(&mut budget);

    // 2. sort_by_key on singleton updates Unordered -> KeyOrdered { strict: true }
    let s1 = Seq::<i64>::singleton(7)
        .unwrap()
        .sort_by_key(88, false, |v| *v)
        .unwrap();
    assert_eq!(
        s1.order(),
        OrderTag::KeyOrdered {
            key_id: 88,
            ascending: false,
            strict: true,
        }
    );

    // 3. sort_with_known_order_report ReverseStableRuns directly + comparator error
    let desc_with_ties: Seq<(i64, usize)> = Seq::from_vec_with_trusted_order_budgeted(
        vec![(3, 0), (3, 1), (2, 2), (1, 3)],
        OrderTag::Descending,
        &mut Some(&mut budget),
    )
    .unwrap();
    let (asc_out, strat) = desc_with_ties
        .sort_with_known_order_report(
            OrderTag::Ascending,
            |a, b| Ok(a.0.cmp(&b.0)),
            &mut Some(&mut budget),
        )
        .unwrap();
    assert_eq!(strat, SortStrategy::ReverseStableRuns);
    assert_eq!(asc_out.to_vec(), vec![(1, 3), (2, 2), (3, 0), (3, 1)]);
    assert_eq!(asc_out.order(), OrderTag::Ascending);

    // Comparator errors inside ReverseStableRuns and StableMergeSort (runs, merge, ties)
    let err_rev = asc_out.share().unwrap().sort_with_known_order_report(
        OrderTag::Descending,
        |_, _| {
            Err(SeqError::Pam(PamError::KeyCompare(RtError::NotHeapPtr {
                tag: 0,
            })))
        },
        &mut Some(&mut budget),
    );
    assert!(err_rev.is_err());

    let unord_nums =
        Seq::<i64>::from_vec_budgeted(vec![4, 2, 5, 1, 6, 3, 7, 0], &mut Some(&mut budget))
            .unwrap();
    for fail_at in [1usize, 3, 6, 12, 20] {
        let mut seen = 0usize;
        let res = unord_nums.share().unwrap().sort_with_known_order_report(
            OrderTag::Ascending,
            |a, b| {
                seen += 1;
                if seen == fail_at {
                    Err(SeqError::Pam(PamError::KeyCompare(RtError::NotHeapPtr {
                        tag: 0,
                    })))
                } else {
                    Ok(a.cmp(b))
                }
            },
            &mut Some(&mut budget),
        );
        assert!(res.is_err() || fail_at >= 20);
        if let Ok((s, _)) = res {
            s.drop_budgeted(&mut budget);
        }
    }
    unord_nums.drop_budgeted(&mut budget);
    asc_out.drop_budgeted(&mut budget);
    assert_eq!(budget.stats().live_nodes, 0);

    // 4. Exhaustive unwind safety sweep on panicking Clone inside DrainGuard & ReverseGuard
    // (including panicking on the final root node `panic_at == 11`!)
    static PANIC_BUDGET: AtomicUsize = AtomicUsize::new(0);
    for panic_at in 0..12usize {
        let mut b_unwind = PamBudget::new();
        let elems: Vec<PanicOnClone> = (0..12)
            .map(|id| PanicOnClone {
                id,
                remaining: &PANIC_BUDGET,
            })
            .collect();
        let base = Seq::<PanicOnClone>::from_vec_budgeted(elems, &mut Some(&mut b_unwind)).unwrap();
        let snap = base.share().unwrap();

        PANIC_BUDGET.store(panic_at, AtomicOrd::SeqCst);
        let res_drain = catch_unwind(AssertUnwindSafe(|| {
            let _ = base.sort_by_budgeted(|a, b| a.id.cmp(&b.id), &mut Some(&mut b_unwind));
        }));
        assert!(res_drain.is_err());

        let snap2 = snap.share().unwrap();
        PANIC_BUDGET.store(panic_at, AtomicOrd::SeqCst);
        let res_rev = catch_unwind(AssertUnwindSafe(|| {
            let _ = snap2.reverse_budgeted(&mut Some(&mut b_unwind));
        }));
        assert!(res_rev.is_err());

        assert_eq!(snap.len(), 12);
        snap.drop_budgeted(&mut b_unwind);
        assert_eq!(
            b_unwind.stats().live_nodes,
            0,
            "Clone panic leaked nodes at panic_at={panic_at}"
        );
    }

    // 5. Exhaustive unwind safety sweep on panicking AugMonoid during unique & shared reverse!
    static MONOID_BUDGET: AtomicUsize = AtomicUsize::new(usize::MAX);
    struct PanicMonoid;
    impl AugMonoid<(), i64> for PanicMonoid {
        type Summary = i64;
        fn identity() -> i64 {
            0
        }
        fn from_entry(_: &(), v: &i64) -> i64 {
            let prev = MONOID_BUDGET.fetch_sub(1, AtomicOrd::SeqCst);
            assert!(prev > 0, "simulated AugMonoid panic");
            *v
        }
        fn combine(l: &i64, r: &i64) -> i64 {
            l.wrapping_add(*r)
        }
    }
    for panic_at in 0..12usize {
        // Unique in-place reverse (`finish_unique_reverse` -> `refresh_node` panic)
        let mut b_u = PamBudget::new();
        MONOID_BUDGET.store(usize::MAX, AtomicOrd::SeqCst);
        let uniq: Seq<i64, PanicMonoid> =
            Seq::from_vec_budgeted((0..12).collect(), &mut Some(&mut b_u)).unwrap();
        MONOID_BUDGET.store(panic_at, AtomicOrd::SeqCst);
        let res_u = catch_unwind(AssertUnwindSafe(|| {
            let _ = uniq.reverse_budgeted(&mut Some(&mut b_u));
        }));
        assert!(res_u.is_err());
        assert_eq!(
            b_u.stats().live_nodes,
            0,
            "unique reverse monoid panic leaked nodes at panic_at={panic_at}"
        );

        // Shared reverse (`finish_shared_reverse` -> `alloc_node` monoid panic, incl. root)
        let mut b_s = PamBudget::new();
        MONOID_BUDGET.store(usize::MAX, AtomicOrd::SeqCst);
        let orig: Seq<i64, PanicMonoid> =
            Seq::from_vec_budgeted((0..12).collect(), &mut Some(&mut b_s)).unwrap();
        let kept = orig.share().unwrap();
        MONOID_BUDGET.store(panic_at, AtomicOrd::SeqCst);
        let res_s = catch_unwind(AssertUnwindSafe(|| {
            let _ = orig.reverse_budgeted(&mut Some(&mut b_s));
        }));
        assert!(res_s.is_err());
        assert_eq!(kept.to_vec(), (0..12).collect::<Vec<_>>());
        kept.drop_budgeted(&mut b_s);
        assert_eq!(
            b_s.stats().live_nodes,
            0,
            "shared reverse monoid panic leaked nodes at panic_at={panic_at}"
        );
    }
}

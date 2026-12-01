//! Edge-case, error-path, OOM-budget, and algebraic-law tests for `zed_rt::join`
//! (`diff`, `leapfrog`, `trie`, and `interval`).

use std::cell::Cell;
use std::cmp::Ordering;
use std::error::Error;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};

use zed_rt::join::{
    DiffMode, IntervalKey, IntervalTree, MaxEnd, OverlapKind, PamCursor, SeqCursor, TrieRelation,
    apply_diff_by_budgeted, canonical_half_open_ranges, diff, diff_by_budgeted,
    interval_overlap_join, leapfrog_intersect_seq_by_budgeted, leapfrog_join_pam_by_budgeted,
    leapfrog_triejoin, query_overlaps, range_algebra_difference, range_algebra_intersect,
    range_algebra_union, trees_equal_by,
};
use zed_rt::{
    AugMonoid, OrderTag, PamBudget, PamError, PamOrder, PamTree, Seq, SeqError, SizeOnly, StdOrd,
};

type TestResult = Result<(), Box<dyn Error>>;

/// Flexible comparator supporting normal ordering, key-triggered failure, or
/// call-count-triggered failure within a single monomorphization.
struct FlexOrd {
    fail_key: Option<i64>,
    countdown: Cell<Option<usize>>,
}

impl FlexOrd {
    fn ok() -> Self {
        Self {
            fail_key: None,
            countdown: Cell::new(None),
        }
    }

    fn on_key(k: i64) -> Self {
        Self {
            fail_key: Some(k),
            countdown: Cell::new(None),
        }
    }

    fn on_call(n: usize) -> Self {
        Self {
            fail_key: None,
            countdown: Cell::new(Some(n)),
        }
    }
}

impl PamOrder<i64> for FlexOrd {
    fn cmp_keys(&self, a: &i64, b: &i64) -> Result<Ordering, PamError> {
        if let Some(rem) = self.countdown.get() {
            if rem == 0 {
                return Err(PamError::UnsortedInput);
            }
            self.countdown.set(Some(rem - 1));
        }
        if self.fail_key == Some(*a) || self.fail_key == Some(*b) {
            Err(PamError::UnsortedInput)
        } else {
            Ok(a.cmp(b))
        }
    }
}

fn take_first(_: &i64, vs: &[&i64]) -> i64 {
    *vs[0]
}

#[test]
fn diff_asymmetric_sizes_oom_rollback_and_comparator_errors() -> TestResult {
    // Exercise both `split_a == true` and `split_a == false` when `other_val == None`
    // across all 4 `DiffMode`s.
    let small = PamTree::<i64, i64>::from_sorted((0..16usize).map(|i| ((i as i64) * 3, i as i64)))?;
    let large = PamTree::<i64, i64>::from_sorted(
        (0..64usize).map(|i| ((i as i64) * 2 + 1, (i as i64) * 10)),
    )?;
    for mode in [
        DiffMode::Symmetric,
        DiffMode::LeftOnly,
        DiffMode::RightOnly,
        DiffMode::AddedOrChanged,
    ] {
        let (d1, _) = diff(&small, &large, mode)?;
        let (d2, _) = diff(&large, &small, mode)?;
        assert_eq!(d1.check_invariants(), Ok(()));
        assert_eq!(d2.check_invariants(), Ok(()));
    }

    // Comparator error propagation through `diff_by_budgeted` and `trees_equal_by`.
    let fail = FlexOrd::on_key(6);
    assert_eq!(
        diff_by_budgeted(
            &small,
            &large,
            &fail,
            DiffMode::Symmetric,
            |a, b| a == b,
            &mut None
        )
        .err(),
        Some(PamError::UnsortedInput)
    );
    let same_len_a = PamTree::<i64, i64>::from_sorted((0..8usize).map(|i| (i as i64, i as i64)))?;
    let same_len_b =
        PamTree::<i64, i64>::from_sorted((0..8usize).map(|i| (i as i64, (i as i64) + 1)))?;
    assert_eq!(
        trees_equal_by(&same_len_a, &same_len_b, &fail, |a, b| a == b).err(),
        Some(PamError::UnsortedInput)
    );

    // Budgeted OOM rollback sweep across every allocation site (`split`, `JoinWith`, `Join2`).
    for mode in [DiffMode::Symmetric, DiffMode::LeftOnly] {
        for limit in (64u64..=6144).step_by(64) {
            let mut oom_b = PamBudget::with_limit(limit);
            match diff_by_budgeted(
                &small,
                &large,
                &StdOrd,
                mode,
                |a, b| a == b,
                &mut Some(&mut oom_b),
            ) {
                Ok((t, _)) => t.drop_budgeted(&mut oom_b),
                Err(PamError::OutOfMemory { .. }) => {}
                Err(other) => return Err(other.into()),
            }
            assert_eq!(oom_b.stats().live_nodes, 0);
        }
    }

    let empty = PamTree::<i64, i64>::new();
    let mut oom_one = PamBudget::with_limit(128);
    assert!(matches!(
        diff_by_budgeted(
            &empty,
            &large,
            &StdOrd,
            DiffMode::Symmetric,
            |a, b| a == b,
            &mut Some(&mut oom_one)
        ),
        Err(PamError::OutOfMemory { .. })
    ));
    assert!(matches!(
        diff_by_budgeted(
            &large,
            &empty,
            &StdOrd,
            DiffMode::Symmetric,
            |a, b| a == b,
            &mut Some(&mut oom_one)
        ),
        Err(PamError::OutOfMemory { .. })
    ));
    assert_eq!(oom_one.stats().live_nodes, 0);

    let (full_delta, _) = diff(&small, &large, DiffMode::Symmetric)?;
    let mut apply_oom = PamBudget::with_limit(256);
    assert!(matches!(
        apply_diff_by_budgeted(&small, &full_delta, &StdOrd, &mut Some(&mut apply_oom)),
        Err(PamError::OutOfMemory { .. })
    ));
    assert_eq!(apply_oom.stats().live_nodes, 0);

    let (rm_delta, _) = diff(&large, &empty, DiffMode::Symmetric)?;
    let mut rm_oom = PamBudget::with_limit(128);
    assert!(matches!(
        apply_diff_by_budgeted(&large, &rm_delta, &StdOrd, &mut Some(&mut rm_oom)),
        Err(PamError::OutOfMemory { .. })
    ));
    assert_eq!(rm_oom.stats().live_nodes, 0);

    // Unwind safety: if user `val_eq` panics mid-`diff_by_budgeted`, `SetWorkGuard`
    // must release all 4 owned split subtrees and every queued task with zero leaks.
    let mut unwind_budget = PamBudget::new();
    let u_old = PamTree::<i64, i64>::from_sorted_budgeted(
        (0..64usize).map(|i| (i as i64, i as i64)),
        &mut Some(&mut unwind_budget),
    )?;
    let u_new = PamTree::<i64, i64>::from_sorted_budgeted(
        (0..64usize).map(|i| (i as i64, (i as i64) + 1)),
        &mut Some(&mut unwind_budget),
    )?;
    let caught = catch_unwind(AssertUnwindSafe(|| {
        let _ = diff_by_budgeted(
            &u_old,
            &u_new,
            &StdOrd,
            DiffMode::Symmetric,
            |a, _b| {
                if *a == 32 {
                    resume_unwind(Box::new("val_eq_unwind"));
                }
                false
            },
            &mut Some(&mut unwind_budget),
        );
    }));
    assert!(caught.is_err());
    u_old.drop_budgeted(&mut unwind_budget);
    u_new.drop_budgeted(&mut unwind_budget);
    assert_eq!(unwind_budget.stats().live_nodes, 0);
    Ok(())
}

#[test]
fn leapfrog_gallop_unsorted_inputs_disjoint_and_comparator_errors() -> TestResult {
    let ok = FlexOrd::ok();
    let empty_pam = PamTree::<i64, i64>::new();
    let mut ep_cur = PamCursor::new(&empty_pam);
    assert!(ep_cur.at_end());
    ep_cur.seek_by(&ok, &10)?;
    let empty_seq = Seq::<i64>::new_with_order(OrderTag::Ascending);
    let mut es_cur = SeqCursor::new(&empty_seq)?;
    assert_eq!(es_cur.current(), None);
    es_cur.seek_by(&ok, &10)?;

    // Exercise every normal + gallop + exact-hit + overshoot + error branch of `PamCursor`
    // and `SeqCursor` inside a single `FlexOrd` monomorphization.
    let big_pam =
        PamTree::<i64, i64>::from_sorted((0..128usize).map(|i| ((i as i64) * 2, i as i64)))?;
    let mut pcur = PamCursor::new(&big_pam);
    for _ in 0..5 {
        pcur.next_entry();
    }
    pcur.seek_by(&ok, &15)?;
    assert_eq!(pcur.current(), Some((&16, &8)));
    pcur.seek_by(&ok, &240)?;
    assert_eq!(pcur.current(), Some((&240, &120)));
    pcur.seek_by(&ok, &10)?;
    assert_eq!(pcur.current(), Some((&240, &120)));
    pcur.seek_by(&ok, &9999)?;
    assert!(pcur.at_end());
    pcur.seek_by(&ok, &9999)?;

    let big_seq = Seq::<i64>::from_vec_checked(
        (0..128usize).map(|i| (i as i64) * 2).collect(),
        OrderTag::StrictlyAscending,
    )?;
    let mut scur = SeqCursor::new(&big_seq)?;
    for _ in 0..5 {
        scur.next_elem();
    }
    scur.seek_by(&ok, &15)?;
    assert_eq!(scur.current(), Some(&16));
    scur.seek_by(&ok, &240)?;
    assert_eq!(scur.current(), Some(&240));
    scur.seek_by(&ok, &10)?;
    assert_eq!(scur.current(), Some(&240));
    scur.seek_by(&ok, &9999)?;
    assert_eq!(scur.current(), None);
    scur.seek_by(&ok, &9999)?;

    for n in 0..10 {
        let mut fp = PamCursor::new(&big_pam);
        let _ = fp.seek_by(&FlexOrd::on_call(n), &240);
        let mut fs = SeqCursor::new(&big_seq)?;
        let _ = fs.seek_by(&FlexOrd::on_call(n), &240);
    }

    // Drive ALL `leapfrog_join_pam_by_budgeted` and `leapfrog_intersect_seq_by_budgeted`
    // cases (empty, unordered error, unsorted sort, matches with duplicates, disjoint,
    // and every `?` comparator failure point) through the single `FlexOrd` + `take_first`.
    let p_hi = PamTree::<i64, i64>::from_sorted((50..80usize).map(|i| (i as i64, i as i64)))?;
    let p_mid = PamTree::<i64, i64>::from_sorted((20..40usize).map(|i| (i as i64, i as i64)))?;
    let p_lo = PamTree::<i64, i64>::from_sorted((0..10usize).map(|i| (i as i64, i as i64)))?;
    let p_a = PamTree::<i64, i64>::from_sorted((20..30usize).map(|i| (i as i64, i as i64)))?;
    let p_b = PamTree::<i64, i64>::from_sorted((22..32usize).map(|i| (i as i64, i as i64)))?;

    let empty_rels: [&PamTree<i64, i64, SizeOnly>; 0] = [];
    let empty_out: PamTree<i64, i64, SizeOnly> =
        leapfrog_join_pam_by_budgeted(&empty_rels, &ok, take_first, &mut None)?;
    assert!(empty_out.is_empty());
    let empty_out2: PamTree<i64, i64, SizeOnly> =
        leapfrog_join_pam_by_budgeted(&[&p_lo, &empty_pam], &ok, take_first, &mut None)?;
    assert!(empty_out2.is_empty());
    let disj_pam: PamTree<i64, i64, SizeOnly> =
        leapfrog_join_pam_by_budgeted(&[&p_hi, &p_lo, &p_mid], &ok, take_first, &mut None)?;
    assert!(disj_pam.is_empty());
    let hit_pam: PamTree<i64, i64, SizeOnly> =
        leapfrog_join_pam_by_budgeted(&[&p_b, &p_a], &ok, take_first, &mut None)?;
    assert_eq!(hit_pam.len(), 8);

    let s_hi = Seq::<i64>::from_vec_checked((50..60).collect(), OrderTag::Ascending)?;
    let s_mid = Seq::<i64>::from_vec_checked((20..30).collect(), OrderTag::Ascending)?;
    let s_lo = Seq::<i64>::from_vec_checked((0..10).collect(), OrderTag::Ascending)?;
    let s_a = Seq::<i64>::from_vec_checked(vec![20, 22, 24, 24, 26], OrderTag::Ascending)?;
    let s_b = Seq::<i64>::from_vec_checked(vec![21, 24, 24, 28], OrderTag::Ascending)?;
    let s_bad = Seq::<i64>::from_vec(vec![3, 1, 2])?;

    assert!(matches!(
        leapfrog_intersect_seq_by_budgeted(&[&s_a, &s_bad], &ok, &mut None),
        Err(SeqError::IncompatibleOrder { .. })
    ));
    assert!(
        leapfrog_intersect_seq_by_budgeted::<i64, SizeOnly, _>(&[], &ok, &mut None)?.is_empty()
    );
    assert!(leapfrog_intersect_seq_by_budgeted(&[&s_lo, &empty_seq], &ok, &mut None)?.is_empty());
    assert!(
        leapfrog_intersect_seq_by_budgeted(&[&s_hi, &s_lo, &s_mid], &ok, &mut None)?.is_empty()
    );
    assert_eq!(
        leapfrog_intersect_seq_by_budgeted(&[&s_b, &s_a], &ok, &mut None)?.to_vec(),
        vec![24]
    );
    assert_eq!(
        leapfrog_intersect_seq_by_budgeted(&[&s_lo], &ok, &mut None)?.len(),
        10
    );

    // Sweep call-count failures 0..16 to hit every `?` site in sort, main loop, dup-skip, and seek.
    for n in 0..16 {
        let r_pam: Result<PamTree<i64, i64, SizeOnly>, PamError> = leapfrog_join_pam_by_budgeted(
            &[&p_b, &p_a],
            &FlexOrd::on_call(n),
            take_first,
            &mut None,
        );
        assert!(r_pam.is_err());
        let r_seq =
            leapfrog_intersect_seq_by_budgeted(&[&s_b, &s_a], &FlexOrd::on_call(n), &mut None);
        if n < 10 {
            assert!(r_seq.is_err());
        }
    }

    // Star query in `leapfrog_triejoin` with dead-end branches and backtracking.
    let r1 = TrieRelation::from_tuples(vec![0, 1], vec![vec![1, 10], vec![2, 20], vec![3, 30]])?;
    let r2 = TrieRelation::from_tuples(vec![0, 2], vec![vec![2, 200], vec![3, 300]])?;
    let r3 = TrieRelation::from_tuples(vec![0, 3], vec![vec![2, 2000]])?;
    let star = leapfrog_triejoin(4, &[&r1, &r2, &r3])?;
    assert_eq!(star, vec![vec![2, 20, 200, 2000]]);
    Ok(())
}

#[test]
fn interval_monoid_laws_probe_tiebreak_sweep_tails_and_range_algebra_edges() -> TestResult {
    // MaxEnd monoid identity and combine laws.
    let id = <MaxEnd<i64> as AugMonoid<IntervalKey<i64>, ()>>::identity();
    assert_eq!(id, None);
    assert_eq!(
        <MaxEnd<i64> as AugMonoid<IntervalKey<i64>, ()>>::combine(&None, &Some(7)),
        Some(7)
    );
    assert_eq!(
        <MaxEnd<i64> as AugMonoid<IntervalKey<i64>, ()>>::combine(&Some(7), &None),
        Some(7)
    );
    assert_eq!(
        <MaxEnd<i64> as AugMonoid<IntervalKey<i64>, ()>>::combine(&Some(9), &Some(4)),
        Some(9)
    );

    let empty_iv = IntervalTree::<i64, usize>::new();
    let mut hits = Vec::new();
    query_overlaps(&empty_iv, &0, &10, OverlapKind::Closed, &mut hits);
    assert!(hits.is_empty());

    // Build dense + sparse with two sparse intervals hitting the same dense key to
    // exercise `probe_right_into_left`'s `.then_with(right_key)` tie-breaker.
    let build = |raw: &[(i64, i64)]| -> Result<IntervalTree<i64, usize>, PamError> {
        let mut v: Vec<(IntervalKey<i64>, usize)> = raw
            .iter()
            .enumerate()
            .map(|(i, &(lo, hi))| (IntervalKey::new(lo, hi, i as u64), i))
            .collect();
        v.sort_by(|a, b| a.0.cmp(&b.0));
        PamTree::from_sorted(v)
    };
    let dense = build(&(0..60).map(|i| (i * 10, i * 10 + 8)).collect::<Vec<_>>())?;
    let sparse = build(&[(20, 24), (22, 26)])?;
    query_overlaps(&dense, &9000, &9010, OverlapKind::Closed, &mut hits);
    assert!(hits.is_empty());
    let probed = interval_overlap_join(&dense, &sparse, OverlapKind::Closed);
    assert_eq!(probed.len(), 2);
    assert!(probed[0].right_key < probed[1].right_key);

    // Sweep with degenerate half-open intervals on both sides + left tail past right end.
    let sweep_l = build(&[(0, 5), (5, 5), (10, 15), (40, 50)])?;
    let sweep_r = build(&[(2, 2), (5, 10), (12, 14)])?;
    let sw_ho = interval_overlap_join(&sweep_l, &sweep_r, OverlapKind::HalfOpen);
    assert_eq!(sw_ho.len(), 1);
    assert_eq!((sw_ho[0].overlap_lo, sw_ho[0].overlap_hi), (12, 14));

    // Range-algebra edge cases: equal hi, left tail in union, disjoint before/after/tail in diff.
    let ra = canonical_half_open_ranges(&[(0, 4), (10, 20), (30, 40), (50, 60)], &mut None)?;
    let rb = canonical_half_open_ranges(&[(5, 8), (15, 20), (32, 35)], &mut None)?;
    let inter = range_algebra_intersect(&ra, &rb, &mut None)?;
    assert_eq!(
        inter.iter().map(|(k, _)| (k.lo, k.hi)).collect::<Vec<_>>(),
        vec![(15, 20), (32, 35)]
    );
    let uni = range_algebra_union(&ra, &rb, &mut None)?;
    assert_eq!(
        uni.iter().map(|(k, _)| (k.lo, k.hi)).collect::<Vec<_>>(),
        vec![(0, 4), (5, 8), (10, 20), (30, 40), (50, 60)]
    );
    let diff_ab = range_algebra_difference(&ra, &rb, &mut None)?;
    assert_eq!(
        diff_ab
            .iter()
            .map(|(k, _)| (k.lo, k.hi))
            .collect::<Vec<_>>(),
        vec![(0, 4), (10, 15), (30, 32), (35, 40), (50, 60)]
    );
    // Test duplicate-start sorting tie-breaker in canonical_half_open_ranges.
    let dup = canonical_half_open_ranges(&[(1, 8), (1, 3), (1, 5)], &mut None)?;
    assert_eq!(
        dup.iter().map(|(k, _)| (k.lo, k.hi)).collect::<Vec<_>>(),
        vec![(1, 8)]
    );
    let _ = SizeOnly;
    Ok(())
}

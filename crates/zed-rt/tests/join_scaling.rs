//! Hardware-PMU `1x -> 8x` scaling benchmarks for `zed_rt::join`:
//! 1. `O(m log(n/m))` sparse 3-region join (`m` fixed, `n` scales 8x -> sublinear),
//! 2. `O(1)` shared-subtree pointer-identity `diff` skip (constant work),
//! 3. `O(log n)` single-edit persistent `diff` skip (sublinear),
//! 4. `<= 9.0x` linear full 3-region join, 3-way leapfrog join, and interval overlap join.

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, check_scaling,
};
use zed_rt::join::{
    DiffMode, IntervalKey, IntervalTree, OverlapKind, OwnedJoin3Opts, SameKeyCombine, diff,
    interval_overlap_join, join3_owned_by_budgeted, leapfrog_intersect_seq, leapfrog_join_pam,
};
use zed_rt::{Join3Policy, OrderTag, PamTree, Seq, StdOrd};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn log_report(r: &ScalingReport) {
    println!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        r.name,
        r.work_ratio,
        r.work_small,
        r.work_large,
        r.bytes_ratio,
        r.bytes_small,
        r.bytes_large,
        r.metric,
    );
}

#[test]
fn zed_rt_join_scaling_suite() -> Result<(), Box<dyn Error>> {
    // 1. O(m log(n/m)) sparse binary join: fixed m=16 vs n=2048 -> 16384 (8x).
    let sparse_res = check_scaling(
        "join3_sparse_m_log_n_over_m",
        2_048,
        8,
        |n| {
            let big = PamTree::<i64, i64>::from_sorted((0..n).map(|i| ((i as i64) * 2, i as i64)))
                .unwrap_or_default();
            let step = (n as i64 / 16).max(1);
            let small = PamTree::<i64, i64>::from_sorted(
                (0..16usize).map(|i| ((i as i64) * step * 2, (i as i64) * 10)),
            )
            .unwrap_or_default();
            (big, small)
        },
        |(big, small)| {
            let (Ok(a), Ok(b)) = (big.share(), small.share()) else {
                return 0;
            };
            let mut opts = OwnedJoin3Opts {
                ord: &StdOrd,
                policy: Join3Policy::inner_join(),
                combine_mode: SameKeyCombine::Custom,
                on_both: &mut |_, u, v| u + v,
            };
            let out = join3_owned_by_budgeted(a, b, &mut opts, &mut None).unwrap_or_default();
            black_box(out.len())
        },
    )?;
    log_report(&sparse_res);
    sparse_res.assert_work(WorkExpectation::Sublinear { max_ratio: 2.5 })?;
    assert!(!sparse_res.above_preferred);

    // 2. O(1) shared-subtree pointer-identity diff skip (n = 4096 -> 32768).
    let diff_o1 = check_scaling(
        "diff_shared_subtree_o1_skip",
        4_096,
        20,
        |n| {
            let tree = PamTree::<i64, i64>::from_sorted((0..n).map(|i| (i as i64, (i as i64) * 3)))
                .unwrap_or_default();
            let snap = tree.share().unwrap_or_default();
            (tree, snap)
        },
        |(tree, snap)| match diff(tree, snap, DiffMode::Symmetric) {
            Ok((delta, stats)) => black_box((delta.len(), stats.skipped_entries)),
            Err(_) => (0, 0),
        },
    )?;
    log_report(&diff_o1);
    diff_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    assert!(!diff_o1.above_preferred);

    // 3. O(log n) single-edit persistent diff skip (n = 2048 -> 16384).
    let diff_logn = check_scaling(
        "diff_single_edit_ologn_skip",
        2_048,
        12,
        |n| {
            let old = PamTree::<i64, i64>::from_sorted((0..n).map(|i| (i as i64, (i as i64) * 3)))
                .unwrap_or_default();
            let new = old
                .share()
                .and_then(|t| t.insert((n / 2) as i64, -1))
                .unwrap_or_default();
            (old, new)
        },
        |(old, new)| match diff(old, new, DiffMode::Symmetric) {
            Ok((delta, stats)) => black_box((delta.len(), stats.skipped_entries)),
            Err(_) => (0, 0),
        },
    )?;
    log_report(&diff_logn);
    diff_logn.assert_work(WorkExpectation::Sublinear { max_ratio: 2.5 })?;
    assert!(!diff_logn.above_preferred);

    // 4. Linear full 3-region join (n = 512 -> 4096, 8x).
    let full_join = check_scaling(
        "join3_full_linear_1x_to_8x",
        512,
        5,
        |n| {
            let a = PamTree::<i64, i64>::from_sorted((0..n).map(|i| ((i as i64) * 2, i as i64)))
                .unwrap_or_default();
            let b =
                PamTree::<i64, i64>::from_sorted((0..n).map(|i| ((i as i64) * 2 + 1, i as i64)))
                    .unwrap_or_default();
            (a, b)
        },
        |(a, b)| {
            let (Ok(ta), Ok(tb)) = (a.share(), b.share()) else {
                return 0;
            };
            let mut opts = OwnedJoin3Opts {
                ord: &StdOrd,
                policy: Join3Policy::outer_join(),
                combine_mode: SameKeyCombine::KeepLeft,
                on_both: &mut |_, u, _| *u,
            };
            let out = join3_owned_by_budgeted(ta, tb, &mut opts, &mut None).unwrap_or_default();
            black_box(out.len())
        },
    )?;
    log_report(&full_join);
    full_join.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    full_join.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(!full_join.above_preferred);

    // 5. Linear 3-way Leapfrog PAM join (n = 512 -> 4096, 8x).
    let lf_join = check_scaling(
        "leapfrog_3way_linear_1x_to_8x",
        512,
        5,
        |n| {
            let t0 = PamTree::<i64, i64>::from_sorted((0..n).map(|i| ((i as i64) * 2, i as i64)))
                .unwrap_or_default();
            let t1 =
                PamTree::<i64, i64>::from_sorted((0..n).map(|i| ((i as i64) * 2, i as i64 + 1)))
                    .unwrap_or_default();
            let t2 =
                PamTree::<i64, i64>::from_sorted((0..n).map(|i| ((i as i64) * 2, i as i64 + 2)))
                    .unwrap_or_default();
            (t0, t1, t2)
        },
        |(t0, t1, t2)| {
            let out = leapfrog_join_pam(&[t0, t1, t2], |_, vs| *vs[0] + *vs[1] + *vs[2])
                .unwrap_or_default();
            black_box(out.len())
        },
    )?;
    log_report(&lf_join);
    lf_join.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    lf_join.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(!lf_join.above_preferred);

    // 6. Linear interval overlap sweep join (n = 512 -> 4096, 8x).
    let iv_join = check_scaling(
        "interval_overlap_sweep_1x_to_8x",
        512,
        5,
        |n| {
            let a: IntervalTree<i64, i64> = PamTree::from_sorted((0..n).map(|i| {
                (
                    IntervalKey::new((i as i64) * 10, (i as i64) * 10 + 6, i as u64),
                    i as i64,
                )
            }))
            .unwrap_or_default();
            let b: IntervalTree<i64, i64> = PamTree::from_sorted((0..n).map(|i| {
                (
                    IntervalKey::new((i as i64) * 10 + 3, (i as i64) * 10 + 8, i as u64),
                    i as i64,
                )
            }))
            .unwrap_or_default();
            (a, b)
        },
        |(a, b)| interval_overlap_join(a, b, OverlapKind::HalfOpen),
    )?;
    log_report(&iv_join);
    iv_join.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    iv_join.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(!iv_join.above_preferred);

    // 7. Descending-singleton leapfrog PAM arity scaling (k = 128 -> 1024, 8x):
    // catches O(k^2) cursor insertion sort regressing to ~64x.
    let lf_pam_arity = check_scaling(
        "leapfrog_pam_descending_arity_128_to_1024",
        128,
        5,
        |k| {
            (0..k)
                .rev()
                .map(|i| PamTree::<i64, i64>::singleton(i as i64, i as i64).unwrap_or_default())
                .collect::<Vec<_>>()
        },
        |trees| {
            let refs: Vec<&PamTree<i64, i64>> = trees.iter().collect();
            leapfrog_join_pam(&refs, |_, vs| *vs[0]).unwrap_or_default()
        },
    )?;
    log_report(&lf_pam_arity);
    lf_pam_arity.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    lf_pam_arity.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(!lf_pam_arity.above_preferred);

    // 8. Descending-singleton leapfrog Seq arity scaling (k = 128 -> 1024, 8x).
    let lf_seq_arity = check_scaling(
        "leapfrog_seq_descending_arity_128_to_1024",
        128,
        5,
        |k| {
            (0..k)
                .rev()
                .map(|i| {
                    Seq::<i64>::from_vec_checked(vec![i as i64], OrderTag::StrictlyAscending)
                        .unwrap_or_default()
                })
                .collect::<Vec<_>>()
        },
        |seqs| {
            let refs: Vec<&Seq<i64>> = seqs.iter().collect();
            leapfrog_intersect_seq(&refs).unwrap_or_default()
        },
    )?;
    log_report(&lf_seq_arity);
    lf_seq_arity.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    lf_seq_arity.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(!lf_seq_arity.above_preferred);

    // 8b. Shuffled pseudo-random leapfrog PAM arity scaling (k = 512 -> 4096, 8x):
    // exercises full multi-run O(k log k) bottom-up mergesort on adversarial non-monotonic order.
    let lf_pam_shuf = check_scaling(
        "leapfrog_pam_shuffled_arity_512_to_4096",
        512,
        5,
        |k| {
            (0..k)
                .map(|i| {
                    let key = ((i as u64).wrapping_mul(2_654_435_761) >> 16) as i64;
                    PamTree::<i64, i64>::singleton(key, i as i64).unwrap_or_default()
                })
                .collect::<Vec<_>>()
        },
        |trees| {
            let refs: Vec<&PamTree<i64, i64>> = trees.iter().collect();
            leapfrog_join_pam(&refs, |_, vs| *vs[0]).unwrap_or_default()
        },
    )?;
    log_report(&lf_pam_shuf);
    lf_pam_shuf.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    lf_pam_shuf.assert_bytes(BytesExpectation::MustAllocate)?;

    // 9. Varying interval expiry shape (mix of long-lived & short expiring right intervals)
    // and varying output size K (n = 512 -> 4096, K = 6*n -> 48*n): O(n log n + K) direct emission.
    let iv_expiry = check_scaling(
        "interval_overlap_mixed_expiry_and_output_k_1x_to_8x",
        512,
        5,
        |n| {
            let a: IntervalTree<i64, i64> = PamTree::from_sorted((0..n).map(|i| {
                let lo = (i as i64) * 10;
                let hi = lo + if i % 8 == 0 { 45 } else { 15 };
                (IntervalKey::new(lo, hi, i as u64), i as i64)
            }))
            .unwrap_or_default();
            let b: IntervalTree<i64, i64> = PamTree::from_sorted((0..n).map(|i| {
                let lo = (i as i64) * 10 + 2;
                let hi = lo
                    + match i % 4 {
                        0 => 80, // outlives many subsequent short intervals
                        1 => 4,  // expires immediately
                        2 => 25, // medium lifetime
                        _ => 12,
                    };
                (IntervalKey::new(lo, hi, i as u64), i as i64)
            }))
            .unwrap_or_default();
            (a, b)
        },
        |(a, b)| {
            let out = interval_overlap_join(a, b, OverlapKind::HalfOpen);
            assert!((out.len() as u64) >= a.len() * 2);
            out
        },
    )?;
    log_report(&iv_expiry);
    iv_expiry.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    iv_expiry.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(!iv_expiry.above_preferred);

    // 10. Asymmetric pruned sweep (nr = 16 fixed, nl = 2048 -> 16384): O(nr log nl + K) sublinear.
    let iv_pruned = check_scaling(
        "interval_overlap_pruned_nr_small_1x_to_8x",
        2_048,
        5,
        |nl| {
            let left: IntervalTree<i64, i64> = PamTree::from_sorted((0..nl).map(|i| {
                let lo = (i as i64) * 10;
                (IntervalKey::new(lo, lo + 6, i as u64), i as i64)
            }))
            .unwrap_or_default();
            let step = ((nl / 16).max(1) as i64) * 10;
            let right: IntervalTree<i64, i64> = PamTree::from_sorted((0..16usize).map(|i| {
                let lo = (i as i64) * step + 2;
                (IntervalKey::new(lo, lo + 15, i as u64), i as i64)
            }))
            .unwrap_or_default();
            (left, right)
        },
        |(left, right)| interval_overlap_join(left, right, OverlapKind::HalfOpen),
    )?;
    log_report(&iv_pruned);
    iv_pruned.assert_work(WorkExpectation::Sublinear { max_ratio: 2.5 })?;
    assert!(!iv_pruned.above_preferred);
    Ok(())
}

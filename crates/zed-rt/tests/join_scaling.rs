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
    interval_overlap_join, join3_owned_by_budgeted, leapfrog_join_pam,
};
use zed_rt::{Join3Policy, PamTree, StdOrd};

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
        |(a, b)| {
            let out = interval_overlap_join(a, b, OverlapKind::HalfOpen);
            black_box(out.len())
        },
    )?;
    log_report(&iv_join);
    iv_join.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    iv_join.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(!iv_join.above_preferred);
    Ok(())
}

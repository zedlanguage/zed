//! Hardware-PMU `1x -> 8x` scaling benchmarks for `zed_rt::join`:
//! 1. `O(m log(n/m))` sparse 3-region join (`m` fixed, `n` scales 8x -> sublinear),
//! 2. `O(1)` shared-subtree pointer-identity `diff` skip (constant work),
//! 3. `O(log n)` single-edit persistent `diff` skip (sublinear),
//! 4. `<= 9.0x` linear full 3-region join, 3-way leapfrog join, and arity scaling
//!    (with cursor slice refs prebuilt outside the measured closure),
//! 5. Interval overlap sweep join: balanced sweep, mixed expiry, 1-long + `n`-expired-short
//!    expiry shape, fixed-`n` / 8x-`K` output-size scaling, asymmetric pruned sweep, and
//!    quadratic negative control.

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, check_scaling,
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
                .expect("build big");
            let step = (n as i64 / 16).max(1);
            let small = PamTree::<i64, i64>::from_sorted(
                (0..16usize).map(|i| ((i as i64) * step * 2, (i as i64) * 10)),
            )
            .expect("build small");
            (big, small)
        },
        |(big, small)| {
            let a = big.share().expect("share big");
            let b = small.share().expect("share small");
            let mut opts = OwnedJoin3Opts {
                ord: &StdOrd,
                policy: Join3Policy::inner_join(),
                combine_mode: SameKeyCombine::Custom,
                on_both: &mut |_, u, v| u + v,
            };
            let out = join3_owned_by_budgeted(a, b, &mut opts, &mut None).expect("join3");
            let len = out.len();
            (out, black_box(len))
        },
    )?;
    log_report(&sparse_res);
    sparse_res.assert_work(WorkExpectation::Sublinear { max_ratio: 2.5 })?;
    sparse_res.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(!sparse_res.above_preferred);

    // 2. O(1) shared-subtree pointer-identity diff skip (n = 4096 -> 32768).
    let diff_o1 = check_scaling(
        "diff_shared_subtree_o1_skip",
        4_096,
        20,
        |n| {
            let tree = PamTree::<i64, i64>::from_sorted((0..n).map(|i| (i as i64, (i as i64) * 3)))
                .expect("build tree");
            let snap = tree.share().expect("share tree");
            (tree, snap)
        },
        |(tree, snap)| {
            let (delta, stats) = diff(tree, snap, DiffMode::Symmetric).expect("diff");
            assert_eq!(delta.len(), 0);
            (delta, black_box(stats.skipped_entries))
        },
    )?;
    log_report(&diff_o1);
    diff_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    diff_o1.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_eq!(diff_o1.bytes_ratio, Some(1.0));
    assert!(!diff_o1.above_preferred);

    // 3. O(log n) single-edit persistent diff skip (n = 2048 -> 16384).
    let diff_logn = check_scaling(
        "diff_single_edit_ologn_skip",
        2_048,
        12,
        |n| {
            let old = PamTree::<i64, i64>::from_sorted((0..n).map(|i| (i as i64, (i as i64) * 3)))
                .expect("build old");
            let new = old
                .share()
                .and_then(|t| t.insert((n / 2) as i64, -1))
                .expect("insert single edit");
            (old, new)
        },
        |(old, new)| {
            let (delta, stats) = diff(old, new, DiffMode::Symmetric).expect("diff");
            assert_eq!(delta.len(), 1);
            (delta, black_box(stats.skipped_entries))
        },
    )?;
    log_report(&diff_logn);
    diff_logn.assert_work(WorkExpectation::Sublinear { max_ratio: 2.5 })?;
    diff_logn.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(!diff_logn.above_preferred);

    // 4. Linear full 3-region join (n = 512 -> 4096, 8x).
    let full_join = check_scaling(
        "join3_full_linear_1x_to_8x",
        512,
        5,
        |n| {
            let a = PamTree::<i64, i64>::from_sorted((0..n).map(|i| ((i as i64) * 2, i as i64)))
                .expect("build a");
            let b =
                PamTree::<i64, i64>::from_sorted((0..n).map(|i| ((i as i64) * 2 + 1, i as i64)))
                    .expect("build b");
            (a, b)
        },
        |(a, b)| {
            let ta = a.share().expect("share a");
            let tb = b.share().expect("share b");
            let mut opts = OwnedJoin3Opts {
                ord: &StdOrd,
                policy: Join3Policy::outer_join(),
                combine_mode: SameKeyCombine::KeepLeft,
                on_both: &mut |_, u, _| *u,
            };
            let out = join3_owned_by_budgeted(ta, tb, &mut opts, &mut None).expect("outer join");
            let len = out.len();
            (out, black_box(len))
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
                .expect("build t0");
            let t1 =
                PamTree::<i64, i64>::from_sorted((0..n).map(|i| ((i as i64) * 2, i as i64 + 1)))
                    .expect("build t1");
            let t2 =
                PamTree::<i64, i64>::from_sorted((0..n).map(|i| ((i as i64) * 2, i as i64 + 2)))
                    .expect("build t2");
            (t0, t1, t2)
        },
        |(t0, t1, t2)| {
            let out =
                leapfrog_join_pam(&[t0, t1, t2], |_, vs| *vs[0] + *vs[1] + *vs[2]).expect("lf");
            let len = out.len();
            (out, black_box(len))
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
            .expect("build iv a");
            let b: IntervalTree<i64, i64> = PamTree::from_sorted((0..n).map(|i| {
                (
                    IntervalKey::new((i as i64) * 10 + 3, (i as i64) * 10 + 8, i as u64),
                    i as i64,
                )
            }))
            .expect("build iv b");
            (a, b)
        },
        |(a, b)| interval_overlap_join(a, b, OverlapKind::HalfOpen),
    )?;
    log_report(&iv_join);
    iv_join.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    iv_join.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(!iv_join.above_preferred);

    // 7. Descending-singleton leapfrog PAM arity scaling (k = 128 -> 1024, 8x):
    // `refs` slices are prebuilt outside the timed region so zero wrapper alloc leaks into PMU.
    let pam_desc_s: Vec<PamTree<i64, i64>> = (0..128)
        .rev()
        .map(|i| PamTree::singleton(i as i64, i as i64).expect("singleton"))
        .collect();
    let pam_desc_l: Vec<PamTree<i64, i64>> = (0..1_024)
        .rev()
        .map(|i| PamTree::singleton(i as i64, i as i64).expect("singleton"))
        .collect();
    let pam_desc_refs_s: Vec<&PamTree<i64, i64>> = pam_desc_s.iter().collect();
    let pam_desc_refs_l: Vec<&PamTree<i64, i64>> = pam_desc_l.iter().collect();
    let lf_pam_arity = check_scaling(
        "leapfrog_pam_descending_arity_128_to_1024",
        128,
        5,
        |k| {
            if k == 128 {
                pam_desc_refs_s.as_slice()
            } else {
                pam_desc_refs_l.as_slice()
            }
        },
        |refs| leapfrog_join_pam(refs, |_, vs| *vs[0]).expect("lf_pam_arity"),
    )?;
    log_report(&lf_pam_arity);
    lf_pam_arity.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    lf_pam_arity.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(!lf_pam_arity.above_preferred);

    // 8. Descending-singleton leapfrog Seq arity scaling (k = 128 -> 1024, 8x), prebuilt `refs`.
    let seq_desc_s: Vec<Seq<i64>> = (0..128)
        .rev()
        .map(|i| Seq::from_vec_checked(vec![i as i64], OrderTag::StrictlyAscending).expect("seq"))
        .collect();
    let seq_desc_l: Vec<Seq<i64>> = (0..1_024)
        .rev()
        .map(|i| Seq::from_vec_checked(vec![i as i64], OrderTag::StrictlyAscending).expect("seq"))
        .collect();
    let seq_desc_refs_s: Vec<&Seq<i64>> = seq_desc_s.iter().collect();
    let seq_desc_refs_l: Vec<&Seq<i64>> = seq_desc_l.iter().collect();
    let lf_seq_arity = check_scaling(
        "leapfrog_seq_descending_arity_128_to_1024",
        128,
        5,
        |k| {
            if k == 128 {
                seq_desc_refs_s.as_slice()
            } else {
                seq_desc_refs_l.as_slice()
            }
        },
        |refs| leapfrog_intersect_seq(refs).expect("lf_seq_arity"),
    )?;
    log_report(&lf_seq_arity);
    lf_seq_arity.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    lf_seq_arity.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(!lf_seq_arity.above_preferred);

    // 8b. Shuffled pseudo-random leapfrog PAM arity scaling (k = 512 -> 4096, 8x), prebuilt `refs`.
    let pam_shuf_s: Vec<PamTree<i64, i64>> = (0..512)
        .map(|i| {
            let key = ((i as u64).wrapping_mul(2_654_435_761) >> 16) as i64;
            PamTree::singleton(key, i as i64).expect("singleton")
        })
        .collect();
    let pam_shuf_l: Vec<PamTree<i64, i64>> = (0..4_096)
        .map(|i| {
            let key = ((i as u64).wrapping_mul(2_654_435_761) >> 16) as i64;
            PamTree::singleton(key, i as i64).expect("singleton")
        })
        .collect();
    let pam_shuf_refs_s: Vec<&PamTree<i64, i64>> = pam_shuf_s.iter().collect();
    let pam_shuf_refs_l: Vec<&PamTree<i64, i64>> = pam_shuf_l.iter().collect();
    let lf_pam_shuf = check_scaling(
        "leapfrog_pam_shuffled_arity_512_to_4096",
        512,
        5,
        |k| {
            if k == 512 {
                pam_shuf_refs_s.as_slice()
            } else {
                pam_shuf_refs_l.as_slice()
            }
        },
        |refs| leapfrog_join_pam(refs, |_, vs| *vs[0]).expect("lf_pam_shuf"),
    )?;
    log_report(&lf_pam_shuf);
    lf_pam_shuf.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    lf_pam_shuf.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(!lf_pam_shuf.above_preferred);

    // 9. Mixed interval expiry shape & output size scaling (n = 512 -> 4096).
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
            .expect("build expiry a");
            let b: IntervalTree<i64, i64> = PamTree::from_sorted((0..n).map(|i| {
                let lo = (i as i64) * 10 + 2;
                let hi = lo
                    + match i % 4 {
                        0 => 80,
                        1 => 4,
                        2 => 25,
                        _ => 12,
                    };
                (IntervalKey::new(lo, hi, i as u64), i as i64)
            }))
            .expect("build expiry b");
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

    // 10. 1-long + n-expired-short expiry-shape benchmark (n = 512 -> 4096):
    // catches any O(n^2) active-set expiry bug where a single long-lived interval blocks
    // eviction of n short already-expired intervals.
    let iv_one_long = check_scaling(
        "interval_overlap_1_long_n_expired_short_1x_to_8x",
        512,
        5,
        |n| {
            let a: IntervalTree<i64, i64> = PamTree::from_sorted((0..n).map(|i| {
                let lo = (i as i64) * 10;
                (IntervalKey::new(lo, lo + 5, i as u64), i as i64)
            }))
            .expect("build 1-long a");
            let mut b_entries = Vec::with_capacity(n + 1);
            b_entries.push((IntervalKey::new(0, (n as i64) * 10 + 100, 0), -1i64));
            for i in 0..n {
                let lo = (i as i64) * 10 + 1;
                b_entries.push((IntervalKey::new(lo, lo + 2, (i + 1) as u64), i as i64));
            }
            let b: IntervalTree<i64, i64> =
                PamTree::from_sorted_checked(b_entries).expect("build 1-long b");
            (a, b, n)
        },
        |(a, b, n)| {
            let out = interval_overlap_join(a, b, OverlapKind::HalfOpen);
            assert_eq!(out.len(), *n * 2);
            out
        },
    )?;
    log_report(&iv_one_long);
    iv_one_long.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    iv_one_long.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(!iv_one_long.above_preferred);

    // 11. Fixed-n / 8x-K output-size scaling (n_a = 256, n_b = 384 fixed; K = 4096 -> 32768):
    // proves O(n log n + K) direct emission scales linearly with output size K alone.
    let iv_fixed_n_8x_k = check_scaling(
        "interval_overlap_fixed_n_8x_output_k",
        16,
        5,
        |mult| {
            let n_a = 256usize;
            let n_b = 384usize;
            let a: IntervalTree<i64, i64> = PamTree::from_sorted((0..n_a).map(|i| {
                let lo = (i as i64) * 10;
                let hi = lo + (mult as i64) * 10;
                (IntervalKey::new(lo, hi, i as u64), i as i64)
            }))
            .expect("build fixed-n a");
            let b: IntervalTree<i64, i64> = PamTree::from_sorted((0..n_b).map(|j| {
                let lo = (j as i64) * 10 + 1;
                (IntervalKey::new(lo, lo + 1, j as u64), j as i64)
            }))
            .expect("build fixed-n b");
            (a, b, n_a * mult)
        },
        |(a, b, expected_k)| {
            let out = interval_overlap_join(a, b, OverlapKind::HalfOpen);
            assert_eq!(out.len(), *expected_k);
            out
        },
    )?;
    log_report(&iv_fixed_n_8x_k);
    iv_fixed_n_8x_k.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    iv_fixed_n_8x_k.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(!iv_fixed_n_8x_k.above_preferred);

    // 12. Asymmetric pruned sweep (nr = 16 fixed, nl = 2048 -> 16384): O(nr log nl + K) sublinear.
    let iv_pruned = check_scaling(
        "interval_overlap_pruned_nr_small_1x_to_8x",
        2_048,
        5,
        |nl| {
            let left: IntervalTree<i64, i64> = PamTree::from_sorted((0..nl).map(|i| {
                let lo = (i as i64) * 10;
                (IntervalKey::new(lo, lo + 6, i as u64), i as i64)
            }))
            .expect("build pruned left");
            let step = ((nl / 16).max(1) as i64) * 10;
            let right: IntervalTree<i64, i64> = PamTree::from_sorted((0..16usize).map(|i| {
                let lo = (i as i64) * step + 2;
                (IntervalKey::new(lo, lo + 15, i as u64), i as i64)
            }))
            .expect("build pruned right");
            (left, right)
        },
        |(left, right)| interval_overlap_join(left, right, OverlapKind::HalfOpen),
    )?;
    log_report(&iv_pruned);
    iv_pruned.assert_work(WorkExpectation::Sublinear { max_ratio: 2.5 })?;
    iv_pruned.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(!iv_pruned.above_preferred);

    // 13. Negative control: O(k^2) descending insertion sort MUST be rejected by `check_scaling`.
    let neg_quad = check_scaling(
        "neg_control_quadratic_cursor_sort",
        128,
        3,
        |k| (0..k as i64).rev().collect::<Vec<_>>(),
        |input| {
            let mut v = input.clone();
            for i in 1..v.len() {
                let mut j = i;
                while j > 0 && v[j - 1] > v[j] {
                    v.swap(j - 1, j);
                    j -= 1;
                }
            }
            v
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio >= 10.5),
        "expected quadratic negative control to fail WorkLimitExceeded, got: {neg_quad:?}"
    );
    Ok(())
}

//! Left-most error/panic determinism and direct `Seq`/`PamTree` subtree-parallel
//! reduction tests (including `O(1)` cached `AugMonoid` root summaries, `O(log n)`
//! range summaries, and `WB(3, 2)` subtree pruning).

use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::atomic::{AtomicUsize, Ordering};

use zed_rt::{
    ExactF64Sum, F64ReduceOp, HeartbeatConfig, HeartbeatError, HeartbeatScheduler, MinMax, PamTree,
    Seq, SizeOnly, SumI64, par_fold_canonical_tree, par_fold_f64_canonical,
    par_fold_f64_compensated, par_fold_f64_exact, par_fold_map, par_fold_pam, par_fold_pam_cached,
    par_fold_pam_map, par_fold_seq, par_fold_seq_cached, par_fold_seq_canonical,
    par_fold_seq_exact_cached, par_fold_seq_f64_canonical, par_fold_seq_f64_compensated,
    par_fold_seq_f64_exact, par_fold_seq_map, par_fold_seq_range_summary,
    try_par_fold_canonical_tree, try_par_fold_map, try_par_fold_seq_canonical,
};

fn make_sched(workers: usize, ticks: u64) -> Result<HeartbeatScheduler, HeartbeatError> {
    HeartbeatScheduler::new(HeartbeatConfig::deterministic(workers, ticks))
}

#[test]
fn leftmost_error_determinism_across_worker_counts() -> Result<(), HeartbeatError> {
    let data: Vec<usize> = (0..512).collect();
    let seq: Seq<usize, SizeOnly> =
        Seq::from_vec(data.clone()).map_err(|_| HeartbeatError::InvalidConfig { reason: "seq" })?;

    for &w in &[1usize, 2, 4, 8, 16] {
        let sched = make_sched(w, 1)?;

        // Empty ok path.
        let empty_res: Result<usize, usize> =
            try_par_fold_map(&sched, &[] as &[usize], 99, &|&x| Ok(x), &|a, b| Ok(a + b));
        assert_eq!(empty_res, Ok(99));

        // Multiple map errors: indices 17, 91, 203, 411 -> 17 MUST win every time!
        let err_map = try_par_fold_map(
            &sched,
            &data,
            0usize,
            &|&x| match x {
                17 | 91 | 203 | 411 => Err(x),
                _ => Ok(x),
            },
            &|a, b| Ok(a + b),
        );
        assert_eq!(err_map, Err(17), "leftmost map error failed for w={w}");

        // Right-only map error: index 499 propagates cleanly.
        let right_err = try_par_fold_map(
            &sched,
            &data,
            0usize,
            &|&x| if x == 499 { Err(499) } else { Ok(1) },
            &|a, b| Ok(a + b),
        );
        assert_eq!(right_err, Err(499), "right-only map error failed for w={w}");

        // Combine-only errors on both left and right halves: left-most combine error wins!
        let combine_err = try_par_fold_canonical_tree(&sched, &data, 0usize, &|a, b| {
            if a == 30 && b == 31 {
                Err(3031usize)
            } else if a == 400 && b == 401 {
                Err(400_401usize)
            } else {
                Ok(a.wrapping_add(b))
            }
        });
        assert_eq!(
            combine_err,
            Err(3031),
            "leftmost combine error failed for w={w}"
        );

        // Right-subtree-only combine error.
        let right_combine_err = try_par_fold_canonical_tree(&sched, &data, 0usize, &|a, b| {
            if a == 400 && b == 401 {
                Err(400_401usize)
            } else {
                Ok(a.wrapping_add(b))
            }
        });
        assert_eq!(right_combine_err, Err(400_401));

        // Fallible Seq canonical fold: leftmost error & empty Seq.
        let empty_seq: Seq<usize, SizeOnly> = Seq::new();
        assert_eq!(
            try_par_fold_seq_canonical(
                &sched,
                &empty_seq,
                7usize,
                &|&x| Ok::<usize, usize>(x),
                &|a, b| Ok(a + b)
            ),
            Ok(7)
        );
        let seq_err = try_par_fold_seq_canonical(
            &sched,
            &seq,
            0usize,
            &|&x| if x == 42 || x == 300 { Err(x) } else { Ok(x) },
            &|a, b| Ok(a + b),
        );
        assert_eq!(seq_err, Err(42));
    }
    Ok(())
}

#[test]
fn leftmost_panic_determinism_and_pool_recovery() -> Result<(), HeartbeatError> {
    let data: Vec<usize> = (0..512).collect();

    for &w in &[1usize, 2, 4, 8] {
        let sched = make_sched(w, 1)?;

        // Both index 13 and index 277 panic -> left-most ("panic_13") MUST propagate!
        let res = catch_unwind(AssertUnwindSafe(|| {
            par_fold_map(
                &sched,
                &data,
                0usize,
                &|&x| {
                    if x == 13 {
                        resume_unwind(Box::new("panic_13"));
                    }
                    if x == 277 {
                        resume_unwind(Box::new("panic_277"));
                    }
                    x
                },
                &|a, b| a + b,
            )
        }));
        let msg = res
            .err()
            .and_then(|p| p.downcast_ref::<&str>().copied())
            .unwrap_or("unexpected");
        assert_eq!(msg, "panic_13", "leftmost panic mismatch for w={w}");

        // Right-only panic propagates cleanly too.
        let res_r = catch_unwind(AssertUnwindSafe(|| {
            par_fold_map(
                &sched,
                &data,
                0usize,
                &|&x| {
                    if x == 450 {
                        resume_unwind(Box::new("panic_450"));
                    }
                    x
                },
                &|a, b| a + b,
            )
        }));
        let msg_r = res_r
            .err()
            .and_then(|p| p.downcast_ref::<&str>().copied())
            .unwrap_or("unexpected");
        assert_eq!(msg_r, "panic_450");

        // Pool stays healthy and reusable after panics!
        let sum = par_fold_canonical_tree(&sched, &data, 0usize, &|a, b| a + b);
        assert_eq!(sum, (511 * 512) / 2);
    }
    Ok(())
}

#[test]
fn par_fold_seq_and_pam_cached_pruned_and_canonical() -> Result<(), Box<dyn std::error::Error>> {
    let sched = make_sched(4, 1)?;
    let vals: Vec<i64> = (1..=500).collect();
    let seq_sum: Seq<i64, SumI64> = Seq::from_vec(vals.clone())?;
    let seq_mm: Seq<i64, MinMax> = Seq::from_vec(vals.clone())?;
    let empty_seq: Seq<i64, SumI64> = Seq::new();

    // O(1) cached root summary & O(log n) range summary.
    assert_eq!(par_fold_seq_cached(&seq_sum), 125_250i128);
    assert_eq!(par_fold_seq_cached(&empty_seq), 0i128);
    assert_eq!(par_fold_seq_range_summary(&seq_sum, 10, 20), 155i128);
    assert_eq!(par_fold_seq_range_summary(&seq_sum, 20, 10), 0i128);

    // Root-hit fast path in `par_fold_seq`: `map` is invoked ZERO times!
    let visits = AtomicUsize::new(0);
    let fast = par_fold_seq(
        &sched,
        &seq_sum,
        0i128,
        &|&sum, _sz| Some(sum),
        &|&v| {
            visits.fetch_add(1, Ordering::Relaxed);
            i128::from(v)
        },
        &|a, b| a + b,
    );
    assert_eq!(fast, 125_250);
    assert_eq!(visits.load(Ordering::Relaxed), 0);

    // Empty `par_fold_seq` returns identity.
    assert_eq!(
        par_fold_seq(
            &sched,
            &empty_seq,
            42i128,
            &|&s, _| Some(s),
            &|&v| i128::from(v),
            &|a, b| a + b,
        ),
        42
    );

    // Partial WB(3, 2) subtree pruning via `MinMax`: count elements > 450.
    // Every subtree with max <= 450 is pruned in O(1) without visiting its leaves!
    let pruned_visits = AtomicUsize::new(0);
    let count_gt_450 = par_fold_seq(
        &sched,
        &seq_mm,
        0usize,
        &|mm, sz| match mm {
            Some((_, hi)) if *hi <= 450 => Some(0usize),
            Some((lo, _)) if *lo > 450 => Some(usize::try_from(sz).unwrap_or(0)),
            _ => None,
        },
        &|&v| {
            pruned_visits.fetch_add(1, Ordering::Relaxed);
            usize::from(v > 450)
        },
        &|a, b| a + b,
    );
    assert_eq!(count_gt_450, 50);
    assert!(
        pruned_visits.load(Ordering::Relaxed) < 30,
        "expected O(log n) leaf visits, got {}",
        pruned_visits.load(Ordering::Relaxed)
    );

    // Full-frontier path (`try_summary` always None) on BOTH 1-worker (inline stack)
    // and 4-worker (heartbeat-promoted) schedules!
    let sched_seq = make_sched(1, 1)?;
    for s_run in [&sched_seq, &sched] {
        let full_sum = par_fold_seq(
            s_run,
            &seq_sum,
            0i128,
            &|_, _| None,
            &|&v| i128::from(v),
            &|a, b| a + b,
        );
        assert_eq!(full_sum, 125_250);
    }

    // Canonical & map variants over Seq (empty + non-empty).
    assert_eq!(
        par_fold_seq_canonical(&sched, &empty_seq, 5, &|a, b| a + b),
        5
    );
    assert_eq!(
        par_fold_seq_canonical(&sched, &seq_sum, 0, &|a, b| a + b),
        125_250
    );
    assert_eq!(
        par_fold_seq_map(&sched, &seq_sum, 0i64, &|&v| v * 2, &|a, b| a + b),
        250_500
    );

    // PamTree direct cached, pruned, and map-reduce APIs.
    let pairs: Vec<(i64, i64)> = (1..=200).map(|k| (k, k * 3)).collect();
    let pam: PamTree<i64, i64, SumI64> = PamTree::from_sorted_checked(pairs)?;
    let empty_pam: PamTree<i64, i64, SumI64> = PamTree::new();
    assert_eq!(par_fold_pam_cached(&pam), 60_300);
    assert_eq!(par_fold_pam_cached(&empty_pam), 0);
    assert_eq!(
        par_fold_pam_map(&sched, &empty_pam, 11i64, &|&k, &v| k + v, &|a, b| a + b),
        11
    );
    assert_eq!(
        par_fold_pam_map(&sched, &pam, 0i64, &|&k, &v| k + v, &|a, b| a + b),
        80_400
    );
    assert_eq!(
        par_fold_pam(
            &sched,
            &pam,
            0i128,
            &|&s, sz| (sz <= 32).then_some(s),
            &|&_k, &v| i128::from(v),
            &|a, b| a + b,
        ),
        60_300
    );

    // Seq<f64, ExactF64Sum> O(1) exact cached sum + Seq<f64, SizeOnly> canonical/compensated/exact.
    let mut fvals = vec![0.1f64; 257];
    fvals[0] = 1e16;
    fvals[256] = -1e16;
    let fseq_exact: Seq<f64, ExactF64Sum> = Seq::from_vec(fvals.clone())?;
    let fseq_plain: Seq<f64, SizeOnly> = Seq::from_vec(fvals.clone())?;
    let empty_fseq: Seq<f64, SizeOnly> = Seq::new();

    assert_eq!(
        par_fold_seq_exact_cached(&fseq_exact).to_bits(),
        par_fold_f64_exact(&sched, &fvals).to_bits()
    );
    assert_eq!(
        par_fold_seq_f64_canonical(&sched, &fseq_plain, F64ReduceOp::Add).map(f64::to_bits),
        par_fold_f64_canonical(&sched, &fvals, F64ReduceOp::Add).map(f64::to_bits)
    );
    assert_eq!(
        par_fold_seq_f64_compensated(&sched, &fseq_plain).to_bits(),
        par_fold_f64_compensated(&sched, &fvals).to_bits()
    );
    assert_eq!(
        par_fold_seq_f64_exact(&sched, &fseq_plain).to_bits(),
        par_fold_f64_exact(&sched, &fvals).to_bits()
    );
    assert_eq!(
        par_fold_seq_f64_canonical(&sched, &empty_fseq, F64ReduceOp::Add).map(f64::to_bits),
        Some((-0.0f64).to_bits())
    );
    assert_eq!(
        par_fold_seq_f64_compensated(&sched, &empty_fseq).to_bits(),
        (-0.0f64).to_bits()
    );
    assert_eq!(
        par_fold_seq_f64_exact(&sched, &empty_fseq).to_bits(),
        (-0.0f64).to_bits()
    );
    Ok(())
}

//! Hardware-PMU `1x -> 8x` scaling benchmarks for `par_fold*` verifying:
//! - `BytesExpectation::ExpectZero` (`0 -> 0` heap bytes) on `f64` leaf reductions
//!   (`par_fold_f64_canonical`, `par_fold_f64_compensated`, `par_fold_f64_exact`),
//! - `O(n)` / `O(n log n)` retired instructions on parallel map-reduce, `Seq`
//!   subtree-parallel reduction, and canonical binary-tree parallel prefix scan
//!   (returning outputs to benchkit for deferred drop outside measurement),
//! - genuinely promoted multi-worker scaling (`stats.promoted_tasks > 0`) metered
//!   via `check_scaling_with_threads` across all worker threads, PLUS a
//!   worker-only `O(n^2)` negative control catching excess work executed solely
//!   on worker threads!

use std::hint::black_box;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::Duration;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, assert_bytes_ratio, assert_work_expectation,
    check_scaling, check_scaling_with_threads, measure_with_threads, nlogn_ratio_limit,
};
use zed_rt::{
    F64ReduceOp, HeartbeatConfig, HeartbeatScheduler, ScanKind, Seq, SumI64,
    par_fold_f64_canonical, par_fold_f64_compensated, par_fold_f64_exact, par_fold_map,
    par_fold_seq_canonical, par_scan_canonical,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn assert_linear_report(
    report: &ScalingReport,
    bytes_exp: BytesExpectation,
    max_work_ratio: f64,
) -> Result<(), BenchError> {
    println!(
        "{}: {:?} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio,
    );
    assert_bytes_ratio(report, bytes_exp)?;
    assert_work_expectation(report, WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        report.work_ratio <= max_work_ratio,
        "{} work_ratio {:.2}x > {:.2}x",
        report.name,
        report.work_ratio,
        max_work_ratio
    );
    if matches!(bytes_exp, BytesExpectation::MustAllocate) {
        assert!(
            report.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO),
            "{} bytes_ratio {:?} > {:.1}x",
            report.name,
            report.bytes_ratio,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

fn make_zero_alloc_sched() -> Result<HeartbeatScheduler, zed_rt::HeartbeatError> {
    HeartbeatScheduler::new(HeartbeatConfig::manual(4, Duration::from_millis(10)))
}

fn make_f64_data(n: usize) -> Vec<f64> {
    (0..n).map(|i| ((i % 97) as f64) * 0.125 - 3.5).collect()
}

#[test]
fn zed_rt_par_fold_scaling_suite() -> Result<(), Box<dyn std::error::Error>> {
    let sched = make_zero_alloc_sched()?;

    // 1. Canonical f64 leaf reduction: ZERO heap allocations + O(n) instructions!
    let r_canon = check_scaling(
        "zed_rt_par_fold_f64_canonical_zero_alloc",
        4096,
        3,
        make_f64_data,
        |data| par_fold_f64_canonical(&sched, data, F64ReduceOp::Add),
    )?;
    assert_linear_report(&r_canon, BytesExpectation::ExpectZero, PREFERRED_RATIO)?;

    // 2. Compensated Neumaier f64 reduction: ZERO heap allocations + O(n) instructions!
    let r_comp = check_scaling(
        "zed_rt_par_fold_f64_compensated_zero_alloc",
        4096,
        3,
        make_f64_data,
        |data| par_fold_f64_compensated(&sched, data),
    )?;
    assert_linear_report(&r_comp, BytesExpectation::ExpectZero, PREFERRED_RATIO)?;

    // 3. Exact 34-limb superaccumulator f64 reduction: ZERO heap allocations + O(n) instructions!
    let r_exact = check_scaling(
        "zed_rt_par_fold_f64_exact_zero_alloc",
        2048,
        3,
        make_f64_data,
        |data| par_fold_f64_exact(&sched, data),
    )?;
    assert_linear_report(&r_exact, BytesExpectation::ExpectZero, PREFERRED_RATIO)?;

    // 4. Fused generic par_fold_map: ZERO heap allocations + O(n) instructions!
    let r_map = check_scaling(
        "zed_rt_par_fold_map_zero_alloc",
        4096,
        3,
        |n| (0..n as i64).collect::<Vec<_>>(),
        |data| {
            par_fold_map(&sched, data, 0i64, &|&x| x.wrapping_mul(3) ^ 7, &|a, b| {
                a.wrapping_add(b)
            })
        },
    )?;
    assert_linear_report(&r_map, BytesExpectation::ExpectZero, PREFERRED_RATIO)?;

    // 5. Direct Seq canonical parallel reduction: O(n) work & O(n) borrowed-ref bytes!
    let r_seq = check_scaling(
        "zed_rt_par_fold_seq_canonical",
        2048,
        3,
        |n| Seq::<i64, SumI64>::from_vec((0..n as i64).collect()).unwrap_or_default(),
        |seq| par_fold_seq_canonical(&sched, seq, 0i64, &|a, b| a.wrapping_add(b)),
    )?;
    assert_linear_report(&r_seq, BytesExpectation::MustAllocate, PREFERRED_RATIO)?;

    // 6. Canonical binary-tree parallel prefix scan: O(n log n) work & O(n) bytes,
    //    returning the output `Vec<i64>` directly to benchkit for deferred drop!
    let r_scan = check_scaling(
        "zed_rt_par_scan_canonical_tree",
        4096,
        3,
        |n| (0..n as i64).collect::<Vec<_>>(),
        |data| {
            par_scan_canonical(
                &sched,
                data,
                ScanKind::Inclusive,
                &|| 0i64,
                &|&v| v,
                &|a, b| a.wrapping_add(b),
            )
        },
    )?;
    let scan_ceiling = nlogn_ratio_limit(4096, 0.03).min(HARD_LIMIT_RATIO);
    assert_linear_report(&r_scan, BytesExpectation::MustAllocate, scan_ceiling)?;

    // Shut down the inline scheduler before spawning the promoted multi-worker pool
    // so `/proc/self/task` contains strictly the active worker pool threads.
    sched.shutdown();

    // 7. Cold-start zero-allocation promotion check (no warmup!) + genuinely
    //    promoted multi-worker scaling (`deterministic(4, 1)` +
    //    `check_scaling_with_threads` summing hardware RetiredInstructions across
    //    main + all 4 live worker threads!).
    let par_sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 1))?;
    let cold_data: Vec<i64> = (0..1024).collect();
    let (_cold_sum, cold_sample) = measure_with_threads(|| {
        par_fold_map(&par_sched, &cold_data, 0i64, &|&x| x, &|a, b| {
            a.wrapping_add(b)
        })
    })?;
    assert_eq!(
        cold_sample.bytes, 0,
        "cold-start active heartbeat promotions must allocate 0 heap bytes, got {}",
        cold_sample.bytes
    );
    assert!(
        par_sched.stats().promoted_tasks > 0,
        "expected cold-start promoted_tasks > 0"
    );
    let main_tid = std::thread::current().id();
    let promoted_worker_hits = AtomicUsize::new(0);
    let stats_before = par_sched.stats();
    let r_promoted = check_scaling_with_threads(
        "zed_rt_par_fold_promoted_multiworker_1x_to_8x",
        4096,
        3,
        |n| (0..n as i64).collect::<Vec<_>>(),
        |data| {
            par_fold_map(
                &par_sched,
                data,
                0i64,
                &|&x| {
                    if std::thread::current().id() != main_tid {
                        promoted_worker_hits.fetch_add(1, Ordering::Relaxed);
                    }
                    let mut acc = x;
                    for k in 0..32i64 {
                        acc = acc.wrapping_mul(6364136223846793005).wrapping_add(k ^ 1);
                    }
                    black_box(acc)
                },
                &|a, b| a.wrapping_add(b),
            )
        },
    )?;
    let stats_after = par_sched.stats();
    let promoted_delta = stats_after.promoted_tasks - stats_before.promoted_tasks;
    let stolen_delta = stats_after.stolen_tasks - stats_before.stolen_tasks;
    let worker_hits = promoted_worker_hits.load(Ordering::Relaxed);
    println!(
        "promoted_multiworker stats: promoted_delta={promoted_delta} stolen_delta={stolen_delta} worker_hits={worker_hits}"
    );
    assert!(
        promoted_delta > 0,
        "expected genuine promoted_tasks > 0 during multi-worker scaling benchmark"
    );
    assert!(
        stolen_delta > 0 && worker_hits > 0,
        "expected real worker-thread participation (stolen_delta={stolen_delta}, worker_hits={worker_hits})"
    );
    #[cfg(target_os = "linux")]
    assert_eq!(r_promoted.metric, WorkMetric::RetiredInstructions);
    assert_linear_report(&r_promoted, BytesExpectation::ExpectZero, PREFERRED_RATIO)?;

    // 8. Negative control: O(n^2) excess work running ONLY on a promoted worker
    //    thread (main thread does strictly O(n)) MUST be caught by
    //    `check_scaling_with_threads` as `BenchError::WorkLimitExceeded`!
    let neg_worker_hits = AtomicUsize::new(0);
    let neg_before = par_sched.stats().promoted_tasks;
    let neg_res = check_scaling_with_threads(
        "zed_rt_par_fold_worker_only_quadratic_negative_control",
        512,
        2,
        |n| (0..n as i64).collect::<Vec<_>>(),
        |data| {
            let n = data.len();
            let quad_fired = AtomicBool::new(false);
            par_fold_map(
                &par_sched,
                data,
                0i64,
                &|&x| {
                    let mut acc = x;
                    if std::thread::current().id() != main_tid
                        && !quad_fired.swap(true, Ordering::AcqRel)
                    {
                        neg_worker_hits.fetch_add(1, Ordering::Relaxed);
                        for i in 0..n as i64 {
                            for j in 0..n as i64 {
                                acc = acc.wrapping_add(black_box(x ^ i ^ j));
                            }
                        }
                    } else {
                        for k in 0..64i64 {
                            acc = acc.wrapping_add(black_box(x ^ k));
                        }
                    }
                    acc
                },
                &|a, b| a.wrapping_add(b),
            )
        },
    );
    assert!(
        par_sched.stats().promoted_tasks > neg_before
            && neg_worker_hits.load(Ordering::Relaxed) >= 4,
        "negative control must actually execute O(n^2) work on promoted worker threads (hits={})",
        neg_worker_hits.load(Ordering::Relaxed)
    );
    assert!(
        matches!(neg_res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected worker-only quadratic negative control to fail WorkLimitExceeded, got {neg_res:?}"
    );

    par_sched.shutdown();
    Ok(())
}

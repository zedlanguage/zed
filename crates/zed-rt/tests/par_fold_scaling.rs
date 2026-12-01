//! Hardware-PMU `1x -> 8x` scaling benchmarks for `par_fold*` verifying:
//! - `BytesExpectation::ExpectZero` (`0 -> 0` heap bytes) on `f64` leaf reductions
//!   (`par_fold_f64_canonical`, `par_fold_f64_compensated`, `par_fold_f64_exact`),
//! - `O(n)` (`<= 9.0x`) retired instructions on parallel map-reduce, `Seq`
//!   subtree-parallel reduction, and Blelloch parallel prefix scan.

use std::hint::black_box;
use std::time::Duration;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, assert_bytes_ratio, assert_work_expectation, check_scaling,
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
        report.work_ratio <= PREFERRED_RATIO,
        "{} work_ratio {:.2}x > {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO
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
        |data| {
            let out = par_fold_f64_canonical(&sched, data, F64ReduceOp::Add);
            let _ = black_box(out);
        },
    )?;
    assert_linear_report(&r_canon, BytesExpectation::ExpectZero)?;

    // 2. Compensated Neumaier f64 reduction: ZERO heap allocations + O(n) instructions!
    let r_comp = check_scaling(
        "zed_rt_par_fold_f64_compensated_zero_alloc",
        4096,
        3,
        make_f64_data,
        |data| {
            let out = par_fold_f64_compensated(&sched, data);
            let _ = black_box(out);
        },
    )?;
    assert_linear_report(&r_comp, BytesExpectation::ExpectZero)?;

    // 3. Exact 34-limb superaccumulator f64 reduction: ZERO heap allocations + O(n) instructions!
    let r_exact = check_scaling(
        "zed_rt_par_fold_f64_exact_zero_alloc",
        2048,
        3,
        make_f64_data,
        |data| {
            let out = par_fold_f64_exact(&sched, data);
            let _ = black_box(out);
        },
    )?;
    assert_linear_report(&r_exact, BytesExpectation::ExpectZero)?;

    // 4. Fused generic par_fold_map: ZERO heap allocations + O(n) instructions!
    let r_map = check_scaling(
        "zed_rt_par_fold_map_zero_alloc",
        4096,
        3,
        |n| (0..n as i64).collect::<Vec<_>>(),
        |data| {
            let out = par_fold_map(&sched, data, 0i64, &|&x| x.wrapping_mul(3) ^ 7, &|a, b| {
                a.wrapping_add(b)
            });
            let _ = black_box(out);
        },
    )?;
    assert_linear_report(&r_map, BytesExpectation::ExpectZero)?;

    // 5. Direct Seq canonical parallel reduction: O(n) work & O(n) borrowed-ref bytes!
    let r_seq = check_scaling(
        "zed_rt_par_fold_seq_canonical",
        2048,
        3,
        |n| Seq::<i64, SumI64>::from_vec((0..n as i64).collect()).unwrap_or_default(),
        |seq| {
            let out = par_fold_seq_canonical(&sched, seq, 0i64, &|a, b| a.wrapping_add(b));
            let _ = black_box(out);
        },
    )?;
    assert_linear_report(&r_seq, BytesExpectation::MustAllocate)?;

    // 6. Parallel Blelloch canonical prefix scan: O(n) work & O(n) bytes!
    let r_scan = check_scaling(
        "zed_rt_par_scan_canonical_blelloch",
        2048,
        3,
        |n| (0..n as i64).collect::<Vec<_>>(),
        |data| {
            let out = par_scan_canonical(
                &sched,
                data,
                ScanKind::Inclusive,
                &|| 0i64,
                &|&v| v,
                &|a, b| a.wrapping_add(b),
            );
            let _ = black_box(out.len());
        },
    )?;
    assert_linear_report(&r_scan, BytesExpectation::MustAllocate)?;
    Ok(())
}

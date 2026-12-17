//! Hardware-PMU `1x -> 8x` self-scaling and negative-control suite for
//! `zed-benchkit` optimization barriers (`black_box`, `keep`) and zero-allocation
//! [`ThroughputReport`].

#![forbid(unsafe_code)]

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    ThroughputReport, ThroughputUnit, WorkExpectation, WorkMetric, black_box, check_scaling,
    evaluate_measurements, keep,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

#[inline(always)]
fn must_ok<T, E: std::fmt::Debug>(res: Result<T, E>) -> T {
    match res {
        Ok(val) => val,
        Err(err) => unreachable!("unexpected error: {err:?}"),
    }
}

/// Pure triangular-sum loop without an internal barrier: under release
/// optimization (`--profile bench-test`), LLVM folds this into closed-form `O(1)`.
fn sum_without_barrier(n: usize) -> u64 {
    let mut acc = 0u64;
    for i in 0..n as u64 {
        acc = acc.wrapping_add(i.wrapping_mul(3).wrapping_add(1));
    }
    acc
}

/// Same arithmetic loop with `black_box` preventing closed-form folding.
fn sum_with_barrier(n: usize) -> u64 {
    let mut acc = 0u64;
    for i in 0..n as u64 {
        acc = acc.wrapping_add(black_box(i).wrapping_mul(3).wrapping_add(1));
    }
    acc
}

#[test]
fn black_box_keep_and_throughput_pmu_scaling_and_negative_controls() {
    // 1. Positive control: `black_box` prevents DCE / closed-form folding so the
    //    linear loop passes `WorkExpectation::Linear { min_ratio: 5.0 }` and
    //    `BytesExpectation::ExpectZero`, with `ThroughputReport` invariant (~1.0x).
    let n_small = 8_192usize;
    let rep = must_ok(check_scaling(
        "benchkit_black_box_linear",
        n_small,
        3,
        |n| n,
        |&n| black_box(sum_with_barrier(n)),
    ));
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "work ratio {:.2}x > {:.1}x",
        rep.work_ratio,
        PREFERRED_RATIO
    );
    must_ok(rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 }));
    must_ok(rep.assert_bytes(BytesExpectation::ExpectZero));

    let tr = must_ok(rep.throughput(
        ThroughputUnit::Elements,
        n_small as u64,
        (n_small * zed_benchkit::FACTOR) as u64,
    ));
    assert!(
        tr.per_unit_ratio <= 1.35,
        "linear per-unit work ratio {:.2}x drifted unexpectedly",
        tr.per_unit_ratio
    );
    assert_eq!(tr.heap_bytes_per_unit(), 0.0);

    // 2. Negative control: omitting `black_box` on a constant-foldable pure loop
    //    collapses under `--profile bench-test` (opt-level = 3) and is caught by
    //    `WorkExpectation::Linear { min_ratio: 5.0 }`.
    let unguarded = must_ok(check_scaling(
        "benchkit_unguarded_dce_neg",
        n_small,
        3,
        |n| n,
        |&n| {
            let v = sum_without_barrier(n);
            let _ = std::hint::black_box(v);
            v
        },
    ));
    #[cfg(not(debug_assertions))]
    {
        let dce_err = unguarded.assert_work(WorkExpectation::Linear { min_ratio: 5.0 });
        assert!(
            matches!(dce_err, Err(BenchError::WorkBelowMinimum { .. })),
            "expected LLVM closed-form DCE to trip WorkBelowMinimum under bench-test, got ratio {:.2}x ({dce_err:?})",
            unguarded.work_ratio
        );
    }
    #[cfg(debug_assertions)]
    {
        let _ = unguarded;
    }

    // 3. `black_box` / `keep` single-call overhead is O(1) (`<= 1.5x`) and zero-alloc.
    let barrier_rep = must_ok(check_scaling(
        "benchkit_barrier_o1_overhead",
        1_024,
        3,
        |n| vec![0u64; n],
        |buf| {
            let mut slot = buf[0];
            for _ in 0..4_096 {
                slot = black_box(slot.wrapping_add(1));
                keep(&slot);
            }
            keep(buf);
            slot
        },
    ));
    must_ok(barrier_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }));
    must_ok(barrier_rep.assert_bytes(BytesExpectation::ExpectZero));

    // 4. `ThroughputReport::from_scaling` allocates strictly zero heap bytes across
    //    1x -> 8x invocations (`BytesExpectation::ExpectZero`).
    let sample_report: ScalingReport = must_ok(evaluate_measurements(
        "sample_kernel",
        1_000,
        8_000,
        WorkMetric::RetiredInstructions,
        (50_000, 4_096),
        (400_000, 32_768),
    ));
    let tp_scale = must_ok(check_scaling(
        "benchkit_throughput_report_zero_alloc",
        4_096,
        3,
        |n| (n, sample_report.clone()),
        |(n, base)| {
            let mut acc = 0.0f64;
            for i in 1..=(*n as u64) {
                let r = must_ok(ThroughputReport::from_scaling(
                    base,
                    ThroughputUnit::Bytes,
                    black_box(i),
                    black_box(i * 8),
                ));
                acc += r.per_unit_ratio;
            }
            black_box(acc)
        },
    ));
    assert!(tp_scale.work_ratio <= PREFERRED_RATIO);
    must_ok(tp_scale.assert_work(WorkExpectation::Linear { min_ratio: 5.0 }));
    must_ok(tp_scale.assert_bytes(BytesExpectation::ExpectZero));

    // 5. Negative control: zero counts return `Err(BenchError::InvalidSize)`.
    assert!(matches!(
        ThroughputReport::from_scaling(&sample_report, ThroughputUnit::Flops, 0, 8),
        Err(BenchError::InvalidSize { count_small: 0, .. })
    ));
    assert!(matches!(
        ThroughputReport::from_scaling(&sample_report, ThroughputUnit::Flops, 8, 0),
        Err(BenchError::InvalidSize { count_large: 0, .. })
    ));
}

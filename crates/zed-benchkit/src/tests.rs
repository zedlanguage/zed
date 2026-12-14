use std::ffi::OsStr;
#[cfg(target_os = "linux")]
use std::path::Path;

use super::measure::{
    BestSamples, MeasurementGuard, RawSample, accumulate_sample, parse_pmu_env_value,
    select_coupled_metric, select_coupled_metric_3, validate_pmu_count_and_time,
};
#[cfg(target_os = "linux")]
use super::pmu::discover_sibling_tids_in;
use super::pmu::{
    PmuSession, aggregate_thread_pmu_counts, collect_thread_counters, parse_proc_stat_tid,
    validate_counter_read, validate_sibling_pmu_count_and_time,
};
use super::*;

fn id_usize(n: usize) -> usize {
    n
}

fn noop_ref(n: &usize) -> usize {
    *n
}

/// Runs all live `check_scaling*` unit checks sequentially inside one `#[test]`
/// so parallel `cargo test` threads never race on the process-global
/// [`MeasurementGuard`], while explicitly verifying concurrent acquisition fails.
#[test]
fn live_scaling_checks_fresh_three_point_and_concurrency_guard() {
    // 1. Linear workload passes and quadratic negative control fails.
    let ok = check_scaling(
        "linear_sum",
        4_000,
        3,
        |n| (0..n as u64).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0u64;
            for &x in xs {
                acc = acc.wrapping_add(x);
            }
            acc
        },
    )
    .unwrap();
    assert!(ok.work_ratio < HARD_LIMIT_RATIO);
    assert!(
        ok.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok()
    );

    let bad = check_scaling(
        "quadratic_negative_control",
        200,
        2,
        |n| (0..n as u64).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0u64;
            for &x in xs {
                for &y in xs {
                    acc = acc.wrapping_add(x ^ y);
                }
            }
            acc
        },
    );
    assert!(matches!(bad, Err(BenchError::WorkLimitExceeded { .. })));

    // 2. Fresh owned inputs built outside measurement.
    let mut setup_calls = 0usize;
    let rep = check_scaling_fresh(
        "fresh_sort",
        1_024,
        3,
        |n| {
            setup_calls += 1;
            (0..n as u64).rev().collect::<Vec<_>>()
        },
        |mut xs| {
            xs.sort_unstable();
            xs[0] ^ xs[xs.len() - 1]
        },
    )
    .unwrap();
    assert!(rep.work_ratio < HARD_LIMIT_RATIO);
    assert_eq!(setup_calls, 8);

    // Exercise `reps == 1` path on `check_scaling_fresh` (no warmup call).
    let mut single_calls = 0usize;
    let single_rep = check_scaling_fresh(
        "fresh_single_rep",
        1_024,
        1,
        |n| {
            single_calls += 1;
            (0..n as u64).collect::<Vec<_>>()
        },
        |xs| xs.iter().copied().fold(0u64, u64::wrapping_add),
    )
    .unwrap();
    assert!(single_rep.work_ratio < HARD_LIMIT_RATIO);
    assert_eq!(single_calls, 2);

    // 3. Opt-in 3-point `(n, 8n, 64n)` check on linear workload (`S1-04`).
    let tp = check_scaling_three_point(
        "three_point_linear",
        2_048,
        2,
        0.20,
        |n| (0..n as u64).collect::<Vec<_>>(),
        |xs| xs.iter().copied().fold(0u64, u64::wrapping_add),
    )
    .unwrap();
    assert!(tp.first.work_ratio < HARD_LIMIT_RATIO);
    assert!(tp.second.work_ratio < HARD_LIMIT_RATIO);
    assert!(tp.acceleration <= tp.max_acceleration);

    // 4. Input validation errors (zero n & overflow) across all entry points.
    assert_eq!(
        check_scaling("z", 0, 1, id_usize, noop_ref),
        Err(BenchError::ZeroInputSize {
            name: "z".to_owned()
        })
    );
    assert_eq!(
        check_scaling("ovf", usize::MAX, 1, id_usize, noop_ref),
        Err(BenchError::InputOverflow {
            name: "ovf".to_owned(),
            n: usize::MAX,
        })
    );
    assert_eq!(
        check_scaling_fresh("zf", 0, 1, id_usize, id_usize),
        Err(BenchError::ZeroInputSize {
            name: "zf".to_owned()
        })
    );
    assert_eq!(
        check_scaling_three_point("tp_ovf", usize::MAX / 16, 1, 0.1, id_usize, noop_ref),
        Err(BenchError::InputOverflow {
            name: "tp_ovf".to_owned(),
            n: usize::MAX / 16,
        })
    );
    assert_eq!(
        check_scaling_three_point("tp_zero", 0, 1, 0.1, id_usize, noop_ref),
        Err(BenchError::ZeroInputSize {
            name: "tp_zero".to_owned()
        })
    );
    assert_eq!(
        check_scaling_allocating("alloc_zero_n", 0, 1, id_usize, noop_ref),
        Err(BenchError::ZeroInputSize {
            name: "alloc_zero_n".to_owned()
        })
    );
    assert_eq!(noop_ref(&id_usize(7)), 7);
    let _alloc = CountingAllocator;

    // 5. Process-global concurrency guard: overlapping calls fail cleanly without allocating.
    let held = MeasurementGuard::acquire().unwrap();
    assert_eq!(
        check_scaling("nested_shared", 64, 1, id_usize, noop_ref),
        Err(BenchError::ConcurrentMeasurement)
    );
    assert_eq!(
        check_scaling_fresh("nested_fresh", 64, 1, id_usize, id_usize),
        Err(BenchError::ConcurrentMeasurement)
    );
    assert_eq!(
        check_scaling_three_point("nested_tp", 64, 1, 0.1, id_usize, noop_ref),
        Err(BenchError::ConcurrentMeasurement)
    );
    drop(held);

    // After releasing the guard, subsequent measurements succeed again.
    let alloc_err = check_scaling_allocating("no_alloc", 64, 1, |n| n, |&n| n + 1);
    assert_eq!(
        alloc_err,
        Err(BenchError::UnexpectedZeroBytes {
            name: "no_alloc".to_owned()
        })
    );

    // 6. Multi-thread PMU helpers: `measure_with_threads` & `check_scaling_with_threads`.
    assert_eq!(
        check_scaling_with_threads("thr_zero", 0, 1, id_usize, noop_ref),
        Err(BenchError::ZeroInputSize {
            name: "thr_zero".to_owned()
        })
    );
    let held2 = MeasurementGuard::acquire().unwrap();
    assert_eq!(
        check_scaling_with_threads("nested_thr", 64, 1, id_usize, noop_ref),
        Err(BenchError::ConcurrentMeasurement)
    );
    assert_eq!(
        measure_with_threads(|| 1u64),
        Err(BenchError::ConcurrentMeasurement)
    );
    drop(held2);

    let (m_out, m_sample) = measure_with_threads(|| {
        let mut s = 0u64;
        for i in 0..4_000u64 {
            s = s.wrapping_add(black_box(i));
        }
        s
    })
    .unwrap();
    assert!(m_out > 0 && m_sample.work > 0);

    let thr_ok = check_scaling_with_threads(
        "thr_linear",
        4_000,
        2,
        |n| (0..n as u64).collect::<Vec<_>>(),
        |xs| xs.iter().copied().fold(0u64, u64::wrapping_add),
    )
    .unwrap();
    assert!(thr_ok.work_ratio < HARD_LIMIT_RATIO);
}

#[test]
fn multicore_pmu_helper_unit_coverage() {
    assert_eq!(parse_proc_stat_tid("12345 (worker) S 1 2"), Some(12345));
    assert_eq!(parse_proc_stat_tid(""), None);
    assert_eq!(parse_proc_stat_tid("not_a_tid (worker) S"), None);

    // Idle sibling (`0, 0, 0`) is valid; multiplexed sibling (`enabled != running`) is rejected.
    assert_eq!(validate_sibling_pmu_count_and_time(0, 0, 0), Some(0));
    assert_eq!(
        validate_sibling_pmu_count_and_time(500, 100, 100),
        Some(500)
    );
    assert_eq!(validate_sibling_pmu_count_and_time(500, 100, 99), None);

    // Aggregation sums all threads and fails closed on any None, overflow, or zero total.
    assert_eq!(
        aggregate_thread_pmu_counts(Some(100), [Some(0), Some(250)]),
        Some(350)
    );
    assert_eq!(aggregate_thread_pmu_counts(None, [Some(100)]), None);
    assert_eq!(aggregate_thread_pmu_counts(Some(100), [None]), None);
    assert_eq!(aggregate_thread_pmu_counts(Some(u64::MAX), [Some(1)]), None);
    assert_eq!(aggregate_thread_pmu_counts(Some(0), [Some(0)]), None);

    // `collect_thread_counters`: handles single-thread, exited sibling (`NotFound`),
    // permission failure on sibling (`None`), and self open failure (`None`).
    assert_eq!(
        collect_thread_counters(false, &[10, 20], |tid| Ok(tid.unwrap_or(0))),
        Some((0, vec![]))
    );
    assert_eq!(
        collect_thread_counters(true, &[10, 20, 30], |tid| match tid {
            None => Ok(0),
            Some(20) => Err(std::io::Error::new(std::io::ErrorKind::NotFound, "exited")),
            Some(id) => Ok(id),
        }),
        Some((0, vec![10, 30]))
    );
    assert_eq!(
        collect_thread_counters(true, &[10], |tid| match tid {
            None => Ok(0),
            Some(_) => Err(std::io::Error::new(
                std::io::ErrorKind::PermissionDenied,
                "denied"
            )),
        }),
        None
    );
    assert_eq!(
        collect_thread_counters::<i32>(true, &[10], |_| Err(std::io::Error::new(
            std::io::ErrorKind::PermissionDenied,
            "denied"
        ))),
        None
    );

    let mut disabled = PmuSession::disabled();
    assert!(!disabled.enable());
    assert_eq!(disabled.stop_and_read(), None);

    #[cfg(target_os = "linux")]
    {
        assert!(
            discover_sibling_tids_in(
                Path::new("/proc/thread-self/stat"),
                Path::new("/proc/self/task"),
            )
            .is_ok()
        );
        // Fail closed on missing stat file, unparseable stat file, missing task dir,
        // and per-entry directory iteration error.
        assert!(
            discover_sibling_tids_in(
                Path::new("/nonexistent/zed_benchkit_stat"),
                Path::new("/proc/self/task"),
            )
            .is_err()
        );
        let bad_stat =
            std::env::temp_dir().join(format!("zed_benchkit_bad_stat_{}.txt", std::process::id()));
        std::fs::write(&bad_stat, "not-a-tid (worker) R").expect("write bad stat");
        let bad_stat_res = discover_sibling_tids_in(&bad_stat, Path::new("/proc/self/task"));
        let _ = std::fs::remove_file(&bad_stat);
        assert!(bad_stat_res.is_err());

        assert!(
            discover_sibling_tids_in(
                Path::new("/proc/thread-self/stat"),
                Path::new("/nonexistent/zed_benchkit_task"),
            )
            .is_err()
        );

        let ok_tids = crate::pmu::collect_sibling_tids(
            42,
            [
                Ok(std::ffi::OsString::from("42")),
                Ok(std::ffi::OsString::from("99")),
                Ok(std::ffi::OsString::from("not_numeric")),
                Ok(std::ffi::OsString::from("17")),
            ],
        )
        .expect("collect_sibling_tids");
        assert_eq!(ok_tids, vec![17, 99]);

        let err_tids = crate::pmu::collect_sibling_tids(
            42,
            [
                Ok(std::ffi::OsString::from("17")),
                Err(std::io::Error::new(
                    std::io::ErrorKind::PermissionDenied,
                    "entry read failed",
                )),
            ],
        );
        assert!(err_tids.is_err());

        // `PmuSession::open_with_paths(true, ...)` MUST fail closed (disabled counters)
        // when sibling thread discovery errors, instead of silently counting only self.
        let mut failed_sess = PmuSession::open_with_paths(
            true,
            Path::new("/nonexistent/zed_benchkit_stat"),
            Path::new("/proc/self/task"),
        );
        assert!(!failed_sess.enable());
        assert_eq!(failed_sess.stop_and_read(), None);
    }
}

#[test]
fn metric_coupling_never_mixes_instructions_and_nanos() {
    let raw = |instrs, nanos, bytes| RawSample {
        instrs,
        nanos,
        bytes,
    };
    let mut small = BestSamples::default();
    accumulate_sample(&mut small, raw(Some(100_000), 8_000, 512));
    accumulate_sample(&mut small, raw(None, 7_500, 512));
    accumulate_sample(&mut small, raw(Some(95_000), 7_800, 512));
    assert_eq!(small.instrs, Some((95_000, 512)));
    assert_eq!(small.nanos, Some((7_500, 512)));

    let large_ok = BestSamples {
        instrs: Some((760_000, 4_096)),
        nanos: Some((60_000, 4_096)),
    };
    let huge_ok = BestSamples {
        instrs: Some((6_080_000, 32_768)),
        nanos: Some((480_000, 32_768)),
    };
    assert_eq!(
        select_coupled_metric(small, large_ok),
        (
            WorkMetric::RetiredInstructions,
            (95_000, 512),
            (760_000, 4_096)
        )
    );
    assert_eq!(
        select_coupled_metric_3(small, large_ok, huge_ok),
        (
            WorkMetric::RetiredInstructions,
            [(95_000, 512), (760_000, 4_096), (6_080_000, 32_768)],
        )
    );

    let large_wall_only = BestSamples {
        instrs: None,
        nanos: Some((60_000, 4_096)),
    };
    assert_eq!(
        select_coupled_metric(small, large_wall_only),
        (WorkMetric::WallNanos, (7_500, 512), (60_000, 4_096))
    );
    assert_eq!(
        select_coupled_metric_3(small, large_wall_only, huge_ok),
        (
            WorkMetric::WallNanos,
            [(7_500, 512), (60_000, 4_096), (480_000, 32_768)],
        )
    );

    let small_wall_only = BestSamples {
        instrs: None,
        nanos: Some((7_500, 512)),
    };
    assert_eq!(
        select_coupled_metric(small_wall_only, large_ok),
        (WorkMetric::WallNanos, (7_500, 512), (60_000, 4_096))
    );
    assert_eq!(
        select_coupled_metric(small_wall_only, large_wall_only),
        (WorkMetric::WallNanos, (7_500, 512), (60_000, 4_096))
    );

    // `A1-06`: partially scheduled / multiplexed PMU counters are rejected.
    assert_eq!(validate_pmu_count_and_time(1_000, 500, 500), Some(1_000));
    assert_eq!(validate_pmu_count_and_time(1_000, 500, 250), None);
    assert_eq!(validate_pmu_count_and_time(1_000, 500, 0), None);
    assert_eq!(validate_pmu_count_and_time(0, 500, 500), None);

    // `C1-10(3)`: `nanos == 0` never overwrites a valid positive `best.nanos`.
    let mut clock = BestSamples::default();
    accumulate_sample(&mut clock, raw(None, 0, 8));
    assert_eq!(clock.nanos, Some((0, 8)));
    accumulate_sample(&mut clock, raw(None, 500, 16));
    assert_eq!(clock.nanos, Some((500, 16)));
    accumulate_sample(&mut clock, raw(None, 0, 32));
    assert_eq!(clock.nanos, Some((500, 16)));
    accumulate_sample(&mut clock, raw(None, 400, 24));
    assert_eq!(clock.nanos, Some((400, 24)));
}

#[test]
fn evaluation_work_expectations_three_point_and_pmu_policy() {
    // Zero measurement, normal bytes overflow, and 0 -> >0 infinite byte jump (`S1-17`).
    let zero_work = evaluate_measurements(
        "zw",
        10,
        80,
        WorkMetric::RetiredInstructions,
        (0, 0),
        (0, 0),
    );
    assert!(matches!(zero_work, Err(BenchError::ZeroMeasurement { .. })));

    let bytes_bad = evaluate_measurements(
        "b",
        10,
        80,
        WorkMetric::RetiredInstructions,
        (100, 100),
        (800, 1_100),
    );
    assert!(matches!(
        bytes_bad,
        Err(BenchError::BytesLimitExceeded { .. })
    ));

    let zero_to_nonzero_bytes = evaluate_measurements(
        "z2nz",
        10,
        80,
        WorkMetric::RetiredInstructions,
        (100, 0),
        (800, 8),
    );
    assert_eq!(
        zero_to_nonzero_bytes,
        Err(BenchError::BytesLimitExceeded {
            name: "z2nz".to_owned(),
            bytes_small: 0,
            bytes_large: 8,
            ratio: f64::INFINITY,
        })
    );

    // Byte expectations & preferred threshold.
    let near = evaluate_measurements(
        "near",
        10,
        80,
        WorkMetric::RetiredInstructions,
        (100, 100),
        (800, 950),
    )
    .unwrap();
    assert!(near.above_preferred);
    assert_eq!(near.bytes_ratio, Some(9.5));
    assert!(near.assert_bytes(BytesExpectation::MustAllocate).is_ok());
    assert_eq!(
        near.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation {
            name: "near".to_owned(),
            bytes_small: 100,
            bytes_large: 950,
        })
    );

    let zero_bytes = evaluate_measurements(
        "zb",
        10,
        80,
        WorkMetric::RetiredInstructions,
        (100, 0),
        (800, 0),
    )
    .unwrap();
    assert!(
        zero_bytes
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_ok()
    );
    assert_eq!(
        zero_bytes.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes {
            name: "zb".to_owned()
        })
    );

    // `WorkExpectation::{Linear, Sublinear}` (`S1-05`).
    let dce_report = evaluate_measurements(
        "dce",
        100,
        800,
        WorkMetric::RetiredInstructions,
        (1_000, 0),
        (1_100, 0),
    )
    .unwrap();
    assert_eq!(
        dce_report.assert_work(WorkExpectation::Linear { min_ratio: 5.0 }),
        Err(BenchError::WorkBelowMinimum {
            name: "dce".to_owned(),
            work_ratio: 1.1,
            min_ratio: 5.0,
        })
    );
    assert!(
        dce_report
            .assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })
            .is_ok()
    );
    assert_eq!(
        near.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded {
            name: "near".to_owned(),
            work_ratio: 8.0,
            max_ratio: 2.0,
        })
    );

    // `nlogn_ratio_limit` (`S1-04`, `design/06-03 §3.4`).
    assert!((nlogn_ratio_limit(512, 0.0) - (8.0 * 12.0 / 9.0)).abs() < 1e-12);
    assert!((nlogn_ratio_limit(4_096, 0.0) - 10.0).abs() < 1e-12);
    assert!((nlogn_ratio_limit(4_096, 0.05) - 10.5).abs() < 1e-12);
    assert!((nlogn_ratio_limit(1, 0.0) - 32.0).abs() < 1e-12);

    // 3-point validation, step-error propagation, and acceleration checks (`S1-04`).
    let eval3 = |name, n, a, b, c| {
        evaluate_three_point(
            name,
            n,
            WorkMetric::RetiredInstructions,
            (a, 0),
            (b, 0),
            (c, 0),
            0.10,
        )
    };
    assert_eq!(
        eval3("tp_z", 0, 10, 80, 640),
        Err(BenchError::ZeroInputSize {
            name: "tp_z".to_owned()
        })
    );
    assert!(matches!(
        eval3("tp_bad1", 100, 100, 1_200, 9_600),
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    assert!(matches!(
        eval3("tp_bad2", 100, 100, 800, 9_600),
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    // Sneaky small-quadratic (`8.4x -> 10.2x`, accel `1.214x > 1.10x`) trips.
    assert!(matches!(
        eval3("sneaky_quad", 100, 1_000, 8_400, 85_680),
        Err(BenchError::SuperlinearAcceleration { .. })
    ));
    // Clean O(n log n) decelerates (`9.0x -> 8.8x`, accel `0.978 <= 1.10`).
    assert!(
        eval3("clean_nlogn", 100, 1_000, 9_000, 79_200)
            .unwrap()
            .acceleration
            < 1.0
    );
    // Fixed-overhead linear (`c0 + c1*n`, `6.2x -> 7.7x`) does not falsely trip,
    // while superlinear growth (`7.5x -> 9.5x`) still trips cleanly.
    assert!(
        eval3("linear_with_c0", 100, 1_000, 6_200, 47_740)
            .unwrap()
            .acceleration
            <= 1.0
    );
    assert!(matches!(
        eval3("superlinear_from_c0", 100, 1_000, 7_500, 71_250),
        Err(BenchError::SuperlinearAcceleration { .. })
    ));
    // `A1-22` / `C1-10(2)`: 3-point byte acceleration & disappearing bytes (`64 -> 0`).
    let m = WorkMetric::RetiredInstructions;
    assert!(matches!(
        evaluate_three_point(
            "qb",
            100,
            m,
            (100, 1_000),
            (800, 8_400),
            (6_400, 85_680),
            0.10
        ),
        Err(BenchError::SuperlinearBytesAcceleration { .. })
    ));
    let gone = evaluate_measurements("gone", 10, 80, m, (100, 64), (800, 0)).unwrap();
    assert_eq!(
        gone.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes {
            name: "gone".to_owned()
        })
    );

    // PMU policy enforcement & env parser (`S1-06`).
    assert!(enforce_pmu_policy("p", WorkMetric::RetiredInstructions, true).is_ok());
    assert!(enforce_pmu_policy("p", WorkMetric::WallNanos, false).is_ok());
    assert_eq!(
        enforce_pmu_policy("p", WorkMetric::WallNanos, true),
        Err(BenchError::PmuUnavailable {
            name: "p".to_owned()
        })
    );
    assert!(!parse_pmu_env_value(None));
    assert!(!parse_pmu_env_value(Some(OsStr::new("0"))));
    assert!(parse_pmu_env_value(Some(OsStr::new("1"))));
    assert!(parse_pmu_env_value(Some(OsStr::new("true"))));
    assert!(parse_pmu_env_value(Some(OsStr::new("TRUE"))));
    assert!(!parse_pmu_env_value(Some(OsStr::new("false"))));
}

#[test]
fn optimization_barriers_and_throughput_report_unit_coverage() {
    let mut buf = [1u64, 2, 3, 4];
    keep(&buf);
    buf[0] = black_box(buf[0].wrapping_add(41));
    keep(&buf);
    assert_eq!(black_box(buf[0]), 42);

    assert_eq!(ThroughputUnit::Elements.label(), "elements");
    assert_eq!(ThroughputUnit::Bytes.label(), "bytes");
    assert_eq!(ThroughputUnit::Flops.label(), "flops");
    assert_eq!(ThroughputUnit::Elements.per_unit_label(), "elem");
    assert_eq!(ThroughputUnit::Bytes.per_unit_label(), "byte");
    assert_eq!(ThroughputUnit::Flops.per_unit_label(), "flop");
    assert_eq!(format!("{}", ThroughputUnit::Elements), "elements");
    assert_eq!(format!("{}", ThroughputUnit::Bytes), "bytes");
    assert_eq!(format!("{}", ThroughputUnit::Flops), "flops");

    let rep = evaluate_measurements(
        "tp_linear",
        1_000,
        8_000,
        WorkMetric::RetiredInstructions,
        (10_000, 4_000),
        (80_000, 32_000),
    )
    .unwrap();
    let tr = rep
        .throughput(ThroughputUnit::Elements, 1_000, 8_000)
        .unwrap();
    assert_eq!(tr.unit, ThroughputUnit::Elements);
    assert_eq!(tr.metric, WorkMetric::RetiredInstructions);
    assert_eq!(tr.count_small, 1_000);
    assert_eq!(tr.count_large, 8_000);
    assert!((tr.instr_per_unit_small - 10.0).abs() < 1e-12);
    assert!((tr.instr_per_unit_large - 10.0).abs() < 1e-12);
    assert!((tr.per_unit_ratio - 1.0).abs() < 1e-12);
    assert!((tr.heap_bytes_per_unit_small - 4.0).abs() < 1e-12);
    assert!((tr.heap_bytes_per_unit() - 4.0).abs() < 1e-12);
    let rendered = format!("{tr}");
    assert!(rendered.contains("instr/elem"));
    assert!(rendered.contains("bytes/elem"));

    let wall_rep = evaluate_measurements(
        "tp_wall",
        100,
        800,
        WorkMetric::WallNanos,
        (500, 0),
        (4_000, 0),
    )
    .unwrap();
    let wall_tr =
        ThroughputReport::from_scaling(&wall_rep, ThroughputUnit::Flops, 200, 1_600).unwrap();
    assert!(format!("{wall_tr}").contains("ns/flop"));

    // Negative controls: zero counts return `BenchError::InvalidSize`, never NaN/Inf.
    let err_small = ThroughputReport::from_scaling(&rep, ThroughputUnit::Bytes, 0, 8_000);
    assert_eq!(
        err_small,
        Err(BenchError::InvalidSize {
            name: "tp_linear".to_owned(),
            count_small: 0,
            count_large: 8_000,
        })
    );
    assert!(
        format!("{}", err_small.unwrap_err()).contains("requires positive unit counts"),
        "InvalidSize Display must be descriptive"
    );
    let err_large = rep.throughput(ThroughputUnit::Flops, 1_000, 0);
    assert_eq!(
        err_large,
        Err(BenchError::InvalidSize {
            name: "tp_linear".to_owned(),
            count_small: 1_000,
            count_large: 0,
        })
    );

    // Negative control: fabricated zero-work ScalingReport returns ZeroMeasurement.
    let mut zero_work = rep;
    zero_work.work_small = 0;
    assert_eq!(
        ThroughputReport::from_scaling(&zero_work, ThroughputUnit::Elements, 10, 80),
        Err(BenchError::ZeroMeasurement {
            name: "tp_linear".to_owned(),
            work_small: 0,
            work_large: 80_000,
        })
    );

    // `validate_counter_read`: self & sibling Ok, multiplexed, and I/O Err cases.
    assert_eq!(validate_counter_read(Ok((120, 10, 10)), false), Some(120));
    assert_eq!(validate_counter_read(Ok((0, 0, 0)), false), None);
    assert_eq!(validate_counter_read(Ok((0, 0, 0)), true), Some(0));
    assert_eq!(validate_counter_read(Ok((10, 10, 5)), true), None);
    assert_eq!(
        validate_counter_read(Err(std::io::Error::other("read failed")), false),
        None
    );
    assert_eq!(
        validate_counter_read(Err(std::io::Error::other("read failed")), true),
        None
    );
}

#[test]
fn non_finite_tolerance_and_zero_large_work_fail_closed() {
    // Non-finite tolerance (`INFINITY`, `NAN`) fails closed to `0.0` (never disables check).
    assert_eq!(
        nlogn_ratio_limit(64, f64::INFINITY),
        nlogn_ratio_limit(64, 0.0)
    );
    assert_eq!(nlogn_ratio_limit(64, f64::NAN), nlogn_ratio_limit(64, 0.0));
    let inf_err = evaluate_three_point(
        "inf_tol",
        100,
        WorkMetric::RetiredInstructions,
        (1_000, 0),
        (8_000, 0),
        (80_000, 0),
        f64::INFINITY,
    );
    assert!(matches!(
        inf_err,
        Err(BenchError::SuperlinearAcceleration { .. })
    ));

    // Fabricated zero `work_large` in `ThroughputReport::from_scaling` returns `ZeroMeasurement`.
    let mut rep = evaluate_measurements(
        "zero_large_tp",
        100,
        800,
        WorkMetric::RetiredInstructions,
        (1_000, 0),
        (8_000, 0),
    )
    .unwrap();
    rep.work_large = 0;
    assert_eq!(
        ThroughputReport::from_scaling(&rep, ThroughputUnit::Elements, 100, 800),
        Err(BenchError::ZeroMeasurement {
            name: "zero_large_tp".to_owned(),
            work_small: 1_000,
            work_large: 0,
        })
    );
}

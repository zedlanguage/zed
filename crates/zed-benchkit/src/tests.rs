#[cfg(target_os = "linux")]
use std::path::Path;

use super::measure::{
    BestSamples, MeasurementGuard, RawSample, accumulate_sample, byte_delta, select_coupled_metric,
    select_coupled_metric_3, validate_pmu_count_and_time,
};
#[cfg(target_os = "linux")]
use super::pmu::discover_sibling_tids_in;
use super::pmu::{
    LINUX_ESRCH, PmuSession, aggregate_thread_pmu_counts, collect_thread_counters,
    is_exited_thread_error, parse_proc_stat_tid, retry_eintr, validate_sibling_pmu_count_and_time,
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
    // Impossible zero-time nonzero-count sibling reading must fail closed.
    assert_eq!(validate_sibling_pmu_count_and_time(1, 0, 0), None);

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
            Some(20) => Err(std::io::Error::from_raw_os_error(LINUX_ESRCH)),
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
fn pmu_esrch_enoent_retry_eintr_and_byte_delta_wraparound() {
    let esrch = std::io::Error::from_raw_os_error(LINUX_ESRCH);
    let enoent = std::io::Error::new(std::io::ErrorKind::NotFound, "no event");
    assert!(is_exited_thread_error(&esrch));
    assert!(!is_exited_thread_error(&enoent));
    // ENOENT (missing/unsupported event) must fail closed, never skip silently.
    assert_eq!(
        collect_thread_counters(true, &[10], |tid| match tid {
            None => Ok(0),
            Some(_) => Err(std::io::Error::new(
                std::io::ErrorKind::NotFound,
                "unsupported"
            )),
        }),
        None
    );
    // retry_eintr retries transient Interrupted and fails closed on other errors or exhaustion.
    let mut attempts = 0usize;
    let ok = retry_eintr(|| {
        attempts += 1;
        if attempts < 3 {
            Err(std::io::Error::new(std::io::ErrorKind::Interrupted, "sig"))
        } else {
            Ok(42u64)
        }
    });
    assert_eq!(ok.ok(), Some(42));
    assert_eq!(attempts, 3);
    let fail = retry_eintr::<u64>(|| {
        Err(std::io::Error::new(
            std::io::ErrorKind::PermissionDenied,
            "eperm",
        ))
    });
    assert_eq!(
        fail.err().map(|e| e.kind()),
        Some(std::io::ErrorKind::PermissionDenied)
    );
    let exhausted =
        retry_eintr::<u64>(|| Err(std::io::Error::new(std::io::ErrorKind::Interrupted, "loop")));
    assert_eq!(
        exhausted.err().map(|e| e.kind()),
        Some(std::io::ErrorKind::Interrupted)
    );
    // Modulo-2^64 byte delta preserves wraparound instead of saturating to 0.
    assert_eq!(byte_delta(100, 164), 64);
    assert_eq!(byte_delta(u64::MAX - 10, 5), 16);
}

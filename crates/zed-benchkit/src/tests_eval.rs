use std::ffi::OsStr;

use super::measure::parse_pmu_env_value;
use super::pmu::validate_counter_read;
use super::*;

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

#[test]
fn non_positive_tids_rejected_fail_closed() {
    use crate::pmu::{collect_thread_counters, parse_proc_stat_tid};

    assert_eq!(parse_proc_stat_tid("0 (self) R 1"), None);
    assert_eq!(parse_proc_stat_tid("-1 (all) R 1"), None);
    assert_eq!(parse_proc_stat_tid("42 (worker) S 1"), Some(42));

    let opened = collect_thread_counters(true, &[0], |_| Ok::<u8, std::io::Error>(1));
    assert!(opened.is_none());
    let opened_neg = collect_thread_counters(true, &[-1], |_| Ok::<u8, std::io::Error>(1));
    assert!(opened_neg.is_none());

    #[cfg(target_os = "linux")]
    {
        use crate::pmu::collect_sibling_tids;
        use std::ffi::OsString;
        let tids = collect_sibling_tids(
            10,
            [
                Ok(OsString::from("0")),
                Ok(OsString::from("-1")),
                Ok(OsString::from("10")),
                Ok(OsString::from("22")),
                Ok(OsString::from("not_a_tid")),
            ],
        )
        .unwrap();
        assert_eq!(tids, vec![22]);
    }
}

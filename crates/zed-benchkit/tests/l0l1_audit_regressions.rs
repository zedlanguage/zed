//! Pre-v0.0.1 L0-L1 foundation audit regression tests for `zed-benchkit`.

use zed_benchkit::{
    BenchError, ScalingReport, WorkExpectation, WorkMetric, assert_work_expectation,
    nlogn_ratio_limit,
};

fn report_with_ratio(work_ratio: f64) -> ScalingReport {
    ScalingReport {
        name: "audit_probe".to_owned(),
        small_n: 10,
        large_n: 80,
        metric: WorkMetric::RetiredInstructions,
        work_small: 100,
        work_large: 800,
        work_ratio,
        bytes_small: 0,
        bytes_large: 0,
        bytes_ratio: None,
        above_preferred: false,
    }
}

#[test]
fn nlogn_ratio_limit_clamps_overflow_to_finite_max() {
    let lim = nlogn_ratio_limit(1024, f64::MAX);
    assert!(lim.is_finite());
    assert_eq!(lim, f64::MAX);
}

#[test]
fn assert_work_expectation_rejects_non_finite_or_non_positive_thresholds_and_ratios() {
    let normal = report_with_ratio(1.0);
    for bad_min in [0.0, -1.0, f64::NEG_INFINITY, f64::INFINITY, f64::NAN] {
        assert!(matches!(
            assert_work_expectation(&normal, WorkExpectation::Linear { min_ratio: bad_min }),
            Err(BenchError::WorkBelowMinimum { .. })
        ));
    }
    let bad_sub = report_with_ratio(64.0);
    for bad_max in [0.0, -1.0, f64::INFINITY, f64::NEG_INFINITY, f64::NAN] {
        assert!(matches!(
            assert_work_expectation(&bad_sub, WorkExpectation::Sublinear { max_ratio: bad_max }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ));
    }

    for bad_ratio in [0.0, -2.0, f64::INFINITY, f64::NEG_INFINITY, f64::NAN] {
        let rep = report_with_ratio(bad_ratio);
        assert!(matches!(
            assert_work_expectation(&rep, WorkExpectation::Linear { min_ratio: 5.0 }),
            Err(BenchError::WorkBelowMinimum { .. })
        ));
        assert!(matches!(
            assert_work_expectation(&rep, WorkExpectation::Sublinear { max_ratio: 2.5 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ));
    }

    assert!(
        assert_work_expectation(
            &report_with_ratio(7.5),
            WorkExpectation::Linear { min_ratio: 5.0 }
        )
        .is_ok()
    );
    assert!(
        assert_work_expectation(
            &report_with_ratio(1.2),
            WorkExpectation::Sublinear { max_ratio: 2.0 }
        )
        .is_ok()
    );
}

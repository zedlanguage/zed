//! Hardware-PMU `1x -> 8x` scaling benchmarks for `zed_opt::bilinear_lower`
//! (`R7-02b/approx-math`, `ZED_BENCH_REQUIRE_PMU=1`).
//!
//! Uses borrowed pre-built fixtures (`check_scaling`) with ZERO setup/teardown
//! noise inside measured closures (`MustAllocate` for linear batch verification,
//! `ExpectZero` for `O(1)` policy/carrier checks, plus quadratic and `ExpectZero`
//! negative controls).

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_num::{Int, Rat};
use zed_opt::bilinear_lower::{
    AlgebraicCarrier, BilinearLoweringPolicy, BilinearSchemeKind, FloatStrassenSpec,
    verify_and_lower_bilinear, verify_float_strassen_fptaylor,
};
use zed_verify::fptaylor::{ErrorBudget, FpFormat, RatInterval};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn assert_linear_alloc(report: &ScalingReport) -> Result<(), BenchError> {
    println!(
        "[scaling] {}: {:?} n={}..{} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.small_n,
        report.large_n,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        report.work_ratio < HARD_LIMIT_RATIO && !report.above_preferred,
        "{} work {:.2}x exceeded preferred {:.1}x ({:?})",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
        report.metric
    );
    Ok(())
}

fn assert_constant_zero_alloc(report: &ScalingReport) -> Result<(), BenchError> {
    println!(
        "[scaling] {}: {:?} n={}..{} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.small_n,
        report.large_n,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
    report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

struct ExactBatchFixture {
    schemes: Vec<BilinearSchemeKind>,
    policy: BilinearLoweringPolicy,
}

fn build_exact_batch(n: usize) -> ExactBatchFixture {
    let all = BilinearSchemeKind::ALL;
    let schemes = (0..n).map(|i| all[i % all.len()]).collect();
    ExactBatchFixture {
        schemes,
        policy: BilinearLoweringPolicy::standard(64, false),
    }
}

struct FloatBatchFixture {
    specs: Vec<FloatStrassenSpec>,
    policy: BilinearLoweringPolicy,
}

fn build_float_batch(n: usize) -> FloatBatchFixture {
    let a_dom = RatInterval::new(Rat::from_int(Int::from(-2)), Rat::from_int(Int::from(2)))
        .unwrap_or_else(|| RatInterval::point(Rat::zero()));
    let b_dom = RatInterval::new(Rat::from_int(Int::from(1)), Rat::from_int(Int::from(3)))
        .unwrap_or_else(|| RatInterval::point(Rat::zero()));
    let budget = ErrorBudget::Abs(
        Rat::new(Int::from(1), Int::from(1_000_000)).unwrap_or_else(|_| Rat::one()),
    );
    let specs = (0..n)
        .map(|i| FloatStrassenSpec {
            format: if i % 2 == 0 {
                FpFormat::F64
            } else {
                FpFormat::F32
            },
            budget: budget.clone(),
            a_domain: a_dom.clone(),
            b_domain: b_dom.clone(),
        })
        .collect();
    FloatBatchFixture {
        specs,
        policy: BilinearLoweringPolicy::standard(64, false),
    }
}

#[test]
fn r7_opt_bilinear_lower_pmu_scaling_suite() -> BenchRes {
    // 1. O(N) exact BilinearCert replay + lowering batch (MustAllocate, 1x -> 8x linear).
    let r_exact = check_scaling(
        "opt_bilinear_cert_replay_batch_16_to_128",
        16,
        8,
        build_exact_batch,
        |fix| {
            let mut acc = 0u64;
            for &scheme in &fix.schemes {
                if let Ok(dec) =
                    verify_and_lower_bilinear(scheme, &AlgebraicCarrier::ExactInt, 128, &fix.policy)
                {
                    match dec {
                        zed_opt::bilinear_lower::BilinearLoweringDecision::LowerToScheme {
                            rank_count,
                            decision_digest,
                            ..
                        } => {
                            acc = acc
                                .wrapping_add(u64::from(rank_count))
                                .wrapping_add(u64::from(decision_digest[0]));
                        }
                        zed_opt::bilinear_lower::BilinearLoweringDecision::KeepSchoolbook {
                            crossover_n,
                            ..
                        } => {
                            acc = acc.wrapping_add(crossover_n);
                        }
                    }
                }
            }
            black_box(acc)
        },
    )?;
    assert_linear_alloc(&r_exact)?;

    // 2. O(N) @approx float Strassen FPTaylor 4-entry certification batch (MustAllocate).
    let r_fp = check_scaling(
        "opt_float_strassen_fptaylor_batch_4_to_32",
        4,
        8,
        build_float_batch,
        |fix| {
            let mut acc = 0u64;
            for spec in &fix.specs {
                if let Ok(bundle) = verify_float_strassen_fptaylor(spec, &fix.policy) {
                    acc = acc.wrapping_add(u64::from(bundle.bundle_digest[0]));
                }
            }
            black_box(acc)
        },
    )?;
    assert_linear_alloc(&r_fp)?;

    // 3. O(1) zero-allocation complexity-floor & carrier compatibility check (<= 1.5x, ExpectZero).
    let scale_six = Int::from(6);
    let r_o1 = check_scaling(
        "opt_bilinear_policy_carrier_check_o1_zero_alloc",
        1_024,
        8,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for step in 0..256u64 {
                let m = ((n as u64) + step) * 6 + 1;
                let pol = BilinearLoweringPolicy::standard(64, false);
                if pol.validate().is_ok()
                    && (AlgebraicCarrier::ModRing { modulus: m }).supports_exact_scale(&scale_six)
                {
                    acc = acc.wrapping_add(1);
                }
            }
            black_box(acc)
        },
    )?;
    assert_constant_zero_alloc(&r_o1)?;

    // 4. Negative controls (quadratic & ExpectZero violation).
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_opt_bilinear_lower",
        64,
        8,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(((i ^ j) & 15) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "neg_ctrl_alloc_under_expect_zero_opt_bilinear_lower",
        64,
        8,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

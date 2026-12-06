//! Hardware-PMU `1x -> 8x` scaling benchmarks for `SpeculationPolicy` &
//! `pure_zed` lowering validation (`R7-00/zed-opt-strategy`, `ZED_BENCH_REQUIRE_PMU=1`).
//!
//! Uses borrowed fixtures (`check_scaling`) with ZERO setup/teardown noise inside
//! measured closures and verifies:
//! 1. `validate_pure_zed_custom_plan` (`O(N)`, `N = 256 -> 2,048` passes, `MustAllocate`),
//! 2. `O(N)` zero-allocation `validate_speculation_policy` + `evaluate_speculative_select`
//!    sweep (`N = 2,048 -> 16,384`, `ExpectZero` `0 -> 0 B`),
//! 3. `O(1)` zero-allocation `target_profile` + `supports_speculative_select` lookup
//!    (`<= 1.5x`, `ExpectZero` `0 -> 0 B`),
//! 4. Quadratic (`WorkLimitExceeded`) & `ExpectZero` (`UnexpectedAllocation`) negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_codegen::strategy::{
    ALL_TARGETS, PureZedPassId, SpeculativeSelectCandidate, TargetKind,
    evaluate_speculative_select, pure_zed_cryptosafe_pipeline, supports_speculative_select,
    target_profile, validate_pure_zed_custom_plan, validate_speculation_policy,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn build_pure_zed_passes(n: usize) -> Vec<PureZedPassId> {
    let base = pure_zed_cryptosafe_pipeline();
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let idx = (i * base.len()) / n.max(1);
        out.push(base[idx.min(base.len() - 1)]);
    }
    out
}

fn assert_linear(report: &ScalingReport, bytes: BytesExpectation) -> Result<(), BenchError> {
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
    report.assert_bytes(bytes)?;
    assert!(
        report.work_ratio < HARD_LIMIT_RATIO && !report.above_preferred,
        "{} work {:.2}x exceeded preferred {:.1}x ({:?})",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
        report.metric
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

fn assert_constant(report: &ScalingReport) -> Result<(), BenchError> {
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

#[test]
fn r7_codegen_opt_strategy_pmu_scaling_suite() -> BenchRes {
    let profile = target_profile(TargetKind::X86_64Avx512);
    let probe = build_pure_zed_passes(32);
    let probe_res = validate_pure_zed_custom_plan(&profile, &probe, true)?;
    assert_eq!(probe_res.passes.len(), 32);

    // 1. O(N) pure-Zed lowering plan validator (borrowed fixture, MustAllocate).
    let r_pz = check_scaling(
        "codegen_pure_zed_validate_plan_256_to_2048",
        256,
        8,
        build_pure_zed_passes,
        |passes| {
            let res = validate_pure_zed_custom_plan(&profile, passes, true);
            assert!(res.is_ok());
            black_box(res.ok())
        },
    )?;
    assert_linear(&r_pz, BytesExpectation::MustAllocate)?;

    // 2. O(N) zero-allocation SpeculationPolicy & SpeculativeSelect sweep (ExpectZero 0 -> 0 B).
    let r_spec = check_scaling(
        "codegen_spec_policy_eval_zero_alloc_2048_to_16384",
        2_048,
        8,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                let kind = ALL_TARGETS[i % ALL_TARGETS.len()];
                let p = target_profile(kind);
                let cand = SpeculativeSelectCandidate {
                    is_cryptosafe_or_secret: false,
                    has_external_side_effect: false,
                    guard_independent_trap_free: true,
                    disabled_by_flag: false,
                    cond_est_us: 30 + (i as u32 & 31),
                    arm_est_us: 30 + (i as u32 & 15),
                    arm_count: 2,
                    mem_headroom_pct_needed: 20,
                };
                acc = acc
                    .wrapping_add(u64::from(validate_speculation_policy(&p).is_ok()))
                    .wrapping_add(u64::from(evaluate_speculative_select(&p, cand).is_ok()));
            }
            black_box(acc)
        },
    )?;
    assert_linear(&r_spec, BytesExpectation::ExpectZero)?;

    // 3. O(1) zero-allocation profile & speculative-select lookup (<= 1.5x, ExpectZero 0 -> 0 B).
    let r_o1 = check_scaling(
        "codegen_spec_policy_o1_lookup_1024_to_8192",
        1_024,
        8,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for step in 0..256usize {
                let kind = ALL_TARGETS[(n + step) % ALL_TARGETS.len()];
                let p = target_profile(kind);
                acc = acc
                    .wrapping_add(u64::from(p.speculation.tau_spec_cond_us))
                    .wrapping_add(u64::from(supports_speculative_select(kind, 45, 45)));
            }
            black_box(acc)
        },
    )?;
    assert_constant(&r_o1)?;

    // 4. Negative controls (quadratic & ExpectZero violation).
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_codegen_opt_strategy",
        64,
        8,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(((i ^ j) & 31) as u64);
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
        "neg_ctrl_alloc_under_expect_zero_codegen_opt_strategy",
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

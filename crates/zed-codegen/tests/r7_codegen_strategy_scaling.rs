//! Hardware-PMU `1x -> 8x` scaling verification for `R7-00/survey-mlir-clif`
//! (`zed_codegen::strategy`):
//! - `O(N)` lowering-plan validation (`N = 256 -> 2,048` pass entries, `MustAllocate`,
//!   `<= 9.0x` RetiredInstructions & heap bytes, zero setup/drop noise inside closure);
//! - `O(N)` zero-allocation target-profile / fork / pass / carrier capability queries
//!   (`N = 2,048 -> 16,384` queries, `ExpectZero 0 -> 0 B`, `<= 9.0x` RetiredInstructions);
//! - Explicit quadratic (`WorkLimitExceeded`) & `ExpectZero` (`UnexpectedAllocation`)
//!   negative controls proving every check can fail cleanly.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::strategy::targets::ALL_CARRIERS;
use zed_codegen::strategy::{
    ALL_TARGETS, LoweringPassId, TargetKind, pass_descriptor, supports_fpu, supports_par_fork,
    target_profile, validate_carrier_on_target, validate_lowering_plan, validate_pass_on_target,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestResult = Result<(), Box<dyn Error>>;

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestResult {
    eprintln!(
        "[r7_codegen_strategy_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work {:.2}x > {PREFERRED_RATIO:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x > {PREFERRED_RATIO:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

/// Builds a valid monotone-phase pass list of length `n` spanning all 7 phases.
fn build_valid_passes(n: usize) -> Vec<LoweringPassId> {
    let stages = [
        LoweringPassId::ClifPreopt,
        LoweringPassId::MlirZirToLinalgScfArith,
        LoweringPassId::ClifEgraphMidEnd,
        LoweringPassId::EmitExactAffineXorSwizzle,
        LoweringPassId::ClifIsleSelect,
        LoweringPassId::ClifRegalloc2Backtrack,
        LoweringPassId::ClifAbiTailCall,
    ];
    let mut passes = Vec::with_capacity(n);
    for i in 0..n {
        let stage_idx = (i * stages.len()) / n.max(1);
        passes.push(stages[stage_idx.min(stages.len() - 1)]);
    }
    passes
}

fn validate_plan_linear_report() -> Result<ScalingReport, BenchError> {
    let profile = target_profile(TargetKind::X86_64Avx512);
    check_scaling_fresh(
        "r7_strategy_validate_lowering_plan_256_to_2048",
        256,
        3,
        build_valid_passes,
        move |passes| {
            let plan = validate_lowering_plan(&profile, &passes, true);
            assert!(plan.is_ok());
            black_box((passes, plan))
        },
    )
}

fn target_and_pass_queries_zero_alloc_report() -> Result<ScalingReport, BenchError> {
    let query_passes = [
        LoweringPassId::ClifPreopt,
        LoweringPassId::ClifEgraphMidEnd,
        LoweringPassId::EmitExactAffineXorSwizzle,
        LoweringPassId::ClifIsleSelect,
        LoweringPassId::ClifRegalloc2Backtrack,
        LoweringPassId::ClifAbiTailCall,
    ];
    check_scaling(
        "r7_strategy_target_and_pass_queries_zero_alloc_2048_to_16384",
        2_048,
        3,
        |n| n,
        move |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                let kind = ALL_TARGETS[i % ALL_TARGETS.len()];
                let profile = target_profile(kind);
                let est_us = 20 + (i as u32 % 80);
                let pass = query_passes[i % query_passes.len()];
                let carrier = ALL_CARRIERS[i % ALL_CARRIERS.len()];
                let desc = pass_descriptor(pass);
                acc = acc.wrapping_add(u64::from(profile.simd_lane_bits));
                acc = acc.wrapping_add(u64::from(supports_par_fork(kind, est_us)));
                acc = acc.wrapping_add(u64::from(supports_fpu(kind)));
                acc = acc.wrapping_add(u64::from(desc.phase as u8));
                if validate_pass_on_target(&profile, None, 0, pass, true).is_ok() {
                    acc = acc.wrapping_add(1);
                }
                if validate_carrier_on_target(&profile, carrier).is_ok() {
                    acc = acc.wrapping_add(1);
                }
            }
            black_box(acc)
        },
    )
}

fn assert_negative_controls() -> TestResult {
    let neg_quad = check_scaling(
        "r7_strategy_neg_control_quadratic",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i.wrapping_mul(j) ^ 0x6b6b);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {neg_quad:?}"
    );
    let neg_alloc = check_scaling(
        "r7_strategy_neg_control_unexpected_alloc",
        128,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v)
        },
    )?;
    let alloc_err = neg_alloc.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_err, Err(BenchError::UnexpectedAllocation { .. })),
        "ExpectZero negative control must fail with UnexpectedAllocation, got {alloc_err:?}"
    );
    Ok(())
}

#[test]
fn r7_codegen_strategy_hardware_pmu_scaling_suite() -> TestResult {
    assert_linear(
        &validate_plan_linear_report()?,
        BytesExpectation::MustAllocate,
    )?;
    assert_linear(
        &target_and_pass_queries_zero_alloc_report()?,
        BytesExpectation::ExpectZero,
    )?;
    assert_negative_controls()?;
    Ok(())
}

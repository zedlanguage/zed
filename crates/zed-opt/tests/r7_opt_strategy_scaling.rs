//! Hardware-PMU `1x -> 8x` scaling benchmarks for `R7-00/zed-opt-strategy`
//! (`crates/zed-opt/src/strategy/{opt_plan, complexity_floor}`, `ZED_BENCH_REQUIRE_PMU=1`).
//!
//! Uses borrowed fixtures (`check_scaling`) with ZERO setup/teardown noise inside
//! measured closures and verifies:
//! 1. `validate_opt_strategy_plan` (`O(N + P)`, `N = 256 -> 2,048` stages + proposals, `MustAllocate`),
//! 2. `O(N)` zero-allocation `validate_complexity_floor` & `opt_stage_descriptor` sweep (`ExpectZero` `0 -> 0 B`),
//! 3. `O(1)` zero-allocation `opt_stage_descriptor` + `opt_pipeline_for_mode` lookup (`<= 1.5x`, `ExpectZero` `0 -> 0 B`),
//! 4. Quadratic (`WorkLimitExceeded`) & `ExpectZero` (`UnexpectedAllocation`) negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_opt::strategy::{
    ALL_OPT_STAGES, AlgebraicRewriteKind, OptStageId, OptStrategyMode, opt_pipeline_for_mode,
    opt_stage_descriptor, r7_egraph_speed_pipeline, validate_complexity_floor_canonical,
    validate_opt_strategy_plan,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

struct OptPlanFixture {
    stages: Vec<OptStageId>,
    proposals: Vec<AlgebraicRewriteKind>,
}

fn build_opt_plan_fixture(n: usize) -> OptPlanFixture {
    let base = r7_egraph_speed_pipeline();
    let mut stages = Vec::with_capacity(n);
    for i in 0..n {
        let idx = (i * base.len()) / n.max(1);
        stages.push(base[idx.min(base.len() - 1)]);
    }
    if let Some(last) = stages.last_mut() {
        *last = OptStageId::ZedVerifyCertEmit;
    }
    let sample_props = [
        AlgebraicRewriteKind::StrictIeeeMatmul,
        AlgebraicRewriteKind::SemiringClosure {
            scc_dim: 16,
            max_scc_dim: 64,
            has_additive_inverse: false,
        },
        AlgebraicRewriteKind::ExactNttCrtConvolution {
            n_log2: 18,
            exact_int_or_rat: true,
            crt_modulus_bits_sufficient: true,
        },
        AlgebraicRewriteKind::HongKungCacheBlocking {
            tile_dim: 64,
            is_affine_or_exact_swizzle: true,
        },
    ];
    let mut proposals = Vec::with_capacity(n / 2 + 1);
    for i in 0..(n / 2) {
        proposals.push(sample_props[i & 3]);
    }
    OptPlanFixture { stages, proposals }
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
fn r7_opt_strategy_pmu_scaling_suite() -> BenchRes {
    let probe = build_opt_plan_fixture(32);
    let probe_res = validate_opt_strategy_plan(
        OptStrategyMode::R7EGraphSpeed,
        &probe.stages,
        &probe.proposals,
    )?;
    assert_eq!(probe_res.stages.len(), 32);

    // 1. O(N + P) opt strategy plan validator (borrowed fixture, MustAllocate).
    let r_plan = check_scaling(
        "opt_strategy_validate_plan_256_to_2048",
        256,
        8,
        build_opt_plan_fixture,
        |fix| {
            let res = validate_opt_strategy_plan(
                OptStrategyMode::R7EGraphSpeed,
                &fix.stages,
                &fix.proposals,
            );
            assert!(res.is_ok());
            black_box(res.ok())
        },
    )?;
    assert_linear(&r_plan, BytesExpectation::MustAllocate)?;

    // 2. O(N) zero-allocation complexity-floor & descriptor sweep (ExpectZero 0 -> 0 B).
    let r_floor = check_scaling(
        "opt_strategy_complexity_floor_zero_alloc_2048_to_16384",
        2_048,
        8,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                let stage = ALL_OPT_STAGES[i % ALL_OPT_STAGES.len()];
                let d = opt_stage_descriptor(stage);
                let proposal = match i & 3 {
                    0 => AlgebraicRewriteKind::StrictIeeeMatmul,
                    1 => AlgebraicRewriteKind::SemiringClosure {
                        scc_dim: (i & 31) + 1,
                        max_scc_dim: 64,
                        has_additive_inverse: false,
                    },
                    2 => AlgebraicRewriteKind::ExactNttCrtConvolution {
                        n_log2: 16,
                        exact_int_or_rat: true,
                        crt_modulus_bits_sufficient: true,
                    },
                    _ => AlgebraicRewriteKind::HongKungCacheBlocking {
                        tile_dim: 32,
                        is_affine_or_exact_swizzle: true,
                    },
                };
                acc = acc
                    .wrapping_add(u64::from(d.phase.tag()))
                    .wrapping_add(u64::from(
                        validate_complexity_floor_canonical(proposal).is_ok(),
                    ));
            }
            black_box(acc)
        },
    )?;
    assert_linear(&r_floor, BytesExpectation::ExpectZero)?;

    // 3. O(1) zero-allocation stage/pipeline lookup (<= 1.5x, ExpectZero 0 -> 0 B).
    let r_o1 = check_scaling(
        "opt_strategy_stage_o1_lookup_1024_to_8192",
        1_024,
        8,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for step in 0..256usize {
                let s = ALL_OPT_STAGES[(n + step) % ALL_OPT_STAGES.len()];
                let m = OptStrategyMode::ALL[(n + step) & 3];
                let d = opt_stage_descriptor(s);
                let p = opt_pipeline_for_mode(m);
                acc = acc
                    .wrapping_add(u64::from(d.complexity.tag()))
                    .wrapping_add(p.len() as u64);
            }
            black_box(acc)
        },
    )?;
    assert_constant(&r_o1)?;

    // 4. Negative controls (quadratic & ExpectZero violation).
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_opt_strategy",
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
        "neg_ctrl_alloc_under_expect_zero_opt_strategy",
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

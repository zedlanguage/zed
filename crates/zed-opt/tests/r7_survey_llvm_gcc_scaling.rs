//! Hardware-PMU `1x -> 8x` scaling benchmarks for `R7-00/survey-llvm-gcc`
//! (`crates/zed-opt/src/strategy`, `ZED_BENCH_REQUIRE_PMU=1`).
//!
//! Runs sequentially in a single `#[test]` entry point so [`CountingAllocator`]
//! has zero cross-thread contamination, uses borrowed fixtures (`check_scaling`)
//! with ZERO setup or fixture-teardown (`Drop`) noise inside measured closures,
//! and verifies:
//! 1. `validate_phase_pipeline_with_deps` (`O(V + E)` with `zed_ds::tarjan_scc`)
//!    over `N = 256 -> 2,048` pass stages & `O(N)` DAG constraints (`MustAllocate`),
//! 2. Zero-allocation `pass_entry` / `passes_eliminated_by_zed` / `phase_order_ok`
//!    disposition sweep over `N = 2,048 -> 16,384` queries (`ExpectZero` `0 -> 0 B`),
//! 3. `O(1)` single-lookup `pass_entry` + `phase_order_ok` query (`Sublinear <= 1.5x`,
//!    `ExpectZero` `0 -> 0 B`),
//! 4. Explicit quadratic (`WorkLimitExceeded`) & `ExpectZero` (`UnexpectedAllocation`)
//!    negative controls proving every check can fail.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_opt::strategy::{
    ALL_CLASSICAL_PASSES, ClassicalPassId, PipelinePolicy, is_eliminated_by_zed, pass_entry,
    passes_eliminated_by_zed, phase_order_ok, validate_phase_pipeline_with_deps,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

struct PipelineFixture {
    passes: Vec<ClassicalPassId>,
    deps: Vec<(usize, usize)>,
}

/// Builds a valid monotone-phase `n`-stage RVSDG pipeline plus `O(n)` DAG edges.
fn build_valid_rvsdg_fixture(n: usize) -> PipelineFixture {
    let stages = [
        ClassicalPassId::InstCombineMatchPd,
        ClassicalPassId::SccpIpsccp,
        ClassicalPassId::DceAdce,
        ClassicalPassId::CorrelatedValuePropVrp,
        ClassicalPassId::BoundsCheckElim,
        ClassicalPassId::StrengthReductionFastDiv,
        ClassicalPassId::Inliner,
        ClassicalPassId::TailCallElimContify,
        ClassicalPassId::IndVarSimplifyScev,
        ClassicalPassId::LoopFusionDeforest,
        ClassicalPassId::LoopVectorize,
        ClassicalPassId::InstructionSelect,
        ClassicalPassId::IfConversion,
        ClassicalPassId::RegisterAlloc,
    ];
    let mut passes = Vec::with_capacity(n);
    for i in 0..n {
        let idx = (i * stages.len()) / n.max(1);
        passes.push(stages[idx.min(stages.len() - 1)]);
    }
    let mut deps = Vec::with_capacity(n.saturating_mul(2));
    for i in 0..n.saturating_sub(1) {
        deps.push((i, i + 1));
        if i + 2 < n {
            deps.push((i, i + 2));
        }
    }
    PipelineFixture { passes, deps }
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
fn r7_survey_llvm_gcc_pmu_scaling_suite() -> BenchRes {
    let policy = PipelinePolicy::zed_speed();

    // Upfront non-triviality validation outside all timed regions.
    let probe = build_valid_rvsdg_fixture(32);
    let probe_res = validate_phase_pipeline_with_deps(&probe.passes, &probe.deps, policy)?;
    assert_eq!(probe_res.passes.len(), 32);
    assert_eq!(probe_res.eliminated_count, 0);

    // 1. O(V + E) phase pipeline + Tarjan-SCC DAG validator (borrowed fixture, MustAllocate).
    let r_val = check_scaling(
        "survey_validate_phase_pipeline_256_to_2048",
        256,
        8,
        build_valid_rvsdg_fixture,
        |fix| {
            let res = validate_phase_pipeline_with_deps(&fix.passes, &fix.deps, policy);
            assert!(res.is_ok());
            black_box(res.ok())
        },
    )?;
    assert_linear(&r_val, BytesExpectation::MustAllocate)?;

    // 2. O(N) zero-allocation pass-lookup and disposition sweep (ExpectZero 0 -> 0 B).
    let r_zero = check_scaling(
        "survey_pass_lookup_disposition_sweep_zero_alloc_2048_to_16384",
        2_048,
        8,
        |n| n,
        |&n| {
            let elim = passes_eliminated_by_zed();
            let mut acc = 0u64;
            for i in 0..n {
                let a = ALL_CLASSICAL_PASSES[i % ALL_CLASSICAL_PASSES.len()];
                let b = ALL_CLASSICAL_PASSES[(i + 7) % ALL_CLASSICAL_PASSES.len()];
                let ea = pass_entry(a);
                acc = acc
                    .wrapping_add(u64::from(ea.phase.tag()))
                    .wrapping_add(u64::from(ea.disposition.tag()))
                    .wrapping_add(u64::from(is_eliminated_by_zed(a)))
                    .wrapping_add(u64::from(phase_order_ok(a, b)))
                    .wrapping_add(elim[i % elim.len()].index() as u64);
            }
            black_box(acc)
        },
    )?;
    assert_linear(&r_zero, BytesExpectation::ExpectZero)?;

    // 3. O(1) zero-allocation direct pass lookup independent of pipeline length (<= 1.5x).
    let r_o1 = check_scaling(
        "survey_pass_entry_o1_lookup_1024_to_8192",
        1_024,
        8,
        build_valid_rvsdg_fixture,
        |fix| {
            let mut acc = 0u64;
            let len = fix.passes.len();
            for step in 0..256usize {
                let idx = (step.wrapping_mul(17)) % len;
                let p = fix.passes[idx];
                let q = fix.passes[(idx + 1) % len];
                let e = pass_entry(p);
                acc = acc
                    .wrapping_add(u64::from(e.zed_cost.tag()))
                    .wrapping_add(u64::from(phase_order_ok(p, q)));
            }
            black_box(acc)
        },
    )?;
    assert_constant(&r_o1)?;

    // 4. Negative control A: quadratic loop MUST fail with WorkLimitExceeded.
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_survey_llvm_gcc",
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

    // 5. Negative control B: allocating closure MUST fail ExpectZero with UnexpectedAllocation.
    let neg_alloc = check_scaling(
        "neg_ctrl_alloc_under_expect_zero_survey_llvm_gcc",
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

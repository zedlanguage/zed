//! Core-0 Hardware-PMU `1x -> 8x` scaling verification and negative controls
//! for UMP-3B `plan_region_arenas` (`zed-zir`) + `verify_region_arena_placements`
//! + `verify_memory_plan_cert` (`zed-verify`).
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --profile bench-test -p zed-verify`\
//! `  --test ump_region_arena_pmu --all-features -- --test-threads=1`

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    MemoryPlanCert, build_memory_plan_cert, verify_memory_plan_cert, verify_region_arena_placements,
};
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ModuleRcPlan, ParamSpec, PrimOp,
    RegionKind, StaticMemoryPlan, ZirModule, ZirType, plan_module_rc, plan_region_arenas,
    plan_static_memory,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

fn i64_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0),
        Int::from(1_000_000),
    )))
}

fn bool_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn arr_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

type ArenaBundle = (
    ZirModule,
    Interner,
    ModuleRcPlan,
    StaticMemoryPlan,
    StaticMemoryPlan,
    MemoryPlanCert,
);

/// Builds a module with `n_regions` independent `Gamma` regions, each containing
/// a multi-node non-escaping connected component of heap allocations that promote
/// to `StaticPlacement::RegionArena`.
fn build_multi_region_bundle(n_regions: usize) -> Result<ArenaBundle, Box<dyn Error>> {
    let mut it = Interner::new();
    let f = it.intern("multi_region_arena");
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (fid, r0, params) = mb.begin_function(f, &[ParamSpec::new(bool_fact())], true, sp)?;
    mb.set_entry(fid);
    let (_, c1) = mb.emit_const(r0, ConstVal::Int(Int::from(1)), i64_fact(), sp)?;
    let mut acc = c1;

    for _ in 0..n_regions {
        let (b0, p0s) = mb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(i64_fact())])?;
        let (_, a0) = mb.emit_prim(b0, PrimOp::ArrayMake, &[p0s[0]], arr_fact(), sp)?;
        let (_, a1) = mb.emit_prim(b0, PrimOp::ArrayPush, &[a0, p0s[0]], arr_fact(), sp)?;
        let (_, a2) = mb.emit_prim(b0, PrimOp::ArrayPush, &[a1, p0s[0]], arr_fact(), sp)?;
        let (_, len) = mb.emit_prim(b0, PrimOp::ArrayLen, &[a2], i64_fact(), sp)?;
        mb.set_region_results(b0, &[len])?;

        let (b1, p1s) = mb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(i64_fact())])?;
        mb.set_region_results(b1, &[p1s[0]])?;

        let (_, outs) = mb.emit_gamma(r0, params[0], &[acc], &[b0, b1], &[i64_fact()], sp)?;
        acc = outs[0];
    }
    mb.set_region_results(r0, &[acc])?;
    let m = mb.finish();
    let rc = plan_module_rc(&m)?;
    let base_plan = plan_static_memory(&m, &rc)?;
    let mut promoted_plan = base_plan.clone();
    let _arena = plan_region_arenas(&m, &rc, &mut promoted_plan);
    let cert = build_memory_plan_cert(&m, &it, &promoted_plan)?;
    Ok((m, it, rc, base_plan, promoted_plan, cert))
}

fn assert_linear(label: &str, rep: &ScalingReport) -> BenchRes {
    eprintln!(
        "[ump3b_verify_pmu] {label}: {:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    if !rep.work_ratio.is_finite() || rep.work_ratio <= 0.0 || rep.work_ratio >= HARD_LIMIT_RATIO {
        return Err(format!(
            "{label}: work {:.2}x >= {HARD_LIMIT_RATIO:.2}x",
            rep.work_ratio
        )
        .into());
    }
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[ump3b_verify_pmu] note: {label} {:.2}x > preferred {PREFERRED_RATIO:.2}x",
            rep.work_ratio
        );
    }
    if let Some(br) = rep.bytes_ratio
        && (!br.is_finite() || br >= HARD_LIMIT_RATIO)
    {
        return Err(format!("{label}: bytes {br:.2}x >= {HARD_LIMIT_RATIO:.2}x").into());
    }
    Ok(())
}

#[test]
fn pmu_plan_region_arenas_linear_8_to_64_regions() -> BenchRes {
    let rep = check_scaling(
        "ump3b_plan_arenas_8_to_64",
        8,
        RUNS,
        |n| build_multi_region_bundle(n).ok(),
        |slot| {
            let Some((m, _it, rc, base_plan, _promoted, _cert)) = slot.as_ref() else {
                return 0;
            };
            let mut copy = base_plan.clone();
            let ap = plan_region_arenas(m, rc, &mut copy);
            black_box(ap.promoted_values)
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear("ump3b_plan_arenas_8_to_64", &rep)
}

#[test]
fn pmu_verify_region_arena_placements_linear_8_to_64_regions() -> BenchRes {
    let rep = check_scaling(
        "ump3b_verify_arenas_8_to_64",
        8,
        RUNS,
        |n| build_multi_region_bundle(n).ok(),
        |slot| {
            let Some((m, it, rc, _base, promoted, cert)) = slot.as_ref() else {
                return 0;
            };
            let a = verify_region_arena_placements(m, rc, promoted)
                .map_or(0, |r| r.verified_arena_values);
            let b = verify_memory_plan_cert(m, it, rc, promoted, cert)
                .map_or(0, |r| r.region_arena_verified);
            black_box(a + b)
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear("ump3b_verify_arenas_8_to_64", &rep)
}

#[test]
fn pmu_region_arena_verify_negative_controls_can_fail() -> BenchRes {
    let quad = check_scaling(
        "ump3b_verify_neg_quadratic",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc = check_scaling(
        "ump3b_verify_neg_unexpected_alloc",
        64,
        RUNS,
        |n| n,
        |&n| black_box(vec![0u64; n].len()),
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

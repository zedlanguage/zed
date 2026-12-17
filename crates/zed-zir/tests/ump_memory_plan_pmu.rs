//! Hardware-PMU `1x -> 8x` scaling verification and negative controls for UMP-1A
//! [`zed_zir::plan_static_memory`] (`O(V + E)` linear CoW chains, `O(touched)`
//! undo-log rollback across `Gamma` ladders, and `O(1)` `StaticCard::join`).
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --profile bench-test -p zed-zir --test ump_memory_plan_pmu --all-features -- --test-threads=1`

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ModuleRcPlan, ParamSpec, PrimOp,
    RegionKind, StaticCard, ZirModule, ZirType, plan_module_rc, plan_static_memory,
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

fn arr_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn assert_linear(label: &str, rep: &ScalingReport) -> BenchRes {
    eprintln!(
        "[ump_pmu] {label}: {:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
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
            "[ump_pmu] note: {label} {:.2}x > preferred {PREFERRED_RATIO:.2}x",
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

fn build_cow_chain(n: usize) -> Result<(ZirModule, ModuleRcPlan), Box<dyn Error>> {
    let mut it = Interner::new();
    let f = it.intern("chain");
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (fid, r0, _) = mb.begin_function(f, &[], true, sp)?;
    mb.set_entry(fid);
    let (_, c1) = mb.emit_const(r0, ConstVal::Int(Int::from(1)), i64_fact(), sp)?;
    let (_, mut cur) = mb.emit_prim(r0, PrimOp::ArrayMake, &[c1], arr_fact(), sp)?;
    for _ in 0..n {
        let (_, next) = mb.emit_prim(r0, PrimOp::ArrayPush, &[cur, c1], arr_fact(), sp)?;
        cur = next;
    }
    let (_, len) = mb.emit_prim(r0, PrimOp::ArrayLen, &[cur], i64_fact(), sp)?;
    mb.set_region_results(r0, &[len])?;
    let m = mb.finish();
    let rc = plan_module_rc(&m)?;
    Ok((m, rc))
}

fn build_gamma_ladder(n: usize) -> Result<(ZirModule, ModuleRcPlan), Box<dyn Error>> {
    let mut it = Interner::new();
    let f = it.intern("ladder");
    let sp = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut mb = ModuleBuilder::new();
    let (fid, r0, ps) = mb.begin_function(f, &[ParamSpec::new(bool_f)], true, sp)?;
    mb.set_entry(fid);
    let (_, c1) = mb.emit_const(r0, ConstVal::Int(Int::from(1)), i64_fact(), sp)?;
    let (_, mut cur) = mb.emit_prim(r0, PrimOp::ArrayMake, &[c1], arr_fact(), sp)?;
    for _ in 0..n {
        let (b0, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
        let (_, v0) = mb.emit_prim(b0, PrimOp::ArrayPush, &[cur, c1], arr_fact(), sp)?;
        mb.set_region_results(b0, &[v0])?;
        let (b1, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
        let (_, v1) = mb.emit_prim(b1, PrimOp::ArrayPush, &[cur, c1], arr_fact(), sp)?;
        mb.set_region_results(b1, &[v1])?;
        let (_, g) = mb.emit_gamma(r0, ps[0], &[], &[b0, b1], &[arr_fact()], sp)?;
        cur = g[0];
    }
    mb.set_region_results(r0, &[cur])?;
    let m = mb.finish();
    let rc = plan_module_rc(&m)?;
    Ok((m, rc))
}

#[test]
fn pmu_plan_static_memory_cow_chain_linear_64_to_512() -> BenchRes {
    let rep = check_scaling(
        "ump_plan_cow_chain_64_to_512",
        64,
        RUNS,
        |n| build_cow_chain(n).ok(),
        |slot| {
            let Some((m, rc)) = slot.as_ref() else {
                return 0;
            };
            let elided = plan_static_memory(m, rc).map_or(0, |p| p.stats.elided_cow_checks);
            black_box(elided)
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear("ump_plan_cow_chain_64_to_512", &rep)
}

#[test]
fn pmu_plan_static_memory_gamma_undo_rollback_linear_32_to_256() -> BenchRes {
    let rep = check_scaling(
        "ump_plan_gamma_undo_32_to_256",
        32,
        RUNS,
        |n| build_gamma_ladder(n).ok(),
        |slot| {
            let Some((m, rc)) = slot.as_ref() else {
                return 0;
            };
            let elided = plan_static_memory(m, rc).map_or(0, |p| p.stats.elided_cow_checks);
            black_box(elided)
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear("ump_plan_gamma_undo_32_to_256", &rep)
}

#[test]
fn pmu_static_card_join_constant_zero_alloc() -> BenchRes {
    let rep = check_scaling(
        "ump_static_card_join_o1",
        1024,
        RUNS,
        |n| (n, StaticCard::Unique, StaticCard::KnownShared),
        |&(_, a, b)| {
            let mut acc = a;
            for _ in 0..256 {
                acc = black_box(acc).join(black_box(b));
            }
            black_box(acc)
        },
    )?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn pmu_negative_controls_can_fail() -> BenchRes {
    let quad = check_scaling(
        "ump_neg_quadratic",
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
        "ump_neg_unexpected_alloc",
        64,
        RUNS,
        |n| n,
        |&n| black_box(vec![0u8; n].len()),
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

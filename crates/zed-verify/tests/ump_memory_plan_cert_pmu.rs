//! Hardware-PMU `1x -> 8x` scaling verification and negative controls for UMP-1A
//! [`zed_verify::build_memory_plan_cert`] + [`zed_verify::verify_memory_plan_cert`]
//! (`O(V + E)` linear certification and `O(1)` zero-alloc commitment digest).
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --profile bench-test -p zed-verify --test ump_memory_plan_cert_pmu --all-features -- --test-threads=1`

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    MemoryPlanCert, build_memory_plan_cert, compute_memory_plan_cert_digest,
    verify_memory_plan_cert,
};
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ModuleRcPlan, PrimOp,
    StaticMemoryPlan, ZirModule, ZirType, plan_module_rc, plan_static_memory,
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

type CertBundle = (
    ZirModule,
    Interner,
    ModuleRcPlan,
    StaticMemoryPlan,
    MemoryPlanCert,
);

fn build_bundle(n: usize) -> Result<CertBundle, Box<dyn Error>> {
    let mut it = Interner::new();
    let f = it.intern("cert_chain");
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
    let plan = plan_static_memory(&m, &rc)?;
    let cert = build_memory_plan_cert(&m, &it, &plan)?;
    Ok((m, it, rc, plan, cert))
}

fn assert_linear(label: &str, rep: &ScalingReport) -> BenchRes {
    eprintln!(
        "[ump_cert_pmu] {label}: {:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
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
            "[ump_cert_pmu] note: {label} {:.2}x > preferred {PREFERRED_RATIO:.2}x",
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
fn pmu_verify_memory_plan_cert_linear_64_to_512() -> BenchRes {
    let rep = check_scaling(
        "ump_verify_cert_64_to_512",
        64,
        RUNS,
        |n| build_bundle(n).ok(),
        |slot| {
            let Some((m, it, rc, plan, cert)) = slot.as_ref() else {
                return 0;
            };
            let verified = verify_memory_plan_cert(m, it, rc, plan, cert)
                .map_or(0, |r| r.elided_cow_checks_verified);
            black_box(verified)
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear("ump_verify_cert_64_to_512", &rep)
}

#[test]
fn pmu_cert_digest_constant_zero_alloc() -> BenchRes {
    let rep = check_scaling(
        "ump_cert_digest_o1",
        1024,
        RUNS,
        |n| {
            (
                n,
                Digest::from_bytes([0x11; Digest::LEN]),
                Digest::from_bytes([0x22; Digest::LEN]),
            )
        },
        |&(_, md, pd)| {
            let mut acc = md;
            for _ in 0..128 {
                acc = compute_memory_plan_cert_digest(black_box(acc), black_box(pd));
            }
            black_box(acc)
        },
    )?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn pmu_cert_negative_controls_can_fail() -> BenchRes {
    let quad = check_scaling(
        "ump_cert_neg_quadratic",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add((i * 3 + j) as u64);
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc = check_scaling(
        "ump_cert_neg_unexpected_alloc",
        64,
        RUNS,
        |n| n,
        |&n| black_box(vec![1u64; n].len()),
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

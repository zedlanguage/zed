//! Core-0 Hardware-PMU `1x -> 8x` scaling verification and negative controls
//! for UMP-2 (`zed_opt::rc_specialize::specialize_rc_ownership` + `zed_verify::verify_rc_spec_cert`).
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --profile bench-test -p zed-opt --test ump_rc_specialize_pmu --all-features -- --test-threads=1`

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::rc_specialize::{RcSpecConfig, specialize_rc_ownership};
use zed_span::Span;
use zed_verify::{RcSpecCloneEntry, compute_rc_spec_cert_digest, verify_rc_spec_cert};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleBuilder, ParamSpec,
    PrimOp, StaticCard, ZirModule, ZirType,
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

fn build_n_mixed_helpers(n: usize) -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let mut helpers = Vec::with_capacity(n);
    for i in 0..n {
        let name = it.intern(&format!("h_{i}"));
        let (hf, hr, hps) = mb.begin_function(
            name,
            &[ParamSpec::new(arr_fact()), ParamSpec::new(i64_fact())],
            false,
            sp,
        )?;
        let (_, out) = mb.emit_prim(hr, PrimOp::ArrayPush, &[hps[0], hps[1]], arr_fact(), sp)?;
        mb.set_region_results(hr, &[out])?;
        helpers.push(hf);
    }
    let f_main = it.intern("main");
    let (mf, rm, mps) = mb.begin_function(f_main, &[ParamSpec::new(arr_fact())], true, sp)?;
    mb.set_entry(mf);
    let (_, c1) = mb.emit_const(rm, ConstVal::Int(Int::from(1)), i64_fact(), sp)?;
    let mut acc = c1;
    for hf in helpers {
        let (_, fr) = mb.emit_prim(rm, PrimOp::ArrayMake, &[c1], arr_fact(), sp)?;
        let (_, ru) = mb.emit_apply(rm, ApplyTarget::Direct(hf), &[fr, c1], &[arr_fact()], sp)?;
        let (_, rd) = mb.emit_apply(
            rm,
            ApplyTarget::Direct(hf),
            &[mps[0], c1],
            &[arr_fact()],
            sp,
        )?;
        let (_, l1) = mb.emit_prim(rm, PrimOp::ArrayLen, &[ru[0]], i64_fact(), sp)?;
        let (_, l2) = mb.emit_prim(rm, PrimOp::ArrayLen, &[rd[0]], i64_fact(), sp)?;
        let (_, s1) = mb.emit_prim(rm, PrimOp::Add, &[acc, l1], i64_fact(), sp)?;
        let (_, s2) = mb.emit_prim(rm, PrimOp::Add, &[s1, l2], i64_fact(), sp)?;
        acc = s2;
    }
    mb.set_region_results(rm, &[acc])?;
    Ok((mb.finish(), it))
}

fn assert_linear(label: &str, rep: &ScalingReport) -> BenchRes {
    eprintln!(
        "[ump2_pmu] {label}: {:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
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
            "[ump2_pmu] note: {label} {:.2}x > preferred {PREFERRED_RATIO:.2}x",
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
fn pmu_specialize_and_verify_rc_spec_linear_8_to_64() -> BenchRes {
    let rep = check_scaling(
        "ump2_rc_spec_and_verify_8_to_64",
        8,
        RUNS,
        |n| build_n_mixed_helpers(n).ok(),
        |slot| {
            let Some((m, it)) = slot.as_ref() else {
                return 0;
            };
            let Ok(res) = specialize_rc_ownership(m, it, &RcSpecConfig::release()) else {
                return 0;
            };
            let ok =
                verify_rc_spec_cert(m, &res.module, it, &res.cert).map_or(0, |a| a.clones_verified);
            black_box(ok)
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear("ump2_rc_spec_and_verify_8_to_64", &rep)
}

#[test]
fn pmu_rc_spec_cert_digest_o1_zero_alloc() -> BenchRes {
    let rep = check_scaling(
        "ump2_rc_spec_cert_digest_o1",
        1024,
        RUNS,
        |n| {
            let entry = RcSpecCloneEntry {
                base_func: FuncId(0),
                spec_func: FuncId(1),
                param_sig: vec![StaticCard::Unique, StaticCard::Scalar],
                self_recursive_remapped: true,
            };
            (
                n,
                Digest::from_bytes([0x33; Digest::LEN]),
                Digest::from_bytes([0x44; Digest::LEN]),
                vec![entry],
            )
        },
        |(_, d0, d1, clones)| {
            let mut acc = *d0;
            for _ in 0..64 {
                acc =
                    compute_rc_spec_cert_digest(black_box(acc), black_box(*d1), black_box(clones));
            }
            black_box(acc)
        },
    )?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn pmu_rc_spec_negative_controls_can_fail() -> BenchRes {
    let quad = check_scaling(
        "ump2_neg_quadratic",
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
        "ump2_neg_unexpected_alloc",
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

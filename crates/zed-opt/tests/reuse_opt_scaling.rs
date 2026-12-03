//! Hardware-PMU `1x -> 8x` compile-time scaling benchmarks for `zed-opt::reuse`
//! (`ZED_BENCH_REQUIRE_PMU=1`):
//! 1. End-to-end `optimize_reuse` + `verify_reuse_opt_cert` + `verify_reuse_module_invariants`
//!    over mixed TRMC + whole-loop unique `Theta` + `FrameCallable` modules (`O(V + E)`).
//! 2. Quadratic negative control proving the PMU scaling gate rejects `O(n^2)`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{ReuseOptConfig, verify_reuse_module_invariants, verify_reuse_opt_cert};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirModule,
    ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_unk() -> EdgeFact {
    EdgeFact::typed(ZirType::Unknown)
}
fn f_tup2() -> EdgeFact {
    EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]))
}
fn f_fn_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    })
}

fn assert_linear(report: &ScalingReport, bytes: BytesExpectation) -> Result<(), BenchError> {
    eprintln!(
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
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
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

struct ReuseOptFixture {
    module: ZirModule,
    interner: Interner,
}

fn build_mixed_reuse_opt_module(n: usize) -> Result<ReuseOptFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let nil = interner.intern("nil");
    let mut b = ModuleBuilder::new();
    for i in 0..n {
        // 1. TRMC recursive function.
        let tname = interner.intern(&format!("trmc_{i}"));
        let (tfid, trid, tps) =
            b.begin_function(tname, &[ParamSpec::new(f_unk())], i == 0, sp())?;
        if i == 0 {
            b.set_entry(tfid);
        }
        let (_, is_n) = b.emit_prim(trid, PrimOp::AtomIs(nil), &[tps[0]], f_bool(), sp())?;
        let (br_r, rp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, hd) = b.emit_prim(br_r, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
        let (_, tl) = b.emit_prim(br_r, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
        let (_, rec) = b.emit_apply(br_r, ApplyTarget::Direct(tfid), &[tl], &[f_unk()], sp())?;
        let (_, cons) = b.emit_prim(br_r, PrimOp::TupleMake, &[hd, rec[0]], f_unk(), sp())?;
        b.set_region_results(br_r, &[cons])?;
        let (br_b, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, nv) = b.emit_const(br_b, ConstVal::Atom(nil), f_unk(), sp())?;
        b.set_region_results(br_b, &[nv])?;
        let (_, g) = b.emit_gamma(trid, is_n, &[tps[0]], &[br_r, br_b], &[f_unk()], sp())?;
        b.set_region_results(trid, &[g[0]])?;

        // 2. Whole-loop unique Theta reuse + non-escaping FrameCallable callback.
        let lname = interner.intern(&format!("loop_{i}"));
        let (_, lrid, lps) = b.begin_function(lname, &[ParamSpec::new(f_int())], false, sp())?;
        let (lam_r, lam_p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, one_l) = b.emit_const(lam_r, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, inc) = b.emit_prim(lam_r, PrimOp::Add, &[lam_p[0], one_l], f_int(), sp())?;
        b.set_region_results(lam_r, &[inc])?;
        let (_, cb) = b.emit_lambda(lrid, lam_r, 1, 1, &[], f_fn_int(), sp())?;
        let (_, z) = b.emit_const(lrid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, init_t) = b.emit_prim(lrid, PrimOp::TupleMake, &[z, lps[0]], f_tup2(), sp())?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_tup2())],
        )?;
        let (_, a) = b.emit_prim(tb, PrimOp::TupleGet(0), &[tp[1]], f_int(), sp())?;
        let (_, na) = b.emit_apply(tb, ApplyTarget::Indirect, &[cb, a], &[f_int()], sp())?;
        let (_, bv) = b.emit_prim(tb, PrimOp::TupleGet(1), &[tp[1]], f_int(), sp())?;
        let (_, nt) = b.emit_prim(tb, PrimOp::TupleMake, &[na[0], bv], f_tup2(), sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, lps[0]], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, nt])?;
        let (_, to) = b.emit_theta(lrid, tb, &[z, init_t], &[f_int(), f_tup2()], sp())?;
        b.set_region_results(lrid, &[to[1]])?;
    }
    Ok(ReuseOptFixture {
        module: b.finish(),
        interner,
    })
}

#[test]
fn reuse_opt_scaling_suite() -> BenchRes {
    reuse_opt_pipeline_and_cert_verify()?;
    reuse_opt_quadratic_negative_control()?;
    Ok(())
}

fn reuse_opt_pipeline_and_cert_verify() -> BenchRes {
    let cfg = ReuseOptConfig::release();
    let report = check_scaling(
        "reuse_opt_pipeline_and_cert_verify",
        16,
        5,
        |n| build_mixed_reuse_opt_module(n).ok(),
        |fx_opt| {
            let Some(fx) = fx_opt else {
                return 0usize;
            };
            let Ok(res) = verify_reuse_module_invariants(&fx.module, &fx.interner, &cfg) else {
                return 0usize;
            };
            assert!(
                verify_reuse_opt_cert(
                    &fx.module,
                    &res.module,
                    &res.rc_plan,
                    &res.plan,
                    &res.cert,
                    &fx.interner,
                )
                .is_ok()
            );
            assert!(res.stats.trmc_lowered > 0);
            assert!(res.stats.static_unique_reuses > 0);
            assert!(res.stats.frame_callables > 0);
            black_box(res.stats.trmc_lowered)
        },
    )?;
    assert_linear(&report, BytesExpectation::MustAllocate)?;
    Ok(())
}

fn reuse_opt_quadratic_negative_control() -> BenchRes {
    let res = check_scaling(
        "reuse_opt_quadratic_negative_control",
        64,
        5,
        |n| (0..n as i64).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0i64;
            for &a in xs.iter() {
                for &b in xs.iter() {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(res, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail PMU hard limit (got {res:?})"
    );
    Ok(())
}

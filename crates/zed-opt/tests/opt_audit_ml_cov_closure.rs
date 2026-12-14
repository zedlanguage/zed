//! Coverage closure tests for `ml_view`, `quant_gemm_fuse`, `online_reduce_fuse`, and `vmap_batch_lift`.

#![forbid(unsafe_code)]
#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::panic,
    reason = "integration test fixtures"
)]

use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_opt::online_reduce_fuse::{ReduceFuseConfig, plan_reduce_fusion};
use zed_opt::quant_gemm_fuse::{QuantFuseConfig, plan_quant_kernels};
use zed_opt::vmap_batch_lift::{BatchLiftConfig, plan_batch_lifts, plan_scan_checkpoints};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirAdKind, ZirAdSite,
    ZirModule, ZirType,
};

fn sp() -> Span {
    Span::synthetic()
}
fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn arr_i_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn arr_f_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
}
fn tup_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Tuple(vec![ZirType::F64, ZirType::Int]))
}

#[test]
fn ml_planners_reject_invalid_zir_modules() {
    let mut bad = ZirModule::new();
    bad.entry = Some(FuncId(999));
    assert!(plan_quant_kernels(&bad, &QuantFuseConfig::default()).is_err());
    assert!(plan_reduce_fusion(&bad, None, &ReduceFuseConfig::default()).is_err());
    assert!(plan_batch_lifts(&bad, &BatchLiftConfig::default()).is_err());
    assert!(plan_scan_checkpoints(&bad, &BatchLiftConfig::default(), &[]).is_err());
}

#[test]
fn ml_view_range_index_tuple_packed_acc_and_quant_rejection_edges() {
    let mut b = ModuleBuilder::new();
    let mut intern = Interner::new();
    let (_, fb, fp) = b
        .begin_function(
            intern.intern("q_edges"),
            &[
                ParamSpec::new(arr_i_f()),
                ParamSpec::new(arr_f_f()),
                ParamSpec::new(arr_f_f()),
                ParamSpec::new(int_f()),
            ],
            true,
            sp(),
        )
        .expect("fn");
    let (_, z0) = b
        .emit_const(fb, ConstVal::Int(Int::from(0_i64)), int_f(), sp())
        .expect("z0");
    let (_, f0) = b
        .emit_const(fb, ConstVal::F64(CanonF64::new(0.0)), f64_f(), sp())
        .expect("f0");
    let (_, init_tup) = b
        .emit_prim(fb, PrimOp::TupleMake, &[f0, z0], tup_f(), sp())
        .expect("it");
    let rng = fp[0];

    // Loop with RangeGet index, TupleGet/TupleMake packed acc, LHS activation, non-invariant weight.
    let (tb, tp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(int_f()), ParamSpec::new(tup_f())],
        )
        .expect("tb");
    let (_, c1) = b
        .emit_const(tb, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("c1");
    let (_, c7) = b
        .emit_const(tb, ConstVal::Int(Int::from(7_i64)), int_f(), sp())
        .expect("c7");
    let (_, ridx) = b
        .emit_prim(tb, PrimOp::RangeGet, &[rng, tp[0]], int_f(), sp())
        .expect("ridx");
    let (_, acc0) = b
        .emit_prim(tb, PrimOp::TupleGet(0), &[tp[1]], f64_f(), sp())
        .expect("t0");
    let (_, loc_arr) = b
        .emit_prim(tb, PrimOp::ArrayMake, &[tp[0]], arr_i_f(), sp())
        .expect("la");
    let (_, lw) = b
        .emit_prim(tb, PrimOp::ArrayGet, &[loc_arr, ridx], int_f(), sp())
        .expect("lw");
    let (_, masked_bad) = b
        .emit_prim(tb, PrimOp::BitAnd, &[lw, c7], int_f(), sp())
        .expect("mb");
    let (_, cf) = b
        .emit_prim(tb, PrimOp::CastToF64, &[masked_bad], f64_f(), sp())
        .expect("cf");
    let (_, xv) = b
        .emit_prim(tb, PrimOp::ArrayGet, &[fp[2], ridx], f64_f(), sp())
        .expect("xv");
    let (_, sc) = b
        .emit_prim(tb, PrimOp::ArrayGet, &[fp[1], ridx], f64_f(), sp())
        .expect("sc");
    let (_, sd) = b
        .emit_prim(tb, PrimOp::Mul, &[cf, sc], f64_f(), sp())
        .expect("sd");
    // Activation on LHS (`xv * sd`) exercises `split_mul` `pred(l)` branch.
    let (_, prod) = b
        .emit_prim(tb, PrimOp::Mul, &[xv, sd], f64_f(), sp())
        .expect("prod");
    let (_, nacc) = b
        .emit_prim(tb, PrimOp::Add, &[acc0, prod], f64_f(), sp())
        .expect("nacc");
    let (_, ni) = b
        .emit_prim(tb, PrimOp::Add, &[tp[0], c1], int_f(), sp())
        .expect("ni");
    let (_, ntup) = b
        .emit_prim(tb, PrimOp::TupleMake, &[nacc, ni], tup_f(), sp())
        .expect("ntup");
    let (_, cond) = b
        .emit_prim(tb, PrimOp::Lt, &[ni, fp[3]], bool_f(), sp())
        .expect("cond");
    b.set_region_results(tb, &[cond, ni, ntup]).expect("tbr");
    let (_, tout) = b
        .emit_theta(fb, tb, &[z0, init_tup], &[int_f(), tup_f()], sp())
        .expect("th");
    b.set_region_results(fb, &[tout[1]]).expect("fbr");
    let m = b.finish();
    let rep = plan_quant_kernels(&m, &QuantFuseConfig::default()).expect("q");
    assert!(rep.kernels.is_empty());
}

#[test]
fn vmap_batch_lift_gamma_enclosing_strides_and_scan_edges() {
    let mut b = ModuleBuilder::new();
    let mut intern = Interner::new();
    let (fid, fb, fp) = b
        .begin_function(
            intern.intern("vmap_edges"),
            &[
                ParamSpec::new(arr_f_f()),
                ParamSpec::new(int_f()),
                ParamSpec::new(bool_f()),
            ],
            true,
            sp(),
        )
        .expect("fn");
    let (_, z0) = b
        .emit_const(fb, ConstVal::Int(Int::from(0_i64)), int_f(), sp())
        .expect("z0");
    let (_, f0) = b
        .emit_const(fb, ConstVal::F64(CanonF64::new(0.0)), f64_f(), sp())
        .expect("f0");
    let (_, ea) = b
        .emit_prim(fb, PrimOp::ArrayMake, &[], arr_f_f(), sp())
        .expect("ea");

    // Outer push-builder theta containing a Gamma containing an inner theta with varied strides.
    let (ob, op) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(int_f()), ParamSpec::new(arr_f_f())],
        )
        .expect("ob");
    let (_, o1) = b
        .emit_const(ob, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("o1");
    let (_, oni) = b
        .emit_prim(ob, PrimOp::Add, &[op[0], o1], int_f(), sp())
        .expect("oni");
    let (_, ocond) = b
        .emit_prim(ob, PrimOp::Lt, &[oni, fp[1]], bool_f(), sp())
        .expect("oc");
    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g0");
    b.set_region_results(g0, &[f0]).expect("g0r");
    let (g1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g1");
    let (ib, ip) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(int_f()), ParamSpec::new(f64_f())],
        )
        .expect("ib");
    let (_, i1) = b
        .emit_const(ib, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("i1");
    let (_, c2) = b
        .emit_const(ib, ConstVal::Int(Int::from(2_i64)), int_f(), sp())
        .expect("c2");
    let (_, ini) = b
        .emit_prim(ib, PrimOp::Add, &[ip[0], i1], int_f(), sp())
        .expect("ini");
    let (_, icond) = b
        .emit_prim(ib, PrimOp::Lt, &[ini, fp[1]], bool_f(), sp())
        .expect("ic");
    // Exercise const-LHS Mul (`2 * op[0]`), invariant-RHS (`ip[0] * fp[1]`), invariant-LHS (`fp[1] * op[0]`),
    // and non-invariant Mul (`op[0] * ip[0]`).
    let (_, m1) = b
        .emit_prim(ib, PrimOp::Mul, &[c2, op[0]], int_f(), sp())
        .expect("m1");
    let (_, m2) = b
        .emit_prim(ib, PrimOp::Mul, &[ip[0], fp[1]], int_f(), sp())
        .expect("m2");
    let (_, m3) = b
        .emit_prim(ib, PrimOp::Mul, &[fp[1], op[0]], int_f(), sp())
        .expect("m3");
    let (_, m4) = b
        .emit_prim(ib, PrimOp::Mul, &[op[0], ip[0]], int_f(), sp())
        .expect("m4");
    let (_, a1) = b
        .emit_prim(ib, PrimOp::ArrayGet, &[fp[0], m1], f64_f(), sp())
        .expect("a1");
    let (_, a2) = b
        .emit_prim(ib, PrimOp::ArrayGet, &[fp[0], m2], f64_f(), sp())
        .expect("a2");
    let (_, a3) = b
        .emit_prim(ib, PrimOp::ArrayGet, &[fp[0], m3], f64_f(), sp())
        .expect("a3");
    let (_, a4) = b
        .emit_prim(ib, PrimOp::ArrayGet, &[fp[0], m4], f64_f(), sp())
        .expect("a4");
    let (_, s1) = b
        .emit_prim(ib, PrimOp::Add, &[a1, a2], f64_f(), sp())
        .expect("s1");
    let (_, s2) = b
        .emit_prim(ib, PrimOp::Add, &[a3, a4], f64_f(), sp())
        .expect("s2");
    let (_, s3) = b
        .emit_prim(ib, PrimOp::Add, &[s1, s2], f64_f(), sp())
        .expect("s3");
    let (_, na) = b
        .emit_prim(ib, PrimOp::Add, &[ip[1], s3], f64_f(), sp())
        .expect("na");
    b.set_region_results(ib, &[icond, ini, na]).expect("ibr");
    let (_, iout) = b
        .emit_theta(g1, ib, &[z0, f0], &[int_f(), f64_f()], sp())
        .expect("ith");
    b.set_region_results(g1, &[iout[1]]).expect("g1r");
    let (_, gres) = b
        .emit_gamma(ob, fp[2], &[], &[g0, g1], &[f64_f()], sp())
        .expect("gm");
    let (_, opush) = b
        .emit_prim(ob, PrimOp::ArrayPush, &[op[1], gres[0]], arr_f_f(), sp())
        .expect("opush");
    b.set_region_results(ob, &[ocond, oni, opush]).expect("obr");
    let (_, oout) = b
        .emit_theta(fb, ob, &[z0, ea], &[int_f(), arr_f_f()], sp())
        .expect("oth");
    b.set_region_results(fb, &[oout[1]]).expect("fbr");

    // Second function with no Theta to hit `first_theta` returning None.
    let (no_th_fid, nfb, _) = b
        .begin_function(intern.intern("no_theta"), &[], true, sp())
        .expect("nth");
    let (_, nz) = b
        .emit_const(nfb, ConstVal::Int(Int::from(0_i64)), int_f(), sp())
        .expect("nz");
    b.set_region_results(nfb, &[nz]).expect("nfbr");

    let mut m = b.finish();
    // AD sites exercising Jvp skip, missing primal_func skip, and no-theta skip.
    m.ad_sites.push(ZirAdSite {
        kind: ZirAdKind::Jvp,
        func: fid,
        primal_func: fid,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: false,
    });
    m.ad_sites.push(ZirAdSite {
        kind: ZirAdKind::Grad,
        func: no_th_fid,
        primal_func: no_th_fid,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: false,
    });

    let bcfg = BatchLiftConfig::default();
    let _ = plan_batch_lifts(&m, &bcfg).expect("bl");
    let sc = plan_scan_checkpoints(&m, &bcfg, &[]).expect("sc");
    assert!(sc.plans.is_empty());
}

#[test]
fn ml_view_gamma_theta_loop_of_and_online_reduce_epilogue_and_quant_budget() {
    let mut b = ModuleBuilder::new();
    let mut intern = Interner::new();
    let (_, fb, fp) = b
        .begin_function(
            intern.intern("reduce_gamma"),
            &[
                ParamSpec::new(arr_f_f()),
                ParamSpec::new(int_f()),
                ParamSpec::new(bool_f()),
            ],
            true,
            sp(),
        )
        .expect("fn");
    let (_, z0) = b
        .emit_const(fb, ConstVal::Int(Int::from(0_i64)), int_f(), sp())
        .expect("z0");
    let (_, f0) = b
        .emit_const(fb, ConstVal::F64(CanonF64::new(0.0)), f64_f(), sp())
        .expect("f0");
    let (_, ea) = b
        .emit_prim(fb, PrimOp::ArrayMake, &[], arr_f_f(), sp())
        .expect("ea");

    // Producer Gamma whose branch 1 contains a push-builder Theta (hits ml_view::loop_of Gamma->Theta).
    let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("gb0");
    b.set_region_results(gb0, &[fp[0]]).expect("gb0r");
    let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("gb1");
    let (ptb, ptp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(int_f()), ParamSpec::new(arr_f_f())],
        )
        .expect("ptb");
    let (_, p1) = b
        .emit_const(ptb, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("p1");
    let (_, pni) = b
        .emit_prim(ptb, PrimOp::Add, &[ptp[0], p1], int_f(), sp())
        .expect("pni");
    let (_, pcond) = b
        .emit_prim(ptb, PrimOp::Lt, &[pni, fp[1]], bool_f(), sp())
        .expect("pc");
    let (_, pv) = b
        .emit_prim(ptb, PrimOp::ArrayGet, &[fp[0], ptp[0]], f64_f(), sp())
        .expect("pv");
    let (_, ppu) = b
        .emit_prim(ptb, PrimOp::ArrayPush, &[ptp[1], pv], arr_f_f(), sp())
        .expect("ppu");
    b.set_region_results(ptb, &[pcond, pni, ppu]).expect("ptbr");
    let (_, pth) = b
        .emit_theta(gb1, ptb, &[z0, ea], &[int_f(), arr_f_f()], sp())
        .expect("pth");
    b.set_region_results(gb1, &[pth[1]]).expect("gb1r");
    let (_, buf) = b
        .emit_gamma(fb, fp[2], &[], &[gb0, gb1], &[arr_f_f()], sp())
        .expect("gbuf");

    // Consumer 1: sum of buf.
    let (c1b, c1p) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(int_f()), ParamSpec::new(f64_f())],
        )
        .expect("c1b");
    let (_, k1) = b
        .emit_const(c1b, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("k1");
    let (_, c1ni) = b
        .emit_prim(c1b, PrimOp::Add, &[c1p[0], k1], int_f(), sp())
        .expect("c1ni");
    let (_, c1c) = b
        .emit_prim(c1b, PrimOp::Lt, &[c1ni, fp[1]], bool_f(), sp())
        .expect("c1c");
    let (_, c1v) = b
        .emit_prim(c1b, PrimOp::ArrayGet, &[buf[0], c1p[0]], f64_f(), sp())
        .expect("c1v");
    let (_, c1na) = b
        .emit_prim(c1b, PrimOp::Add, &[c1p[1], c1v], f64_f(), sp())
        .expect("c1na");
    b.set_region_results(c1b, &[c1c, c1ni, c1na]).expect("c1br");
    let (_, s1) = b
        .emit_theta(fb, c1b, &[z0, f0], &[int_f(), f64_f()], sp())
        .expect("s1");

    // Consumer 2: depends on s1[1] (level 1) and pushes normalized values (EpilogueNorm + push consumer).
    let (c2b, c2p) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(int_f()), ParamSpec::new(arr_f_f())],
        )
        .expect("c2b");
    let (_, k2) = b
        .emit_const(c2b, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("k2");
    let (_, c2ni) = b
        .emit_prim(c2b, PrimOp::Add, &[c2p[0], k2], int_f(), sp())
        .expect("c2ni");
    let (_, c2c) = b
        .emit_prim(c2b, PrimOp::Lt, &[c2ni, fp[1]], bool_f(), sp())
        .expect("c2c");
    let (_, c2v) = b
        .emit_prim(c2b, PrimOp::ArrayGet, &[buf[0], c2p[0]], f64_f(), sp())
        .expect("c2v");
    let (_, c2norm) = b
        .emit_prim(c2b, PrimOp::Sub, &[c2v, s1[1]], f64_f(), sp())
        .expect("c2norm");
    let (_, c2pu) = b
        .emit_prim(c2b, PrimOp::ArrayPush, &[c2p[1], c2norm], arr_f_f(), sp())
        .expect("c2pu");
    b.set_region_results(c2b, &[c2c, c2ni, c2pu]).expect("c2br");
    let (_, s2) = b
        .emit_theta(fb, c2b, &[z0, ea], &[int_f(), arr_f_f()], sp())
        .expect("s2");
    b.set_region_results(fb, &[s2[1]]).expect("fbr");
    let m = b.finish();
    let rep = plan_reduce_fusion(&m, None, &ReduceFuseConfig::default()).expect("rf");
    assert!(!rep.plans.is_empty());
}

//! Targeted coverage closure tests for the final uncovered branches in
//! `online_reduce_fuse`, `quant_gemm_fuse`, `vmap_batch_lift`, `fold_plan_lower`,
//! and `rec_fuse_analyze_rec`.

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
use zed_opt::vmap_batch_lift::{
    BatchLiftConfig, ScanUnits, plan_batch_lifts, plan_scan_checkpoints,
};
use zed_span::Span;
use zed_zir::ml_kernel::{PhysDim, QuantFormat};
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirAdKind, ZirAdSite, ZirType,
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

#[test]
fn online_reduce_fuse_non_push_theta_producer_fallback() {
    let mut b = ModuleBuilder::new();
    let mut intern = Interner::new();
    let (_, fb, fp) = b
        .begin_function(
            intern.intern("non_push_prod"),
            &[ParamSpec::new(arr_f_f()), ParamSpec::new(int_f())],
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

    // Producer Theta carrying `(i, buf, acc)` without `ArrayPush`, so `producer_of`
    // falls through to `view.accumulators(body).into_iter().any(|a| view.is_push_builder(a))`.
    let (pb, pp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(int_f()),
                ParamSpec::new(arr_f_f()),
                ParamSpec::new(f64_f()),
            ],
        )
        .expect("pb");
    let (_, p1) = b
        .emit_const(pb, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("p1");
    let (_, pf1) = b
        .emit_const(pb, ConstVal::F64(CanonF64::new(1.0)), f64_f(), sp())
        .expect("pf1");
    let (_, pni) = b
        .emit_prim(pb, PrimOp::Add, &[pp[0], p1], int_f(), sp())
        .expect("pni");
    let (_, pna) = b
        .emit_prim(pb, PrimOp::Add, &[pp[2], pf1], f64_f(), sp())
        .expect("pna");
    let (_, pcond) = b
        .emit_prim(pb, PrimOp::Lt, &[pni, fp[1]], bool_f(), sp())
        .expect("pc");
    b.set_region_results(pb, &[pcond, pni, pp[1], pna])
        .expect("pr");
    let (_, pouts) = b
        .emit_theta(
            fb,
            pb,
            &[z0, fp[0], f0],
            &[int_f(), arr_f_f(), f64_f()],
            sp(),
        )
        .expect("pt");
    let buf = pouts[1];

    // Two consumer sum loops reading `buf` so `plan_reduce_fusion` inspects `producer_of(buf)`.
    let mut sum_outs = Vec::new();
    for _ in 0..2 {
        let (cb, cp) = b
            .create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(int_f()), ParamSpec::new(f64_f())],
            )
            .expect("cb");
        let (_, c1) = b
            .emit_const(cb, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
            .expect("c1");
        let (_, x) = b
            .emit_prim(cb, PrimOp::ArrayGet, &[buf, cp[0]], f64_f(), sp())
            .expect("x");
        let (_, na) = b
            .emit_prim(cb, PrimOp::Add, &[cp[1], x], f64_f(), sp())
            .expect("na");
        let (_, ni) = b
            .emit_prim(cb, PrimOp::Add, &[cp[0], c1], int_f(), sp())
            .expect("ni");
        let (_, cc) = b
            .emit_prim(cb, PrimOp::Lt, &[ni, fp[1]], bool_f(), sp())
            .expect("cc");
        b.set_region_results(cb, &[cc, ni, na]).expect("cr");
        let (_, outs) = b
            .emit_theta(fb, cb, &[z0, f0], &[int_f(), f64_f()], sp())
            .expect("ct");
        sum_outs.push(outs[1]);
    }
    let (_, tot) = b
        .emit_prim(fb, PrimOp::Add, &[sum_outs[0], sum_outs[1]], f64_f(), sp())
        .expect("tot");
    b.set_region_results(fb, &[tot]).expect("fr");
    let m = b.finish();
    let rep = plan_reduce_fusion(&m, Some(&intern), &ReduceFuseConfig::default()).expect("ok");
    assert!(rep.plans.len() <= 1);
}

#[test]
fn quant_gemm_fuse_q80_and_rejection_paths() {
    let mut b = ModuleBuilder::new();
    let mut intern = Interner::new();
    let (_, fb, fp) = b
        .begin_function(
            intern.intern("q80_and_rejects"),
            &[
                ParamSpec::new(arr_i_f()), // 0: w
                ParamSpec::new(arr_f_f()), // 1: s
                ParamSpec::new(arr_f_f()), // 2: x
                ParamSpec::new(int_f()),   // 3: n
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
    let mut acc_outs = Vec::new();

    // Case 0: term is not a Mul (`acc + x[i]`) -> `split_mul` returns None (L139, L155).
    {
        let (tb, tp) = b
            .create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(int_f()), ParamSpec::new(f64_f())],
            )
            .expect("tb");
        let (_, c1) = b
            .emit_const(tb, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
            .expect("c1");
        let (_, xv) = b
            .emit_prim(tb, PrimOp::ArrayGet, &[fp[2], tp[0]], f64_f(), sp())
            .expect("x");
        let (_, na) = b
            .emit_prim(tb, PrimOp::Add, &[tp[1], xv], f64_f(), sp())
            .expect("na");
        let (_, ni) = b
            .emit_prim(tb, PrimOp::Add, &[tp[0], c1], int_f(), sp())
            .expect("ni");
        let (_, cc) = b
            .emit_prim(tb, PrimOp::Lt, &[ni, fp[3]], bool_f(), sp())
            .expect("cc");
        b.set_region_results(tb, &[cc, ni, na]).expect("tr");
        let (_, o) = b
            .emit_theta(fb, tb, &[z0, f0], &[int_f(), f64_f()], sp())
            .expect("t");
        acc_outs.push(o[1]);
    }

    // Cases 1..5: Q80 valid + scale non-invariant + scale Mul(good, bad) + Sub non-const + non-inv w.
    for kind in 0..5_u8 {
        let (tb, tp) = b
            .create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(int_f()), ParamSpec::new(f64_f())],
            )
            .expect("tb");
        let (_, c1) = b
            .emit_const(tb, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
            .expect("c1");
        let (_, c3) = b
            .emit_const(tb, ConstVal::Int(Int::from(3_i64)), int_f(), sp())
            .expect("c3");
        let (_, c5) = b
            .emit_const(tb, ConstVal::Int(Int::from(5_i64)), int_f(), sp())
            .expect("c5");
        let (_, c255) = b
            .emit_const(tb, ConstVal::Int(Int::from(255_i64)), int_f(), sp())
            .expect("m");
        let (_, c15) = b
            .emit_const(tb, ConstVal::Int(Int::from(15_i64)), int_f(), sp())
            .expect("m15");
        let (_, wi) = b
            .emit_prim(tb, PrimOp::Shr, &[tp[0], c3], int_f(), sp())
            .expect("wi");
        let (_, si) = b
            .emit_prim(tb, PrimOp::Shr, &[tp[0], c5], int_f(), sp())
            .expect("si");
        let (_, loc_i) = b
            .emit_prim(tb, PrimOp::ArrayMake, &[tp[0]], arr_i_f(), sp())
            .expect("li");
        let (_, loc_f) = b
            .emit_prim(tb, PrimOp::ArrayMake, &[tp[1]], arr_f_f(), sp())
            .expect("lf");
        let w_arr = if kind == 4 { loc_i } else { fp[0] };
        let (_, wv) = b
            .emit_prim(tb, PrimOp::ArrayGet, &[w_arr, wi], int_f(), sp())
            .expect("wv");
        let (_, sh) = b
            .emit_prim(tb, PrimOp::Shr, &[wv, c3], int_f(), sp())
            .expect("sh");
        let mask_c = if kind == 0 { c255 } else { c15 };
        let (_, mk) = b
            .emit_prim(tb, PrimOp::BitAnd, &[sh, mask_c], int_f(), sp())
            .expect("mk");
        let code = if kind == 3 {
            b.emit_prim(tb, PrimOp::Sub, &[mk, tp[0]], int_f(), sp())
                .expect("sub")
                .1
        } else {
            mk
        };
        let (_, cf) = b
            .emit_prim(tb, PrimOp::CastToF64, &[code], f64_f(), sp())
            .expect("cf");
        let (_, sc_ok) = b
            .emit_prim(tb, PrimOp::ArrayGet, &[fp[1], si], f64_f(), sp())
            .expect("s1");
        let (_, sc_bad) = b
            .emit_prim(tb, PrimOp::ArrayGet, &[loc_f, si], f64_f(), sp())
            .expect("sb");
        let sc = match kind {
            1 => sc_bad,
            2 => {
                b.emit_prim(tb, PrimOp::Mul, &[sc_ok, sc_bad], f64_f(), sp())
                    .expect("sm")
                    .1
            }
            _ => sc_ok,
        };
        let (_, xv) = b
            .emit_prim(tb, PrimOp::ArrayGet, &[fp[2], tp[0]], f64_f(), sp())
            .expect("x");
        let (_, sd) = b
            .emit_prim(tb, PrimOp::Mul, &[sc, cf], f64_f(), sp())
            .expect("sd");
        let (_, prod) = b
            .emit_prim(tb, PrimOp::Mul, &[sd, xv], f64_f(), sp())
            .expect("pr");
        let (_, na) = b
            .emit_prim(tb, PrimOp::Add, &[tp[1], prod], f64_f(), sp())
            .expect("na");
        let (_, ni) = b
            .emit_prim(tb, PrimOp::Add, &[tp[0], c1], int_f(), sp())
            .expect("ni");
        let (_, cc) = b
            .emit_prim(tb, PrimOp::Lt, &[ni, fp[3]], bool_f(), sp())
            .expect("cc");
        b.set_region_results(tb, &[cc, ni, na]).expect("tr");
        let (_, o) = b
            .emit_theta(fb, tb, &[z0, f0], &[int_f(), f64_f()], sp())
            .expect("t");
        acc_outs.push(o[1]);
    }
    let mut sum = acc_outs[0];
    for &v in &acc_outs[1..] {
        sum = b
            .emit_prim(fb, PrimOp::Add, &[sum, v], f64_f(), sp())
            .expect("a")
            .1;
    }
    b.set_region_results(fb, &[sum]).expect("fr");
    let m = b.finish();
    let rep = plan_quant_kernels(&m, &QuantFuseConfig::default()).expect("ok");
    assert_eq!(rep.kernels.len(), 1);
    assert_eq!(rep.kernels[0].plan.format, QuantFormat::Q80);
}

#[test]
fn vmap_batch_lift_non_affine_strides_and_scan_unit_mismatch() {
    let mut b = ModuleBuilder::new();
    let mut intern = Interner::new();
    let (fid, fb, fp) = b
        .begin_function(
            intern.intern("vmap_edges"),
            &[ParamSpec::new(arr_f_f()), ParamSpec::new(int_f())],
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

    let (_, init_arr) = b
        .emit_prim(fb, PrimOp::ArrayMake, &[], arr_f_f(), sp())
        .expect("ia");
    let (ob, op) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(int_f()), ParamSpec::new(arr_f_f())],
        )
        .expect("ob");
    let (_, oc1) = b
        .emit_const(ob, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("oc1");
    let (ib, ip) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(int_f()), ParamSpec::new(f64_f())],
        )
        .expect("ib");
    let (_, ic1) = b
        .emit_const(ib, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("ic1");
    let (_, ic2) = b
        .emit_const(ib, ConstVal::Int(Int::from(2_i64)), int_f(), sp())
        .expect("ic2");
    let (_, loc_a) = b
        .emit_prim(ib, PrimOp::ArrayMake, &[ip[1]], arr_f_f(), sp())
        .expect("la");
    let (_, non_aff) = b
        .emit_prim(ib, PrimOp::BitXor, &[op[0], ip[0]], int_f(), sp())
        .expect("xor");
    let (_, add_l) = b
        .emit_prim(ib, PrimOp::Add, &[non_aff, ip[0]], int_f(), sp())
        .expect("al");
    let (_, add_r) = b
        .emit_prim(ib, PrimOp::Add, &[ip[0], non_aff], int_f(), sp())
        .expect("ar");
    let (_, shl_nc) = b
        .emit_prim(ib, PrimOp::Shl, &[op[0], ip[0]], int_f(), sp())
        .expect("snc");
    let (_, shl_na) = b
        .emit_prim(ib, PrimOp::Shl, &[non_aff, ic2], int_f(), sp())
        .expect("sna");
    let (_, mul_na) = b
        .emit_prim(ib, PrimOp::Mul, &[non_aff, ic2], int_f(), sp())
        .expect("mna");
    let (_, ic63) = b
        .emit_const(ib, ConstVal::Int(Int::from(63_i64)), int_f(), sp())
        .expect("ic63");
    let (_, shl_63) = b
        .emit_prim(ib, PrimOp::Shl, &[op[0], ic63], int_f(), sp())
        .expect("s63");
    let (_, mul_cl) = b
        .emit_prim(ib, PrimOp::Mul, &[ic2, non_aff], int_f(), sp())
        .expect("mcl");
    let (_, mul_ir) = b
        .emit_prim(ib, PrimOp::Mul, &[op[0], fp[1]], int_f(), sp())
        .expect("mir");
    let (_, mul_il) = b
        .emit_prim(ib, PrimOp::Mul, &[fp[1], op[0]], int_f(), sp())
        .expect("mil");
    let (_, mul_vv) = b
        .emit_prim(ib, PrimOp::Mul, &[op[0], ip[0]], int_f(), sp())
        .expect("mvv");
    let (_, r0) = b
        .emit_prim(ib, PrimOp::ArrayGet, &[loc_a, ip[0]], f64_f(), sp())
        .expect("r0");
    let mut s = r0;
    for idx in [
        non_aff, add_l, add_r, shl_nc, shl_na, shl_63, mul_na, mul_cl, mul_ir, mul_il, mul_vv,
    ] {
        let (_, rv) = b
            .emit_prim(ib, PrimOp::ArrayGet, &[fp[0], idx], f64_f(), sp())
            .expect("rv");
        s = b
            .emit_prim(ib, PrimOp::Add, &[s, rv], f64_f(), sp())
            .expect("add")
            .1;
    }
    let (_, ina) = b
        .emit_prim(ib, PrimOp::Add, &[ip[1], s], f64_f(), sp())
        .expect("ina");
    let (_, ini) = b
        .emit_prim(ib, PrimOp::Add, &[ip[0], ic1], int_f(), sp())
        .expect("ini");
    let (_, ic) = b
        .emit_prim(ib, PrimOp::Lt, &[ini, fp[1]], bool_f(), sp())
        .expect("ic");
    b.set_region_results(ib, &[ic, ini, ina]).expect("ir");
    let (_, io) = b
        .emit_theta(ob, ib, &[z0, f0], &[int_f(), f64_f()], sp())
        .expect("it");
    let (_, opush) = b
        .emit_prim(ob, PrimOp::ArrayPush, &[op[1], io[1]], arr_f_f(), sp())
        .expect("opush");
    let (_, oni) = b
        .emit_prim(ob, PrimOp::Add, &[op[0], oc1], int_f(), sp())
        .expect("oni");
    let (_, oc) = b
        .emit_prim(ob, PrimOp::Lt, &[oni, fp[1]], bool_f(), sp())
        .expect("oc");
    b.set_region_results(ob, &[oc, oni, opush]).expect("or");
    let (_, oo) = b
        .emit_theta(fb, ob, &[z0, init_arr], &[int_f(), arr_f_f()], sp())
        .expect("ot");
    b.set_region_results(fb, &[oo[1]]).expect("fr");
    let mut m = b.finish();

    let rep = plan_batch_lifts(&m, &BatchLiftConfig::default()).expect("ok");
    assert!(rep.plans.is_empty());

    // `site.steps = None` with non-const outer bound `fp[1]` hits `static_trip_count` L349 None.
    m.ad_sites.push(ZirAdSite {
        kind: ZirAdKind::Grad,
        func: fid,
        primal_func: fid,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        steps: None,
        checkpoints: None,
        lowered: false,
    });
    let srep = plan_scan_checkpoints(&m, &BatchLiftConfig::default(), &[]).expect("ok");
    assert_eq!(srep.plans.len(), 1);

    // Unit mismatch on `state_out.expect(state_in)` hits L294 Err.
    m.ad_sites[0].steps = Some(16);
    let bad_units = [ScanUnits {
        func: fid,
        state_in: PhysDim::METER,
        state_out: PhysDim::SECOND,
        objective: PhysDim::ONE,
        param: PhysDim::ONE,
    }];
    assert!(plan_scan_checkpoints(&m, &BatchLiftConfig::default(), &bad_units).is_err());
}

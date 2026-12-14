//! Targeted coverage closure for `fold_plan_lower` and `rec_fuse_analyze_rec`.

#![forbid(unsafe_code)]
#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::panic,
    reason = "integration test fixtures"
)]

use zed_intern::Interner;
use zed_num::Int;
use zed_opt::fold_plan::Determinism;
use zed_opt::fold_plan_lower::apply_fold_plans;
use zed_opt::rec_fuse::{RecFuseConfig, optimize_rec_fuse};
use zed_opt::vmap_batch_lift::{BatchLiftConfig, plan_batch_lifts};
use zed_span::Span;
use zed_zir::ml_kernel::LiftDecision;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType,
};

fn sp() -> Span {
    Span::synthetic()
}
fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn dyn_f() -> EdgeFact {
    EdgeFact::unknown()
}
fn arr_i_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

#[test]
fn fold_plan_lower_three_param_theta_and_rec_fuse_outer_nil_const() {
    // 1. 3-param Theta fold hits `fold_plan_lower.rs` L309 (`t_in.len() != 2`).
    let mut b = ModuleBuilder::new();
    let mut intern = Interner::new();
    let (_, fb, fp) = b
        .begin_function(
            intern.intern("three_param_fold"),
            &[ParamSpec::new(arr_i_f()), ParamSpec::new(int_f())],
            true,
            sp(),
        )
        .expect("fn");
    let (_, z0) = b
        .emit_const(fb, ConstVal::Int(Int::from(0_i64)), int_f(), sp())
        .expect("z0");
    let (tb, tp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(int_f()),
                ParamSpec::new(int_f()),
                ParamSpec::new(int_f()),
            ],
        )
        .expect("tb");
    let (_, c1) = b
        .emit_const(tb, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("c1");
    let (_, el) = b
        .emit_prim(tb, PrimOp::ArrayGet, &[fp[0], tp[0]], int_f(), sp())
        .expect("el");
    let (_, na) = b
        .emit_prim(tb, PrimOp::Add, &[tp[1], el], int_f(), sp())
        .expect("na");
    let (_, ni) = b
        .emit_prim(tb, PrimOp::Add, &[tp[0], c1], int_f(), sp())
        .expect("ni");
    let (_, nx) = b
        .emit_prim(tb, PrimOp::Add, &[tp[2], c1], int_f(), sp())
        .expect("nx");
    let (_, cc) = b
        .emit_prim(tb, PrimOp::Lt, &[ni, fp[1]], bool_f(), sp())
        .expect("cc");
    b.set_region_results(tb, &[cc, ni, na, nx]).expect("tr");
    let (_, o) = b
        .emit_theta(fb, tb, &[z0, z0, z0], &[int_f(), int_f(), int_f()], sp())
        .expect("t");
    let (_, res) = b
        .emit_prim(fb, PrimOp::Add, &[o[1], o[2]], int_f(), sp())
        .expect("r");
    b.set_region_results(fb, &[res]).expect("fr");
    let mut m1 = b.finish();
    let rep = apply_fold_plans(&mut m1, Determinism::BitIdentical).expect("ok");
    assert_eq!(rep.rewritten_thetas, 0);

    // 2. TRMC list function whose base branch returns a `#nil` ConstAtom defined in outer `body`
    //    (with 1 dummy node inside `base_br`) hits `rec_fuse_analyze_rec.rs` L31.
    let mut b2 = ModuleBuilder::new();
    let nil_sym = intern.intern("nil");
    let (fid2, fb2, fp2) = b2
        .begin_function(
            intern.intern("trmc_outer_nil"),
            &[ParamSpec::new(dyn_f())],
            true,
            sp(),
        )
        .expect("fn2");
    let (_, outer_nil) = b2
        .emit_const(fb2, ConstVal::Atom(nil_sym), dyn_f(), sp())
        .expect("onil");
    let (_, is_nil) = b2
        .emit_prim(fb2, PrimOp::Eq, &[fp2[0], outer_nil], bool_f(), sp())
        .expect("eq");
    let (br_base, _) = b2.create_region(RegionKind::GammaBranch, &[]).expect("bb");
    let (_, _) = b2
        .emit_const(br_base, ConstVal::Int(Int::from(0_i64)), int_f(), sp())
        .expect("dummy");
    b2.set_region_results(br_base, &[outer_nil]).expect("bbr");

    let (br_rec, _) = b2.create_region(RegionKind::GammaBranch, &[]).expect("br");
    let (_, hd) = b2
        .emit_prim(br_rec, PrimOp::TupleGet(0), &[fp2[0]], dyn_f(), sp())
        .expect("hd");
    let (_, tl) = b2
        .emit_prim(br_rec, PrimOp::TupleGet(1), &[fp2[0]], dyn_f(), sp())
        .expect("tl");
    let (_, rec_outs) = b2
        .emit_apply(br_rec, ApplyTarget::Direct(fid2), &[tl], &[dyn_f()], sp())
        .expect("rec");
    let (_, cons) = b2
        .emit_prim(br_rec, PrimOp::TupleMake, &[hd, rec_outs[0]], dyn_f(), sp())
        .expect("cons");
    b2.set_region_results(br_rec, &[cons]).expect("brr");

    let (_, g_outs) = b2
        .emit_gamma(fb2, is_nil, &[], &[br_base, br_rec], &[dyn_f()], sp())
        .expect("g");
    b2.set_region_results(fb2, &[g_outs[0]]).expect("f2r");
    let m2 = b2.finish();
    let r2 = optimize_rec_fuse(&m2, &intern, &RecFuseConfig::default()).expect("ok2");
    assert_eq!(r2.stats.steps_applied, 0);
}

fn build_vmap_nest(mode: u8) -> zed_zir::ZirModule {
    let mut b = ModuleBuilder::new();
    let mut intern = Interner::new();
    let (_, fb, fp) = b
        .begin_function(
            intern.intern("vmap_cov"),
            &[
                ParamSpec::new(arr_i_f()),
                ParamSpec::new(int_f()),
                ParamSpec::new(int_f()),
            ],
            true,
            sp(),
        )
        .expect("fn");
    let (_, z0) = b
        .emit_const(fb, ConstVal::Int(Int::from(0_i64)), int_f(), sp())
        .expect("z0");
    let (_, one) = b
        .emit_const(fb, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("one");
    let (_, two) = b
        .emit_const(fb, ConstVal::Int(Int::from(2_i64)), int_f(), sp())
        .expect("two");
    let (_, empty_arr) = b
        .emit_prim(fb, PrimOp::ArrayMake, &[], arr_i_f(), sp())
        .expect("ea");

    let (ob, op) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(int_f()), ParamSpec::new(arr_i_f())],
        )
        .expect("ob");
    let (ib, ip) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
        )
        .expect("ib");
    let idx = match mode {
        0 => {
            let (_, sh) = b
                .emit_prim(ib, PrimOp::Shl, &[op[0], two], int_f(), sp())
                .expect("sh");
            b.emit_prim(ib, PrimOp::Add, &[sh, ip[0]], int_f(), sp())
                .expect("add")
                .1
        }
        1 => {
            let (_, mul) = b
                .emit_prim(ib, PrimOp::Mul, &[fp[2], op[0]], int_f(), sp())
                .expect("mul");
            b.emit_prim(ib, PrimOp::Add, &[mul, ip[0]], int_f(), sp())
                .expect("add")
                .1
        }
        _ => {
            let (_, mb) = b
                .emit_prim(ib, PrimOp::Mul, &[two, op[0]], int_f(), sp())
                .expect("mb");
            let (_, mj) = b
                .emit_prim(ib, PrimOp::Mul, &[ip[0], two], int_f(), sp())
                .expect("mj");
            b.emit_prim(ib, PrimOp::Add, &[mb, mj], int_f(), sp())
                .expect("add")
                .1
        }
    };
    let (_, elem) = b
        .emit_prim(ib, PrimOp::ArrayGet, &[fp[0], idx], int_f(), sp())
        .expect("get");
    let (_, nacc) = b
        .emit_prim(ib, PrimOp::Add, &[ip[1], elem], int_f(), sp())
        .expect("nacc");
    let (_, nj) = b
        .emit_prim(ib, PrimOp::Add, &[ip[0], one], int_f(), sp())
        .expect("nj");
    let (_, jcond) = b
        .emit_prim(ib, PrimOp::Lt, &[nj, fp[1]], bool_f(), sp())
        .expect("jc");
    b.set_region_results(ib, &[jcond, nj, nacc]).expect("ir");
    let (_, iout) = b
        .emit_theta(ob, ib, &[z0, z0], &[int_f(), int_f()], sp())
        .expect("it");
    let (_, pushed) = b
        .emit_prim(ob, PrimOp::ArrayPush, &[op[1], iout[1]], arr_i_f(), sp())
        .expect("push");
    let (_, nb) = b
        .emit_prim(ob, PrimOp::Add, &[op[0], one], int_f(), sp())
        .expect("nb");
    let (_, bcond) = b
        .emit_prim(ob, PrimOp::Lt, &[nb, fp[1]], bool_f(), sp())
        .expect("bc");
    b.set_region_results(ob, &[bcond, nb, pushed]).expect("or");
    let (_, oout) = b
        .emit_theta(fb, ob, &[z0, empty_arr], &[int_f(), arr_i_f()], sp())
        .expect("ot");
    b.set_region_results(fb, &[oout[1]]).expect("fr");
    b.finish()
}

#[test]
fn vmap_batch_lift_covers_shl_runtime_mul_and_non_unit_strides() {
    let cfg = BatchLiftConfig::default();
    let r_shl = plan_batch_lifts(&build_vmap_nest(0), &cfg).expect("shl");
    assert_eq!(r_shl.plans.len(), 1);
    assert_eq!(r_shl.plans[0].batch_stride, 4);
    assert_eq!(r_shl.plans[0].inner_stride, 1);
    assert_eq!(r_shl.plans[0].decision, LiftDecision::KeepContiguous);

    let r_mul = plan_batch_lifts(&build_vmap_nest(1), &cfg).expect("mul");
    assert_eq!(r_mul.plans.len(), 1);
    assert_eq!(r_mul.plans[0].batch_stride, 0);
    assert_eq!(r_mul.plans[0].inner_stride, 1);

    let r_nonunit = plan_batch_lifts(&build_vmap_nest(2), &cfg).expect("nonunit");
    assert!(r_nonunit.plans.is_empty());
}

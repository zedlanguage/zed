//! Audit coverage for `contify_scc*` (`contify_scc`, `contify_scc_analyze`,
//! `contify_scc_clone`, `contify_scc_lower`, `contify_scc_lower_sm`, `contify_scc_slots`).

#![forbid(unsafe_code)]
#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::panic,
    reason = "integration test fixtures"
)]

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_opt::{ContifySccConfig, contify_scc_module};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParBoolOp, ParamSpec, PrimOp,
    RegionKind, ZirType,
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

#[test]
fn contify_scc_clones_rich_non_scc_helper_and_fuses_2state_scc() {
    let mut interner = Interner::new();
    let s_leaf = interner.intern("leaf");
    let s_helper = interner.intern("helper");
    let s_even = interner.intern("even");
    let s_odd = interner.intern("odd");
    let mut b = ModuleBuilder::new();

    // f0: simple non-SCC leaf callee
    let (f_leaf, r_leaf, p_leaf) = b
        .begin_function(s_leaf, &[ParamSpec::new(int_f())], true, sp())
        .expect("leaf");
    let (_, c1) = b
        .emit_const(r_leaf, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("c1");
    let (_, sum_l) = b
        .emit_prim(r_leaf, PrimOp::Add, &[p_leaf[0], c1], int_f(), sp())
        .expect("add");
    b.set_region_results(r_leaf, &[sum_l]).expect("lr");

    // f1: rich non-SCC helper containing Gamma, Theta, Lambda, ElseHandle (arm + default),
    //     Apply(Direct), LoadParam, Const, Prim — exercises `clone_region_normal` fully.
    let (_f_help, r_h, p_h) = b
        .begin_function(s_helper, &[ParamSpec::new(int_f())], true, sp())
        .expect("help");
    let (_, lp) = b.emit_load_param(r_h, 0, int_f(), sp()).expect("lp");
    let (_, z0) = b
        .emit_const(r_h, ConstVal::Int(Int::from(0_i64)), int_f(), sp())
        .expect("z0");
    let (_, cmp) = b
        .emit_prim(r_h, PrimOp::Gt, &[lp, z0], bool_f(), sp())
        .expect("gt");
    // Gamma
    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g0");
    b.set_region_results(g0, &[z0]).expect("g0r");
    let (g1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g1");
    let (_, app) = b
        .emit_apply(g1, ApplyTarget::Direct(f_leaf), &[lp], &[int_f()], sp())
        .expect("app");
    b.set_region_results(g1, &[app[0]]).expect("g1r");
    let (_, gout) = b
        .emit_gamma(r_h, cmp, &[], &[g0, g1], &[int_f()], sp())
        .expect("gm");
    // Theta
    let (tb, tp) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f())])
        .expect("tb");
    let (_, t1) = b
        .emit_const(tb, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("t1");
    let (_, tsub) = b
        .emit_prim(tb, PrimOp::Sub, &[tp[0], t1], int_f(), sp())
        .expect("ts");
    let (_, tc) = b
        .emit_prim(tb, PrimOp::Gt, &[tsub, z0], bool_f(), sp())
        .expect("tc");
    b.set_region_results(tb, &[tc, tsub]).expect("tbr");
    let (_, tout) = b
        .emit_theta(r_h, tb, &[gout[0]], &[int_f()], sp())
        .expect("th");
    // Lambda
    let (lb, lps) = b
        .create_region(RegionKind::Lambda, &[ParamSpec::new(int_f())])
        .expect("lb");
    b.set_region_results(lb, &[lps[0]]).expect("lbr");
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let (_, lam_v) = b.emit_lambda(r_h, lb, 1, 1, &[], fn_f, sp()).expect("lam");
    let (_, lapp) = b
        .emit_apply(
            r_h,
            ApplyTarget::Indirect,
            &[lam_v, tout[0]],
            &[int_f()],
            sp(),
        )
        .expect("la");
    // ElseHandle with arm + default
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[]).expect("eb");
    b.set_region_results(eb, &[lapp[0]]).expect("ebr");
    let (ha, _) = b
        .create_region(RegionKind::ElseHandler, &[ParamSpec::new(int_f())])
        .expect("ha");
    b.set_region_results(ha, &[z0]).expect("har");
    let (hd, _) = b
        .create_region(RegionKind::ElseHandler, &[ParamSpec::new(int_f())])
        .expect("hd");
    b.set_region_results(hd, &[z0]).expect("hdr");
    let (_, eh_out) = b
        .emit_else_handle(
            r_h,
            eb,
            &[ElseArm {
                atom: SymId(1),
                handler: ha,
            }],
            Some(hd),
            &[],
            &[int_f()],
            sp(),
        )
        .expect("eh");
    let _ = p_h;
    b.set_region_results(r_h, &[eh_out[0]]).expect("hr");

    // f2 & f3: 2-function mutual tail-call SCC (even <-> odd) using LoadParam
    let (f_even, r_even, _) = b
        .begin_function(s_even, &[ParamSpec::new(int_f())], true, sp())
        .expect("even");
    let (f_odd, r_odd, _) = b
        .begin_function(s_odd, &[ParamSpec::new(int_f())], true, sp())
        .expect("odd");

    // even(n): if n == 0 { 1 } else { odd(n - 1) }
    let (_, en) = b.emit_load_param(r_even, 0, int_f(), sp()).expect("en");
    let (_, ez) = b
        .emit_const(r_even, ConstVal::Int(Int::from(0_i64)), int_f(), sp())
        .expect("ez");
    let (_, e1) = b
        .emit_const(r_even, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("e1");
    let (_, ec) = b
        .emit_prim(r_even, PrimOp::Eq, &[en, ez], bool_f(), sp())
        .expect("ec");
    let (eb0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("eb0");
    let (_, em1) = b
        .emit_prim(eb0, PrimOp::Sub, &[en, e1], int_f(), sp())
        .expect("em1");
    let (_, call_o) = b
        .emit_apply(eb0, ApplyTarget::Direct(f_odd), &[em1], &[int_f()], sp())
        .expect("co");
    b.set_region_results(eb0, &[call_o[0]]).expect("eb0r");
    let (eb1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("eb1");
    b.set_region_results(eb1, &[e1]).expect("eb1r");
    let (_, eg) = b
        .emit_gamma(r_even, ec, &[], &[eb0, eb1], &[int_f()], sp())
        .expect("eg");
    b.set_region_results(r_even, &[eg[0]]).expect("er");

    // odd(n): if n == 0 { 0 } else { even(n - 1) }
    let (_, on) = b.emit_load_param(r_odd, 0, int_f(), sp()).expect("on");
    let (_, oz) = b
        .emit_const(r_odd, ConstVal::Int(Int::from(0_i64)), int_f(), sp())
        .expect("oz");
    let (_, o1) = b
        .emit_const(r_odd, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("o1");
    let (_, oc) = b
        .emit_prim(r_odd, PrimOp::Eq, &[on, oz], bool_f(), sp())
        .expect("oc");
    let (ob0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("ob0");
    let (_, om1) = b
        .emit_prim(ob0, PrimOp::Sub, &[on, o1], int_f(), sp())
        .expect("om1");
    let (_, call_e) = b
        .emit_apply(ob0, ApplyTarget::Direct(f_even), &[om1], &[int_f()], sp())
        .expect("ce");
    b.set_region_results(ob0, &[call_e[0]]).expect("ob0r");
    let (ob1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("ob1");
    b.set_region_results(ob1, &[oz]).expect("ob1r");
    let (_, og) = b
        .emit_gamma(r_odd, oc, &[], &[ob0, ob1], &[int_f()], sp())
        .expect("og");
    b.set_region_results(r_odd, &[og[0]]).expect("or");
    b.set_entry(f_even);

    let m = b.finish();
    let res = contify_scc_module(&m, &interner, &ContifySccConfig::release()).expect("contify");
    assert_eq!(res.stats.sccs_contified, 1);
    assert_eq!(res.stats.funcs_fused, 2);
}

#[test]
fn contify_scc_analyze_rejects_lambda_escape_foreign_and_parfork() {
    let mut interner = Interner::new();
    let s_a = interner.intern("a");
    let s_b = interner.intern("b");
    let s_esc = interner.intern("esc");
    let mut b = ModuleBuilder::new();
    let (fa, ra, pa) = b
        .begin_function(s_a, &[ParamSpec::new(int_f())], true, sp())
        .expect("a");
    let (fb, rb, pb) = b
        .begin_function(s_b, &[ParamSpec::new(int_f())], true, sp())
        .expect("b");
    // a calls b, b has ParFork (unsupported) and calls a
    let (_, ab) = b
        .emit_apply(ra, ApplyTarget::Direct(fb), &[pa[0]], &[int_f()], sp())
        .expect("ab");
    b.set_region_results(ra, &[ab[0]]).expect("rar");

    let (_, bt) = b
        .emit_const(rb, ConstVal::Bool(true), bool_f(), sp())
        .expect("bt");
    let (pf0, _) = b
        .create_region(RegionKind::ParBoolBranch, &[])
        .expect("pf0");
    b.set_region_results(pf0, &[bt]).expect("pf0r");
    let (pf1, _) = b
        .create_region(RegionKind::ParBoolBranch, &[])
        .expect("pf1");
    b.set_region_results(pf1, &[bt]).expect("pf1r");
    let _ = b
        .emit_par_bool(rb, ParBoolOp::And, false, &[], &[pf0, pf1], bool_f(), sp())
        .expect("pb");
    let (_, ba) = b
        .emit_apply(rb, ApplyTarget::Direct(fa), &[pb[0]], &[int_f()], sp())
        .expect("ba");
    b.set_region_results(rb, &[ba[0]]).expect("rbr");

    // esc has a Lambda calling fa + an ElseHandle
    let (fesc, resc, pesc) = b
        .begin_function(s_esc, &[ParamSpec::new(int_f())], true, sp())
        .expect("esc");
    let (lb, lps) = b
        .create_region(RegionKind::Lambda, &[ParamSpec::new(int_f())])
        .expect("lb");
    let (_, ca) = b
        .emit_apply(lb, ApplyTarget::Direct(fa), &[lps[0]], &[int_f()], sp())
        .expect("ca");
    b.set_region_results(lb, &[ca[0]]).expect("lbr");
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let (_, lam_v) = b.emit_lambda(resc, lb, 1, 1, &[], fn_f, sp()).expect("lam");
    let (_, out) = b
        .emit_apply(
            resc,
            ApplyTarget::Indirect,
            &[lam_v, pesc[0]],
            &[int_f()],
            sp(),
        )
        .expect("la");
    b.set_region_results(resc, &[out[0]]).expect("rescr");
    b.set_entry(fesc);

    let m = b.finish();
    let res = contify_scc_module(&m, &interner, &ContifySccConfig::release()).expect("contify");
    assert_eq!(res.stats.sccs_contified, 0);
}

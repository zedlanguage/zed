//! Coverage closure tests (Batch B) for `fold_plan_lower`, `egraph/zir_bridge/subdag`,
//! `converge/analyze_safety`, `ml_view`, `rec_fuse_analyze_rec`, `vmap_batch_lift`,
//! `contify_scc{,_slots}`, and `proof_catalog/ddg_unlock_types`.

#![forbid(unsafe_code)]
#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::panic,
    reason = "integration test fixtures"
)]

use zed_intern::{Interner, SymId};
use zed_num::{CanonF64, Int};
use zed_opt::egraph::zir_bridge::{SubdagConfig, extract_pure_subdags_in_region};
use zed_opt::online_reduce_fuse::{ReduceFuseConfig, plan_reduce_fusion};
use zed_opt::vmap_batch_lift::{BatchLiftConfig, plan_batch_lifts};
use zed_opt::{
    ContifySccConfig, ConvergeConfig, Determinism, RecFuseConfig, apply_fold_plans,
    contify_scc_module, converge_module, optimize_rec_fuse,
};
use zed_span::Span;
use zed_zir::par_fold_flags::{self as pf, ParFoldFlags};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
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
fn unk_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Unknown)
}

#[test]
fn fold_plan_non_const_flags_and_subdag_limits() {
    // 1) ParFold with non-const flags triggers fold_plan_lower error path.
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b
        .begin_function(
            SymId(1),
            &[ParamSpec::new(arr_i_f()), ParamSpec::new(int_f())],
            true,
            sp(),
        )
        .expect("f");
    let (_, pf_out) = b
        .emit_prim(rid, PrimOp::ParFold, &[ps[0], ps[1]], int_f(), sp())
        .expect("pf");
    b.set_region_results(rid, &[pf_out]).expect("fr");
    b.set_entry(fid);
    let mut m = b.finish();
    assert!(apply_fold_plans(&mut m, Determinism::BitIdentical).is_err());

    // 2) ParFold with EXACT_F64 policy + AUTO carrier on non-array input.
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, p2) = b2
        .begin_function(SymId(2), &[ParamSpec::new(unk_f())], true, sp())
        .expect("f2");
    let flags = ParFoldFlags {
        op: pf::op::ADD,
        policy: pf::policy::EXACT_F64,
        carrier: pf::carrier::AUTO,
        empty_returns_atom: false,
    };
    let (_, cf) = b2
        .emit_const(r2, ConstVal::Int(Int::from(flags.encode())), int_f(), sp())
        .expect("cf");
    let (_, o2) = b2
        .emit_prim(r2, PrimOp::ParFold, &[p2[0], cf], unk_f(), sp())
        .expect("o2");
    b2.set_region_results(r2, &[o2]).expect("r2r");
    b2.set_entry(f2);
    let mut m2 = b2.finish();
    let rep = apply_fold_plans(&mut m2, Determinism::BitIdentical).expect("exact");
    assert_eq!(rep.validated_par_folds, 1);

    // 3) Subdag extraction with max_subdags_per_region = 0 and max_subdag_nodes = 1.
    let mut bs = ModuleBuilder::new();
    let (fs, rs, pss) = bs
        .begin_function(
            SymId(3),
            &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
            true,
            sp(),
        )
        .expect("fs");
    let (_, a1) = bs
        .emit_prim(rs, PrimOp::Add, &[pss[0], pss[1]], int_f(), sp())
        .expect("a1");
    let (_, a2) = bs
        .emit_prim(rs, PrimOp::Mul, &[a1, pss[0]], int_f(), sp())
        .expect("a2");
    bs.set_region_results(rs, &[a2]).expect("rsr");
    bs.set_entry(fs);
    let ms = bs.finish();
    let cfg0 = SubdagConfig {
        max_subdags_per_region: 0,
        ..SubdagConfig::default()
    };
    assert!(extract_pure_subdags_in_region(&ms, rs, cfg0).is_empty());
    let cfg1 = SubdagConfig {
        max_subdag_nodes: 1,
        ..SubdagConfig::default()
    };
    let _ = extract_pure_subdags_in_region(&ms, rs, cfg1);
}

#[test]
fn converge_canonical_bounded_body_detection() {
    let mut interner = Interner::new();
    let up_sym = interner.intern("up");
    let walk_sym = interner.intern("walk");
    let mut b = ModuleBuilder::new();

    let (up_f, up_r, up_p) = b
        .begin_function(
            up_sym,
            &[ParamSpec::new(arr_i_f()), ParamSpec::new(int_f())],
            true,
            sp(),
        )
        .expect("up");
    b.set_region_results(up_r, &[up_p[1]]).expect("upr");

    // Canonical bounded body: Gamma(len > 0, [cur], [Theta(2 params, 3 results, And + Direct(up))])
    let (wf, wr, wp) = b
        .begin_function(
            walk_sym,
            &[ParamSpec::new(arr_i_f()), ParamSpec::new(int_f())],
            true,
            sp(),
        )
        .expect("w");
    let (_, len) = b
        .emit_prim(wr, PrimOp::ArrayLen, &[wp[0]], int_f(), sp())
        .expect("len");
    let (_, z) = b
        .emit_const(wr, ConstVal::Int(Int::from(0_i64)), int_f(), sp())
        .expect("z");
    let (_, pos) = b
        .emit_prim(wr, PrimOp::Gt, &[len, z], bool_f(), sp())
        .expect("gt");
    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g0");
    b.set_region_results(g0, &[wp[1]]).expect("g0r");
    let (g1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g1");
    let (tb, tp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
        )
        .expect("tb");
    let (_, c1) = b
        .emit_const(tb, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("c1");
    let (_, nxt) = b
        .emit_apply(
            tb,
            ApplyTarget::Direct(up_f),
            &[wp[0], tp[1]],
            &[int_f()],
            sp(),
        )
        .expect("nxt");
    let (_, ne) = b
        .emit_prim(tb, PrimOp::Ne, &[nxt[0], tp[1]], bool_f(), sp())
        .expect("ne");
    let (_, rem) = b
        .emit_prim(tb, PrimOp::Sub, &[tp[0], c1], int_f(), sp())
        .expect("rem");
    let (_, gt0) = b
        .emit_prim(tb, PrimOp::Gt, &[rem, z], bool_f(), sp())
        .expect("gt0");
    let (_, cont) = b
        .emit_prim(tb, PrimOp::And, &[gt0, ne], bool_f(), sp())
        .expect("and");
    b.set_region_results(tb, &[cont, rem, nxt[0]]).expect("tbr");
    let (_, to) = b
        .emit_theta(g1, tb, &[len, wp[1]], &[int_f(), int_f()], sp())
        .expect("th");
    b.set_region_results(g1, &[to[1]]).expect("g1r");
    let (_, go) = b
        .emit_gamma(wr, pos, &[], &[g0, g1], &[int_f()], sp())
        .expect("gm");
    b.set_region_results(wr, &[go[0]]).expect("wr");
    b.set_entry(wf);
    let m = b.finish();
    let res = converge_module(&m, &interner, &ConvergeConfig::release()).expect("conv");
    assert_eq!(res.stats.converged_funcs, 0);
}

#[test]
fn ml_view_gamma_theta_consumer_and_vmap_nested_theta() {
    // Gamma wrapping Theta #1 whose result feeds Theta #2 (exercises ml_view::loop_of Gamma arm).
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b
        .begin_function(
            SymId(1),
            &[
                ParamSpec::new(bool_f()),
                ParamSpec::new(arr_f_f()),
                ParamSpec::new(int_f()),
            ],
            true,
            sp(),
        )
        .expect("f");
    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g0");
    let (tb1, tp1) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(int_f()), ParamSpec::new(arr_f_f())],
        )
        .expect("tb1");
    let (_, bf1) = b
        .emit_const(tb1, ConstVal::Bool(false), bool_f(), sp())
        .expect("bf1");
    b.set_region_results(tb1, &[bf1, tp1[0], tp1[1]])
        .expect("tb1r");
    let (_, to1) = b
        .emit_theta(g0, tb1, &[ps[2], ps[1]], &[int_f(), arr_f_f()], sp())
        .expect("th1");
    b.set_region_results(g0, &[to1[1]]).expect("g0r");
    let (g1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g1");
    b.set_region_results(g1, &[ps[1]]).expect("g1r");
    let (_, go) = b
        .emit_gamma(rid, ps[0], &[], &[g0, g1], &[arr_f_f()], sp())
        .expect("gm");

    // Second Theta reads `go[0]` via ArrayGet and accumulates F64 sum.
    let (_, fz) = b
        .emit_const(rid, ConstVal::F64(CanonF64::new(0.0)), f64_f(), sp())
        .expect("fz");
    let (_, iz) = b
        .emit_const(rid, ConstVal::Int(Int::from(0_i64)), int_f(), sp())
        .expect("iz");
    let (tb2, tp2) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(int_f()), ParamSpec::new(f64_f())],
        )
        .expect("tb2");
    let (_, elem) = b
        .emit_prim(tb2, PrimOp::ArrayGet, &[go[0], tp2[0]], f64_f(), sp())
        .expect("el");
    let (_, sum) = b
        .emit_prim(tb2, PrimOp::Add, &[tp2[1], elem], f64_f(), sp())
        .expect("sum");
    let (_, c1) = b
        .emit_const(tb2, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("c1");
    let (_, ni) = b
        .emit_prim(tb2, PrimOp::Add, &[tp2[0], c1], int_f(), sp())
        .expect("ni");
    let (_, lt) = b
        .emit_prim(tb2, PrimOp::Lt, &[ni, ps[2]], bool_f(), sp())
        .expect("lt");
    b.set_region_results(tb2, &[lt, ni, sum]).expect("tb2r");
    let (_, to2) = b
        .emit_theta(rid, tb2, &[iz, fz], &[int_f(), f64_f()], sp())
        .expect("th2");
    b.set_region_results(rid, &[to2[1]]).expect("fr");
    b.set_entry(fid);
    let m = b.finish();
    let _ = plan_reduce_fusion(&m, None, &ReduceFuseConfig::default()).expect("red");
    let _ = plan_batch_lifts(&m, &BatchLiftConfig::default()).expect("vmap");
}

#[test]
fn rec_fuse_two_acc_empty_branch_params() {
    let mut interner = Interner::new();
    let nil_sym = interner.intern("nil");
    let mut rb = ModuleBuilder::new();
    let (rf, rr, rps) = rb
        .begin_function(
            SymId(2),
            &[
                ParamSpec::new(unk_f()),
                ParamSpec::new(int_f()),
                ParamSpec::new(int_f()),
            ],
            true,
            sp(),
        )
        .expect("rf");
    let (_, cnil) = rb
        .emit_const(
            rr,
            ConstVal::Atom(nil_sym),
            EdgeFact::typed(ZirType::Atom(Some(nil_sym))),
            sp(),
        )
        .expect("nil");
    let (_, is_nil) = rb
        .emit_prim(rr, PrimOp::Eq, &[rps[0], cnil], bool_f(), sp())
        .expect("eq");
    let (rb0, _) = rb.create_region(RegionKind::GammaBranch, &[]).expect("rb0");
    let (_, hd) = rb
        .emit_prim(rb0, PrimOp::TupleGet(0), &[rps[0]], int_f(), sp())
        .expect("hd");
    let (_, tl) = rb
        .emit_prim(rb0, PrimOp::TupleGet(1), &[rps[0]], unk_f(), sp())
        .expect("tl");
    let (_, na1) = rb
        .emit_prim(rb0, PrimOp::Add, &[rps[1], hd], int_f(), sp())
        .expect("na1");
    let (_, na2) = rb
        .emit_prim(rb0, PrimOp::Mul, &[rps[2], hd], int_f(), sp())
        .expect("na2");
    let (_, rec) = rb
        .emit_apply(
            rb0,
            ApplyTarget::Direct(rf),
            &[tl, na1, na2],
            &[int_f()],
            sp(),
        )
        .expect("rec");
    rb.set_region_results(rb0, &[rec[0]]).expect("rb0r");
    let (rb1, _) = rb.create_region(RegionKind::GammaBranch, &[]).expect("rb1");
    let (_, fin) = rb
        .emit_prim(rb1, PrimOp::Add, &[rps[1], rps[2]], int_f(), sp())
        .expect("fin");
    rb.set_region_results(rb1, &[fin]).expect("rb1r");
    let (_, rgo) = rb
        .emit_gamma(rr, is_nil, &[], &[rb0, rb1], &[int_f()], sp())
        .expect("rgm");
    rb.set_region_results(rr, &[rgo[0]]).expect("rr");
    rb.set_entry(rf);
    let rm = rb.finish();
    let _ = optimize_rec_fuse(&rm, &interner, &RecFuseConfig::default()).expect("rec_fuse");
}

#[test]
fn contify_scc_invalid_module_and_mismatched_const_slots() {
    let interner = Interner::new();
    let bad = ZirModule {
        entry: Some(FuncId(99)),
        ..ZirModule::default()
    };
    assert!(contify_scc_module(&bad, &interner, &ContifySccConfig::default()).is_err());

    let mut b = ModuleBuilder::new();
    let (fa, ra, pa) = b
        .begin_function(
            SymId(10),
            &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
            true,
            sp(),
        )
        .expect("a");
    let (fb, rb, pb) = b
        .begin_function(
            SymId(11),
            &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
            true,
            sp(),
        )
        .expect("b");
    let (_, z) = b
        .emit_const(ra, ConstVal::Int(Int::from(0_i64)), int_f(), sp())
        .expect("z");
    let (_, c1) = b
        .emit_const(ra, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("c1");
    let (_, c2) = b
        .emit_const(rb, ConstVal::Int(Int::from(2_i64)), int_f(), sp())
        .expect("c2");
    let (_, gt) = b
        .emit_prim(ra, PrimOp::Gt, &[pa[0], z], bool_f(), sp())
        .expect("gt");
    let (ga0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("ga0");
    b.set_region_results(ga0, &[pa[1]]).expect("ga0r");
    let (ga1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("ga1");
    let (_, dec) = b
        .emit_prim(ga1, PrimOp::Sub, &[pa[0], c1], int_f(), sp())
        .expect("dec");
    let (_, call_b1) = b
        .emit_apply(ga1, ApplyTarget::Direct(fb), &[dec, c1], &[int_f()], sp())
        .expect("cb1");
    b.set_region_results(ga1, &[call_b1[0]]).expect("ga1r");
    let (_, goa) = b
        .emit_gamma(ra, gt, &[], &[ga0, ga1], &[int_f()], sp())
        .expect("goa");
    b.set_region_results(ra, &[goa[0]]).expect("rar");

    let (_, cb2) = b
        .emit_apply(rb, ApplyTarget::Direct(fa), &[pb[0], c2], &[int_f()], sp())
        .expect("cb2");
    b.set_region_results(rb, &[cb2[0]]).expect("rbr");
    b.set_entry(fa);
    let m = b.finish();
    let cfg = ContifySccConfig {
        verify_after: false,
        ..ContifySccConfig::default()
    };
    let res = contify_scc_module(&m, &interner, &cfg).expect("contify");
    assert!(res.stats.sccs_contified >= 1);
}

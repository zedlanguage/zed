//! Coverage closure tests (Batch A) for `gamma_refine`, `wave_o8_util`, `fold_plan_lower`,
//! `ddg_unlock_types`, `egraph/zir_bridge/subdag*`, `converge/{emit,analyze_safety}`,
//! `ml_view`, `rec_fuse_analyze_rec`, and `contify_scc{,_slots}`.

#![forbid(unsafe_code)]
#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::panic,
    reason = "integration test fixtures"
)]

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_opt::egraph::EGraph;
use zed_opt::egraph::zir_bridge::{
    SubdagConfig, extract_pure_subdags_in_region, lower_pure_subdag_to_egraph,
};
use zed_opt::online_reduce_fuse::{ReduceFuseConfig, plan_reduce_fusion};
use zed_opt::slp_vec::{SlpConfig, plan_strict_ieee_slp};
use zed_opt::vectorize::SimdTargetSpec;
use zed_opt::{
    ConvergeConfig, RecFuseConfig, converge_module, optimize_rec_fuse, refine_gamma_predicates,
};
use zed_span::{BytePos, FileId, Span};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParamSpec,
    PrimOp, RegionKind, ThetaKeyOnlySplit, ThetaLoopKind, ThetaLoopPlan, ThetaStepCountSpec,
    ZirType,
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
fn any_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Unknown)
}
fn arr_i_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

#[test]
fn gamma_refine_extreme_ne_and_wave_o8_and_slp_secret() {
    let mut b = ModuleBuilder::new();
    let mut bounded = EdgeFact::typed(ZirType::Int);
    bounded.domain = Some(DomainSummary {
        interval: Some(IntInterval::closed(Int::from(0_i64), Int::from(10_i64))),
        congruence: None,
        finite_set: Some(vec![Int::from(0_i64), Int::from(5_i64), Int::from(10_i64)]),
        is_bottom: false,
    });
    let mut max_dom = EdgeFact::typed(ZirType::Int);
    max_dom.domain = Some(DomainSummary {
        interval: Some(IntInterval::closed(
            Int::from(i128::MAX),
            Int::from(i128::MAX),
        )),
        ..DomainSummary::default()
    });
    let mut min_dom = EdgeFact::typed(ZirType::Int);
    min_dom.domain = Some(DomainSummary {
        interval: Some(IntInterval::closed(
            Int::from(i128::MIN),
            Int::from(i128::MIN),
        )),
        ..DomainSummary::default()
    });
    let mut bot = EdgeFact::typed(ZirType::Int);
    bot.domain = Some(DomainSummary {
        is_bottom: true,
        ..DomainSummary::default()
    });
    let (fid, rid, ps) = b
        .begin_function(
            SymId(1),
            &[
                ParamSpec::new(bounded),
                ParamSpec::new(bot),
                ParamSpec::new(max_dom),
                ParamSpec::new(min_dom),
            ],
            true,
            sp(),
        )
        .expect("f");
    let (_, c0) = b
        .emit_const(rid, ConstVal::Int(Int::from(0_i64)), int_f(), sp())
        .expect("c0");
    let (_, c10) = b
        .emit_const(rid, ConstVal::Int(Int::from(10_i64)), int_f(), sp())
        .expect("c10");
    let (_, cmax) = b
        .emit_const(rid, ConstVal::Int(Int::from(i128::MAX)), int_f(), sp())
        .expect("cmax");
    let (_, cmin) = b
        .emit_const(rid, ConstVal::Int(Int::from(i128::MIN)), int_f(), sp())
        .expect("cmin");
    let (_, ne0) = b
        .emit_prim(rid, PrimOp::Ne, &[ps[0], c0], bool_f(), sp())
        .expect("ne0");
    let (_, ne10) = b
        .emit_prim(rid, PrimOp::Ne, &[ps[0], c10], bool_f(), sp())
        .expect("ne10");
    let (_, bne) = b
        .emit_prim(rid, PrimOp::Ne, &[ps[1], c0], bool_f(), sp())
        .expect("bne");
    let (_, nemax) = b
        .emit_prim(rid, PrimOp::Ne, &[ps[2], cmax], bool_f(), sp())
        .expect("nemax");
    let (_, nemin) = b
        .emit_prim(rid, PrimOp::Ne, &[ps[3], cmin], bool_f(), sp())
        .expect("nemin");
    let (_, not_ne0) = b
        .emit_prim(rid, PrimOp::Not, &[ne0], bool_f(), sp())
        .expect("not");
    let (_, and_p) = b
        .emit_prim(rid, PrimOp::And, &[ne0, ne10], bool_f(), sp())
        .expect("and");
    let (_, or_p) = b
        .emit_prim(rid, PrimOp::Or, &[ne0, ne10], bool_f(), sp())
        .expect("or");
    let (_, arr) = b
        .emit_prim(rid, PrimOp::ArrayMake, &[c0, c10], arr_i_f(), sp())
        .expect("arr");
    let (_, alen) = b
        .emit_prim(rid, PrimOp::ArrayLen, &[arr], int_f(), sp())
        .expect("alen");
    let (_, lt_len) = b
        .emit_prim(rid, PrimOp::Lt, &[ps[0], alen], bool_f(), sp())
        .expect("lt");
    let mut acc = ps[0];
    for p in [ne0, ne10, bne, nemax, nemin, not_ne0, and_p, or_p, lt_len] {
        let (g0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g0");
        b.set_region_results(g0, &[acc]).expect("g0r");
        let (g1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g1");
        b.set_region_results(g1, &[ps[0]]).expect("g1r");
        let (_, go) = b
            .emit_gamma(rid, p, &[], &[g0, g1], &[int_f()], sp())
            .expect("gm");
        acc = go[0];
    }
    b.set_region_results(rid, &[acc]).expect("fr");
    b.set_entry(fid);
    let mut m = b.finish();
    let rep = refine_gamma_predicates(&mut m).expect("refine");
    assert!(rep.gammas_inspected >= 9);

    let mut bs = ModuleBuilder::new();
    let (fs, rs, pss) = bs
        .begin_function(
            SymId(2),
            &[
                ParamSpec::new(bool_f()),
                ParamSpec::new(f64_f()),
                ParamSpec::new(f64_f()),
                ParamSpec::new(f64_f()),
                ParamSpec::new(f64_f()),
            ],
            true,
            sp(),
        )
        .expect("fs");
    let (sg0, _) = bs.create_region(RegionKind::GammaBranch, &[]).expect("sg0");
    let (_, sm) = bs
        .emit_prim(sg0, PrimOp::Add, &[pss[1], pss[2]], f64_f(), sp())
        .expect("sm");
    bs.set_region_results(sg0, &[sm]).expect("sg0r");
    let (sg1, _) = bs.create_region(RegionKind::GammaBranch, &[]).expect("sg1");
    bs.set_region_results(sg1, &[pss[2]]).expect("sg1r");
    let (_, sgo) = bs
        .emit_gamma(rs, pss[0], &[], &[sg0, sg1], &[f64_f()], sp())
        .expect("sgm");
    let (_, a0) = bs
        .emit_prim(rs, PrimOp::Add, &[sgo[0], pss[3]], f64_f(), sp())
        .expect("a0");
    let (_, a1) = bs
        .emit_prim(rs, PrimOp::Add, &[pss[3], pss[4]], f64_f(), sp())
        .expect("a1");
    let (_, out) = bs
        .emit_prim(rs, PrimOp::Mul, &[a0, a1], f64_f(), sp())
        .expect("out");
    bs.set_region_results(rs, &[out]).expect("fsr");
    bs.set_entry(fs);
    let ms = bs.finish();
    let mut cfg = SlpConfig::for_target(SimdTargetSpec::avx2());
    cfg.secret_values.insert(pss[1]);
    let _ = plan_strict_ieee_slp(&ms, &cfg);
}

#[test]
fn subdag_ac_tree_and_mixed_region_extraction() {
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b
        .begin_function(
            SymId(1),
            &[
                ParamSpec::new(int_f()),
                ParamSpec::new(int_f()),
                ParamSpec::new(int_f()),
                ParamSpec::new(arr_i_f()),
            ],
            true,
            sp(),
        )
        .expect("f");
    let (_, alen) = b
        .emit_prim(rid, PrimOp::ArrayLen, &[ps[3]], int_f(), sp())
        .expect("len");
    let (_, s1) = b
        .emit_prim(rid, PrimOp::Add, &[ps[0], ps[1]], int_f(), sp())
        .expect("s1");
    let (_, s2) = b
        .emit_prim(rid, PrimOp::Add, &[s1, ps[2]], int_f(), sp())
        .expect("s2");
    let (_, s3) = b
        .emit_prim(rid, PrimOp::Add, &[ps[2], s1], int_f(), sp())
        .expect("s3");
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]));
    let (_, s4) = b
        .emit_prim(rid, PrimOp::Add, &[s2, ps[0]], int_f(), sp())
        .expect("s4");
    let (_, tup) = b
        .emit_prim(rid, PrimOp::TupleMake, &[s4, s3], tup_f, sp())
        .expect("tup");
    let (tb, tps) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f())])
        .expect("tb");
    let (_, bf) = b
        .emit_const(tb, ConstVal::Bool(false), bool_f(), sp())
        .expect("bf");
    b.set_region_results(tb, &[bf, tps[0]]).expect("tbr");
    let (_, tout) = b
        .emit_theta(rid, tb, &[alen], &[int_f()], sp())
        .expect("th");
    b.set_region_results(rid, &[tup, tout[0]]).expect("fr");
    b.set_entry(fid);
    let m = b.finish();

    let sds = extract_pure_subdags_in_region(&m, rid, SubdagConfig::default());
    assert!(!sds.is_empty());
    let mut eg = EGraph::new();
    for sd in &sds {
        let _ = lower_pure_subdag_to_egraph(&m, sd, &mut eg, true).expect("lower secret ac");
    }
    assert!(
        extract_pure_subdags_in_region(&m, zed_zir::RegionId(999), SubdagConfig::default())
            .is_empty()
    );
}

#[test]
fn converge_double_run_and_stale_plan_span_pruning() {
    let mut interner = Interner::new();
    let oob_sym = interner.intern("outOfBounds");
    let up_sym = interner.intern("up");
    let walk_sym = interner.intern("walk");
    let fn_sp = Span::new(FileId(1), BytePos(0), BytePos(200));
    let inner_sp = Span::new(FileId(1), BytePos(10), BytePos(40));
    let mut b = ModuleBuilder::new();

    let (up_fid, up_body, up_ps) = b
        .begin_function(
            up_sym,
            &[ParamSpec::new(arr_i_f()), ParamSpec::new(int_f())],
            true,
            sp(),
        )
        .expect("up");
    let (eb, ebp) = b
        .create_region(
            RegionKind::ElseBody,
            &[ParamSpec::new(arr_i_f()), ParamSpec::new(int_f())],
        )
        .expect("eb");
    let (_, g) = b
        .emit_prim(eb, PrimOp::ArrayGet, &[ebp[0], ebp[1]], int_f(), sp())
        .expect("g");
    b.set_region_results(eb, &[g]).expect("ebr");
    let (hd, hdp) = b
        .create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(oob_sym)))),
                ParamSpec::new(arr_i_f()),
                ParamSpec::new(int_f()),
            ],
        )
        .expect("hd");
    b.set_region_results(hd, &[hdp[2]]).expect("hdr");
    let (_, eh) = b
        .emit_else_handle(
            up_body,
            eb,
            &[ElseArm {
                atom: oob_sym,
                handler: hd,
            }],
            None,
            &[up_ps[0], up_ps[1]],
            &[int_f()],
            sp(),
        )
        .expect("eh");
    b.set_region_results(up_body, &[eh[0]]).expect("upr");

    let (w_fid, w_body, w_ps) = b
        .begin_function(
            walk_sym,
            &[ParamSpec::new(arr_i_f()), ParamSpec::new(int_f())],
            true,
            fn_sp,
        )
        .expect("w");
    let (_, nxt) = b
        .emit_apply(
            w_body,
            ApplyTarget::Direct(up_fid),
            &[w_ps[0], w_ps[1]],
            &[int_f()],
            sp(),
        )
        .expect("nxt");
    let (_, done) = b
        .emit_prim(w_body, PrimOp::Eq, &[nxt[0], w_ps[1]], bool_f(), sp())
        .expect("eq");
    let (b0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("b0");
    let (_, rec) = b
        .emit_apply(
            b0,
            ApplyTarget::Direct(w_fid),
            &[w_ps[0], nxt[0]],
            &[int_f()],
            sp(),
        )
        .expect("rec");
    b.set_region_results(b0, &[rec[0]]).expect("b0r");
    let (b1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("b1");
    b.set_region_results(b1, &[w_ps[1]]).expect("b1r");
    let (_, go) = b
        .emit_gamma(w_body, done, &[], &[b0, b1], &[int_f()], sp())
        .expect("gm");
    b.set_region_results(w_body, &[go[0]]).expect("wr");
    b.set_entry(w_fid);
    let mut m = b.finish();
    m.theta_plans.push(ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        ThetaStepCountSpec::RuntimeTested { min_steps: 0 },
        None,
        ThetaKeyOnlySplit::default(),
        false,
        None,
        inner_sp,
        &interner,
    ));

    let cfg = ConvergeConfig::release();
    let r1 = converge_module(&m, &interner, &cfg).expect("converge 1");
    assert_eq!(r1.stats.converged_funcs, 1);
    assert!(r1.module.theta_plans.is_empty());
    let r2 = converge_module(&r1.module, &interner, &cfg).expect("converge 2");
    assert_eq!(r2.stats.converged_funcs, 0);
}

#[test]
fn ml_view_gamma_wrapping_theta_and_rec_fuse_empty_branch_params() {
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b
        .begin_function(
            SymId(1),
            &[ParamSpec::new(bool_f()), ParamSpec::new(int_f())],
            true,
            sp(),
        )
        .expect("f");
    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g0");
    let (tb, tps) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f())])
        .expect("tb");
    let (_, bf) = b
        .emit_const(tb, ConstVal::Bool(false), bool_f(), sp())
        .expect("bf");
    b.set_region_results(tb, &[bf, tps[0]]).expect("tbr");
    let (_, to) = b
        .emit_theta(g0, tb, &[ps[1]], &[int_f()], sp())
        .expect("th");
    b.set_region_results(g0, &[to[0]]).expect("g0r");
    let (g1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g1");
    b.set_region_results(g1, &[ps[1]]).expect("g1r");
    let (_, go) = b
        .emit_gamma(rid, ps[0], &[], &[g0, g1], &[int_f()], sp())
        .expect("gm");
    b.set_region_results(rid, &[go[0]]).expect("fr");
    b.set_entry(fid);
    let m = b.finish();
    let _ = plan_reduce_fusion(&m, None, &ReduceFuseConfig::default()).expect("red");

    // Recursive cons-list fold with empty GammaBranch params (capturing outer xs_p/acc_p).
    let mut interner = Interner::new();
    let nil_sym = interner.intern("nil");
    let mut rb = ModuleBuilder::new();
    let (rf, rr, rps) = rb
        .begin_function(
            SymId(2),
            &[ParamSpec::new(any_f()), ParamSpec::new(int_f())],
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
        .emit_prim(rb0, PrimOp::TupleGet(1), &[rps[0]], any_f(), sp())
        .expect("tl");
    let (_, na) = rb
        .emit_prim(rb0, PrimOp::Add, &[rps[1], hd], int_f(), sp())
        .expect("na");
    let (_, rec) = rb
        .emit_apply(rb0, ApplyTarget::Direct(rf), &[tl, na], &[int_f()], sp())
        .expect("rec");
    rb.set_region_results(rb0, &[rec[0]]).expect("rb0r");
    let (rb1, _) = rb.create_region(RegionKind::GammaBranch, &[]).expect("rb1");
    rb.set_region_results(rb1, &[rps[1]]).expect("rb1r");
    let (_, rgo) = rb
        .emit_gamma(rr, is_nil, &[], &[rb0, rb1], &[int_f()], sp())
        .expect("rgm");
    rb.set_region_results(rr, &[rgo[0]]).expect("rr");
    rb.set_entry(rf);
    let rm = rb.finish();
    let _ = optimize_rec_fuse(&rm, &interner, &RecFuseConfig::default()).expect("rec_fuse");
}

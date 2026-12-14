//! Audit coverage for `converge*` (`converge.rs`, `cert.rs`, `emit.rs`, `analyze_safety.rs`,
//! `analyze_indexed.rs`), `egraph` (`zir_bridge/emit.rs`, `subdag*.rs`, `cert/lca.rs`), and
//! `@cryptosafe` isolation regressions for `converge_module` and `unpack_theta_aggregate_state`.

#![forbid(unsafe_code)]
#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::panic,
    reason = "integration test fixtures"
)]

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_opt::egraph::zir_bridge::splice_extracted_funcs_into_module;
use zed_opt::egraph::{
    DefaultCostModel, EBinOp, EGraph, ENode, ExtractConfig, MergeReason, RewriteSafety,
    extract_dag_aware,
};
use zed_opt::{
    ConvergeConfig, PipelineOptConfig, RecFuseConfig, ReuseOptConfig, converge_module,
    optimize_r4_converged, unpack_theta_aggregate_state,
};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ThetaKeyOnlySplit, ThetaLoopKind, ThetaLoopPlan, ThetaStepCountSpec, ZirModule, ZirType,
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
fn arr_i_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn build_bounded_loop_module(interner: &mut Interner) -> (ZirModule, FuncId) {
    let oob_sym = interner.intern("outOfBounds");
    let up_sym = interner.intern("up");
    let walk_sym = interner.intern("walk");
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
            sp(),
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
    let (_, gout) = b
        .emit_gamma(w_body, done, &[], &[b0, b1], &[int_f()], sp())
        .expect("gm");
    b.set_region_results(w_body, &[gout[0]]).expect("wr");
    b.set_entry(w_fid);
    (b.finish(), w_fid)
}

#[test]
fn converge_debug_r4_pipeline_idempotence_and_cryptosafe_guard() {
    let mut interner = Interner::new();
    let (mut m, w_fid) = build_bounded_loop_module(&mut interner);

    let dbg_res = converge_module(&m, &interner, &ConvergeConfig::debug()).expect("dbg");
    assert_eq!(dbg_res.stats.converged_funcs, 0);

    // @cryptosafe function MUST be skipped by converge_module
    let mut m_ct = m.clone();
    m_ct.cryptosafe_funcs.push(w_fid);
    let ct_res = converge_module(&m_ct, &interner, &ConvergeConfig::release()).expect("ct");
    assert_eq!(ct_res.stats.converged_funcs, 0);

    // Attach a stale ThetaLoopPlan so `emit.rs` `is_stale` cleanup runs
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
        sp(),
        &interner,
    ));
    let r1 = converge_module(&m, &interner, &ConvergeConfig::release()).expect("r1");
    assert_eq!(r1.stats.converged_funcs, 1);

    // Second pass on bounded-converged module exercises `is_canonical_bounded_body`
    let r2 = converge_module(&r1.module, &interner, &ConvergeConfig::release()).expect("r2");
    assert_eq!(r2.stats.converged_funcs, 0);

    let r4 = optimize_r4_converged(
        &m,
        &interner,
        &PipelineOptConfig::default(),
        &RecFuseConfig::default(),
        &ReuseOptConfig::default(),
        &ConvergeConfig::release(),
    )
    .expect("r4");
    assert_eq!(r4.converge.stats.converged_funcs, 1);
}

#[test]
fn theta_unpack_skips_cryptosafe_functions() {
    let mut b = ModuleBuilder::new();
    let tup_ty = ZirType::Tuple(vec![ZirType::Int, ZirType::Int]);
    let tup_f = EdgeFact::typed(tup_ty);
    let (fid, rid, ps) = b
        .begin_function(SymId(1), &[ParamSpec::new(int_f())], true, sp())
        .expect("f");
    let (_, z0) = b
        .emit_const(rid, ConstVal::Int(Int::from(0_i64)), int_f(), sp())
        .expect("z0");
    let (_, init_t) = b
        .emit_prim(rid, PrimOp::TupleMake, &[z0, ps[0]], tup_f.clone(), sp())
        .expect("tm");
    let (tb, tp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(int_f()), ParamSpec::new(tup_f.clone())],
        )
        .expect("tb");
    let (_, one) = b
        .emit_const(tb, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("1");
    let (_, a) = b
        .emit_prim(tb, PrimOp::TupleGet(0), &[tp[1]], int_f(), sp())
        .expect("a");
    let (_, bv) = b
        .emit_prim(tb, PrimOp::TupleGet(1), &[tp[1]], int_f(), sp())
        .expect("b");
    let (_, na) = b
        .emit_prim(tb, PrimOp::Add, &[a, one], int_f(), sp())
        .expect("na");
    let (_, ntup) = b
        .emit_prim(tb, PrimOp::TupleMake, &[na, bv], tup_f.clone(), sp())
        .expect("nt");
    let (_, ni) = b
        .emit_prim(tb, PrimOp::Add, &[tp[0], one], int_f(), sp())
        .expect("ni");
    let (_, cond) = b
        .emit_prim(tb, PrimOp::Lt, &[ni, ps[0]], bool_f(), sp())
        .expect("lt");
    b.set_region_results(tb, &[cond, ni, ntup]).expect("tbr");
    let (_, tout) = b
        .emit_theta(rid, tb, &[z0, init_t], &[int_f(), tup_f], sp())
        .expect("th");
    b.set_region_results(rid, &[tout[0]]).expect("fr");
    b.set_entry(fid);
    let mut m = b.finish();
    m.cryptosafe_funcs.push(fid);
    let rep = unpack_theta_aggregate_state(&mut m).expect("unpack");
    assert_eq!(rep.slots_unpacked, 0);
}

#[test]
fn egraph_splice_and_lca_equal_depth_paths() {
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b
        .begin_function(SymId(10), &[ParamSpec::new(int_f())], true, sp())
        .expect("f");
    let (_, z0) = b
        .emit_const(rid, ConstVal::Int(Int::from(0_i64)), int_f(), sp())
        .expect("z");
    let (_, add) = b
        .emit_prim(rid, PrimOp::Add, &[ps[0], z0], int_f(), sp())
        .expect("add");
    b.set_region_results(rid, &[add]).expect("fr");
    b.set_entry(fid);
    let m = b.finish();

    let interner = Interner::new();
    let mut eg = EGraph::new();
    let v0 = eg.add(ENode::Var(0)).expect("v0");
    let c0 = eg.add(ENode::ConstInt(Int::from(0_i64))).expect("c0");
    let sum = eg.add(ENode::Binary(EBinOp::Sub, v0, c0)).expect("sum");
    let r = MergeReason::Explicit {
        rule_id: 1,
        safety: RewriteSafety::SecretSafe,
    };
    let _ = eg.union(sum, v0, r).expect("u");
    eg.rebuild().expect("rb");
    let cost = DefaultCostModel::default();
    let ext = extract_dag_aware(&eg, sum, &cost, ExtractConfig::default()).expect("ext");
    let spliced =
        splice_extracted_funcs_into_module(&m, &[(fid, &ext)], &interner).expect("splice");
    assert_eq!(spliced.funcs.len(), 1);
    assert!(splice_extracted_funcs_into_module(&m, &[(FuncId(99), &ext)], &interner).is_err());
}

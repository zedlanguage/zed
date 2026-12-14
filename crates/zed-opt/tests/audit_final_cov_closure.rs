//! Final audit coverage closure for remaining `< 95.0%` tail paths across
//! `ddg_unlock_types`, `egraph/cert/lca`, `egraph/zir_bridge/subdag*`,
//! `contify_scc*`, `fold_plan_lower`, `symbolic/zir_lower`, `gamma_refine`,
//! and `slp_vec/analyze`.

#![forbid(unsafe_code)]
#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::panic,
    reason = "integration test fixtures"
)]

use zed_intern::{Interner, SymId};
use zed_num::{CanonF32, CanonF64, Int};
use zed_opt::Determinism;
use zed_opt::contify_scc::{ContifySccConfig, contify_scc_module};
use zed_opt::egraph::cert::ProofTreeIndex;
use zed_opt::egraph::zir_bridge::{
    SubdagConfig, SubdagReplacement, extract_pure_subdags_in_region, lower_pure_subdag_to_egraph,
    splice_extracted_subdags_into_module,
};
use zed_opt::egraph::{
    DefaultCostModel, EGraph, ENode, ENodeId, ExtractConfig, MergeReason, RewriteSafety,
    extract_dag_aware,
};
use zed_opt::fold_plan_lower::apply_fold_plans;
use zed_opt::proof_catalog::analyze_ddg_proof_unlocks;
use zed_opt::symbolic::{
    BinderAssumptions, BinderSpec, SymArena, SymCarrier, from_zir_region, to_zir_region,
};
use zed_span::Span;
use zed_zir::ddg_rank::{DdgEdgeRank, ValueDdgRank, VersionRank};
use zed_zir::par_fold_flags::{self as pf, ParFoldFlags};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PortOp, PrimOp, RegionKind, ZirType,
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
fn f64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn f32_f() -> EdgeFact {
    EdgeFact::typed(ZirType::F32)
}
fn unit_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Unit)
}

#[test]
fn ddg_unlock_types_tier2_branch_grounded_and_theta_grounded() {
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b
        .begin_function(SymId(1), &[ParamSpec::new(int_f())], true, sp())
        .expect("f");
    let (_, c0) = b
        .emit_const(rid, ConstVal::Int(Int::from(0_i64)), int_f(), sp())
        .expect("c0");
    let (_, cmp) = b
        .emit_prim(rid, PrimOp::Gt, &[ps[0], c0], bool_f(), sp())
        .expect("cmp");
    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g0");
    let (_, inc) = b
        .emit_prim(g0, PrimOp::Add, &[ps[0], c0], int_f(), sp())
        .expect("inc");
    b.set_region_results(g0, &[inc]).expect("g0r");
    let (g1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g1");
    b.set_region_results(g1, &[c0]).expect("g1r");
    let (_, go) = b
        .emit_gamma(rid, cmp, &[], &[g0, g1], &[int_f()], sp())
        .expect("gm");
    b.set_region_results(rid, &[go[0]]).expect("fr");
    b.set_entry(fid);
    let mut m = b.finish();
    m.ddg_ranks.push(ValueDdgRank::new(
        ps[0],
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        c0,
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        cmp,
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 1),
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        inc,
        None,
        DdgEdgeRank::Tier2BranchInduced,
        VersionRank::new(0, 2),
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        go[0],
        None,
        DdgEdgeRank::Tier2BranchInduced,
        VersionRank::new(0, 3),
    ));
    let rep = analyze_ddg_proof_unlocks(&m, None).expect("ddg");
    assert_eq!(rep.tier2_count, 2);
}

#[test]
fn egraph_proof_tree_lca_equal_depth_and_limits() {
    let mut eg = EGraph::new();
    let v0 = eg.add(ENode::Var(0)).expect("v0");
    let v1 = eg.add(ENode::Var(1)).expect("v1");
    let v2 = eg.add(ENode::Var(2)).expect("v2");
    let v3 = eg.add(ENode::Var(3)).expect("v3");
    let _v4 = eg.add(ENode::Var(4)).expect("v4");
    let r = MergeReason::Explicit {
        rule_id: 1,
        safety: RewriteSafety::SecretSafe,
    };
    let _ = eg.union(v0, v1, r).expect("u01");
    let _ = eg.union(v0, v2, r).expect("u02");
    let _ = eg.union(v2, v3, r).expect("u23");
    eg.rebuild().expect("rb");

    let lca = ProofTreeIndex::build(&eg);
    assert!(lca.explain_lca(ENodeId(0), ENodeId(4)).is_none());
    assert_eq!(lca.explain_lca(ENodeId(0), ENodeId(0)), Some(Vec::new()));
    let p12 = lca.explain_lca(ENodeId(1), ENodeId(2)).expect("p12");
    assert_eq!(p12.len(), 2);
    assert!(!lca.path_max_edge_below(ENodeId(3), ENodeId(1), 2));
    assert!(!lca.path_max_edge_below(ENodeId(1), ENodeId(3), 2));
    assert!(!lca.path_max_edge_below(ENodeId(1), ENodeId(2), 1));
    assert!(lca.path_max_edge_below(ENodeId(1), ENodeId(2), 10));
    assert!(!lca.path_max_edge_below(ENodeId(0), ENodeId(4), 10));
    assert!(lca.component_nodes_below(ENodeId(99), 10).is_empty());
    assert!(!lca.component_nodes_below(ENodeId(0), 2).is_empty());
}

#[test]
fn egraph_subdag_extract_and_splice_roundtrip() {
    let interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b
        .begin_function(SymId(1), &[ParamSpec::new(int_f())], true, sp())
        .expect("f");
    let (_, z0) = b
        .emit_const(rid, ConstVal::Int(Int::from(0_i64)), int_f(), sp())
        .expect("z0");
    let (_, s1) = b
        .emit_prim(rid, PrimOp::Sub, &[ps[0], z0], int_f(), sp())
        .expect("s1");
    let (root_nid, s2) = b
        .emit_prim(rid, PrimOp::Sub, &[s1, z0], int_f(), sp())
        .expect("s2");
    b.set_region_results(rid, &[s2]).expect("fr");
    b.set_entry(fid);
    let m = b.finish();

    let subdags = extract_pure_subdags_in_region(&m, rid, SubdagConfig::default());
    assert!(!subdags.is_empty());
    let sd = &subdags[0];
    let mut eg = EGraph::new();
    let lowered = lower_pure_subdag_to_egraph(&m, sd, &mut eg, false).expect("lower");
    let v0 = eg.add(ENode::Var(0)).expect("v0");
    let r = MergeReason::Explicit {
        rule_id: 2,
        safety: RewriteSafety::SecretSafe,
    };
    let _ = eg.union(lowered, v0, r).expect("u");
    eg.rebuild().expect("rb");
    let ext = extract_dag_aware(
        &eg,
        lowered,
        &DefaultCostModel::default(),
        ExtractConfig::default(),
    )
    .expect("ext");
    let rep = SubdagReplacement {
        region: rid,
        root_node: root_nid,
        root_value: s2,
        root_type: ZirType::Int,
        var_values: sd.var_values.clone(),
        var_types: sd.var_types.clone(),
        extracted: &ext,
        span: sp(),
    };
    let spliced = splice_extracted_subdags_into_module(&m, &[rep], &interner).expect("splice");
    assert_eq!(spliced.funcs.len(), 1);
    assert_eq!(
        splice_extracted_subdags_into_module(&m, &[], &interner)
            .expect("empty")
            .funcs
            .len(),
        1
    );
}

#[test]
fn contify_scc_three_state_portcall_and_sentinels() {
    let mut b = ModuleBuilder::new();
    let params = [
        ParamSpec::new(int_f()),
        ParamSpec::new(bool_f()),
        ParamSpec::new(f64_f()),
        ParamSpec::new(f32_f()),
        ParamSpec::new(unit_f()),
    ];
    let (fa, ra, pa) = b.begin_function(SymId(10), &params, true, sp()).expect("a");
    let (fb, rb, pb) = b.begin_function(SymId(11), &params, true, sp()).expect("b");
    let (fc, rc, pc) = b.begin_function(SymId(12), &params, true, sp()).expect("c");

    let (_, z0) = b
        .emit_const(ra, ConstVal::Int(Int::from(0_i64)), int_f(), sp())
        .expect("z0");
    let (_, one) = b
        .emit_const(ra, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("1");
    let (_, le) = b
        .emit_prim(ra, PrimOp::Le, &[pa[0], z0], bool_f(), sp())
        .expect("le");
    let (ga0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("ga0");
    let (_, nm1) = b
        .emit_prim(ga0, PrimOp::Sub, &[pa[0], one], int_f(), sp())
        .expect("nm1");
    let (_, ca) = b
        .emit_apply(
            ga0,
            ApplyTarget::Direct(fb),
            &[nm1, pa[1], pa[2], pa[3], pa[4]],
            &[unit_f(), bool_f(), int_f(), f64_f(), f32_f()],
            sp(),
        )
        .expect("ca");
    b.set_region_results(ga0, &ca).expect("ga0r");
    let (ga1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("ga1");
    b.set_region_results(ga1, &[pa[4], pa[1], pa[0], pa[2], pa[3]])
        .expect("ga1r");
    let (_, goa) = b
        .emit_gamma(
            ra,
            le,
            &[],
            &[ga0, ga1],
            &[unit_f(), bool_f(), int_f(), f64_f(), f32_f()],
            sp(),
        )
        .expect("goa");
    b.set_region_results(ra, &goa).expect("rar");

    let (_, c2) = b
        .emit_const(rb, ConstVal::Int(Int::from(2_i64)), int_f(), sp())
        .expect("c2");
    let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("gb0");
    let (_, cb) = b
        .emit_apply(
            gb0,
            ApplyTarget::Direct(fc),
            &[c2, pb[1], pb[2], pb[3], pb[4]],
            &[unit_f(), bool_f(), int_f(), f64_f(), f32_f()],
            sp(),
        )
        .expect("cb");
    b.set_region_results(gb0, &cb).expect("gb0r");
    let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("gb1");
    b.set_region_results(gb1, &[pb[4], pb[1], pb[0], pb[2], pb[3]])
        .expect("gb1r");
    let (_, gob) = b
        .emit_gamma(
            rb,
            pb[1],
            &[],
            &[gb0, gb1],
            &[unit_f(), bool_f(), int_f(), f64_f(), f32_f()],
            sp(),
        )
        .expect("gob");
    b.set_region_results(rb, &gob).expect("rbr");

    let (_, f64c) = b
        .emit_const(rc, ConstVal::F64(CanonF64::new(1.0)), f64_f(), sp())
        .expect("f64c");
    let (_, f32c) = b
        .emit_const(rc, ConstVal::F32(CanonF32::new(1.0)), f32_f(), sp())
        .expect("f32c");
    let (_, cc) = b
        .emit_apply(
            rc,
            ApplyTarget::Direct(fa),
            &[pc[0], pc[1], f64c, f32c, pc[4]],
            &[unit_f(), bool_f(), int_f(), f64_f(), f32_f()],
            sp(),
        )
        .expect("cc");
    b.set_region_results(rc, &cc).expect("rcr");

    let (_fh, rh, ph) = b
        .begin_function(SymId(13), &[ParamSpec::new(int_f())], false, sp())
        .expect("h");
    let (_, st0) = b
        .emit_const(rh, ConstVal::Unit, unit_f(), sp())
        .expect("st0");
    let (_, ps_out) = b
        .emit_port_call(
            rh,
            SymId(50),
            PortOp::Push,
            &[st0, ph[0]],
            &[EdgeFact::typed(ZirType::State(SymId(50)))],
            sp(),
        )
        .expect("pc");
    b.set_region_results(rh, &[ps_out[0]]).expect("rhr");
    b.set_entry(fa);
    let m = b.finish();
    let interner = Interner::new();
    let res =
        contify_scc_module(&m, &interner, &ContifySccConfig::default()).expect("contify 3-state");
    assert!(res.stats.funcs_fused >= 2, "stats: {:?}", res.stats);
}

#[test]
fn fold_plan_lower_f64_bool_and_invalid_op() {
    let mut b = ModuleBuilder::new();
    let arr_f64 = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));
    let arr_bool = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Bool)));
    let (fid, rid, ps) = b
        .begin_function(
            SymId(1),
            &[ParamSpec::new(arr_f64), ParamSpec::new(arr_bool)],
            true,
            sp(),
        )
        .expect("f");
    let f64_flags = ParFoldFlags {
        op: pf::op::ADD,
        policy: pf::policy::COMPENSATED_F64,
        carrier: pf::carrier::F64,
        empty_returns_atom: false,
    };
    let bool_flags = ParFoldFlags {
        op: pf::op::AND,
        policy: pf::policy::CANONICAL_TREE,
        carrier: pf::carrier::BOOL,
        empty_returns_atom: false,
    };
    let (_, cf) = b
        .emit_const(
            rid,
            ConstVal::Int(Int::from(f64_flags.encode())),
            int_f(),
            sp(),
        )
        .expect("cf");
    let (_, cb) = b
        .emit_const(
            rid,
            ConstVal::Int(Int::from(bool_flags.encode())),
            int_f(),
            sp(),
        )
        .expect("cb");
    let (_, of) = b
        .emit_prim(rid, PrimOp::ParFold, &[ps[0], cf], f64_f(), sp())
        .expect("of");
    let (_, ob) = b
        .emit_prim(rid, PrimOp::ParFold, &[ps[1], cb], bool_f(), sp())
        .expect("ob");
    b.set_region_results(rid, &[of, ob]).expect("fr");
    b.set_entry(fid);
    let mut m = b.finish();
    let rep = apply_fold_plans(&mut m, Determinism::BitIdentical).expect("apply");
    assert_eq!(rep.validated_par_folds, 2);

    let mut b2 = ModuleBuilder::new();
    let (f2, r2, p2) = b2
        .begin_function(SymId(2), &[ParamSpec::new(int_f())], true, sp())
        .expect("f2");
    let bad_flags = ParFoldFlags {
        op: 15,
        policy: pf::policy::CANONICAL_TREE,
        carrier: pf::carrier::INT,
        empty_returns_atom: false,
    };
    let (_, cbad) = b2
        .emit_const(
            r2,
            ConstVal::Int(Int::from(bad_flags.encode())),
            int_f(),
            sp(),
        )
        .expect("cbad");
    let (_, obad) = b2
        .emit_prim(r2, PrimOp::ParFold, &[p2[0], cbad], int_f(), sp())
        .expect("obad");
    b2.set_region_results(r2, &[obad]).expect("r2r");
    b2.set_entry(f2);
    let mut m2 = b2.finish();
    assert!(apply_fold_plans(&mut m2, Determinism::BitIdentical).is_err());
}

#[test]
fn symbolic_pow_and_gamma_outer_param_lift() {
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b
        .begin_function(
            SymId(1),
            &[ParamSpec::new(bool_f()), ParamSpec::new(bool_f())],
            true,
            sp(),
        )
        .expect("f");
    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g0");
    let (_, bf) = b
        .emit_const(g0, ConstVal::Bool(false), bool_f(), sp())
        .expect("bf");
    b.set_region_results(g0, &[bf]).expect("g0r");
    let (g1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g1");
    b.set_region_results(g1, &[ps[1]]).expect("g1r");
    let (_, go) = b
        .emit_gamma(rid, ps[0], &[], &[g0, g1], &[bool_f()], sp())
        .expect("gm");
    b.set_region_results(rid, &[go[0]]).expect("fr");
    b.set_entry(fid);
    let m = b.finish();
    let mut arena = SymArena::new();
    let _ = from_zir_region(&m, rid, &mut arena).expect("lift gamma");

    let mut a2 = SymArena::new();
    let x = a2.var(0, SymCarrier::Int);
    let c2 = a2.int(Int::from(2_i64));
    let pw = a2.pow(x, c2);
    let mut assumptions = BinderAssumptions::default();
    assumptions.push(BinderSpec::new(SymCarrier::Int));
    let _ = to_zir_region(&a2, pw, &assumptions, SymId(2), sp()).expect("lower pow");
}

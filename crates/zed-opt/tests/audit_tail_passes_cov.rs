//! Audit coverage for tail gaps across `proof_catalog/ddg_unlock_types.rs`,
//! `wave_o8_util.rs`, `gamma_refine.rs`, `symbolic/integral.rs`, `slp_vec/analyze.rs`,
//! and `par_fork_plan/quantum.rs`.

#![forbid(unsafe_code)]
#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::panic,
    reason = "integration test fixtures"
)]

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_opt::par_fork_plan::estimate_module_region_quanta;
use zed_opt::proof_catalog::analyze_ddg_proof_unlocks;
use zed_opt::slp_vec::{SlpConfig, plan_strict_ieee_slp};
use zed_opt::symbolic::{NoClosedFormReason, SymId as SymExprId};
use zed_opt::vectorize::SimdTargetSpec;
use zed_opt::{Determinism, apply_fold_plans};
use zed_opt::{refine_gamma_predicates, run_wave_o8_passes};
use zed_span::Span;
use zed_verify::{DisjointWriteWitness, TraceOrderCert};
use zed_zir::par_fold_flags::{self as pf, ParFoldFlags};
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParBoolOp, ParamSpec, PrimOp, RegionKind, ZirType,
};
use zed_zir::{ValueId, alpha_hash_module};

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

#[test]
fn symbolic_integral_refusal_display_covers_all_variants() {
    assert_eq!(
        format!("{}", NoClosedFormReason::NotInCarrier),
        "#notInCarrier"
    );
    assert_eq!(
        format!("{}", NoClosedFormReason::NotElementary),
        "#notElementary"
    );
    assert_eq!(
        format!(
            "{}",
            NoClosedFormReason::OutsideFragment { at: SymExprId(7) }
        ),
        "#outsideFragment(at: s7)"
    );
}

#[test]
fn wave_o8_util_and_gamma_refine_cover_cmp_flips_parbool_and_cryptosafe() {
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b
        .begin_function(SymId(1), &[ParamSpec::new(int_f())], true, sp())
        .expect("f");
    let (_, c5) = b
        .emit_const(rid, ConstVal::Int(Int::from(5_i64)), int_f(), sp())
        .expect("c5");
    let ops = [
        (PrimOp::Lt, c5, ps[0]),
        (PrimOp::Le, c5, ps[0]),
        (PrimOp::Gt, c5, ps[0]),
        (PrimOp::Ge, c5, ps[0]),
        (PrimOp::Eq, c5, ps[0]),
        (PrimOp::Ne, c5, ps[0]),
    ];
    let mut acc = ps[0];
    for (op, lhs, rhs) in ops {
        let (_, pred) = b
            .emit_prim(rid, op, &[lhs, rhs], bool_f(), sp())
            .expect("p");
        let (g0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g0");
        b.set_region_results(g0, &[acc]).expect("g0r");
        let (g1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g1");
        b.set_region_results(g1, &[ps[0]]).expect("g1r");
        let (_, go) = b
            .emit_gamma(rid, pred, &[], &[g0, g1], &[int_f()], sp())
            .expect("gm");
        acc = go[0];
    }
    let (_, bt) = b
        .emit_const(rid, ConstVal::Bool(true), bool_f(), sp())
        .expect("bt");
    let (pb0, _) = b.create_region(RegionKind::ParBoolBranch, &[]).expect("p0");
    b.set_region_results(pb0, &[bt]).expect("p0r");
    let (pb1, _) = b.create_region(RegionKind::ParBoolBranch, &[]).expect("p1");
    b.set_region_results(pb1, &[bt]).expect("p1r");
    let _ = b
        .emit_par_bool(rid, ParBoolOp::And, true, &[], &[pb0, pb1], bool_f(), sp())
        .expect("pb");
    b.set_region_results(rid, &[acc]).expect("fr");
    b.set_entry(fid);
    let mut m = b.finish();

    let (gr, _tl) = run_wave_o8_passes(&mut m);
    assert!(gr.gammas_inspected >= 6);

    m.cryptosafe_funcs.push(fid);
    let gr_ct = refine_gamma_predicates(&mut m).expect("ct");
    assert!(gr_ct.cryptosafe_skipped >= 6);
}

#[test]
fn ddg_unlock_types_branch_and_theta_grounded_and_par_fork_quantum() {
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b
        .begin_function(SymId(2), &[ParamSpec::new(int_f())], true, sp())
        .expect("f");
    let (_, c0) = b
        .emit_const(rid, ConstVal::Int(Int::from(0_i64)), int_f(), sp())
        .expect("c0");
    let (_, cmp) = b
        .emit_prim(rid, PrimOp::Gt, &[ps[0], c0], bool_f(), sp())
        .expect("gt");
    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g0");
    let (_, arr) = b
        .emit_prim(
            g0,
            PrimOp::ArrayMake,
            &[ps[0]],
            EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
            sp(),
        )
        .expect("am");
    let (_, alen) = b
        .emit_prim(g0, PrimOp::ArrayLen, &[arr], int_f(), sp())
        .expect("al");
    b.set_region_results(g0, &[alen]).expect("g0r");
    let (g1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g1");
    let (_, tup) = b
        .emit_prim(
            g1,
            PrimOp::TupleMake,
            &[ps[0], c0],
            EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int])),
            sp(),
        )
        .expect("tm");
    let (_, tg) = b
        .emit_prim(g1, PrimOp::TupleGet(0), &[tup], int_f(), sp())
        .expect("tg");
    let _ = b
        .emit_prim(g1, PrimOp::AtomWrap(SymId(9)), &[tg], int_f(), sp())
        .expect("aw");
    b.set_region_results(g1, &[tg]).expect("g1r");
    let (_, go) = b
        .emit_gamma(rid, cmp, &[], &[g0, g1], &[int_f()], sp())
        .expect("gm");
    b.set_region_results(rid, &[go[0]]).expect("fr");
    b.set_entry(fid);
    let m = b.finish();

    let _ = analyze_ddg_proof_unlocks(&m, None);
    let _ = estimate_module_region_quanta(&m, &Default::default());
}

#[test]
fn slp_vec_analyze_covers_secret_taint_and_scalar_uses() {
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b
        .begin_function(
            SymId(3),
            &[
                ParamSpec::new(f64_f()),
                ParamSpec::new(f64_f()),
                ParamSpec::new(f64_f()),
                ParamSpec::new(f64_f()),
            ],
            true,
            sp(),
        )
        .expect("f");
    let (_, s0) = b
        .emit_prim(rid, PrimOp::Add, &[ps[0], ps[1]], f64_f(), sp())
        .expect("s0");
    let (_, s1) = b
        .emit_prim(rid, PrimOp::Add, &[ps[2], ps[3]], f64_f(), sp())
        .expect("s1");
    let (_, out) = b
        .emit_prim(rid, PrimOp::Mul, &[s0, s1], f64_f(), sp())
        .expect("out");
    b.set_region_results(rid, &[out]).expect("fr");
    b.set_entry(fid);
    let m = b.finish();
    let mut cfg = SlpConfig::for_target(SimdTargetSpec::avx2());
    cfg.secret_values.insert(ps[0]);
    let _ = plan_strict_ieee_slp(&m, &cfg);
}

#[test]
fn fold_plan_auto_carrier_and_ddg_ungrounded_targets() {
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b
        .begin_function(
            SymId(1),
            &[ParamSpec::new(EdgeFact::typed(ZirType::Unit))],
            true,
            sp(),
        )
        .expect("f");
    let flags = ParFoldFlags {
        op: pf::op::ADD,
        policy: pf::policy::CANONICAL_TREE,
        carrier: pf::carrier::AUTO,
        empty_returns_atom: false,
    };
    let (_, cf) = b
        .emit_const(rid, ConstVal::Int(Int::from(flags.encode())), int_f(), sp())
        .expect("cf");
    let (_, out) = b
        .emit_prim(
            rid,
            PrimOp::ParFold,
            &[ps[0], cf],
            EdgeFact::typed(ZirType::Unit),
            sp(),
        )
        .expect("pf");
    b.set_region_results(rid, &[out]).expect("fr");
    b.set_entry(fid);
    let mut m = b.finish();
    let rep = apply_fold_plans(&mut m, Determinism::BitIdentical).expect("fold");
    assert_eq!(rep.validated_par_folds, 1);

    // DDG unlock: RegionParam target hits `is_theta_grounded_value` L193.
    let interner = Interner::new();
    let alpha = alpha_hash_module(&m, &interner).expect("alpha");
    let w_param = DisjointWriteWitness {
        witness_id: 1,
        target_value: ps[0],
        region: rid,
        partition_keys: vec![0, 1],
    };
    let cert1 = TraceOrderCert::new(alpha, vec![w_param], vec![], vec![]);
    assert!(analyze_ddg_proof_unlocks(&m, Some(&cert1)).is_err());

    let w_oob = DisjointWriteWitness {
        witness_id: 2,
        target_value: ValueId(9999),
        region: rid,
        partition_keys: vec![0, 1],
    };
    let cert2 = TraceOrderCert::new(alpha, vec![w_oob], vec![], vec![]);
    assert!(analyze_ddg_proof_unlocks(&m, Some(&cert2)).is_err());
}

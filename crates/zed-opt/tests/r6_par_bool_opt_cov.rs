//! Coverage tests exercising `NodeKind::ParBool` across `zed-opt` passes:
//! - `ad_opt::rebuild` (`optimize_ad_module` rebuilding `ParBool` regions)
//! - `laws::clone` and `laws::purity_cache` (`DiscardDiscardCompose` cloning
//!   and purity-checking predicate lambdas containing `NodeKind::ParBool`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{AdOptConfig, LawConfig, apply_law, optimize_ad_module};
use zed_span::Span;
use zed_verify::{AlgebraLawId, validate_verify_cert};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, EmptyLevelPolicy, LineageTransform, ModuleBuilder,
    NodeRemapInfo, ParBoolOp, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirRemapOp,
    ZirType, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn emit_par_bool_pred_lambda(
    b: &mut ModuleBuilder,
    root: RegionId,
    op: ParBoolOp,
    full_scan: bool,
    bound: i64,
) -> Result<ValueId, zed_zir::ZirError> {
    let (body, ps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (br0, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, c0) = b.emit_const(br0, ConstVal::Int(Int::from(bound)), f_int(), sp())?;
    let (_, cmp0) = b.emit_prim(br0, PrimOp::Gt, &[ps[0], c0], f_bool(), sp())?;
    b.set_region_results(br0, &[cmp0])?;

    let (br1, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, c1) = b.emit_const(br1, ConstVal::Int(Int::from(bound + 10)), f_int(), sp())?;
    let (_, cmp1) = b.emit_prim(br1, PrimOp::Lt, &[ps[0], c1], f_bool(), sp())?;
    b.set_region_results(br1, &[cmp1])?;

    let (_, pb) = b.emit_par_bool(body, op, full_scan, &[], &[br0, br1], f_bool(), sp())?;
    b.set_region_results(body, &[pb])?;
    let (_, lam) = b.emit_lambda(
        root,
        body,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?;
    Ok(lam)
}

#[test]
fn ad_opt_rebuild_and_laws_clone_purity_preserve_par_bool() -> TestRes {
    let mut interner = Interner::new();

    // 1. `ad_opt::rebuild`: rebuild a module containing `NodeKind::ParBool`.
    let mut b_ad = ModuleBuilder::new();
    let (f_ad, r_ad, p_ad) = b_ad.begin_function(
        interner.intern("ad_pb"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b_ad.set_entry(f_ad);
    let (br0, _) = b_ad.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, zero) = b_ad.emit_const(br0, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, gt0) = b_ad.emit_prim(br0, PrimOp::Gt, &[p_ad[0], zero], f_bool(), sp())?;
    b_ad.set_region_results(br0, &[gt0])?;
    let (br1, _) = b_ad.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, ten) = b_ad.emit_const(br1, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, lt10) = b_ad.emit_prim(br1, PrimOp::Lt, &[p_ad[0], ten], f_bool(), sp())?;
    b_ad.set_region_results(br1, &[lt10])?;
    let (_, pb_out) = b_ad.emit_par_bool(
        r_ad,
        ParBoolOp::And,
        false,
        &[],
        &[br0, br1],
        f_bool(),
        sp(),
    )?;
    b_ad.set_region_results(r_ad, &[pb_out])?;
    let m_ad = b_ad.finish();
    validate_module(&m_ad)?;
    let opt_ad = optimize_ad_module(&m_ad, &AdOptConfig::default())?;
    validate_module(&opt_ad.module)?;

    // 2. `laws::clone` + `laws::purity_cache`: compose two `Discard` nodes whose predicates
    //    both contain `NodeKind::ParBool` (exercises purity tables, region traversal, and cloning).
    let mut b_law = ModuleBuilder::new();
    let (f_law, r_law, p_law) = b_law.begin_function(
        interner.intern("law_pb"),
        &[ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    b_law.set_entry(f_law);
    let pred1 = emit_par_bool_pred_lambda(&mut b_law, r_law, ParBoolOp::And, false, 0)?;
    let pred2 = emit_par_bool_pred_lambda(&mut b_law, r_law, ParBoolOp::Or, true, 5)?;
    let (d1_n, d1_v) = b_law.emit_prim(
        r_law,
        PrimOp::Discard,
        &[p_law[0], pred1],
        f_map_int(),
        sp(),
    )?;
    let (d2_n, d2_v) =
        b_law.emit_prim(r_law, PrimOp::Discard, &[d1_v, pred2], f_map_int(), sp())?;
    b_law.set_region_results(r_law, &[d2_v])?;
    let mut m_law = b_law.finish();
    for nid in [d1_n, d2_n] {
        m_law.remaps.push(NodeRemapInfo {
            node: nid,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    validate_module(&m_law)?;
    let res = apply_law(
        &m_law,
        &interner,
        AlgebraLawId::DiscardIdentityFusion,
        &LawConfig::default(),
    )?;
    validate_module(&res.module)?;
    validate_verify_cert(&res.cert)?;
    assert!(!res.cert.steps.is_empty());

    // 3. `laws::clone` (`clone_node_kind` ParBool arm, lines 142-153): `FixUnfolding` (Law 12)
    //    clones a `Theta` body containing `NodeKind::ParBool` into the peeled `Gamma` branch.
    let mut b_fix = ModuleBuilder::new();
    let (f_fix, r_fix, _) = b_fix.begin_function(interner.intern("unfold_pb"), &[], true, sp())?;
    b_fix.set_entry(f_fix);
    let (_, i0) = b_fix.emit_const(r_fix, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (tb, tp) = b_fix.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, one) = b_fix.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, i_next) = b_fix.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (pb0, _) = b_fix.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, ten) = b_fix.emit_const(pb0, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, c0) = b_fix.emit_prim(pb0, PrimOp::Lt, &[i_next, ten], f_bool(), sp())?;
    b_fix.set_region_results(pb0, &[c0])?;
    let (pb1, _) = b_fix.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, zero_tb) = b_fix.emit_const(pb1, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, c1) = b_fix.emit_prim(pb1, PrimOp::Gt, &[i_next, zero_tb], f_bool(), sp())?;
    b_fix.set_region_results(pb1, &[c1])?;
    let (_, cont) =
        b_fix.emit_par_bool(tb, ParBoolOp::And, false, &[], &[pb0, pb1], f_bool(), sp())?;
    let (_, acc_next) = b_fix.emit_prim(tb, PrimOp::Add, &[tp[1], one], f_int(), sp())?;
    b_fix.set_region_results(tb, &[cont, i_next, acc_next])?;
    let (_, touts) = b_fix.emit_theta(r_fix, tb, &[i0, i0], &[f_int(), f_int()], sp())?;
    b_fix.set_region_results(r_fix, &[touts[1]])?;
    let m_fix = b_fix.finish();
    validate_module(&m_fix)?;
    let fix_res = apply_law(
        &m_fix,
        &interner,
        AlgebraLawId::FixUnfolding,
        &LawConfig::release(),
    )?;
    validate_module(&fix_res.module)?;
    validate_verify_cert(&fix_res.cert)?;
    assert!(!fix_res.cert.steps.is_empty());

    // 4. `laws::clone` (`region_tree_uses_any_set` across `ParBool`/`Gamma`/`Theta`/`Lambda`/`ElseHandle`)
    //    via `PredicatePushdown` (Law 22) over a 2-arg key-only predicate lambda.
    let mut b_pp = ModuleBuilder::new();
    let (f_pp, r_pp, p_pp) = b_pp.begin_function(
        interner.intern("push_pb"),
        &[ParamSpec::new(f_map_int()), ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    b_pp.set_entry(f_pp);
    let (_, fl4) = b_pp.emit_const(r_pp, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (_, jv) = b_pp.emit_prim(
        r_pp,
        PrimOp::Join3,
        &[p_pp[0], p_pp[1], fl4],
        f_map_int(),
        sp(),
    )?;
    let (pred_b, pred_p) = b_pp.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, z_p) = b_pp.emit_const(pred_b, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, gt_p) = b_pp.emit_prim(pred_b, PrimOp::Gt, &[pred_p[0], z_p], f_bool(), sp())?;
    // Nested Gamma
    let (gb0, _) = b_pp.create_region(RegionKind::GammaBranch, &[])?;
    b_pp.set_region_results(gb0, &[gt_p])?;
    let (gb1, _) = b_pp.create_region(RegionKind::GammaBranch, &[])?;
    b_pp.set_region_results(gb1, &[gt_p])?;
    let (_, g_out) = b_pp.emit_gamma(pred_b, gt_p, &[], &[gb0, gb1], &[f_bool()], sp())?;
    // Nested Lambda
    let (il_b, il_p) = b_pp.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b_pp.set_region_results(il_b, &[il_p[0]])?;
    let (_, _il) = b_pp.emit_lambda(
        pred_b,
        il_b,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    // Nested ElseHandle (arm + default)
    let (eb_b, _) = b_pp.create_region(RegionKind::ElseBody, &[])?;
    b_pp.set_region_results(eb_b, &[g_out[0]])?;
    let (eh_a, _) = b_pp.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::default())],
    )?;
    b_pp.set_region_results(eh_a, &[g_out[0]])?;
    let (eh_d, _) = b_pp.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::default())],
    )?;
    b_pp.set_region_results(eh_d, &[g_out[0]])?;
    let atom_sym = interner.intern("err");
    let (_, eh_o) = b_pp.emit_else_handle(
        pred_b,
        eb_b,
        &[ElseArm {
            atom: atom_sym,
            handler: eh_a,
        }],
        Some(eh_d),
        &[],
        &[f_bool()],
        sp(),
    )?;
    // Nested ParBool
    let (pbb0, _) = b_pp.create_region(RegionKind::ParBoolBranch, &[])?;
    b_pp.set_region_results(pbb0, &[eh_o[0]])?;
    let (pbb1, _) = b_pp.create_region(RegionKind::ParBoolBranch, &[])?;
    b_pp.set_region_results(pbb1, &[gt_p])?;
    let (_, pb_res) = b_pp.emit_par_bool(
        pred_b,
        ParBoolOp::And,
        false,
        &[],
        &[pbb0, pbb1],
        f_bool(),
        sp(),
    )?;
    b_pp.set_region_results(pred_b, &[pb_res])?;
    let (_, pred_lam) = b_pp.emit_lambda(
        r_pp,
        pred_b,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?;
    let (dn_pp, dv_pp) =
        b_pp.emit_prim(r_pp, PrimOp::Discard, &[jv, pred_lam], f_map_int(), sp())?;
    b_pp.set_region_results(r_pp, &[dv_pp])?;
    let mut m_pp = b_pp.finish();
    m_pp.remaps.push(NodeRemapInfo {
        node: dn_pp,
        op: ZirRemapOp::Discard { top_down: false },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    validate_module(&m_pp)?;
    let pp_res = apply_law(
        &m_pp,
        &interner,
        AlgebraLawId::PredicatePushdown,
        &LawConfig::release(),
    )?;
    validate_module(&pp_res.module)?;
    validate_verify_cert(&pp_res.cert)?;
    assert!(!pp_res.cert.steps.is_empty());

    // 5. `laws::purity_cache`: exercise `MapKeys`, `Pow`, `BoxAllocZeroed`, `ApplyTarget::Direct`,
    //    and `SeqSort` (with key_fn) inside `DeadPruning` (Law 11) so `ModuleIndex` builds full
    //    `pure_total` and `fuse_no_fail` tables across all of them.
    let mut b_pu = ModuleBuilder::new();
    let (f_helper, r_h, p_h) = b_pu.begin_function(
        interner.intern("pure_h"),
        &[ParamSpec::new(f_int())],
        false,
        sp(),
    )?;
    b_pu.set_region_results(r_h, &[p_h[0]])?;
    let (f_pu, r_pu, p_pu) = b_pu.begin_function(
        interner.intern("pu_edges"),
        &[ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    b_pu.set_entry(f_pu);
    let (_, ks) = b_pu.emit_prim(
        r_pu,
        PrimOp::MapKeys,
        &[p_pu[0]],
        EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (_, c2) = b_pu.emit_const(r_pu, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, _pw) = b_pu.emit_prim(r_pu, PrimOp::Pow, &[c2, c2], f_int(), sp())?;
    let (_, _ba) = b_pu.emit_prim(r_pu, PrimOp::BoxAllocZeroed, &[c2, c2], f_int(), sp())?;
    let (_, _dc) = b_pu.emit_apply(r_pu, ApplyTarget::Direct(f_helper), &[c2], &[f_int()], sp())?;
    let (kf_b, kf_p) = b_pu.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b_pu.set_region_results(kf_b, &[kf_p[0]])?;
    let (_, kf_l) = b_pu.emit_lambda(
        r_pu,
        kf_b,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let (_, dir_c) = b_pu.emit_const(r_pu, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, _ss) = b_pu.emit_prim(
        r_pu,
        PrimOp::SeqSort,
        &[ks, dir_c, kf_l],
        EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
        sp(),
    )?;
    b_pu.set_region_results(r_pu, &[p_pu[0]])?;
    let m_pu = b_pu.finish();
    validate_module(&m_pu)?;
    let _ = apply_law(
        &m_pu,
        &interner,
        AlgebraLawId::DeadPruning,
        &LawConfig::release(),
    )?;
    Ok(())
}

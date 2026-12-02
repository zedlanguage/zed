//! Group A, C, and D refusal-boundary and edge-branch tests for `zed-verify`
//! 28-law structural replay.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, LawReplayContext, LawReplayError, RewriteStep, StepJustification, replay_law_step,
};
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeRemapInfo,
    ParamSpec, PrimOp, RegionId, RegionKind, RemapMoveKind, ValueId,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_cert, alpha_hash_module,
};

type TestResult = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_arr(ty: ZirType) -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ty)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn id_cert(interner: &Interner) -> ZirInjectivityCert {
    let mut c = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail: ZirWitnessDetail::Identity,
        sub_witnesses: Vec::new(),
    };
    c.digest = alpha_hash_cert(&c, interner);
    c
}

fn aff_cert(interner: &Interner, slope: i64, offset: i64) -> ZirInjectivityCert {
    let mut c = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::StrictMonotone,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail: ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(slope),
            offset: Int::from(offset),
        },
        sub_witnesses: Vec::new(),
    };
    c.digest = alpha_hash_cert(&c, interner);
    c
}

fn emit_id_lam(
    b: &mut ModuleBuilder,
    root: RegionId,
) -> Result<(zed_zir::NodeId, ValueId), zed_zir::ZirError> {
    let (body, ps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(body, &[ps[0]])?;
    b.emit_lambda(
        root,
        body,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )
}

fn emit_bin_lam(
    b: &mut ModuleBuilder,
    root: RegionId,
    op: PrimOp,
    ty: ZirType,
) -> Result<ValueId, zed_zir::ZirError> {
    let f = EdgeFact::typed(ty.clone());
    let (body, ps) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f.clone()), ParamSpec::new(f.clone())],
    )?;
    let (_, r) = b.emit_prim(body, op, &[ps[0], ps[1]], f, sp())?;
    b.set_region_results(body, &[r])?;
    Ok(b.emit_lambda(
        root,
        body,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ty.clone(), ty.clone()],
            results: vec![ty],
        }),
        sp(),
    )?
    .1)
}

fn assert_fires(
    m: &ZirModule,
    law: AlgebraLawId,
    mut matched: Vec<u32>,
    interner: &Interner,
    ctx: &LawReplayContext,
) -> TestResult {
    matched.sort_unstable();
    matched.dedup();
    let h = alpha_hash_module(m, interner)?;
    let step = RewriteStep {
        before: h,
        after: h,
        matched,
        justification: StepJustification::Law { law, side: None },
    };
    assert_eq!(
        replay_law_step(m, m, &step, interner, ctx),
        Err(LawReplayError::ReplayHashMismatch { step: 0, law })
    );
    Ok(())
}

fn assert_refused(
    m: &ZirModule,
    law: AlgebraLawId,
    mut matched: Vec<u32>,
    interner: &Interner,
    ctx: &LawReplayContext,
) -> TestResult {
    matched.sort_unstable();
    matched.dedup();
    let h = alpha_hash_module(m, interner)?;
    let step = RewriteStep {
        before: h,
        after: h,
        matched,
        justification: StepJustification::Law { law, side: None },
    };
    let res = replay_law_step(m, m, &step, interner, ctx);
    assert!(
        matches!(res, Err(LawReplayError::SideConditionFailed { law: l, .. }) if l == law),
        "expected SideConditionFailed({law:?}), got {res:?} for matched={:?}",
        step.matched
    );
    Ok(())
}

#[test]
fn cov_groups_a_c_d_edges() -> TestResult {
    let mut interner = Interner::new();
    let ctx = LawReplayContext::strict();
    let c_id = id_cert(&interner);
    let c_aff1 = aff_cert(&interner, 1, 5);
    let c_aff2 = aff_cert(&interner, 2, 1);

    // 1. Group A1 (Law 3 lambda slope=+1 fires; slope=2, Identity cert, non-Int map key, ArrayMake refused)
    let mut ba1 = ModuleBuilder::new();
    let (fa1, ra1, psa1) = ba1.begin_function(
        interner.intern("a1_edges"),
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr(ZirType::Int))],
        true,
        sp(),
    )?;
    ba1.set_entry(fa1);
    let (id_ln, id_l) = emit_id_lam(&mut ba1, ra1)?;
    let (_, bt) = ba1.emit_const(ra1, ConstVal::Bool(true), f_bool(), sp())?;
    let (mn_n, m_nonint) =
        ba1.emit_prim(ra1, PrimOp::MapMake, &[bt, psa1[0]], f_map_int(), sp())?;
    let (mp_n, m_pk) =
        ba1.emit_prim(ra1, PrimOp::MapMake, &[psa1[0], psa1[0]], f_map_int(), sp())?;
    let (am_n, arr_mk) = ba1.emit_prim(
        ra1,
        PrimOp::ArrayMake,
        &[psa1[0]],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (r_ok, v_ok) = ba1.emit_prim(
        ra1,
        PrimOp::Reindex,
        &[id_l, id_l],
        EdgeFact::default(),
        sp(),
    )?;
    let (r_s2, v_s2) = ba1.emit_prim(
        ra1,
        PrimOp::Reindex,
        &[id_l, id_l],
        EdgeFact::default(),
        sp(),
    )?;
    let (r_id, v_id) = ba1.emit_prim(
        ra1,
        PrimOp::Reindex,
        &[id_l, id_l],
        EdgeFact::default(),
        sp(),
    )?;
    let (r_mk, v_mk) = ba1.emit_prim(ra1, PrimOp::Reindex, &[m_nonint, id_l], f_map_int(), sp())?;
    let (r_mp, v_mp) = ba1.emit_prim(ra1, PrimOp::Reindex, &[m_pk, id_l], f_map_int(), sp())?;
    let (r_ar, v_ar) = ba1.emit_prim(
        ra1,
        PrimOp::Reindex,
        &[arr_mk, id_l],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (r_pr, v_pr) = ba1.emit_prim(
        ra1,
        PrimOp::Reindex,
        &[psa1[1], id_l],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (_, ta1) = ba1.emit_prim(
        ra1,
        PrimOp::TupleMake,
        &[v_ok, v_s2, v_id, v_mk, v_mp, v_ar, v_pr],
        EdgeFact::default(),
        sp(),
    )?;
    ba1.set_region_results(ra1, &[ta1])?;
    let mut ma1 = ba1.finish();
    for (node, cert) in [
        (r_ok, c_aff1.clone()),
        (r_s2, c_aff2.clone()),
        (r_id, c_id.clone()),
        (r_mk, c_aff1.clone()),
        (r_mp, c_aff1.clone()),
        (r_ar, c_aff1.clone()),
        (r_pr, c_aff1.clone()),
    ] {
        ma1.remaps.push(NodeRemapInfo {
            node,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(cert),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    assert_fires(
        &ma1,
        AlgebraLawId::FamReindexFusion,
        vec![id_ln.0, r_ok.0],
        &interner,
        &ctx,
    )?;
    for ids in [
        vec![id_ln.0, r_s2.0],
        vec![id_ln.0, r_id.0],
        vec![mn_n.0, r_mk.0],
        vec![mp_n.0, r_mp.0],
        vec![am_n.0, r_ar.0],
        vec![r_pr.0],
    ] {
        assert_refused(&ma1, AlgebraLawId::FamReindexFusion, ids, &interner, &ctx)?;
    }
    assert_refused(
        &ma1,
        AlgebraLawId::ReindexFusion,
        vec![am_n.0, r_ar.0],
        &interner,
        &ctx,
    )?;

    // 2. Group A2 (Law 4/5/6 refusals)
    let mut ba2 = ModuleBuilder::new();
    let (fa2, ra2, _psa2) = ba2.begin_function(
        interner.intern("a2_edges"),
        &[ParamSpec::new(f_arr(ZirType::Int)), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    ba2.set_entry(fa2);
    let (_, c1) = ba2.emit_const(ra2, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (lb_i, _) = ba2.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    ba2.set_region_results(lb_i, &[c1])?;
    let (_, lam_int) = ba2.emit_lambda(
        ra2,
        lb_i,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let bin_eq = emit_bin_lam(&mut ba2, ra2, PrimOp::Eq, ZirType::Int)?;
    let (imp_b2, imp_ps2) = ba2.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, pw2) = ba2.emit_prim(imp_b2, PrimOp::Pow, &[imp_ps2[0], c1], f_int(), sp())?;
    ba2.set_region_results(imp_b2, &[pw2])?;
    let (_, lam_imp2) = ba2.emit_lambda(ra2, imp_b2, 1, 1, &[], EdgeFact::default(), sp())?;
    let (am2_n, am2_v) = ba2.emit_prim(ra2, PrimOp::ArrayMake, &[c1], f_arr(ZirType::Int), sp())?;
    let (d_nlam, v1) = ba2.emit_prim(
        ra2,
        PrimOp::Discard,
        &[am2_v, c1],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (d_imp, vi) = ba2.emit_prim(
        ra2,
        PrimOp::Discard,
        &[am2_v, lam_imp2],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (d_ic, v2) = ba2.emit_prim(
        ra2,
        PrimOp::Discard,
        &[am2_v, lam_int],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (d_mis, v3) = ba2.emit_prim(
        ra2,
        PrimOp::Discard,
        &[v2, bin_eq],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (_, ta2) = ba2.emit_prim(
        ra2,
        PrimOp::TupleMake,
        &[v1, vi, v2, v3],
        EdgeFact::default(),
        sp(),
    )?;
    ba2.set_region_results(ra2, &[ta2])?;
    let mut ma2 = ba2.finish();
    for dn in [d_nlam, d_imp, d_ic, d_mis] {
        ma2.remaps.push(NodeRemapInfo {
            node: dn,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    assert_refused(
        &ma2,
        AlgebraLawId::DiscardReindexCommutation,
        vec![am2_n.0, d_nlam.0],
        &interner,
        &ctx,
    )?;
    for ids in [
        vec![am2_n.0, d_nlam.0],
        vec![am2_n.0, d_imp.0],
        vec![am2_n.0, d_ic.0],
        vec![d_ic.0, d_mis.0],
    ] {
        assert_refused(
            &ma2,
            AlgebraLawId::DiscardIdentityFusion,
            ids,
            &interner,
            &ctx,
        )?;
    }
    assert_refused(
        &ma2,
        AlgebraLawId::DisjointUnionDistribution,
        vec![am2_n.0, d_ic.0],
        &interner,
        &ctx,
    )?;

    // 3. Group C1/C2/C3 refusals
    let mut bc1 = ModuleBuilder::new();
    let (fc1, rc1, psc1) = bc1.begin_function(
        interner.intern("c_edges"),
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr(ZirType::Int))],
        true,
        sp(),
    )?;
    bc1.set_entry(fc1);
    let (_, c0) = bc1.emit_const(rc1, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, c5) = bc1.emit_const(rc1, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, bt1) = bc1.emit_const(rc1, ConstVal::Bool(true), f_bool(), sp())?;
    let (_, fl16) = bc1.emit_const(rc1, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let (tb1, _tps1) = bc1.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
    bc1.set_region_results(tb1, &[bt1, c0])?;
    let (tb2, tps2) = bc1.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
    let (_, s2_b) = bc1.emit_prim(tb2, PrimOp::Add, &[tps2[0], bt1], f_int(), sp())?;
    let (_, c2_b) = bc1.emit_prim(tb2, PrimOp::Lt, &[s2_b, bt1], f_bool(), sp())?;
    bc1.set_region_results(tb2, &[c2_b, s2_b])?;
    let (tb3, tps3) = bc1.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
    let (_, s3_b) = bc1.emit_prim(tb3, PrimOp::Add, &[tps3[0], psc1[0]], f_int(), sp())?;
    let (_, c3_b) = bc1.emit_prim(tb3, PrimOp::Lt, &[s3_b, psc1[0]], f_bool(), sp())?;
    bc1.set_region_results(tb3, &[c3_b, s3_b])?;
    let (th1, tho1) = bc1.emit_theta(rc1, tb1, &[c0], &[f_int()], sp())?;
    let (th2, tho2) = bc1.emit_theta(rc1, tb2, &[c0], &[f_int()], sp())?;
    let (th3, tho3) = bc1.emit_theta(rc1, tb3, &[c0], &[f_int()], sp())?;
    let add_c = emit_bin_lam(&mut bc1, rc1, PrimOp::Add, ZirType::Int)?;
    let (rng_emp, rv_e) = bc1.emit_prim(
        rc1,
        PrimOp::RangeMake { inclusive: false },
        &[c5, c5],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (rng_nc, rv_nc) = bc1.emit_prim(
        rc1,
        PrimOp::RangeMake { inclusive: false },
        &[psc1[0], c5],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (arr_1, av_1) = bc1.emit_prim(rc1, PrimOp::ArrayMake, &[c0], f_arr(ZirType::Int), sp())?;
    let (p_emp, pv1) = bc1.emit_prim(
        rc1,
        PrimOp::PrefixScan,
        &[rv_e, fl16, add_c, c0],
        f_int(),
        sp(),
    )?;
    let (p_nc, pv2) = bc1.emit_prim(
        rc1,
        PrimOp::PrefixScan,
        &[rv_nc, fl16, add_c, c0],
        f_int(),
        sp(),
    )?;
    let (p_a1, pv3) = bc1.emit_prim(
        rc1,
        PrimOp::PrefixScan,
        &[av_1, fl16, add_c, c0],
        f_int(),
        sp(),
    )?;
    let (p_no, pv4) = bc1.emit_prim(
        rc1,
        PrimOp::PrefixScan,
        &[av_1, c0, add_c, c0],
        f_int(),
        sp(),
    )?;
    let (_, id_c) = emit_id_lam(&mut bc1, rc1)?;
    let (r_nov, rvv1) = bc1.emit_prim(
        rc1,
        PrimOp::Reindex,
        &[psc1[1], id_c],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (l_nov, lv1) = bc1.emit_prim(rc1, PrimOp::ArrayLen, &[rvv1], f_int(), sp())?;
    let (r_col, rvv2) = bc1.emit_prim(
        rc1,
        PrimOp::Reindex,
        &[psc1[1], id_c, id_c],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (l_col, lv2) = bc1.emit_prim(rc1, PrimOp::ArrayLen, &[rvv2], f_int(), sp())?;
    let (z_arr, zv) = bc1.emit_prim(rc1, PrimOp::ArrayMake, &[], f_arr(ZirType::Int), sp())?;
    let (imp_pw, pwv) = bc1.emit_prim(rc1, PrimOp::Pow, &[psc1[0], c5], f_int(), sp())?;
    let (gb_a, _) = bc1.create_region(RegionKind::GammaBranch, &[])?;
    bc1.set_region_results(gb_a, &[psc1[0]])?;
    let (gb_b, _) = bc1.create_region(RegionKind::GammaBranch, &[])?;
    bc1.set_region_results(gb_b, &[psc1[0]])?;
    let (gn_nc, gv_nc) = bc1.emit_gamma(rc1, bt1, &[], &[gb_a, gb_b], &[f_int()], sp())?;
    let (add_nc, ancv) = bc1.emit_prim(rc1, PrimOp::Add, &[gv_nc[0], c5], f_int(), sp())?;
    let (_, tc1) = bc1.emit_prim(
        rc1,
        PrimOp::TupleMake,
        &[
            tho1[0], tho2[0], tho3[0], pv1, pv2, pv3, pv4, lv1, lv2, zv, pwv, ancv,
        ],
        EdgeFact::default(),
        sp(),
    )?;
    bc1.set_region_results(rc1, &[tc1])?;
    let mut mc1 = bc1.finish();
    mc1.remaps.push(NodeRemapInfo {
        node: r_nov,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(c_id.clone()),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    mc1.remaps.push(NodeRemapInfo {
        node: r_col,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: true,
        },
        cert: Some(c_id.clone()),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: true,
    });
    assert_refused(
        &mc1,
        AlgebraLawId::FixFusion,
        vec![th1.0, th2.0],
        &interner,
        &ctx,
    )?;
    assert_refused(
        &mc1,
        AlgebraLawId::FixFusion,
        vec![th2.0, th3.0],
        &interner,
        &ctx,
    )?;
    for ids in [
        vec![rng_emp.0, p_emp.0],
        vec![rng_nc.0, p_nc.0],
        vec![arr_1.0, p_a1.0],
        vec![arr_1.0, p_no.0],
    ] {
        assert_refused(&mc1, AlgebraLawId::GenUnfoldingPeel, ids, &interner, &ctx)?;
    }
    assert_refused(
        &mc1,
        AlgebraLawId::GenKeyOnlySplit,
        vec![r_nov.0, l_nov.0],
        &interner,
        &ctx,
    )?;
    assert_refused(
        &mc1,
        AlgebraLawId::GenKeyOnlySplit,
        vec![r_col.0, l_col.0],
        &interner,
        &ctx,
    )?;
    for ids in [vec![z_arr.0], vec![imp_pw.0], vec![gn_nc.0, add_nc.0]] {
        assert_refused(
            &mc1,
            AlgebraLawId::ConditionalCommuting,
            ids,
            &interner,
            &ctx,
        )?;
    }

    // 4. Group D1/D1b/D3/D4 refusal & edge branches
    let mut bd = ModuleBuilder::new();
    let (fd, rd, psd) = bd.begin_function(
        interner.intern("d_edges"),
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(f_arr(ZirType::Int)),
            ParamSpec::new(f_map_int()),
            ParamSpec::new(f_map_int()),
        ],
        true,
        sp(),
    )?;
    bd.set_entry(fd);
    let (_, c0d) = bd.emit_const(rd, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, c1d) = bd.emit_const(rd, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, c9d) = bd.emit_const(rd, ConstVal::Int(Int::from(9)), f_int(), sp())?;
    let (_, btd) = bd.emit_const(rd, ConstVal::Bool(true), f_bool(), sp())?;
    let (arr2_n, arr2) = bd.emit_prim(
        rd,
        PrimOp::ArrayMake,
        &[c0d, c1d],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (rng_ne_n, rng_ne) = bd.emit_prim(
        rd,
        PrimOp::RangeMake { inclusive: false },
        &[c0d, c1d],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (_, rng_p) = bd.emit_prim(
        rd,
        PrimOp::RangeMake { inclusive: false },
        &[psd[0], c1d],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (ac_ne, d0) = bd.emit_prim(
        rd,
        PrimOp::ArrayConcat,
        &[rng_ne, rng_p],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (ag_p, d1) = bd.emit_prim(rd, PrimOp::ArrayGet, &[rng_ne, c0d], f_int(), sp())?;
    let (ag_pm, d1b) = bd.emit_prim(rd, PrimOp::ArrayGet, &[psd[1], c0d], f_int(), sp())?;
    let (al_2, d2) = bd.emit_prim(rd, PrimOp::ArrayLen, &[arr2], f_int(), sp())?;
    let (al_pm, d2b) = bd.emit_prim(rd, PrimOp::ArrayLen, &[psd[1]], f_int(), sp())?;
    let (mg_p, d3) = bd.emit_prim(rd, PrimOp::MapGet, &[arr2, c0d], f_int(), sp())?;
    let (mg_pm, d3b) = bd.emit_prim(rd, PrimOp::MapGet, &[psd[2], c0d], f_int(), sp())?;
    let (p_add_b, p_aps) = bd.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, pa_r) = bd.emit_prim(p_add_b, PrimOp::Add, &[p_aps[0], c1d], f_int(), sp())?;
    bd.set_region_results(p_add_b, &[pa_r])?;
    let (_, l_add) = bd.emit_lambda(rd, p_add_b, 1, 1, &[], EdgeFact::default(), sp())?;
    let (p_eqb, p_eps) = bd.create_region(RegionKind::Lambda, &[ParamSpec::new(f_bool())])?;
    let (_, pe_r) = bd.emit_prim(p_eqb, PrimOp::Eq, &[p_eps[0], btd], f_bool(), sp())?;
    bd.set_region_results(p_eqb, &[pe_r])?;
    let (_, l_eqb) = bd.emit_lambda(rd, p_eqb, 1, 1, &[], EdgeFact::default(), sp())?;
    let (p_gt, p_gps) = bd.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, pg_r) = bd.emit_prim(p_gt, PrimOp::Gt, &[p_gps[0], c0d], f_bool(), sp())?;
    bd.set_region_results(p_gt, &[pg_r])?;
    let (_, l_gt) = bd.emit_lambda(rd, p_gt, 1, 1, &[], EdgeFact::default(), sp())?;
    let (p_par, p_pps) = bd.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, pp_r) = bd.emit_prim(p_par, PrimOp::Gt, &[p_pps[0], p_pps[0]], f_bool(), sp())?;
    bd.set_region_results(p_par, &[pp_r])?;
    let (_, l_par) = bd.emit_lambda(rd, p_par, 1, 1, &[], EdgeFact::default(), sp())?;
    let (arr_b_n, arr_b) =
        bd.emit_prim(rd, PrimOp::ArrayMake, &[btd], f_arr(ZirType::Bool), sp())?;
    let (arr_pm_n, arr_pm) =
        bd.emit_prim(rd, PrimOp::ArrayMake, &[psd[0]], f_arr(ZirType::Int), sp())?;
    let (m_bool_n, m_bool) = bd.emit_prim(rd, PrimOp::MapMake, &[c0d, btd], f_map_int(), sp())?;
    let (d20_nl, d4) =
        bd.emit_prim(rd, PrimOp::Discard, &[arr2, c0d], f_arr(ZirType::Int), sp())?;
    let (d20_np, d4b) = bd.emit_prim(
        rd,
        PrimOp::Discard,
        &[psd[1], psd[0]],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (d20_nc, d5) = bd.emit_prim(
        rd,
        PrimOp::Discard,
        &[arr2, l_add],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (d20_nr, d6) = bd.emit_prim(
        rd,
        PrimOp::Discard,
        &[arr2, l_eqb],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (d20_pr, d6b) = bd.emit_prim(
        rd,
        PrimOp::Discard,
        &[arr2, l_par],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (d20_nb, d7) = bd.emit_prim(
        rd,
        PrimOp::Discard,
        &[arr_b, l_gt],
        f_arr(ZirType::Bool),
        sp(),
    )?;
    let (d20_pe, d7b) = bd.emit_prim(
        rd,
        PrimOp::Discard,
        &[arr_pm, l_gt],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (d20_nf, d8) = bd.emit_prim(
        rd,
        PrimOp::Discard,
        &[rng_ne, l_gt],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (d20_mb, d8b) = bd.emit_prim(rd, PrimOp::Discard, &[m_bool, l_gt], f_map_int(), sp())?;
    let (d20_pf, d8c) = bd.emit_prim(
        rd,
        PrimOp::Discard,
        &[psd[1], l_gt],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (j3_nf, d9) = bd.emit_prim(
        rd,
        PrimOp::Join3,
        &[psd[2], psd[3], psd[0]],
        f_map_int(),
        sp(),
    )?;
    let (j3_ne, d10) =
        bd.emit_prim(rd, PrimOp::Join3, &[psd[2], psd[3], c0d], f_map_int(), sp())?;
    let (jd_d, d11) = bd.emit_prim(
        rd,
        PrimOp::JoinDiff,
        &[psd[2], psd[3], c0d],
        f_map_int(),
        sp(),
    )?;
    let (_, c4d) = bd.emit_const(rd, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (jn_nm, d12) = bd.emit_prim(
        rd,
        PrimOp::JoinNWay,
        &[psd[0], psd[1], psd[1]],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (jn_di, d13) = bd.emit_prim(
        rd,
        PrimOp::JoinNWay,
        &[c4d, psd[1], arr2],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (jn_nc, d14) = bd.emit_prim(
        rd,
        PrimOp::JoinNWay,
        &[c4d, arr2, arr2],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (rg_oob, d15) = bd.emit_prim(rd, PrimOp::RangeGet, &[rng_ne, c9d], f_int(), sp())?;
    let (rg_nb, d16) = bd.emit_prim(rd, PrimOp::RangeGet, &[rng_ne, btd], f_int(), sp())?;
    let (rg_pk, d16b) = bd.emit_prim(rd, PrimOp::RangeGet, &[rng_p, psd[0]], f_int(), sp())?;
    let (ag_oob, d17) = bd.emit_prim(rd, PrimOp::ArrayGet, &[arr2, c9d], f_int(), sp())?;
    let (ag_nb, d18) = bd.emit_prim(rd, PrimOp::ArrayGet, &[arr2, btd], f_int(), sp())?;
    let (ag_pk, d18b) = bd.emit_prim(rd, PrimOp::ArrayGet, &[arr2, psd[0]], f_int(), sp())?;
    let (_, m_1) = bd.emit_prim(rd, PrimOp::MapMake, &[c0d, c1d], f_map_int(), sp())?;
    let (_, m_dup) = bd.emit_prim(
        rd,
        PrimOp::MapMake,
        &[c0d, c1d, c0d, c9d],
        f_map_int(),
        sp(),
    )?;
    let (_, pw_imp) = bd.emit_prim(rd, PrimOp::Pow, &[psd[0], c1d], f_int(), sp())?;
    let (_, m_imp) = bd.emit_prim(
        rd,
        PrimOp::MapMake,
        &[c0d, c1d, c1d, pw_imp],
        f_map_int(),
        sp(),
    )?;
    let (mg_1, d19) = bd.emit_prim(rd, PrimOp::MapGet, &[m_1, c0d], f_int(), sp())?;
    let (mg_dup, d20) = bd.emit_prim(rd, PrimOp::MapGet, &[m_dup, c0d], f_int(), sp())?;
    let (mg_imp, d21) = bd.emit_prim(rd, PrimOp::MapGet, &[m_imp, c0d], f_int(), sp())?;
    let (mg_pk, d21b) = bd.emit_prim(rd, PrimOp::MapGet, &[m_dup, psd[0]], f_int(), sp())?;
    let (_, id_d) = emit_id_lam(&mut bd, rd)?;
    let (grp_n, grp_v) = bd.emit_prim(rd, PrimOp::Group, &[psd[1], id_d], f_map_int(), sp())?;
    let (mg_gu, d22) =
        bd.emit_prim(rd, PrimOp::MapGet, &[grp_v, c0d], EdgeFact::default(), sp())?;
    let (grp_n2, grp_v2) = bd.emit_prim(rd, PrimOp::Group, &[psd[1], id_d], f_map_int(), sp())?;
    let (mg_gu2, d22b) = bd.emit_prim(
        rd,
        PrimOp::MapGet,
        &[grp_v2, c0d],
        EdgeFact::default(),
        sp(),
    )?;
    let (ss_nc, d23) = bd.emit_prim(
        rd,
        PrimOp::SeqSort,
        &[psd[1], psd[0]],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (r_id2, rv_id2) = bd.emit_prim(
        rd,
        PrimOp::Reindex,
        &[psd[1], id_d],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (r_vf2, rv_vf2) = bd.emit_prim(
        rd,
        PrimOp::Reindex,
        &[rv_id2, id_d, id_d],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (_, fl_rev) = bd.emit_const(rd, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, fl_and) = bd.emit_const(rd, ConstVal::Int(Int::from(8 << 5)), f_int(), sp())?;
    let and_l = emit_bin_lam(&mut bd, rd, PrimOp::And, ZirType::Bool)?;
    let (rv_map, rvm_v) =
        bd.emit_prim(rd, PrimOp::SeqSort, &[psd[2], fl_rev], f_map_int(), sp())?;
    let (df_map, d24) = bd.emit_prim(
        rd,
        PrimOp::PrefixScan,
        &[rvm_v, fl_and, and_l],
        f_bool(),
        sp(),
    )?;
    let (df_2in, d25) = bd.emit_prim(
        rd,
        PrimOp::PrefixScan,
        &[rvm_v, fl_and, and_l],
        f_arr(ZirType::Bool),
        sp(),
    )?;
    let (_, td) = bd.emit_prim(
        rd,
        PrimOp::TupleMake,
        &[
            d0, d1, d1b, d2, d2b, d3, d3b, d4, d4b, d5, d6, d6b, d7, d7b, d8, d8b, d8c, d9, d10,
            d11, d12, d13, d14, d15, d16, d16b, d17, d18, d18b, d19, d20, d21, d21b, d22, d22b,
            d23, rv_vf2, d24, d25, grp_v,
        ],
        EdgeFact::default(),
        sp(),
    )?;
    bd.set_region_results(rd, &[td])?;
    let mut md = bd.finish();
    for dn in [
        d20_nl, d20_np, d20_nc, d20_nr, d20_pr, d20_nb, d20_pe, d20_nf, d20_mb, d20_pf,
    ] {
        md.remaps.push(NodeRemapInfo {
            node: dn,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    for gn in [grp_n, grp_n2] {
        md.remaps.push(NodeRemapInfo {
            node: gn,
            op: ZirRemapOp::Group,
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    md.remaps.push(NodeRemapInfo {
        node: r_id2,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(c_id),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    md.remaps.push(NodeRemapInfo {
        node: r_vf2,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: true,
        },
        cert: Some(c_aff1),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    for n in [ac_ne.0, ag_p.0, ag_pm.0, al_2.0, al_pm.0, mg_p.0, mg_pm.0] {
        assert_refused(
            &md,
            AlgebraLawId::EmptySingletonFam,
            vec![n],
            &interner,
            &ctx,
        )?;
    }
    for ids in [
        vec![arr2_n.0, d20_nl.0],
        vec![d20_np.0],
        vec![arr2_n.0, d20_nc.0],
        vec![arr2_n.0, d20_nr.0],
        vec![arr2_n.0, d20_pr.0],
        vec![arr_b_n.0, d20_nb.0],
        vec![arr_pm_n.0, d20_pe.0],
        vec![rng_ne_n.0, d20_nf.0],
        vec![m_bool_n.0, d20_mb.0],
        vec![d20_pf.0],
    ] {
        assert_refused(&md, AlgebraLawId::DiscardFamFusion, ids, &interner, &ctx)?;
    }
    for n in [j3_nf.0, j3_ne.0, jd_d.0, jn_nm.0, jn_di.0, jn_nc.0] {
        assert_refused(&md, AlgebraLawId::JoinEquivalence, vec![n], &interner, &ctx)?;
    }
    for n in [
        rg_oob.0, rg_nb.0, rg_pk.0, ag_oob.0, ag_nb.0, ag_pk.0, mg_1.0, mg_dup.0, mg_imp.0,
        mg_pk.0, mg_p.0, mg_pm.0, ag_p.0,
    ] {
        assert_refused(
            &md,
            AlgebraLawId::LookupThroughFam,
            vec![n],
            &interner,
            &ctx,
        )?;
    }
    assert_refused(
        &md,
        AlgebraLawId::LookupThroughGroup,
        vec![grp_n.0, mg_gu.0],
        &interner,
        &ctx,
    )?;
    assert_refused(
        &md,
        AlgebraLawId::LookupThroughGroup,
        vec![grp_n2.0, mg_gu2.0],
        &interner,
        &ctx,
    )?;
    assert_refused(
        &md,
        AlgebraLawId::OrderPreservingReindex,
        vec![ss_nc.0],
        &interner,
        &ctx,
    )?;
    for ids in [vec![ss_nc.0], vec![r_id2.0, r_vf2.0]] {
        assert_refused(&md, AlgebraLawId::RankPassBijection, ids, &interner, &ctx)?;
    }
    for ids in [vec![rv_map.0, df_map.0], vec![rv_map.0, df_2in.0]] {
        assert_refused(
            &md,
            AlgebraLawId::OrderReversalDualFold,
            ids,
            &interner,
            &ctx,
        )?;
    }
    Ok(())
}

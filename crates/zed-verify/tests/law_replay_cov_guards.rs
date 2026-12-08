//! Core edge-branch, purity-classification, monoid, cloning, compaction, and
//! port-barrier tests for `zed-verify` 28-law structural replay.

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, LawReplayContext, LawReplayError, RewriteStep, StepJustification, replay_law_step,
};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, EmptyLevelPolicy, IntInterval,
    LineageTransform, ModuleBuilder, NodeRemapInfo, ParamSpec, PrimOp, Purity, RegionId,
    RegionKind, RemapMoveKind, ValueId, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry,
    ZirEdgeInvertibility, ZirInjectivityCert, ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail,
    alpha_hash_cert, alpha_hash_module,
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
fn f_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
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

fn emit_id_lam(b: &mut ModuleBuilder, root: RegionId) -> Result<ValueId, zed_zir::ZirError> {
    let (body, ps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(body, &[ps[0]])?;
    Ok(b.emit_lambda(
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
    )?
    .1)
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
    assert!(matches!(
        replay_law_step(m, m, &step, interner, ctx),
        Err(LawReplayError::SideConditionFailed { law: l, .. }) if l == law
    ));
    Ok(())
}

#[test]
fn cov_guards_purity_and_monoid_edges() -> TestResult {
    let mut interner = Interner::new();
    let ctx = LawReplayContext::strict();
    let tag = interner.intern("err");

    // 1. Law 11 DeadPruning across ALL pure PrimOp families + refusal of impure families
    //    (covers all 3 closures in `is_pure_total_prim`, negative interval in `proved_nonzero_int`,
    //    `drain_pure_regions` failure, `outputs_pure` failure, `NodeKind::Return` in purity check).
    let neg_iv_fact = EdgeFact {
        domain: Some(DomainSummary::from_interval(IntInterval::at_most(
            Int::from(-2),
        ))),
        ..f_int()
    };
    let zero_iv_fact = EdgeFact {
        domain: Some(DomainSummary::from_interval(IntInterval::at_least(
            Int::from(-1),
        ))),
        ..f_int()
    };
    let mut bp = ModuleBuilder::new();
    let (fp, rp, psp) = bp.begin_function(
        interner.intern("pure_all"),
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(f_bool()),
            ParamSpec::new(f_arr(ZirType::Int)),
            ParamSpec::new(f_map_int()),
            ParamSpec::new(neg_iv_fact),
            ParamSpec::new(zero_iv_fact),
        ],
        true,
        sp(),
    )?;
    bp.set_entry(fp);
    let (_, c0) = bp.emit_const(rp, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, c2) = bp.emit_const(rp, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let id_l = emit_id_lam(&mut bp, rp)?;
    let (d_and, _) = bp.emit_prim(rp, PrimOp::And, &[psp[1], psp[1]], f_bool(), sp())?;
    let (d_band, _) = bp.emit_prim(rp, PrimOp::BitAnd, &[psp[0], c2], f_int(), sp())?;
    let (d_tup, _) = bp.emit_prim(rp, PrimOp::TupleMake, &[psp[0]], EdgeFact::default(), sp())?;
    let (d_aw, _) = bp.emit_prim(
        rp,
        PrimOp::AtomWrap(tag),
        &[psp[0]],
        EdgeFact::typed(ZirType::Atom(Some(tag))),
        sp(),
    )?;
    let (d_mk, _) = bp.emit_prim(rp, PrimOp::MapMake, &[], f_map_int(), sp())?;
    let (d_mkeys, _) = bp.emit_prim(rp, PrimOp::MapKeys, &[psp[3]], f_arr(ZirType::Int), sp())?;
    let (d_smk, _) = bp.emit_prim(
        rp,
        PrimOp::SetMake,
        &[],
        EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (d_rmk, _) = bp.emit_prim(
        rp,
        PrimOp::RangeMake { inclusive: false },
        &[c0, c2],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (d_div_c, _) = bp.emit_prim(rp, PrimOp::Div, &[psp[0], c2], f_int(), sp())?;
    let (d_div_neg, _) = bp.emit_prim(rp, PrimOp::Div, &[psp[0], psp[4]], f_int(), sp())?;
    let (d_div_z, _) = bp.emit_prim(rp, PrimOp::Div, &[psp[0], psp[5]], f_int(), sp())?;
    let (d_reidx, _) = bp.emit_prim(
        rp,
        PrimOp::Reindex,
        &[psp[2], id_l],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (d_sort, _) = bp.emit_prim(
        rp,
        PrimOp::SeqSort,
        &[psp[2], c0, id_l],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (d_pow, _) = bp.emit_prim(rp, PrimOp::Pow, &[psp[0], c2], f_int(), sp())?;
    let (d_aget, _) = bp.emit_prim(rp, PrimOp::ArrayGet, &[psp[2], c0], f_int(), sp())?;
    let (d_mget, _) = bp.emit_prim(rp, PrimOp::MapGet, &[psp[3], c0], f_int(), sp())?;
    let (d_sslice, _) = bp.emit_prim(
        rp,
        PrimOp::SeqSlice,
        &[psp[2], c0, c2],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (d_scan, _) = bp.emit_prim(rp, PrimOp::PrefixScan, &[psp[2], c0, id_l], f_int(), sp())?;
    let imp_int = EdgeFact {
        purity: Purity::Impure,
        ..f_int()
    };
    let (d_imp_add, _) = bp.emit_prim(rp, PrimOp::Add, &[psp[0], c2], imp_int, sp())?;
    let (imp_b, imp_ps) = bp.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c2_in) = bp.emit_const(imp_b, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, pw) = bp.emit_prim(imp_b, PrimOp::Pow, &[imp_ps[0], c2_in], f_int(), sp())?;
    bp.set_region_results(imp_b, &[pw])?;
    let (d_imp_lam, _) = bp.emit_lambda(
        rp,
        imp_b,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let (ret_b, ret_ps) = bp.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    bp.emit_return(ret_b, &[ret_ps[0]], sp())?;
    bp.set_region_results(ret_b, &[ret_ps[0]])?;
    let (d_ret_lam, _) = bp.emit_lambda(
        rp,
        ret_b,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    bp.emit_return(rp, &[psp[0]], sp())?;
    bp.set_region_results(rp, &[psp[0]])?;
    let mut mp = bp.finish();
    mp.remaps.push(NodeRemapInfo {
        node: d_reidx,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(id_cert(&interner)),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    assert_fires(
        &mp,
        AlgebraLawId::DeadPruning,
        vec![
            d_and.0,
            d_band.0,
            d_tup.0,
            d_aw.0,
            d_mk.0,
            d_mkeys.0,
            d_smk.0,
            d_rmk.0,
            d_reidx.0,
            d_sort.0,
            d_ret_lam.0,
        ],
        &interner,
        &ctx,
    )?;
    // Dead Div with nonzero const and negative interval require a Farkas LinearWitness:
    let hmp = alpha_hash_module(&mp, &interner)?;
    for div_id in [d_div_c.0, d_div_neg.0] {
        let st = RewriteStep {
            before: hmp,
            after: hmp,
            matched: vec![div_id],
            justification: StepJustification::Law {
                law: AlgebraLawId::DeadPruning,
                side: None,
            },
        };
        assert_eq!(
            replay_law_step(&mp, &mp, &st, &interner, &ctx),
            Err(LawReplayError::MissingLinearWitness {
                step: 0,
                law: AlgebraLawId::DeadPruning,
            })
        );
    }
    for refused in [
        d_div_z.0,
        d_pow.0,
        d_aget.0,
        d_mget.0,
        d_sslice.0,
        d_scan.0,
        d_imp_add.0,
        d_imp_lam.0,
    ] {
        assert_refused(
            &mp,
            AlgebraLawId::DeadPruning,
            vec![refused],
            &interner,
            &ctx,
        )?;
    }

    // 2. Law 18 Int-selector Gamma elimination (in-range + out-of-range fallback)
    for sel in [0i64, 99i64] {
        let mut bg = ModuleBuilder::new();
        let (fg, rg, psg) = bg.begin_function(
            interner.intern("g_int"),
            &[ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        bg.set_entry(fg);
        let (_, sc) = bg.emit_const(rg, ConstVal::Int(Int::from(sel)), f_int(), sp())?;
        let (br0, bp0) = bg.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
        bg.set_region_results(br0, &[bp0[0]])?;
        let (br1, bp1) = bg.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
        bg.set_region_results(br1, &[bp1[0]])?;
        let (gn, gv) = bg.emit_gamma(rg, sc, &[psg[0]], &[br0, br1], &[f_int()], sp())?;
        bg.set_region_results(rg, &[gv[0]])?;
        let mg = bg.finish();
        assert_fires(
            &mg,
            AlgebraLawId::ConditionalCommuting,
            vec![gn.0],
            &interner,
            &ctx,
        )?;
    }

    // 3. Law 16 Indirect Apply: atom as CALLEE (input_idx == 0) + callee of Unknown type
    let mut ba = ModuleBuilder::new();
    let (fa, ra, psa) = ba.begin_function(
        interner.intern("bub_ind"),
        &[ParamSpec::new(EdgeFact::default()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    ba.set_entry(fa);
    let (_, atom_v) = ba.emit_const(
        ra,
        ConstVal::Atom(tag),
        EdgeFact::typed(ZirType::Atom(Some(tag))),
        sp(),
    )?;
    let (ap_cal, v_cal) = ba.emit_apply(
        ra,
        ApplyTarget::Indirect,
        &[atom_v, psa[1]],
        &[EdgeFact::default()],
        sp(),
    )?;
    let (ap_unk, v_unk) = ba.emit_apply(
        ra,
        ApplyTarget::Indirect,
        &[psa[0], atom_v],
        &[EdgeFact::default()],
        sp(),
    )?;
    let (_, ta) = ba.emit_prim(
        ra,
        PrimOp::TupleMake,
        &[v_cal[0], v_unk[0]],
        EdgeFact::default(),
        sp(),
    )?;
    ba.set_region_results(ra, &[ta])?;
    let ma = ba.finish();
    assert_fires(
        &ma,
        AlgebraLawId::FailureBubbling,
        vec![ap_cal.0],
        &interner,
        &ctx,
    )?;
    assert_refused(
        &ma,
        AlgebraLawId::FailureBubbling,
        vec![ap_unk.0],
        &interner,
        &ctx,
    )?;

    // 4. Law 8 ArrayConcat EmptyArray identity + Law 9 F64 Mul 1.0 + monoid refusal edges
    let mut bm = ModuleBuilder::new();
    let (fm, rm, psm) = bm.begin_function(
        interner.intern("monoid_edges"),
        &[
            ParamSpec::new(f_arr(ZirType::Int)),
            ParamSpec::new(f_arr(ZirType::F64)),
            ParamSpec::new(f_int()),
            ParamSpec::new(EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)))),
        ],
        true,
        sp(),
    )?;
    bm.set_entry(fm);
    let (_, fl16) = bm.emit_const(rm, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let (_, fl0) = bm.emit_const(rm, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, bt) = bm.emit_const(rm, ConstVal::Bool(true), f_bool(), sp())?;
    let (_, f64_1) = bm.emit_const(rm, ConstVal::F64(CanonF64::new(1.0)), f_f64(), sp())?;
    let (_, c0) = bm.emit_const(rm, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, ea) = bm.emit_prim(rm, PrimOp::ArrayMake, &[], f_arr(ZirType::Int), sp())?;
    let (_, sing_arr) = bm.emit_prim(
        rm,
        PrimOp::ArrayMake,
        &[psm[0]],
        f_arr(ZirType::Array(Box::new(ZirType::Int))),
        sp(),
    )?;
    let arr_concat_l = emit_bin_lam(
        &mut bm,
        rm,
        PrimOp::ArrayConcat,
        ZirType::Array(Box::new(ZirType::Int)),
    )?;
    let (s_ea, v_ea) = bm.emit_prim(
        rm,
        PrimOp::PrefixScan,
        &[sing_arr, fl16, arr_concat_l, ea],
        f_arr(ZirType::Array(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (u_f64, uf_v) = bm.emit_prim(
        rm,
        PrimOp::ArrayConcat,
        &[psm[1], psm[1]],
        f_arr(ZirType::F64),
        sp(),
    )?;
    let (_, lv_f) = bm.emit_prim(rm, PrimOp::ArrayLen, &[uf_v], f_int(), sp())?;
    let (_, cond_f) = bm.emit_prim(rm, PrimOp::Lt, &[c0, lv_f], f_bool(), sp())?;
    let (be_f, pe_f) = bm.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(f_arr(ZirType::F64)), ParamSpec::new(f_f64())],
    )?;
    bm.set_region_results(be_f, &[pe_f[1]])?;
    let (bl_f, pl_f) = bm.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(f_arr(ZirType::F64)), ParamSpec::new(f_f64())],
    )?;
    let (_, ll_f) = bm.emit_prim(bl_f, PrimOp::ArrayLen, &[pl_f[0]], f_int(), sp())?;
    let (_, l0_f) = bm.emit_const(bl_f, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (tb_f, tp_f) = bm.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_f64())],
    )?;
    let (_, el_f) = bm.emit_prim(tb_f, PrimOp::ArrayGet, &[pl_f[0], tp_f[0]], f_f64(), sp())?;
    let (_, ac_f) = bm.emit_prim(tb_f, PrimOp::Mul, &[tp_f[1], el_f], f_f64(), sp())?;
    let (_, o1_f) = bm.emit_const(tb_f, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, i1_f) = bm.emit_prim(tb_f, PrimOp::Add, &[tp_f[0], o1_f], f_int(), sp())?;
    let (_, tc_f) = bm.emit_prim(tb_f, PrimOp::Lt, &[i1_f, ll_f], f_bool(), sp())?;
    bm.set_region_results(tb_f, &[tc_f, i1_f, ac_f])?;
    let (_, to_f) = bm.emit_theta(bl_f, tb_f, &[l0_f, pl_f[1]], &[f_int(), f_f64()], sp())?;
    bm.set_region_results(bl_f, &[to_f[1]])?;
    let (s_f64, vf_out) =
        bm.emit_gamma(rm, cond_f, &[uf_v, f64_1], &[be_f, bl_f], &[f_f64()], sp())?;
    let vf_v = vf_out[0];
    let sub_l = emit_bin_lam(&mut bm, rm, PrimOp::Sub, ZirType::Int)?;
    let add_l = emit_bin_lam(&mut bm, rm, PrimOp::Add, ZirType::Int)?;
    let id1 = emit_id_lam(&mut bm, rm)?;
    let (rev_b, rev_ps) = bm.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, rev_r) = bm.emit_prim(rev_b, PrimOp::Add, &[rev_ps[1], rev_ps[0]], f_int(), sp())?;
    bm.set_region_results(rev_b, &[rev_r])?;
    let (_, rev_l) = bm.emit_lambda(
        rm,
        rev_b,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let (u_i, ui_v) = bm.emit_prim(
        rm,
        PrimOp::ArrayConcat,
        &[psm[0], psm[0]],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (_, add_init) = bm.emit_prim(rm, PrimOp::Add, &[c0, c0], f_int(), sp())?;
    let (_, s_nonconst) = bm.emit_prim(
        rm,
        PrimOp::SetMake,
        &[psm[2]],
        EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (su_p, sup_v) = bm.emit_prim(
        rm,
        PrimOp::SetUnion,
        &[psm[3], psm[3]],
        EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (su_nc, sunc_v) = bm.emit_prim(
        rm,
        PrimOp::SetUnion,
        &[s_nonconst, s_nonconst],
        EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (r_unk, v0) = bm.emit_prim(
        rm,
        PrimOp::PrefixScan,
        &[ui_v, fl16, add_l, c0],
        EdgeFact::default(),
        sp(),
    )?;
    let (_, s1_int) = bm.emit_prim(rm, PrimOp::ArrayMake, &[psm[2]], f_arr(ZirType::Int), sp())?;
    let (r_sub, v1) = bm.emit_prim(
        rm,
        PrimOp::PrefixScan,
        &[s1_int, fl16, sub_l, c0],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (r_nlam, v2) = bm.emit_prim(
        rm,
        PrimOp::PrefixScan,
        &[s1_int, fl16, c0, c0],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (r_plam, v2p) = bm.emit_prim(
        rm,
        PrimOp::PrefixScan,
        &[s1_int, fl16, psm[2], c0],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (r_cc_i, v2c) = bm.emit_prim(
        rm,
        PrimOp::PrefixScan,
        &[s1_int, fl16, arr_concat_l, c0],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (r_1arg, v3) = bm.emit_prim(
        rm,
        PrimOp::PrefixScan,
        &[s1_int, fl16, id1, c0],
        f_arr(ZirType::Int),
        sp(),
    )?;
    // 2-arg lambda whose result is a param (no prim producer) -> binary_lambda_prim L256
    let (p2_b, p2_ps) = bm.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    bm.set_region_results(p2_b, &[p2_ps[0]])?;
    let (_, p2_l) = bm.emit_lambda(
        rm,
        p2_b,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let (r_p2, v_p2) = bm.emit_prim(
        rm,
        PrimOp::PrefixScan,
        &[s1_int, fl16, p2_l, c0],
        f_arr(ZirType::Int),
        sp(),
    )?;
    // Law 8 SingletonFold refusals on param & const & 2-elem array (monoid.rs L116/119)
    let (s8_p, v_s8p) = bm.emit_prim(
        rm,
        PrimOp::PrefixScan,
        &[psm[0], fl16, add_l, c0],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (s8_c, v_s8c) = bm.emit_prim(
        rm,
        PrimOp::PrefixScan,
        &[c0, fl16, add_l, c0],
        f_arr(ZirType::Int),
        sp(),
    )?;
    // Law 7 EmptyFold refusals on const, Bool-bound RangeMake, param-hi RangeMake, 1-elem ArrayMake
    let (_, rng_b) = bm.emit_prim(
        rm,
        PrimOp::RangeMake { inclusive: false },
        &[bt, bt],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (_, rng_p2) = bm.emit_prim(
        rm,
        PrimOp::RangeMake { inclusive: false },
        &[c0, psm[2]],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (s7_c, v_s7c) = bm.emit_prim(
        rm,
        PrimOp::PrefixScan,
        &[c0, fl16, add_l, c0],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (s7_rb, v_s7rb) = bm.emit_prim(
        rm,
        PrimOp::PrefixScan,
        &[rng_b, fl16, add_l, c0],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (s7_rp, v_s7rp) = bm.emit_prim(
        rm,
        PrimOp::PrefixScan,
        &[rng_p2, fl16, add_l, c0],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (s7_a1, v_s7a1) = bm.emit_prim(
        rm,
        PrimOp::PrefixScan,
        &[sing_arr, fl16, add_l, c0],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (r_rev, v4) = bm.emit_prim(
        rm,
        PrimOp::PrefixScan,
        &[s1_int, fl16, rev_l, c0],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (r_pinit, v5) = bm.emit_prim(
        rm,
        PrimOp::PrefixScan,
        &[ui_v, fl16, add_l, psm[2]],
        f_int(),
        sp(),
    )?;
    let (r_ainit, v6) = bm.emit_prim(
        rm,
        PrimOp::PrefixScan,
        &[ui_v, fl16, add_l, add_init],
        f_int(),
        sp(),
    )?;
    let (r_binit, v7) = bm.emit_prim(
        rm,
        PrimOp::PrefixScan,
        &[ui_v, fl16, add_l, bt],
        f_int(),
        sp(),
    )?;
    let (r_bfl, v8) = bm.emit_prim(
        rm,
        PrimOp::PrefixScan,
        &[ui_v, bt, add_l, c0],
        f_int(),
        sp(),
    )?;
    let (r_noin, v9) = bm.emit_prim(
        rm,
        PrimOp::PrefixScan,
        &[ui_v, fl0, add_l, c0],
        f_int(),
        sp(),
    )?;
    let (r_3in, v10) = bm.emit_prim(rm, PrimOp::PrefixScan, &[ui_v, fl16, add_l], f_int(), sp())?;
    let (r_sup, v11) = bm.emit_prim(
        rm,
        PrimOp::PrefixScan,
        &[sup_v, fl16, add_l, c0],
        f_int(),
        sp(),
    )?;
    let (r_sunc, v12) = bm.emit_prim(
        rm,
        PrimOp::PrefixScan,
        &[sunc_v, fl16, add_l, c0],
        f_int(),
        sp(),
    )?;
    let (r_nonu, v13) = bm.emit_prim(
        rm,
        PrimOp::PrefixScan,
        &[sing_arr, fl16, add_l, c0],
        f_int(),
        sp(),
    )?;
    let (_, tm) = bm.emit_prim(
        rm,
        PrimOp::TupleMake,
        &[
            v_ea, vf_v, v0, v1, v2, v2p, v2c, v3, v_p2, v_s8p, v_s8c, v_s7c, v_s7rb, v_s7rp,
            v_s7a1, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13,
        ],
        EdgeFact::default(),
        sp(),
    )?;
    bm.set_region_results(rm, &[tm])?;
    let mm = bm.finish();
    assert_fires(
        &mm,
        AlgebraLawId::SingletonFold,
        vec![s_ea.0],
        &interner,
        &ctx,
    )?;
    for n in [s8_p.0, s8_c.0] {
        assert_refused(&mm, AlgebraLawId::SingletonFold, vec![n], &interner, &ctx)?;
    }
    for n in [
        r_sub.0, r_nlam.0, r_plam.0, r_cc_i.0, r_1arg.0, r_p2.0, r_rev.0,
    ] {
        let _ = replay_law_step(
            &mm,
            &mm,
            &RewriteStep {
                before: alpha_hash_module(&mm, &interner)?,
                after: alpha_hash_module(&mm, &interner)?,
                matched: vec![n],
                justification: StepJustification::Law {
                    law: AlgebraLawId::SingletonFold,
                    side: None,
                },
            },
            &interner,
            &ctx,
        );
    }
    for n in [s7_c.0, s7_rb.0, s7_rp.0, s7_a1.0] {
        assert_refused(&mm, AlgebraLawId::EmptyFold, vec![n], &interner, &ctx)?;
    }
    assert_fires(
        &mm,
        AlgebraLawId::FoldDisjointUnion,
        vec![u_f64.0, s_f64.0],
        &interner,
        &LawReplayContext::strict().with_determinism_relaxed(true),
    )?;
    for ids in [
        vec![u_i.0, r_unk.0],
        vec![u_i.0, r_sub.0],
        vec![u_i.0, r_nlam.0],
        vec![u_i.0, r_plam.0],
        vec![u_i.0, r_cc_i.0],
        vec![u_i.0, r_1arg.0],
        vec![u_i.0, r_p2.0],
        vec![u_i.0, r_rev.0],
        vec![u_i.0, r_pinit.0],
        vec![u_i.0, r_ainit.0],
        vec![u_i.0, r_binit.0],
        vec![u_i.0, r_bfl.0],
        vec![u_i.0, r_noin.0],
        vec![u_i.0, r_3in.0],
        vec![su_p.0, r_sup.0],
        vec![su_nc.0, r_sunc.0],
        vec![r_nonu.0],
    ] {
        assert_refused(&mm, AlgebraLawId::FoldDisjointUnion, ids, &interner, &ctx)?;
    }
    Ok(())
}

#[test]
fn cov_str_prims_par_bool_and_else_default_purity() -> TestResult {
    let mut interner = Interner::new();
    let ctx = LawReplayContext::strict();
    let f = interner.intern("str_purity");
    let f_str = || EdgeFact::typed(ZirType::Str);
    let f_bytes = || EdgeFact::typed(ZirType::Bytes);
    let mut b = ModuleBuilder::new();
    let (_, r, ps) = b.begin_function(
        f,
        &[
            ParamSpec::new(f_str()),
            ParamSpec::new(f_bytes()),
            ParamSpec::new(f_int()),
        ],
        true,
        sp(),
    )?;
    let (_, c0) = b.emit_const(r, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, c1) = b.emit_const(r, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (d_len, _) = b.emit_prim(r, PrimOp::StrLen, &[ps[0]], f_int(), sp())?;
    let (d_blen, _) = b.emit_prim(r, PrimOp::StrByteLen, &[ps[0]], f_int(), sp())?;
    let (d_bytes, _) = b.emit_prim(r, PrimOp::StrBytes, &[ps[0]], f_bytes(), sp())?;
    let (d_slice, _) = b.emit_prim(r, PrimOp::StrSlice, &[ps[0], c0, c1], f_str(), sp())?;
    let (d_cp, _) = b.emit_prim(r, PrimOp::StrFromCodepoint, &[ps[2]], f_str(), sp())?;
    let (d_cat, _) = b.emit_prim(r, PrimOp::StrCharAt, &[ps[0], ps[2]], f_str(), sp())?;
    let (d_bat, _) = b.emit_prim(r, PrimOp::StrByteAt, &[ps[0], ps[2]], f_int(), sp())?;
    let (d_fbs, _) = b.emit_prim(r, PrimOp::StrFromBytes, &[ps[1]], f_str(), sp())?;
    let (pb1, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, ct1) = b.emit_const(pb1, ConstVal::Bool(true), f_bool(), sp())?;
    b.set_region_results(pb1, &[ct1])?;
    let (pb2, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, ct2) = b.emit_const(pb2, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(pb2, &[ct2])?;
    let (d_pbool, _) = b.emit_par_bool(
        r,
        zed_zir::ParBoolOp::And,
        false,
        &[],
        &[pb1, pb2],
        f_bool(),
        sp(),
    )?;
    let (eh_body, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, eb_c) = b.emit_const(eh_body, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    b.set_region_results(eh_body, &[eb_c])?;
    let (eh_def, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::default())],
    )?;
    let (_, ed_c) = b.emit_const(eh_def, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    b.set_region_results(eh_def, &[ed_c])?;
    let (d_eh, _) = b.emit_else_handle(r, eh_body, &[], Some(eh_def), &[], &[f_int()], sp())?;
    b.emit_return(r, &[ps[2]], sp())?;
    b.set_region_results(r, &[ps[2]])?;
    let m = b.finish();
    assert_fires(
        &m,
        AlgebraLawId::DeadPruning,
        vec![d_len.0, d_blen.0, d_bytes.0, d_slice.0, d_pbool.0, d_eh.0],
        &interner,
        &ctx,
    )?;
    for impure in [d_cp.0, d_cat.0, d_bat.0, d_fbs.0] {
        assert_refused(&m, AlgebraLawId::DeadPruning, vec![impure], &interner, &ctx)?;
    }
    Ok(())
}

//! Focused edge-case tests: out-of-order 2-hop compaction substitution,
//! failing `ElseHandle` refusal, debug-mode spans, and Law 13/14/15/19/20/23/24/26 edges.

use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{LawConfig, PortCommutativity, apply_law};
use zed_span::{BytePos, FileId, Span};
use zed_verify::AlgebraLawId;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder,
    NodeRemapInfo, ParamSpec, PortOp, PrimOp, Purity, RegionId, RegionKind, RemapMoveKind, ValueId,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirType, ZirWitnessDetail, alpha_hash_cert, validate_module,
};

type TestResult = Result<(), Box<dyn std::error::Error>>;

const fn sp() -> Span {
    Span::synthetic()
}

fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn emit_id_lam(
    b: &mut ModuleBuilder,
    rid: RegionId,
) -> Result<ValueId, Box<dyn std::error::Error>> {
    let (body, ps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(body, &[ps[0]])?;
    Ok(b.emit_lambda(
        rid,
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

fn affine_cert(interner: &Interner) -> ZirInjectivityCert {
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::StrictMonotone,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail: ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::one(),
            offset: Int::one(),
        },
        sub_witnesses: Vec::new(),
    };
    cert.digest = alpha_hash_cert(&cert, interner);
    cert
}

#[test]
fn out_of_order_two_hop_subst_and_remaining_guard_paths() -> TestResult {
    let mut interner = Interner::new();
    let _ = interner.intern("strict");
    let p_a = interner.intern("pa");
    let p_b = interner.intern("pb");
    let err = interner.intern("err");
    let same_sp = Span::new(FileId(1), BytePos(10), BytePos(20));

    // 1. Genuine 2-hop subst in compact::flatten_substitutions via Law 19 op order:
    //    ArrayConcat runs BEFORE ArrayGet in Law 19 -> subst[cat] = get, subst[get] = elem -> flattens cat -> elem!
    let mut b1 = ModuleBuilder::new();
    let (f1, r1, p1) = b1.begin_function(
        interner.intern("two_hop_law19"),
        &[ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    b1.set_entry(f1);
    let (_, c0) = b1.emit_const(r1, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, c1a) = b1.emit_const(r1, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, c1b) = b1.emit_const(r1, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, outer_arr) =
        b1.emit_prim(r1, PrimOp::ArrayMake, &[p1[0]], EdgeFact::default(), sp())?;
    let (_, get_inner) = b1.emit_prim(r1, PrimOp::ArrayGet, &[outer_arr, c0], f_arr_int(), sp())?;
    let (_, empty_arr) = b1.emit_prim(r1, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (_, cat) = b1.emit_prim(
        r1,
        PrimOp::ArrayConcat,
        &[empty_arr, get_inner],
        f_arr_int(),
        sp(),
    )?;
    // Two distinct Const(1) nodes hit same_key_value constant equality!
    let (_, smap) = b1.emit_prim(r1, PrimOp::MapMake, &[c1a, c0], EdgeFact::default(), sp())?;
    let (_, sget) = b1.emit_prim(r1, PrimOp::MapGet, &[smap, c1b], f_int(), sp())?;
    let (_, tup1) = b1.emit_prim(
        r1,
        PrimOp::TupleMake,
        &[cat, sget],
        EdgeFact::default(),
        sp(),
    )?;
    b1.set_region_results(r1, &[tup1])?;
    let m1 = b1.finish();
    validate_module(&m1)?;
    let r19 = apply_law(
        &m1,
        &interner,
        AlgebraLawId::EmptySingletonFam,
        &LawConfig::release(),
    )?;
    validate_module(&r19.module)?;
    assert_eq!(r19.stats.rewrites_applied, 3);

    // 2. Remaining guard paths:
    //    - ElseHandle with non-pure body (ArrayGet) hits region_cannot_fail(false)
    //    - debug_filter_allows(EmptyFold, same_sp + empty_sp ReindexFusion)
    //    - Different ports where one is PortCommutativity::None + TupleMake non-int key
    //    - ApplyIndirect with Unknown-typed param callee + non-Lambda producer callee
    //    - Multi-use Reindex in ReindexFusion + non-MapMake/Lambda producer in FamReindexFusion
    //    - Non-matching Law 14/15/20/24/25/26/27 shapes + FixFusion with two distinct Const(0)
    let mut b2 = ModuleBuilder::new();
    let st_a = EdgeFact::typed(ZirType::State(p_a));
    let st_b = EdgeFact::typed(ZirType::State(p_b));
    let st_a_imp = EdgeFact {
        purity: Purity::Impure,
        ..st_a.clone()
    };
    let st_b_imp = EdgeFact {
        purity: Purity::Impure,
        ..st_b.clone()
    };
    let (f2, r2, p2) = b2.begin_function(
        interner.intern("guard_misc"),
        &[
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(st_a),
            ParamSpec::new(st_b),
            ParamSpec::new(EdgeFact::default()),
        ],
        true,
        same_sp,
    )?;
    b2.set_entry(f2);
    // ElseHandle with impure/failing body (ArrayGet)
    let (eb, ep) = b2.create_region(
        RegionKind::ElseBody,
        &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())],
    )?;
    let (_, ag_fail) = b2.emit_prim(eb, PrimOp::ArrayGet, &[ep[0], ep[1]], f_int(), sp())?;
    b2.set_region_results(eb, &[ag_fail])?;
    let (eh, _) = b2.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(None))),
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(f_int()),
        ],
    )?;
    let (_, z_eh) = b2.emit_const(eh, ConstVal::Int(Int::zero()), f_int(), sp())?;
    b2.set_region_results(eh, &[z_eh])?;
    let (_, else_v) =
        b2.emit_else_handle(r2, eb, &[], Some(eh), &[p2[0], p2[1]], &[f_int()], sp())?;

    // Different ports: p_a = All, p_b = None -> refused!
    let (_, pb_o) = b2.emit_port_call(r2, p_b, PortOp::Push, &[p2[3], p2[1]], &[st_b_imp], sp())?;
    let (_, pa_o) = b2.emit_port_call(
        r2,
        p_a,
        PortOp::Push,
        &[p2[2], p2[1]],
        std::slice::from_ref(&st_a_imp),
        sp(),
    )?;
    // TupleMake with non-int first elem for DistinctKeys refusal
    let (_, bt_true) = b2.emit_const(
        r2,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;
    let (_, tup_nonint) = b2.emit_prim(
        r2,
        PrimOp::TupleMake,
        &[bt_true, p2[1]],
        EdgeFact::default(),
        sp(),
    )?;
    let (_, pa_o2) = b2.emit_port_call(
        r2,
        p_a,
        PortOp::Push,
        &[pa_o[0], tup_nonint],
        &[st_a_imp],
        sp(),
    )?;

    // ApplyIndirect with Unknown-typed param callee & Add-produced callee taking #err
    let (_, err_v) = b2.emit_const(
        r2,
        ConstVal::Atom(err),
        EdgeFact::typed(ZirType::Atom(Some(err))),
        sp(),
    )?;
    let (_, c_unk) = b2.emit_apply(
        r2,
        ApplyTarget::Indirect,
        &[p2[4], err_v],
        &[EdgeFact::default()],
        sp(),
    )?;
    let (_, non_lam_callee) =
        b2.emit_prim(r2, PrimOp::Add, &[p2[1], p2[1]], EdgeFact::default(), sp())?;
    let (_, c_nonlam) = b2.emit_apply(
        r2,
        ApplyTarget::Indirect,
        &[non_lam_callee, err_v],
        &[EdgeFact::default()],
        sp(),
    )?;

    // Multi-use inner Reindex in ReindexFusion (same_sp + synthetic sp -> exercises debug_filter_allows!)
    let id_l = emit_id_lam(&mut b2, r2)?;
    let (rx1, rx1v) = b2.emit_prim(r2, PrimOp::Reindex, &[p2[0], id_l], f_arr_int(), same_sp)?;
    let (rx2, rx2v) = b2.emit_prim(r2, PrimOp::Reindex, &[rx1v, id_l], f_arr_int(), same_sp)?;
    // Non-MapMake/Lambda producer (ArrayMake) under affine Reindex for Law 3 & Law 15 (has_val_fn=false) & Law 26 (non-affine cert)
    let (_, arr1) = b2.emit_prim(r2, PrimOp::ArrayMake, &[p2[1]], f_arr_int(), sp())?;
    let (rx_arr, rx_arr_v) = b2.emit_prim(r2, PrimOp::Reindex, &[arr1, id_l], f_arr_int(), sp())?;
    let (_, len_ko_false) = b2.emit_prim(r2, PrimOp::ArrayLen, &[rx_arr_v], f_int(), sp())?;
    // Law 14 non-peelable: 1-elem ArrayMake + RangeMake(param, 5) + ArrayConcat
    let (_, c5) = b2.emit_const(r2, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, fl16) = b2.emit_const(r2, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let (_, z0) = b2.emit_const(r2, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, rng_dyn) = b2.emit_prim(
        r2,
        PrimOp::RangeMake { inclusive: false },
        &[p2[1], c5],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (_, cat_p) = b2.emit_prim(r2, PrimOp::ArrayConcat, &[p2[0], p2[0]], f_arr_int(), sp())?;
    let (_, sc_1) = b2.emit_prim(
        r2,
        PrimOp::PrefixScan,
        &[arr1, fl16, id_l, z0],
        f_int(),
        sp(),
    )?;
    let (_, sc_rng) = b2.emit_prim(
        r2,
        PrimOp::PrefixScan,
        &[rng_dyn, fl16, id_l, z0],
        f_int(),
        sp(),
    )?;
    let (_, sc_cat) = b2.emit_prim(
        r2,
        PrimOp::PrefixScan,
        &[cat_p, fl16, id_l, z0],
        f_int(),
        sp(),
    )?;
    // Law 24 non-const lookups + impure non-matched map entry + wrong maker
    let (_, rget_dyn) = b2.emit_prim(r2, PrimOp::RangeGet, &[rng_dyn, p2[1]], f_int(), sp())?;
    let (_, aget_dyn) = b2.emit_prim(r2, PrimOp::ArrayGet, &[arr1, p2[1]], f_int(), sp())?;
    let (_, mget_arr) = b2.emit_prim(r2, PrimOp::MapGet, &[arr1, p2[1]], f_int(), sp())?;
    let (_, c2) = b2.emit_const(r2, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, imp_v) = b2.emit_prim(r2, PrimOp::ArrayGet, &[p2[0], p2[1]], f_int(), sp())?;
    let (_, map_imp) = b2.emit_prim(
        r2,
        PrimOp::MapMake,
        &[c2, c5, c5, imp_v],
        EdgeFact::default(),
        sp(),
    )?;
    let (_, mget_imp) = b2.emit_prim(r2, PrimOp::MapGet, &[map_imp, c2], f_int(), sp())?;
    // Law 26: SeqSort(ArrayMake, asc) + SeqSort(Reindex(residue_cert), asc) + SeqSort(p, dyn_flags)
    let (_, s_arr) = b2.emit_prim(r2, PrimOp::SeqSort, &[arr1, z0], f_arr_int(), sp())?;
    let (rx_res, rx_res_v) =
        b2.emit_prim(r2, PrimOp::Reindex, &[p2[0], id_l], f_arr_int(), sp())?;
    let (_, s_res) = b2.emit_prim(r2, PrimOp::SeqSort, &[rx_res_v, z0], f_arr_int(), sp())?;
    let (_, s_dyn) = b2.emit_prim(r2, PrimOp::SeqSort, &[p2[0], p2[1]], f_arr_int(), sp())?;
    // Law 19/20 refusals: ArrayLen(2-elem), Discard(cat_p, cmp), Discard(arr1, non_cmp)
    let (_, arr2) = b2.emit_prim(r2, PrimOp::ArrayMake, &[c2, c5], f_arr_int(), sp())?;
    let (_, alen2) = b2.emit_prim(r2, PrimOp::ArrayLen, &[arr2], f_int(), sp())?;
    let (d_noncmp_n, d_noncmp) =
        b2.emit_prim(r2, PrimOp::Discard, &[arr2, id_l], f_arr_int(), sp())?;
    // Law 7 empty fold under --debug
    let (_, empty_a) = b2.emit_prim(r2, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (_, empty_fold) = b2.emit_prim(
        r2,
        PrimOp::PrefixScan,
        &[empty_a, fl16, id_l, z0],
        f_arr_int(),
        sp(),
    )?;
    // Law 13 FixFusion with two distinct Const(0) nodes!
    let (_, i0_a) = b2.emit_const(r2, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, i0_b) = b2.emit_const(r2, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let make_loop = |b: &mut ModuleBuilder| -> Result<RegionId, zed_zir::ZirError> {
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
        let (_, k1) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, k5) = b.emit_const(tb, ConstVal::Int(Int::from(5)), f_int(), sp())?;
        let (_, nx) = b.emit_prim(tb, PrimOp::Add, &[tp[0], k1], f_int(), sp())?;
        let (_, cond) = b.emit_prim(
            tb,
            PrimOp::Lt,
            &[nx, k5],
            EdgeFact::typed(ZirType::Bool),
            sp(),
        )?;
        b.set_region_results(tb, &[cond, nx])?;
        Ok(tb)
    };
    let lb1 = make_loop(&mut b2)?;
    let lb2 = make_loop(&mut b2)?;
    let (_, th_a) = b2.emit_theta(r2, lb1, &[i0_a], &[f_int()], sp())?;
    let (_, th_b) = b2.emit_theta(r2, lb2, &[i0_b], &[f_int()], sp())?;

    let (_, out_all) = b2.emit_prim(
        r2,
        PrimOp::TupleMake,
        &[
            else_v[0],
            c_unk[0],
            c_nonlam[0],
            rx1v,
            rx2v,
            len_ko_false,
            sc_1,
            sc_rng,
            sc_cat,
            rget_dyn,
            aget_dyn,
            mget_arr,
            mget_imp,
            s_arr,
            s_res,
            s_dyn,
            alen2,
            d_noncmp,
            empty_fold,
            th_a[0],
            th_b[0],
        ],
        EdgeFact::default(),
        sp(),
    )?;
    b2.set_region_results(r2, &[out_all, pb_o[0], pa_o2[0]])?;
    let mut m2 = b2.finish();
    let aff = affine_cert(&interner);
    let mut res_cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::WideningResidue,
        invertibility: ZirEdgeInvertibility::Backlinked,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail: ZirWitnessDetail::Residue { output_arity: 2 },
        sub_witnesses: Vec::new(),
    };
    res_cert.digest = alpha_hash_cert(&res_cert, &interner);
    for (rn, cert) in [
        (rx1, aff.clone()),
        (rx2, aff.clone()),
        (rx_arr, aff),
        (rx_res, res_cert),
    ] {
        m2.remaps.push(NodeRemapInfo {
            node: rn,
            op: zed_zir::ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(cert),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    m2.remaps.push(NodeRemapInfo {
        node: d_noncmp_n,
        op: zed_zir::ZirRemapOp::Discard { top_down: false },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    validate_module(&m2)?;

    let mut cfg_p = LawConfig::release();
    cfg_p.port_commutativity.insert(p_a, PortCommutativity::All);
    assert!(
        apply_law(&m2, &interner, AlgebraLawId::PortCommutationBarrier, &cfg_p)?
            .cert
            .steps
            .is_empty()
    );
    let mut cfg_dk = LawConfig::release();
    cfg_dk
        .port_commutativity
        .insert(p_a, PortCommutativity::DistinctKeys);
    assert!(
        apply_law(
            &m2,
            &interner,
            AlgebraLawId::PortCommutationBarrier,
            &cfg_dk
        )?
        .cert
        .steps
        .is_empty()
    );
    assert!(
        apply_law(
            &m2,
            &interner,
            AlgebraLawId::ElseRecovery,
            &LawConfig::release()
        )?
        .cert
        .steps
        .is_empty()
    );
    assert!(
        apply_law(
            &m2,
            &interner,
            AlgebraLawId::FailureBubbling,
            &LawConfig::release()
        )?
        .cert
        .steps
        .is_empty()
    );
    assert!(
        apply_law(
            &m2,
            &interner,
            AlgebraLawId::FamReindexFusion,
            &LawConfig::release()
        )?
        .cert
        .steps
        .is_empty()
    );
    assert!(
        apply_law(
            &m2,
            &interner,
            AlgebraLawId::GenUnfoldingPeel,
            &LawConfig::release()
        )?
        .cert
        .steps
        .is_empty()
    );
    assert!(
        apply_law(
            &m2,
            &interner,
            AlgebraLawId::GenKeyOnlySplit,
            &LawConfig::release()
        )?
        .cert
        .steps
        .is_empty()
    );
    assert!(
        apply_law(
            &m2,
            &interner,
            AlgebraLawId::LookupThroughFam,
            &LawConfig::release()
        )?
        .cert
        .steps
        .is_empty()
    );
    assert!(
        apply_law(
            &m2,
            &interner,
            AlgebraLawId::OrderPreservingReindex,
            &LawConfig::release()
        )?
        .cert
        .steps
        .is_empty()
    );
    assert!(
        apply_law(
            &m2,
            &interner,
            AlgebraLawId::RankPassBijection,
            &LawConfig::release()
        )?
        .cert
        .steps
        .is_empty()
    );
    assert!(
        apply_law(
            &m2,
            &interner,
            AlgebraLawId::DiscardFamFusion,
            &LawConfig::release()
        )?
        .cert
        .steps
        .is_empty()
    );
    assert!(
        apply_law(
            &m2,
            &interner,
            AlgebraLawId::EmptySingletonFam,
            &LawConfig::release()
        )?
        .cert
        .steps
        .is_empty()
    );
    // Same-span ReindexFusion + EmptyFold under --debug + FixFusion with distinct Const(0)
    assert_eq!(
        apply_law(
            &m2,
            &interner,
            AlgebraLawId::ReindexFusion,
            &LawConfig::debug_fast()
        )?
        .stats
        .rewrites_applied,
        1
    );
    assert_eq!(
        apply_law(
            &m2,
            &interner,
            AlgebraLawId::EmptyFold,
            &LawConfig::debug_fast()
        )?
        .stats
        .rewrites_applied,
        1
    );
    assert_eq!(
        apply_law(
            &m2,
            &interner,
            AlgebraLawId::FixFusion,
            &LawConfig::release()
        )?
        .stats
        .rewrites_applied,
        1
    );
    Ok(())
}

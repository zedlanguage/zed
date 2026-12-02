//! Focused edge-case tests across all 28 laws: positive-slope affine lambda
//! fusion, mixed synthetic/real debug spans, multi-use MapReduce/Discard,
//! non-matching induction drivers, and Group/Keypath barrier edge cases.

use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{LawConfig, PortCommutativity, apply_law};
use zed_span::{BytePos, FileId, Span};
use zed_verify::AlgebraLawId;
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeRemapInfo,
    ParamSpec, PortOp, PrimOp, Purity, RegionId, RegionKind, RemapMoveKind, ValueId,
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
fn final_edge_cases_across_groups() -> TestResult {
    let mut interner = Interner::new();
    let _ = interner.intern("strict");
    let p_a = interner.intern("pa2");
    let sp_real = Span::new(FileId(2), BytePos(4), BytePos(12));
    let st_a = EdgeFact::typed(ZirType::State(p_a));
    let st_a_imp = EdgeFact {
        purity: Purity::Impure,
        ..st_a.clone()
    };

    let mut b = ModuleBuilder::new();
    let (fid, r, p) = b.begin_function(
        interner.intern("final_edges"),
        &[
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(st_a),
            ParamSpec::new(EdgeFact::typed(ZirType::Bool)),
        ],
        true,
        sp_real,
    )?;
    b.set_entry(fid);
    let id_l = emit_id_lam(&mut b, r)?;
    let (_, c0) = b.emit_const(r, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, c1) = b.emit_const(r, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, c2) = b.emit_const(r, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, b_true) = b.emit_const(
        r,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;

    // 1. Law 3 Lambda affine with slope = +1 (hits group_a1::fuse_lambda_affine `shifted` branch)
    let (rx_lam_p1, rx_lam_p1_v) = b.emit_prim(
        r,
        PrimOp::Reindex,
        &[id_l, id_l],
        EdgeFact::default(),
        sp_real,
    )?;
    // 2. Mixed empty + real span ReindexFusion under --debug (hits guards::debug_filter_allows empty span skip)
    let (rx_sp1, rx_sp1_v) = b.emit_prim(r, PrimOp::Reindex, &[p[0], id_l], f_arr_int(), sp())?;
    let (rx_sp2, rx_sp2_v) =
        b.emit_prim(r, PrimOp::Reindex, &[rx_sp1_v, id_l], f_arr_int(), sp_real)?;
    // 3. Law 10 MapReduceFusion: (a) multi-use identity Reindex, (b) non-eligible Reindex (has_val_fn=false)
    let (rx_mr_n, rx_mr_v) =
        b.emit_prim(r, PrimOp::Reindex, &[p[0], id_l, id_l], f_arr_int(), sp())?;
    let (_, fl16) = b.emit_const(r, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let (add_b, add_p) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, add_r) = b.emit_prim(add_b, PrimOp::Add, &[add_p[0], add_p[1]], f_int(), sp())?;
    b.set_region_results(add_b, &[add_r])?;
    let (_, add_lam) = b.emit_lambda(
        r,
        add_b,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let (_, scan_mr) = b.emit_prim(
        r,
        PrimOp::PrefixScan,
        &[rx_mr_v, fl16, add_lam, c0],
        f_int(),
        sp(),
    )?;
    let (_, scan_mr_refuse) = b.emit_prim(
        r,
        PrimOp::PrefixScan,
        &[rx_sp1_v, fl16, add_lam, c0],
        f_int(),
        sp(),
    )?;
    // 4. Law 11/19/28/group_b2 edges: const_i64 on Bool, static_empty_collection on Lambda & Bool Range,
    //    binary_lambda_prim on non-lambda, 1-param lambda, and 2-param non-matching Add(p0, p0)
    let (_, s_bool_fl) = b.emit_prim(r, PrimOp::SeqSort, &[p[0], b_true], f_arr_int(), sp())?;
    let (_, rev_fl) = b.emit_const(r, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, rev_seq) = b.emit_prim(r, PrimOp::SeqSort, &[p[0], rev_fl], f_arr_int(), sp())?;
    let (_, fl0) = b.emit_const(r, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (dup_b, dup_p) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, dup_r) = b.emit_prim(dup_b, PrimOp::Add, &[dup_p[0], dup_p[0]], f_int(), sp())?;
    b.set_region_results(dup_b, &[dup_r])?;
    let (_, dup_lam) = b.emit_lambda(
        r,
        dup_b,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let (_, sc_nonlam_step) =
        b.emit_prim(r, PrimOp::PrefixScan, &[rev_seq, fl0, p[1]], f_int(), sp())?;
    let (_, sc_1p_step) =
        b.emit_prim(r, PrimOp::PrefixScan, &[rev_seq, fl0, id_l], f_int(), sp())?;
    let (_, sc_dup_step) = b.emit_prim(
        r,
        PrimOp::PrefixScan,
        &[rev_seq, fl0, dup_lam],
        f_int(),
        sp(),
    )?;
    let (_, rng_bool) = b.emit_prim(
        r,
        PrimOp::RangeMake { inclusive: false },
        &[b_true, b_true],
        EdgeFact::default(),
        sp(),
    )?;
    let (_, sc_lam_coll) = b.emit_prim(
        r,
        PrimOp::PrefixScan,
        &[id_l, fl16, add_lam, c0],
        f_int(),
        sp(),
    )?;
    let (_, sc_brng_coll) = b.emit_prim(
        r,
        PrimOp::PrefixScan,
        &[rng_bool, fl16, add_lam, c0],
        f_int(),
        sp(),
    )?;

    // 5. Law 13 non-matching induction drivers: Const step + non-const rhs + bool rhs
    let make_const_step_theta = |mb: &mut ModuleBuilder| -> Result<RegionId, zed_zir::ZirError> {
        let (tb, _) = mb.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
        let (_, ct) = mb.emit_const(
            tb,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            sp(),
        )?;
        let (_, z) = mb.emit_const(tb, ConstVal::Int(Int::zero()), f_int(), sp())?;
        mb.set_region_results(tb, &[ct, z])?;
        Ok(tb)
    };
    let make_nonconst_step_theta = |mb: &mut ModuleBuilder| -> Result<RegionId, zed_zir::ZirError> {
        let (tb, tp) = mb.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
        let (_, nx) = mb.emit_prim(tb, PrimOp::Add, &[tp[0], tp[0]], f_int(), sp())?;
        let (_, cmp) = mb.emit_prim(
            tb,
            PrimOp::Lt,
            &[nx, tp[0]],
            EdgeFact::typed(ZirType::Bool),
            sp(),
        )?;
        mb.set_region_results(tb, &[cmp, nx])?;
        Ok(tb)
    };
    let make_bool_rhs_theta = |mb: &mut ModuleBuilder| -> Result<RegionId, zed_zir::ZirError> {
        let (tb, tp) = mb.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
        let (_, bt) = mb.emit_const(
            tb,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            sp(),
        )?;
        let (_, nx) = mb.emit_prim(tb, PrimOp::Add, &[tp[0], bt], f_int(), sp())?;
        let (_, cmp) = mb.emit_prim(
            tb,
            PrimOp::Lt,
            &[nx, bt],
            EdgeFact::typed(ZirType::Bool),
            sp(),
        )?;
        mb.set_region_results(tb, &[cmp, nx])?;
        Ok(tb)
    };
    let pt1 = make_const_step_theta(&mut b)?;
    let pt2 = make_nonconst_step_theta(&mut b)?;
    let pt3 = make_bool_rhs_theta(&mut b)?;
    let (_, th1) = b.emit_theta(r, pt1, &[c0], &[f_int()], sp())?;
    let (_, th2) = b.emit_theta(r, pt2, &[c0], &[f_int()], sp())?;
    let (_, th3) = b.emit_theta(r, pt3, &[c0], &[f_int()], sp())?;

    // 6. Law 4/6/19/20/25 edges:
    //    - Discard with non-lambda, impure lambda, const-int lambda, non-cmp Add lambda, non-const rhs cmp, bool rhs cmp, non-literal producer
    //    - ArrayGet on ArrayConcat (non-ArrayMake)
    //    - Group (multi-use) + MapGet(group) + MapGet(map) with Group present in module!
    let (imp_b, imp_p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, imp_ag) = b.emit_prim(
        imp_b,
        PrimOp::ArrayGet,
        &[p[0], imp_p[0]],
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;
    b.set_region_results(imp_b, &[imp_ag])?;
    let (_, imp_lam) = b.emit_lambda(r, imp_b, 1, 1, &[], EdgeFact::default(), sp())?;
    let (ci_b, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, ci_v) = b.emit_const(ci_b, ConstVal::Int(Int::from(7)), f_int(), sp())?;
    b.set_region_results(ci_b, &[ci_v])?;
    let (_, ci_lam) = b.emit_lambda(r, ci_b, 1, 1, &[], EdgeFact::default(), sp())?;
    let (add1_b, add1_p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, add1_v) = b.emit_prim(add1_b, PrimOp::Add, &[add1_p[0], c1], f_int(), sp())?;
    b.set_region_results(add1_b, &[add1_v])?;
    let (_, add1_lam) = b.emit_lambda(r, add1_b, 1, 1, &[], EdgeFact::default(), sp())?;
    let (dyn_cmp_b, dyn_cmp_p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, dyn_cmp_v) = b.emit_prim(
        dyn_cmp_b,
        PrimOp::Eq,
        &[dyn_cmp_p[0], p[1]],
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;
    b.set_region_results(dyn_cmp_b, &[dyn_cmp_v])?;
    let (_, dyn_cmp_lam) = b.emit_lambda(r, dyn_cmp_b, 1, 1, &[], EdgeFact::default(), sp())?;
    let (bcmp_b, bcmp_p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, bcmp_v) = b.emit_prim(
        bcmp_b,
        PrimOp::Eq,
        &[bcmp_p[0], b_true],
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;
    b.set_region_results(bcmp_b, &[bcmp_v])?;
    let (_, bcmp_lam) = b.emit_lambda(r, bcmp_b, 1, 1, &[], EdgeFact::default(), sp())?;
    let (gt_b, gt_p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, gt_v) = b.emit_prim(
        gt_b,
        PrimOp::Gt,
        &[gt_p[0], c0],
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;
    b.set_region_results(gt_b, &[gt_v])?;
    let (_, gt_lam) = b.emit_lambda(r, gt_b, 1, 1, &[], EdgeFact::default(), sp())?;

    let (_, arr_bool) = b.emit_prim(r, PrimOp::ArrayMake, &[b_true], EdgeFact::default(), sp())?;
    let (_, cat_ab) = b.emit_prim(r, PrimOp::ArrayConcat, &[p[0], p[0]], f_arr_int(), sp())?;
    let (_, aget_cat) = b.emit_prim(r, PrimOp::ArrayGet, &[cat_ab, c0], f_int(), sp())?;
    let (d1, d1v) = b.emit_prim(r, PrimOp::Discard, &[p[0], p[1]], f_arr_int(), sp())?;
    let (d2, d2v) = b.emit_prim(r, PrimOp::Discard, &[p[0], imp_lam], f_arr_int(), sp())?;
    let (d3, d3v) = b.emit_prim(r, PrimOp::Discard, &[p[0], ci_lam], f_arr_int(), sp())?;
    let (d4, d4v) = b.emit_prim(r, PrimOp::Discard, &[p[0], add1_lam], f_arr_int(), sp())?;
    let (d5, d5v) = b.emit_prim(r, PrimOp::Discard, &[p[0], dyn_cmp_lam], f_arr_int(), sp())?;
    let (d6, d6v) = b.emit_prim(r, PrimOp::Discard, &[p[0], bcmp_lam], f_arr_int(), sp())?;
    let (d7, d7v) = b.emit_prim(r, PrimOp::Discard, &[cat_ab, gt_lam], f_arr_int(), sp())?;
    let (d8, d8v) = b.emit_prim(
        r,
        PrimOp::Discard,
        &[arr_bool, gt_lam],
        EdgeFact::default(),
        sp(),
    )?;
    let (grp_n, grp_v) = b.emit_prim(r, PrimOp::Group, &[p[0], id_l], EdgeFact::default(), sp())?;
    let (_, mg_grp_multi) = b.emit_prim(r, PrimOp::MapGet, &[grp_v, c1], f_arr_int(), sp())?;
    let (_, single_arr) = b.emit_prim(r, PrimOp::ArrayMake, &[c1], f_arr_int(), sp())?;
    let (_, mg_not_grp) = b.emit_prim(r, PrimOp::MapGet, &[single_arr, c1], f_arr_int(), sp())?;
    let (_, aget_bool_k) = b.emit_prim(
        r,
        PrimOp::ArrayGet,
        &[arr_bool, b_true],
        EdgeFact::default(),
        sp(),
    )?;
    let (d_multi_r, d_multi_rv) =
        b.emit_prim(r, PrimOp::Discard, &[rx_sp1_v, gt_lam], f_arr_int(), sp())?;

    // 7. Law 23: TupleMake non-int key FIRST + Keypath policy with missing keypaths
    let (_, tup_b) = b.emit_prim(
        r,
        PrimOp::TupleMake,
        &[b_true, c2],
        EdgeFact::default(),
        sp(),
    )?;
    let (_, po1) = b.emit_port_call(
        r,
        p_a,
        PortOp::Push,
        &[p[2], tup_b],
        std::slice::from_ref(&st_a_imp),
        sp(),
    )?;
    let (_, po2) = b.emit_port_call(r, p_a, PortOp::Push, &[po1[0], c1], &[st_a_imp], sp())?;

    let (_, out_v) = b.emit_prim(
        r,
        PrimOp::TupleMake,
        &[
            rx_lam_p1_v,
            rx_sp1_v,
            rx_sp2_v,
            rx_mr_v,
            scan_mr,
            scan_mr_refuse,
            s_bool_fl,
            sc_nonlam_step,
            sc_1p_step,
            sc_dup_step,
            sc_lam_coll,
            sc_brng_coll,
            th1[0],
            th2[0],
            th3[0],
            aget_cat,
            d1v,
            d2v,
            d3v,
            d4v,
            d5v,
            d6v,
            d7v,
            d8v,
            grp_v,
            mg_grp_multi,
            mg_not_grp,
            aget_bool_k,
            d_multi_rv,
        ],
        EdgeFact::default(),
        sp(),
    )?;
    b.set_region_results(r, &[out_v, po2[0]])?;
    let mut m = b.finish();
    let aff = affine_cert(&interner);
    let mut id_cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail: ZirWitnessDetail::Identity,
        sub_witnesses: Vec::new(),
    };
    id_cert.digest = alpha_hash_cert(&id_cert, &interner);
    for (rn, has_vf, cert) in [
        (rx_lam_p1, false, aff.clone()),
        (rx_sp1, false, aff.clone()),
        (rx_sp2, false, aff),
        (rx_mr_n, true, id_cert),
    ] {
        m.remaps.push(NodeRemapInfo {
            node: rn,
            op: zed_zir::ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: has_vf,
            },
            cert: Some(cert),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    for dn in [d1, d2, d3, d4, d5, d6, d7, d8, d_multi_r] {
        m.remaps.push(NodeRemapInfo {
            node: dn,
            op: zed_zir::ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    m.remaps.push(NodeRemapInfo {
        node: grp_n,
        op: zed_zir::ZirRemapOp::Group,
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    validate_module(&m)?;

    assert_eq!(
        apply_law(
            &m,
            &interner,
            AlgebraLawId::FamReindexFusion,
            &LawConfig::release()
        )?
        .stats
        .rewrites_applied,
        1
    );
    assert_eq!(
        apply_law(
            &m,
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
            &m,
            &interner,
            AlgebraLawId::MapReduceFusion,
            &LawConfig::release()
        )?
        .stats
        .rewrites_applied,
        1
    );
    assert!(
        apply_law(
            &m,
            &interner,
            AlgebraLawId::DiscardIdentityFusion,
            &LawConfig::release()
        )?
        .cert
        .steps
        .is_empty()
    );
    assert!(
        apply_law(
            &m,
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
            &m,
            &interner,
            AlgebraLawId::EmptyFold,
            &LawConfig::release()
        )?
        .cert
        .steps
        .is_empty()
    );
    assert!(
        apply_law(
            &m,
            &interner,
            AlgebraLawId::EmptySingletonFam,
            &LawConfig::release()
        )?
        .cert
        .steps
        .is_empty()
    );
    assert!(
        apply_law(
            &m,
            &interner,
            AlgebraLawId::FixFusion,
            &LawConfig::release()
        )?
        .cert
        .steps
        .is_empty()
    );
    assert_eq!(
        apply_law(
            &m,
            &interner,
            AlgebraLawId::DiscardReindexCommutation,
            &LawConfig::release()
        )?
        .stats
        .rewrites_applied,
        1
    );
    assert_eq!(
        apply_law(
            &m,
            &interner,
            AlgebraLawId::DisjointUnionDistribution,
            &LawConfig::release()
        )?
        .stats
        .rewrites_applied,
        1
    );
    assert!(
        apply_law(
            &m,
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
            &m,
            &interner,
            AlgebraLawId::LookupThroughGroup,
            &LawConfig::release()
        )?
        .cert
        .steps
        .is_empty()
    );
    assert!(
        apply_law(
            &m,
            &interner,
            AlgebraLawId::OrderReversalDualFold,
            &LawConfig::release()
        )?
        .cert
        .steps
        .is_empty()
    );
    assert!(
        apply_law(
            &m,
            &interner,
            AlgebraLawId::OrderPreservingReindex,
            &LawConfig::release()
        )?
        .cert
        .steps
        .is_empty()
    );

    let mut cfg_dk = LawConfig::release();
    cfg_dk
        .port_commutativity
        .insert(p_a, PortCommutativity::DistinctKeys);
    assert!(
        apply_law(&m, &interner, AlgebraLawId::PortCommutationBarrier, &cfg_dk)?
            .cert
            .steps
            .is_empty()
    );
    let mut cfg_kp = LawConfig::release();
    cfg_kp
        .port_commutativity
        .insert(p_a, PortCommutativity::Keypath);
    assert!(
        apply_law(&m, &interner, AlgebraLawId::PortCommutationBarrier, &cfg_kp)?
            .cert
            .steps
            .is_empty()
    );
    Ok(())
}

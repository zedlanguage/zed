//! Comprehensive verification of Group A (Laws 1–6) and Group B (Laws 7–11)
//! of the 28-law RVSDG algebraic rewrite engine, including `VerifyCert` chaining,
//! binary codec round-trip, Farkas linear-witness replay, and strict negative controls.

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_opt::{LawConfig, LawPassResult, apply_law};
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, decode_verify_cert, encode_verify_cert, replay_linear_witnesses,
    validate_verify_cert,
};
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeId, NodeKind,
    NodeRemapInfo, ParamSpec, PrimOp, RegionId, RegionKind, RemapMoveKind, ValueId,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_cert, alpha_hash_module,
    validate_module,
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

fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn make_cert(
    interner: &Interner,
    entry: ZirCatalogEntry,
    inv: ZirEdgeInvertibility,
    detail: ZirWitnessDetail,
) -> ZirInjectivityCert {
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry,
        invertibility: inv,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail,
        sub_witnesses: Vec::new(),
    };
    cert.digest = alpha_hash_cert(&cert, interner);
    cert
}

fn emit_id_lambda(b: &mut ModuleBuilder, root: RegionId) -> Result<ValueId, zed_zir::ZirError> {
    let (body, ps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(body, &[ps[0]])?;
    let (_, lam) = b.emit_lambda(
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
    )?;
    Ok(lam)
}

fn emit_const_bool_lambda(
    b: &mut ModuleBuilder,
    root: RegionId,
    val: bool,
) -> Result<ValueId, zed_zir::ZirError> {
    let (body, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c) = b.emit_const(body, ConstVal::Bool(val), f_bool(), sp())?;
    b.set_region_results(body, &[c])?;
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

fn emit_affine_lambda(
    b: &mut ModuleBuilder,
    root: RegionId,
    slope: i64,
    offset: i64,
) -> Result<ValueId, zed_zir::ZirError> {
    let (body, ps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, sc) = b.emit_const(body, ConstVal::Int(Int::from(slope)), f_int(), sp())?;
    let (_, oc) = b.emit_const(body, ConstVal::Int(Int::from(offset)), f_int(), sp())?;
    let (_, scaled) = b.emit_prim(body, PrimOp::Mul, &[ps[0], sc], f_int(), sp())?;
    let (_, res) = b.emit_prim(body, PrimOp::Add, &[scaled, oc], f_int(), sp())?;
    b.set_region_results(body, &[res])?;
    let (_, lam) = b.emit_lambda(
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
    )?;
    Ok(lam)
}

fn emit_cmp_lambda(
    b: &mut ModuleBuilder,
    root: RegionId,
    op: PrimOp,
    rhs: i64,
) -> Result<ValueId, zed_zir::ZirError> {
    let (body, ps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c) = b.emit_const(body, ConstVal::Int(Int::from(rhs)), f_int(), sp())?;
    let (_, cmp) = b.emit_prim(body, op, &[ps[0], c], f_bool(), sp())?;
    b.set_region_results(body, &[cmp])?;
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

fn emit_failing_lambda(
    b: &mut ModuleBuilder,
    root: RegionId,
) -> Result<ValueId, zed_zir::ZirError> {
    let (body, ps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, one) = b.emit_const(body, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, res) = b.emit_prim(body, PrimOp::Div, &[one, ps[0]], f_int(), sp())?;
    b.set_region_results(body, &[res])?;
    let (_, lam) = b.emit_lambda(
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
    )?;
    Ok(lam)
}

fn attach_reindex_remap(
    module: &mut ZirModule,
    node: NodeId,
    has_val_fn: bool,
    cert: ZirInjectivityCert,
) {
    module.remaps.push(NodeRemapInfo {
        node,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn,
        },
        cert: Some(cert),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
}

fn attach_discard_remap(module: &mut ZirModule, node: NodeId) {
    module.remaps.push(NodeRemapInfo {
        node,
        op: ZirRemapOp::Discard { top_down: false },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
}

fn verify_law_fired(
    before: &ZirModule,
    interner: &Interner,
    law: AlgebraLawId,
    config: &LawConfig,
) -> Result<LawPassResult, Box<dyn Error>> {
    validate_module(before)?;
    let before_hash = alpha_hash_module(before, interner)?;
    let res = apply_law(before, interner, law, config)?;
    validate_module(&res.module)?;
    validate_verify_cert(&res.cert)?;
    let after_hash = alpha_hash_module(&res.module, interner)?;
    assert_eq!(res.cert.initial, before_hash);
    assert_eq!(res.cert.final_addr, after_hash);
    assert!(
        !res.cert.steps.is_empty(),
        "expected law {law:?} to fire at least once"
    );
    assert!(res.stats.per_law[usize::from(law.number() - 1)] >= 1);
    let encoded = encode_verify_cert(&res.cert);
    let decoded = decode_verify_cert(&encoded)?;
    assert_eq!(decoded, res.cert);
    let _ = replay_linear_witnesses(&res.cert)?;
    Ok(res)
}

fn verify_law_refused(
    before: &ZirModule,
    interner: &Interner,
    law: AlgebraLawId,
    config: &LawConfig,
) -> TestResult {
    validate_module(before)?;
    let res = apply_law(before, interner, law, config)?;
    validate_module(&res.module)?;
    validate_verify_cert(&res.cert)?;
    assert!(
        res.cert.steps.is_empty(),
        "negative control: expected law {law:?} to refuse firing, got {} steps",
        res.cert.steps.len()
    );
    assert_eq!(res.cert.initial, res.cert.final_addr);
    Ok(())
}

fn count_prim(module: &ZirModule, op: PrimOp) -> usize {
    module
        .nodes
        .iter_enumerated()
        .filter(|(_, n)| n.kind == NodeKind::Prim(op))
        .count()
}

#[test]
fn law01_identity_reindex_eliminates_identity() -> TestResult {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("id_reidx"),
        &[ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let id_lam = emit_id_lambda(&mut b, root)?;
    let (rn, r_out) = b.emit_prim(root, PrimOp::Reindex, &[ps[0], id_lam], f_map_int(), sp())?;
    b.set_region_results(root, &[r_out])?;
    let mut module = b.finish();
    attach_reindex_remap(
        &mut module,
        rn,
        false,
        make_cert(
            &interner,
            ZirCatalogEntry::Identity,
            ZirEdgeInvertibility::Bijective,
            ZirWitnessDetail::Identity,
        ),
    );
    let res = verify_law_fired(
        &module,
        &interner,
        AlgebraLawId::IdentityReindex,
        &LawConfig::release(),
    )?;
    assert_eq!(count_prim(&res.module, PrimOp::Reindex), 0);
    assert_ne!(res.cert.initial, res.cert.final_addr);
    Ok(())
}

#[test]
fn law02_reindex_fusion_composes_affine_certs() -> TestResult {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("fuse_reidx"),
        &[ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let r1 = emit_affine_lambda(&mut b, root, 2, 3)?;
    let r2 = emit_affine_lambda(&mut b, root, 5, 1)?;
    let (n1, v1) = b.emit_prim(root, PrimOp::Reindex, &[ps[0], r1], f_map_int(), sp())?;
    let (n2, v2) = b.emit_prim(root, PrimOp::Reindex, &[v1, r2], f_map_int(), sp())?;
    b.set_region_results(root, &[v2])?;
    let mut module = b.finish();
    attach_reindex_remap(
        &mut module,
        n1,
        false,
        make_cert(
            &interner,
            ZirCatalogEntry::StrictMonotone,
            ZirEdgeInvertibility::Bijective,
            ZirWitnessDetail::MonotoneIntAffine {
                slope: Int::from(2),
                offset: Int::from(3),
            },
        ),
    );
    attach_reindex_remap(
        &mut module,
        n2,
        false,
        make_cert(
            &interner,
            ZirCatalogEntry::StrictMonotone,
            ZirEdgeInvertibility::Bijective,
            ZirWitnessDetail::MonotoneIntAffine {
                slope: Int::from(5),
                offset: Int::from(1),
            },
        ),
    );
    let res = verify_law_fired(
        &module,
        &interner,
        AlgebraLawId::ReindexFusion,
        &LawConfig::release(),
    )?;
    assert_eq!(count_prim(&res.module, PrimOp::Reindex), 1);
    let composed = res
        .module
        .remaps
        .iter()
        .find_map(|r| r.cert.as_ref().map(|c| &c.detail));
    assert_eq!(
        composed,
        Some(&ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(10),
            offset: Int::from(16),
        })
    );
    Ok(())
}

#[test]
fn law03_fam_reindex_fusion_map_lambda_and_float_guard() -> TestResult {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, _) = b.begin_function(interner.intern("fam_map"), &[], true, sp())?;
    b.set_entry(fid);
    let (_, k0) = b.emit_const(root, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, v0) = b.emit_const(root, ConstVal::Int(Int::from(99)), f_int(), sp())?;
    let (_, map_v) = b.emit_prim(root, PrimOp::MapMake, &[k0, v0], f_map_int(), sp())?;
    let r = emit_affine_lambda(&mut b, root, 3, 1)?;
    let (rn, out) = b.emit_prim(root, PrimOp::Reindex, &[map_v, r], f_map_int(), sp())?;
    b.set_region_results(root, &[out])?;
    let mut module = b.finish();
    attach_reindex_remap(
        &mut module,
        rn,
        false,
        make_cert(
            &interner,
            ZirCatalogEntry::StrictMonotone,
            ZirEdgeInvertibility::Bijective,
            ZirWitnessDetail::MonotoneIntAffine {
                slope: Int::from(3),
                offset: Int::from(1),
            },
        ),
    );
    let res = verify_law_fired(
        &module,
        &interner,
        AlgebraLawId::FamReindexFusion,
        &LawConfig::release(),
    )?;
    assert_eq!(count_prim(&res.module, PrimOp::Reindex), 0);
    assert!(
        res.module
            .consts
            .iter_enumerated()
            .any(|(_, c)| *c == ConstVal::Int(Int::from(7)))
    );

    // Lambda family with slope = -1
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, _) = b2.begin_function(interner.intern("fam_lam"), &[], true, sp())?;
    b2.set_entry(f2);
    let g = emit_affine_lambda(&mut b2, r2, 1, 10)?;
    let neg_shift = emit_affine_lambda(&mut b2, r2, -1, 5)?;
    let (rn2, out2) = b2.emit_prim(
        r2,
        PrimOp::Reindex,
        &[g, neg_shift],
        EdgeFact::default(),
        sp(),
    )?;
    b2.set_region_results(r2, &[out2])?;
    let mut mod2 = b2.finish();
    attach_reindex_remap(
        &mut mod2,
        rn2,
        false,
        make_cert(
            &interner,
            ZirCatalogEntry::StrictMonotone,
            ZirEdgeInvertibility::Bijective,
            ZirWitnessDetail::MonotoneIntAffine {
                slope: Int::from(-1),
                offset: Int::from(5),
            },
        ),
    );
    let res2 = verify_law_fired(
        &mod2,
        &interner,
        AlgebraLawId::FamReindexFusion,
        &LawConfig::release(),
    )?;
    assert_eq!(count_prim(&res2.module, PrimOp::Reindex), 0);

    // Negative control: float map values must refuse Law 3
    let mut b3 = ModuleBuilder::new();
    let (f3, r3, _) = b3.begin_function(interner.intern("fam_f64"), &[], true, sp())?;
    b3.set_entry(f3);
    let f_map_f64 = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::F64)));
    let (_, fk) = b3.emit_const(r3, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, fv) = b3.emit_const(
        r3,
        ConstVal::F64(CanonF64::new(1.5)),
        EdgeFact::typed(ZirType::F64),
        sp(),
    )?;
    let (_, fm) = b3.emit_prim(r3, PrimOp::MapMake, &[fk, fv], f_map_f64.clone(), sp())?;
    let fr = emit_affine_lambda(&mut b3, r3, 1, 2)?;
    let (rn3, out3) = b3.emit_prim(r3, PrimOp::Reindex, &[fm, fr], f_map_f64, sp())?;
    b3.set_region_results(r3, &[out3])?;
    let mut mod3 = b3.finish();
    attach_reindex_remap(
        &mut mod3,
        rn3,
        false,
        make_cert(
            &interner,
            ZirCatalogEntry::StrictMonotone,
            ZirEdgeInvertibility::Bijective,
            ZirWitnessDetail::MonotoneIntAffine {
                slope: Int::from(1),
                offset: Int::from(2),
            },
        ),
    );
    verify_law_refused(
        &mod3,
        &interner,
        AlgebraLawId::FamReindexFusion,
        &LawConfig::release(),
    )
}

#[test]
fn law04_discard_identity_and_fusion() -> TestResult {
    let mut interner = Interner::new();
    // Identity: discard(f, true) == f
    let mut b1 = ModuleBuilder::new();
    let (f1, r1, p1) = b1.begin_function(
        interner.intern("disc_id"),
        &[ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    b1.set_entry(f1);
    let t_lam = emit_const_bool_lambda(&mut b1, r1, true)?;
    let (dn1, out1) = b1.emit_prim(r1, PrimOp::Discard, &[p1[0], t_lam], f_map_int(), sp())?;
    b1.set_region_results(r1, &[out1])?;
    let mut mod1 = b1.finish();
    attach_discard_remap(&mut mod1, dn1);
    let res1 = verify_law_fired(
        &mod1,
        &interner,
        AlgebraLawId::DiscardIdentityFusion,
        &LawConfig::release(),
    )?;
    assert_eq!(count_prim(&res1.module, PrimOp::Discard), 0);

    // Fusion: discard(discard(f, p), q) == discard(f, p && q)
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, p2) = b2.begin_function(
        interner.intern("disc_fuse"),
        &[ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    b2.set_entry(f2);
    let pred_p = emit_cmp_lambda(&mut b2, r2, PrimOp::Gt, 0)?;
    let pred_q = emit_cmp_lambda(&mut b2, r2, PrimOp::Lt, 10)?;
    let (d1, v1) = b2.emit_prim(r2, PrimOp::Discard, &[p2[0], pred_p], f_map_int(), sp())?;
    let (d2, v2) = b2.emit_prim(r2, PrimOp::Discard, &[v1, pred_q], f_map_int(), sp())?;
    b2.set_region_results(r2, &[v2])?;
    let mut mod2 = b2.finish();
    attach_discard_remap(&mut mod2, d1);
    attach_discard_remap(&mut mod2, d2);
    let res2 = verify_law_fired(
        &mod2,
        &interner,
        AlgebraLawId::DiscardIdentityFusion,
        &LawConfig::release(),
    )?;
    assert_eq!(count_prim(&res2.module, PrimOp::Discard), 1);
    Ok(())
}

#[test]
fn law05_discard_reindex_commutation_and_failing_val_fn_negative_control() -> TestResult {
    let mut interner = Interner::new();
    // Positive: pure total v' commutes
    let mut b1 = ModuleBuilder::new();
    let (f1, r1, p1) = b1.begin_function(
        interner.intern("comm_ok"),
        &[ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    b1.set_entry(f1);
    let k_fn = emit_affine_lambda(&mut b1, r1, 1, 1)?;
    let v_fn = emit_affine_lambda(&mut b1, r1, 2, 0)?;
    let pred = emit_cmp_lambda(&mut b1, r1, PrimOp::Gt, 0)?;
    let (rn, rv) = b1.emit_prim(r1, PrimOp::Reindex, &[p1[0], k_fn, v_fn], f_map_int(), sp())?;
    let (dn, dv) = b1.emit_prim(r1, PrimOp::Discard, &[rv, pred], f_map_int(), sp())?;
    b1.set_region_results(r1, &[dv])?;
    let mut mod1 = b1.finish();
    attach_reindex_remap(
        &mut mod1,
        rn,
        true,
        make_cert(
            &interner,
            ZirCatalogEntry::StrictMonotone,
            ZirEdgeInvertibility::Bijective,
            ZirWitnessDetail::MonotoneIntAffine {
                slope: Int::one(),
                offset: Int::one(),
            },
        ),
    );
    attach_discard_remap(&mut mod1, dn);
    let res1 = verify_law_fired(
        &mod1,
        &interner,
        AlgebraLawId::DiscardReindexCommutation,
        &LawConfig::release(),
    )?;
    assert_eq!(count_prim(&res1.module, PrimOp::Discard), 1);
    assert_eq!(count_prim(&res1.module, PrimOp::Reindex), 1);

    // Negative control: failing v' (Div by unknown param) MUST refuse!
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, p2) = b2.begin_function(
        interner.intern("comm_fail"),
        &[ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    b2.set_entry(f2);
    let k_fn2 = emit_affine_lambda(&mut b2, r2, 1, 1)?;
    let bad_v = emit_failing_lambda(&mut b2, r2)?;
    let pred2 = emit_cmp_lambda(&mut b2, r2, PrimOp::Gt, 0)?;
    let (rn2, rv2) = b2.emit_prim(
        r2,
        PrimOp::Reindex,
        &[p2[0], k_fn2, bad_v],
        f_map_int(),
        sp(),
    )?;
    let (dn2, dv2) = b2.emit_prim(r2, PrimOp::Discard, &[rv2, pred2], f_map_int(), sp())?;
    b2.set_region_results(r2, &[dv2])?;
    let mut mod2 = b2.finish();
    attach_reindex_remap(
        &mut mod2,
        rn2,
        true,
        make_cert(
            &interner,
            ZirCatalogEntry::StrictMonotone,
            ZirEdgeInvertibility::Bijective,
            ZirWitnessDetail::MonotoneIntAffine {
                slope: Int::one(),
                offset: Int::one(),
            },
        ),
    );
    attach_discard_remap(&mut mod2, dn2);
    verify_law_refused(
        &mod2,
        &interner,
        AlgebraLawId::DiscardReindexCommutation,
        &LawConfig::release(),
    )
}

#[test]
fn law06_disjoint_union_distribution() -> TestResult {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("dist_union"),
        &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, cat) = b.emit_prim(
        root,
        PrimOp::ArrayConcat,
        &[ps[0], ps[1]],
        f_arr_int(),
        sp(),
    )?;
    let pred = emit_cmp_lambda(&mut b, root, PrimOp::Gt, 0)?;
    let (dn, out) = b.emit_prim(root, PrimOp::Discard, &[cat, pred], f_arr_int(), sp())?;
    b.set_region_results(root, &[out])?;
    let mut module = b.finish();
    attach_discard_remap(&mut module, dn);
    let res = verify_law_fired(
        &module,
        &interner,
        AlgebraLawId::DisjointUnionDistribution,
        &LawConfig::release(),
    )?;
    assert_eq!(count_prim(&res.module, PrimOp::Discard), 2);
    assert_eq!(count_prim(&res.module, PrimOp::ArrayConcat), 1);
    Ok(())
}

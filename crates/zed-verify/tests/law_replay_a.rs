//! Independent structural law-replay verification for Group A (Laws 1–6):
//! `IdentityReindex`, `ReindexFusion`, `FamReindexFusion`,
//! `DiscardIdentityFusion`, `DiscardReindexCommutation`, and
//! `DisjointUnionDistribution`.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, Grade, LawReplayContext, LinearWitness, RewriteStep, StepJustification,
    VerifyCert, decode_verify_cert, encode_verify_cert, replay_law_cert, replay_law_step,
    replay_law_trace,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeId,
    NodeRemapInfo, ParamSpec, PrimOp, RegionId, RegionKind, RemapMoveKind, ValueId,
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

fn attach_reindex(
    m: &mut ZirModule,
    node: NodeId,
    has_val_fn: bool,
    cert: Option<ZirInjectivityCert>,
) {
    m.remaps.push(NodeRemapInfo {
        node,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn,
        },
        cert,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
}

fn attach_discard(m: &mut ZirModule, node: NodeId) {
    m.remaps.push(NodeRemapInfo {
        node,
        op: ZirRemapOp::Discard { top_down: false },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
}

fn emit_id_lambda(b: &mut ModuleBuilder, root: RegionId) -> Result<ValueId, zed_zir::ZirError> {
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

fn emit_const_bool_lambda(
    b: &mut ModuleBuilder,
    root: RegionId,
    val: bool,
) -> Result<ValueId, zed_zir::ZirError> {
    let (body, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c) = b.emit_const(body, ConstVal::Bool(val), f_bool(), sp())?;
    b.set_region_results(body, &[c])?;
    Ok(b.emit_lambda(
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
    )?
    .1)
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
    Ok(b.emit_lambda(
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
    )?
    .1)
}

fn emit_key_only_2arg_pred(
    b: &mut ModuleBuilder,
    root: RegionId,
    rhs: i64,
) -> Result<ValueId, zed_zir::ZirError> {
    let (body, ps) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, c) = b.emit_const(body, ConstVal::Int(Int::from(rhs)), f_int(), sp())?;
    let (_, cmp) = b.emit_prim(body, PrimOp::Gt, &[ps[0], c], f_bool(), sp())?;
    b.set_region_results(body, &[cmp])?;
    Ok(b.emit_lambda(
        root,
        body,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?
    .1)
}

fn emit_composed_unary(
    b: &mut ModuleBuilder,
    root: RegionId,
    f1: ValueId,
    f2: ValueId,
) -> Result<ValueId, zed_zir::ZirError> {
    let fn_ty = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let (body, ps) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(EdgeFact::default()),
            ParamSpec::new(fn_ty.clone()),
            ParamSpec::new(fn_ty),
        ],
    )?;
    let (_, mid) = b.emit_apply(
        body,
        ApplyTarget::Indirect,
        &[ps[1], ps[0]],
        &[EdgeFact::default()],
        sp(),
    )?;
    let (_, res) = b.emit_apply(
        body,
        ApplyTarget::Indirect,
        &[ps[2], mid[0]],
        &[EdgeFact::default()],
        sp(),
    )?;
    b.set_region_results(body, &[res[0]])?;
    Ok(b.emit_lambda(
        root,
        body,
        1,
        1,
        &[f1, f2],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Unknown],
            results: vec![ZirType::Unknown],
        }),
        sp(),
    )?
    .1)
}

fn check_single_step(
    before: &ZirModule,
    after: &ZirModule,
    law: AlgebraLawId,
    mut matched: Vec<u32>,
    side: Option<LinearWitness>,
    interner: &Interner,
    ctx: &LawReplayContext,
) -> TestResult {
    matched.sort_unstable();
    matched.dedup();
    let bh = alpha_hash_module(before, interner)?;
    let ah = alpha_hash_module(after, interner)?;
    let step = RewriteStep {
        before: bh,
        after: ah,
        matched,
        justification: StepJustification::Law { law, side },
    };
    assert_eq!(
        replay_law_step(before, after, &step, interner, ctx)?,
        Grade::Proved
    );
    let cert = VerifyCert {
        initial: bh,
        final_addr: ah,
        steps: vec![step],
    };
    let roundtrip = decode_verify_cert(&encode_verify_cert(&cert))?;
    assert_eq!(roundtrip, cert);
    assert_eq!(
        replay_law_cert(before, after, &roundtrip, interner, ctx)?,
        Grade::Proved
    );
    assert_eq!(
        replay_law_trace(before, &[after], &roundtrip, interner, ctx)?,
        Grade::Proved
    );
    Ok(())
}

/// Builds Law 1 before/after modules with two Reindex sites carrying identity-style certificates.
/// The second site uses `λx. 1*x + 0` when `affine_second` is set, otherwise a structural identity.
fn law01_pair(
    interner: &mut Interner,
    affine_second: bool,
) -> Result<(ZirModule, ZirModule, Vec<u32>), Box<dyn std::error::Error>> {
    let id_cert = make_cert(
        interner,
        ZirCatalogEntry::Identity,
        ZirEdgeInvertibility::Bijective,
        ZirWitnessDetail::Identity,
    );
    let second = |b: &mut ModuleBuilder, r: RegionId| {
        if affine_second {
            emit_affine_lambda(b, r, 1, 0)
        } else {
            emit_id_lambda(b, r)
        }
    };
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("l01"),
        &[ParamSpec::new(f_map_int()), ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let id_lam = emit_id_lambda(&mut b, root)?;
    let other_lam = second(&mut b, root)?;
    let (n1, r1) = b.emit_prim(root, PrimOp::Reindex, &[ps[0], id_lam], f_map_int(), sp())?;
    let (n2, r2) = b.emit_prim(
        root,
        PrimOp::Reindex,
        &[ps[1], other_lam],
        f_map_int(),
        sp(),
    )?;
    let (_, tup) = b.emit_prim(
        root,
        PrimOp::TupleMake,
        &[r1, r2],
        EdgeFact::default(),
        sp(),
    )?;
    b.set_region_results(root, &[tup])?;
    let mut before = b.finish();
    let aff_id_cert = make_cert(
        interner,
        ZirCatalogEntry::StrictMonotone,
        ZirEdgeInvertibility::Bijective,
        ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::one(),
            offset: Int::zero(),
        },
    );
    attach_reindex(&mut before, n1, false, Some(aff_id_cert));
    attach_reindex(&mut before, n2, false, Some(id_cert));

    let mut a = ModuleBuilder::new();
    let (af, ar, aps) = a.begin_function(
        interner.intern("l01"),
        &[ParamSpec::new(f_map_int()), ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    a.set_entry(af);
    let _ = emit_id_lambda(&mut a, ar)?;
    let _ = second(&mut a, ar)?;
    let (_, atup) = a.emit_prim(
        ar,
        PrimOp::TupleMake,
        &[aps[0], aps[1]],
        EdgeFact::default(),
        sp(),
    )?;
    a.set_region_results(ar, &[atup])?;
    Ok((before, a.finish(), vec![n1.0, n2.0]))
}

#[test]
fn replay_law01_identity_reindex_and_batched_sites() -> TestResult {
    let mut interner = Interner::new();
    let (before, after, matched) = law01_pair(&mut interner, false)?;
    check_single_step(
        &before,
        &after,
        AlgebraLawId::IdentityReindex,
        matched,
        None,
        &interner,
        &LawReplayContext::strict(),
    )?;
    // An Identity certificate alone does not prove `λx. 1*x + 0` is the identity function.
    let (before, after, matched) = law01_pair(&mut interner, true)?;
    let step = RewriteStep {
        before: alpha_hash_module(&before, &interner)?,
        after: alpha_hash_module(&after, &interner)?,
        matched,
        justification: StepJustification::Law {
            law: AlgebraLawId::IdentityReindex,
            side: None,
        },
    };
    let res = replay_law_step(
        &before,
        &after,
        &step,
        &interner,
        &LawReplayContext::strict(),
    );
    assert!(!matches!(res, Ok(Grade::Proved)), "{res:?}");
    Ok(())
}

#[test]
fn replay_law02_reindex_fusion_affine_and_composed_certs() -> TestResult {
    let mut interner = Interner::new();
    let c1 = make_cert(
        &interner,
        ZirCatalogEntry::StrictMonotone,
        ZirEdgeInvertibility::Bijective,
        ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(2),
            offset: Int::from(1),
        },
    );
    let c2 = make_cert(
        &interner,
        ZirCatalogEntry::StrictMonotone,
        ZirEdgeInvertibility::Bijective,
        ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(3),
            offset: Int::from(4),
        },
    );
    let c_comp = make_cert(
        &interner,
        ZirCatalogEntry::StrictMonotone,
        ZirEdgeInvertibility::Bijective,
        ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(6),
            offset: Int::from(7),
        },
    );

    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("l02"),
        &[ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let r1 = emit_affine_lambda(&mut b, root, 2, 1)?;
    let r2 = emit_affine_lambda(&mut b, root, 3, 4)?;
    let (n1, v1) = b.emit_prim(root, PrimOp::Reindex, &[ps[0], r1], f_map_int(), sp())?;
    let (n2, v2) = b.emit_prim(root, PrimOp::Reindex, &[v1, r2], f_map_int(), sp())?;
    b.set_region_results(root, &[v2])?;
    let mut before = b.finish();
    attach_reindex(&mut before, n1, false, Some(c1));
    attach_reindex(&mut before, n2, false, Some(c2));

    let mut a = ModuleBuilder::new();
    let (af, ar, aps) = a.begin_function(
        interner.intern("l02"),
        &[ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    a.set_entry(af);
    let ar1 = emit_affine_lambda(&mut a, ar, 2, 1)?;
    let ar2 = emit_affine_lambda(&mut a, ar, 3, 4)?;
    let rcomp = emit_composed_unary(&mut a, ar, ar1, ar2)?;
    let (an, av) = a.emit_prim(ar, PrimOp::Reindex, &[aps[0], rcomp], f_map_int(), sp())?;
    a.set_region_results(ar, &[av])?;
    let mut after = a.finish();
    attach_reindex(&mut after, an, false, Some(c_comp));

    check_single_step(
        &before,
        &after,
        AlgebraLawId::ReindexFusion,
        vec![n1.0, n2.0],
        None,
        &interner,
        &LawReplayContext::strict(),
    )
}

#[test]
fn replay_law03_fam_reindex_fusion_map_and_lambda() -> TestResult {
    let mut interner = Interner::new();
    let c_aff = make_cert(
        &interner,
        ZirCatalogEntry::StrictMonotone,
        ZirEdgeInvertibility::Bijective,
        ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(2),
            offset: Int::from(3),
        },
    );
    let mut b = ModuleBuilder::new();
    let (fid, root, _) = b.begin_function(interner.intern("l03_m"), &[], true, sp())?;
    b.set_entry(fid);
    let (_, k1) = b.emit_const(root, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, v1) = b.emit_const(root, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (mn, mval) = b.emit_prim(root, PrimOp::MapMake, &[k1, v1], f_map_int(), sp())?;
    let r = emit_affine_lambda(&mut b, root, 2, 3)?;
    let (rn, out) = b.emit_prim(root, PrimOp::Reindex, &[mval, r], f_map_int(), sp())?;
    b.set_region_results(root, &[out])?;
    let mut before = b.finish();
    attach_reindex(&mut before, rn, false, Some(c_aff));

    let mut a = ModuleBuilder::new();
    let (af, ar, _) = a.begin_function(interner.intern("l03_m"), &[], true, sp())?;
    a.set_entry(af);
    let _ = a.emit_const(ar, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, av1) = a.emit_const(ar, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let _ = emit_affine_lambda(&mut a, ar, 2, 3)?;
    let (_, nk) = a.emit_const(ar, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, am) = a.emit_prim(ar, PrimOp::MapMake, &[nk, av1], f_map_int(), sp())?;
    a.set_region_results(ar, &[am])?;
    check_single_step(
        &before,
        &a.finish(),
        AlgebraLawId::FamReindexFusion,
        vec![mn.0, rn.0],
        None,
        &interner,
        &LawReplayContext::strict(),
    )?;

    let c_neg = make_cert(
        &interner,
        ZirCatalogEntry::StrictMonotone,
        ZirEdgeInvertibility::Bijective,
        ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(-1),
            offset: Int::from(4),
        },
    );
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, _) = b2.begin_function(interner.intern("l03_l"), &[], true, sp())?;
    b2.set_entry(f2);
    let (ln_body, lps) = b2.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b2.set_region_results(ln_body, &[lps[0]])?;
    let (lam_n, lam_v) = b2.emit_lambda(
        r2,
        ln_body,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let r_neg = emit_affine_lambda(&mut b2, r2, -1, 4)?;
    let (rn2, out2) = b2.emit_prim(
        r2,
        PrimOp::Reindex,
        &[lam_v, r_neg],
        EdgeFact::default(),
        sp(),
    )?;
    b2.set_region_results(r2, &[out2])?;
    let mut before2 = b2.finish();
    attach_reindex(&mut before2, rn2, false, Some(c_neg));

    let mut a2 = ModuleBuilder::new();
    let (af2, ar2, _) = a2.begin_function(interner.intern("l03_l"), &[], true, sp())?;
    a2.set_entry(af2);
    let lam_a = emit_id_lambda(&mut a2, ar2)?;
    let _ = emit_affine_lambda(&mut a2, ar2, -1, 4)?;
    let (ibody, ips) = a2.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            })),
        ],
    )?;
    let (_, off) = a2.emit_const(ibody, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (_, sh) = a2.emit_prim(ibody, PrimOp::Sub, &[ips[0], off], f_int(), sp())?;
    let (_, neg) = a2.emit_prim(ibody, PrimOp::Neg, &[sh], f_int(), sp())?;
    let (_, app) = a2.emit_apply(
        ibody,
        ApplyTarget::Indirect,
        &[ips[1], neg],
        &[EdgeFact::default()],
        sp(),
    )?;
    a2.set_region_results(ibody, &[app[0]])?;
    let (_, fl) = a2.emit_lambda(
        ar2,
        ibody,
        1,
        1,
        &[lam_a],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Unknown],
        }),
        sp(),
    )?;
    a2.set_region_results(ar2, &[fl])?;
    check_single_step(
        &before2,
        &a2.finish(),
        AlgebraLawId::FamReindexFusion,
        vec![lam_n.0, rn2.0],
        None,
        &interner,
        &LawReplayContext::strict(),
    )
}

#[test]
fn replay_laws_04_05_06_discard_commute_and_union_dist() -> TestResult {
    let mut interner = Interner::new();
    let ctx = LawReplayContext::strict();
    // Law 4a: discard(f, true) -> f (Map/Set carrier only — never Array)
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("l04a"),
        &[ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let t_lam = emit_const_bool_lambda(&mut b, root, true)?;
    let (dn, dv) = b.emit_prim(root, PrimOp::Discard, &[ps[0], t_lam], f_map_int(), sp())?;
    b.set_region_results(root, &[dv])?;
    let mut before = b.finish();
    attach_discard(&mut before, dn);

    let mut a = ModuleBuilder::new();
    let (af, ar, aps) = a.begin_function(
        interner.intern("l04a"),
        &[ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    a.set_entry(af);
    let _ = emit_const_bool_lambda(&mut a, ar, true)?;
    a.set_region_results(ar, &[aps[0]])?;
    check_single_step(
        &before,
        &a.finish(),
        AlgebraLawId::DiscardIdentityFusion,
        vec![dn.0],
        None,
        &interner,
        &ctx,
    )?;

    // Law 4b: discard(discard(f, p), q) -> discard(f, p && q)
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, ps2) = b2.begin_function(
        interner.intern("l04b"),
        &[ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    b2.set_entry(f2);
    let p_lam = emit_cmp_lambda(&mut b2, r2, PrimOp::Gt, 0)?;
    let q_lam = emit_cmp_lambda(&mut b2, r2, PrimOp::Lt, 10)?;
    let (d1, v1) = b2.emit_prim(r2, PrimOp::Discard, &[ps2[0], p_lam], f_arr_int(), sp())?;
    let (d2, v2) = b2.emit_prim(r2, PrimOp::Discard, &[v1, q_lam], f_arr_int(), sp())?;
    b2.set_region_results(r2, &[v2])?;
    let mut before2 = b2.finish();
    attach_discard(&mut before2, d1);
    attach_discard(&mut before2, d2);

    let mut a2 = ModuleBuilder::new();
    let (af2, ar2, aps2) = a2.begin_function(
        interner.intern("l04b"),
        &[ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    a2.set_entry(af2);
    let ap = emit_cmp_lambda(&mut a2, ar2, PrimOp::Gt, 0)?;
    let aq = emit_cmp_lambda(&mut a2, ar2, PrimOp::Lt, 10)?;
    let pred_ty = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Bool],
    });
    let (cbody, cps) = a2.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(EdgeFact::default()),
            ParamSpec::new(pred_ty.clone()),
            ParamSpec::new(pred_ty),
        ],
    )?;
    let (_, pr) = a2.emit_apply(
        cbody,
        ApplyTarget::Indirect,
        &[cps[1], cps[0]],
        &[f_bool()],
        sp(),
    )?;
    let (_, qr) = a2.emit_apply(
        cbody,
        ApplyTarget::Indirect,
        &[cps[2], cps[0]],
        &[f_bool()],
        sp(),
    )?;
    let (_, conj) = a2.emit_prim(cbody, PrimOp::And, &[pr[0], qr[0]], f_bool(), sp())?;
    a2.set_region_results(cbody, &[conj])?;
    let (_, pq) = a2.emit_lambda(
        ar2,
        cbody,
        1,
        1,
        &[ap, aq],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Unknown],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?;
    let (ad, av) = a2.emit_prim(ar2, PrimOp::Discard, &[aps2[0], pq], f_arr_int(), sp())?;
    a2.set_region_results(ar2, &[av])?;
    let mut after2 = a2.finish();
    attach_discard(&mut after2, ad);
    check_single_step(
        &before2,
        &after2,
        AlgebraLawId::DiscardIdentityFusion,
        vec![d1.0, d2.0],
        None,
        &interner,
        &ctx,
    )?;

    // Law 5: DiscardReindexCommutation (2-arg key-only predicate)
    let mut b5 = ModuleBuilder::new();
    let (f5, r5, ps5) = b5.begin_function(
        interner.intern("l05"),
        &[ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    b5.set_entry(f5);
    let kfn = emit_affine_lambda(&mut b5, r5, 1, 1)?;
    let pred2 = emit_key_only_2arg_pred(&mut b5, r5, 3)?;
    let (rn5, rv5) = b5.emit_prim(r5, PrimOp::Reindex, &[ps5[0], kfn], f_map_int(), sp())?;
    let (dn5, dv5) = b5.emit_prim(r5, PrimOp::Discard, &[rv5, pred2], f_map_int(), sp())?;
    b5.set_region_results(r5, &[dv5])?;
    let mut before5 = b5.finish();
    let c5 = make_cert(
        &interner,
        ZirCatalogEntry::StrictMonotone,
        ZirEdgeInvertibility::Bijective,
        ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::one(),
            offset: Int::one(),
        },
    );
    attach_reindex(&mut before5, rn5, false, Some(c5.clone()));
    attach_discard(&mut before5, dn5);

    let mut a5 = ModuleBuilder::new();
    let (af5, ar5, aps5) = a5.begin_function(
        interner.intern("l05"),
        &[ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    a5.set_entry(af5);
    let akfn = emit_affine_lambda(&mut a5, ar5, 1, 1)?;
    let apred2 = emit_key_only_2arg_pred(&mut a5, ar5, 3)?;
    let (kb, kps) = a5.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(EdgeFact::default()),
            ParamSpec::new(EdgeFact::default()),
            ParamSpec::new(EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            })),
            ParamSpec::new(EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int, ZirType::Int],
                results: vec![ZirType::Bool],
            })),
        ],
    )?;
    let (_, rk) = a5.emit_apply(
        kb,
        ApplyTarget::Indirect,
        &[kps[2], kps[0]],
        &[EdgeFact::default()],
        sp(),
    )?;
    let (_, kp_res) = a5.emit_apply(
        kb,
        ApplyTarget::Indirect,
        &[kps[3], rk[0], kps[1]],
        &[f_bool()],
        sp(),
    )?;
    a5.set_region_results(kb, &[kp_res[0]])?;
    let (_, comp_p) = a5.emit_lambda(
        ar5,
        kb,
        2,
        1,
        &[akfn, apred2],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Unknown, ZirType::Unknown],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?;
    let (ad5, adv5) = a5.emit_prim(ar5, PrimOp::Discard, &[aps5[0], comp_p], f_map_int(), sp())?;
    let (arn5, arv5) = a5.emit_prim(ar5, PrimOp::Reindex, &[adv5, akfn], f_map_int(), sp())?;
    a5.set_region_results(ar5, &[arv5])?;
    let mut after5 = a5.finish();
    attach_discard(&mut after5, ad5);
    attach_reindex(&mut after5, arn5, false, Some(c5));
    check_single_step(
        &before5,
        &after5,
        AlgebraLawId::DiscardReindexCommutation,
        vec![rn5.0, dn5.0],
        None,
        &interner,
        &ctx,
    )?;

    // Law 6: DisjointUnionDistribution over ArrayConcat
    let mut b6 = ModuleBuilder::new();
    let (f6, r6, ps6) = b6.begin_function(
        interner.intern("l06"),
        &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    b6.set_entry(f6);
    let p6 = emit_cmp_lambda(&mut b6, r6, PrimOp::Gt, 0)?;
    let (un6, uv6) = b6.emit_prim(
        r6,
        PrimOp::ArrayConcat,
        &[ps6[0], ps6[1]],
        f_arr_int(),
        sp(),
    )?;
    let (dn6, dv6) = b6.emit_prim(r6, PrimOp::Discard, &[uv6, p6], f_arr_int(), sp())?;
    b6.set_region_results(r6, &[dv6])?;
    let mut before6 = b6.finish();
    attach_discard(&mut before6, dn6);

    let mut a6 = ModuleBuilder::new();
    let (af6, ar6, aps6) = a6.begin_function(
        interner.intern("l06"),
        &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    a6.set_entry(af6);
    let ap6 = emit_cmp_lambda(&mut a6, ar6, PrimOp::Gt, 0)?;
    let (da6, va6) = a6.emit_prim(ar6, PrimOp::Discard, &[aps6[0], ap6], f_arr_int(), sp())?;
    let (db6, vb6) = a6.emit_prim(ar6, PrimOp::Discard, &[aps6[1], ap6], f_arr_int(), sp())?;
    let (_, m6) = a6.emit_prim(ar6, PrimOp::ArrayConcat, &[va6, vb6], f_arr_int(), sp())?;
    a6.set_region_results(ar6, &[m6])?;
    let mut after6 = a6.finish();
    attach_discard(&mut after6, da6);
    attach_discard(&mut after6, db6);
    check_single_step(
        &before6,
        &after6,
        AlgebraLawId::DisjointUnionDistribution,
        vec![un6.0, dn6.0],
        None,
        &interner,
        &ctx,
    )
}

#[test]
fn law1_rejects_non_map_receivers_array_range_set() -> TestResult {
    let mut interner = Interner::new();
    let ctx = LawReplayContext::default();
    let non_map_facts = [
        ("arr", f_arr_int()),
        (
            "rng",
            EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        ),
        ("set", EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)))),
    ];
    for (tag, recv_fact) in non_map_facts {
        let mut b = ModuleBuilder::new();
        let (f, r, ps) = b.begin_function(
            interner.intern(&format!("l1_reject_{tag}")),
            &[ParamSpec::new(recv_fact.clone())],
            true,
            sp(),
        )?;
        b.set_entry(f);
        let id_fn = emit_id_lambda(&mut b, r)?;
        let (rn, rv) = b.emit_prim(r, PrimOp::Reindex, &[ps[0], id_fn], f_map_int(), sp())?;
        b.set_region_results(r, &[rv])?;
        let mut before = b.finish();
        attach_reindex(
            &mut before,
            rn,
            false,
            Some(make_cert(
                &interner,
                ZirCatalogEntry::Identity,
                ZirEdgeInvertibility::Bijective,
                ZirWitnessDetail::Identity,
            )),
        );
        let mut a = ModuleBuilder::new();
        let (af, ar, aps) = a.begin_function(
            interner.intern(&format!("l1_reject_{tag}")),
            &[ParamSpec::new(recv_fact)],
            true,
            sp(),
        )?;
        a.set_entry(af);
        a.set_region_results(ar, &[aps[0]])?;
        let after = a.finish();
        let step = RewriteStep {
            before: alpha_hash_module(&before, &interner)?,
            after: alpha_hash_module(&after, &interner)?,
            matched: vec![rn.0],
            justification: StepJustification::Law {
                law: AlgebraLawId::IdentityReindex,
                side: None,
            },
        };
        assert!(
            replay_law_step(&before, &after, &step, &interner, &ctx).is_err(),
            "IdentityReindex must reject non-Map receiver `{tag}`"
        );
    }
    // Also reject ArrayMake even if its output EdgeFact claims Map.
    let mut bm = ModuleBuilder::new();
    let (fm, rm, pm) = bm.begin_function(
        interner.intern("l1_reject_array_make"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    bm.set_entry(fm);
    let (_, am) = bm.emit_prim(rm, PrimOp::ArrayMake, &[pm[0]], f_map_int(), sp())?;
    let id_fn = emit_id_lambda(&mut bm, rm)?;
    let (rn, rv) = bm.emit_prim(rm, PrimOp::Reindex, &[am, id_fn], f_map_int(), sp())?;
    bm.set_region_results(rm, &[rv])?;
    let mut before_m = bm.finish();
    attach_reindex(&mut before_m, rn, false, None);
    let mut am_b = ModuleBuilder::new();
    let (afm, arm, apm) = am_b.begin_function(
        interner.intern("l1_reject_array_make"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    am_b.set_entry(afm);
    let (_, aam) = am_b.emit_prim(arm, PrimOp::ArrayMake, &[apm[0]], f_map_int(), sp())?;
    am_b.set_region_results(arm, &[aam])?;
    let after_m = am_b.finish();
    let step_m = RewriteStep {
        before: alpha_hash_module(&before_m, &interner)?,
        after: alpha_hash_module(&after_m, &interner)?,
        matched: vec![rn.0],
        justification: StepJustification::Law {
            law: AlgebraLawId::IdentityReindex,
            side: None,
        },
    };
    assert!(replay_law_step(&before_m, &after_m, &step_m, &interner, &ctx).is_err());
    Ok(())
}

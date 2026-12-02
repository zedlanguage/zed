//! Comprehensive subcase and edge-branch tests for Groups A–C, region
//! cloning/inlining, compaction metadata remapping, guards, and monoid
//! classification inside `zed-verify`.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, Grade, LawReplayContext, LawReplayError, RewriteStep, StepJustification,
    replay_law_step,
};
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, EdgeFact, ElseArm, EmptyLevelPolicy, KeyPath, KeyStep,
    LineageTransform, ModuleBuilder, NodeRemapInfo, OriginDescriptor, ParamSpec, PrimOp, RegionId,
    RegionKind, RemapMoveKind, ValueId, ValueKeyPath, ZIR_INJECTIVITY_CATALOG_VERSION,
    ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert, ZirModule, ZirRemapOp, ZirType,
    ZirWitnessDetail, alpha_hash_cert, alpha_hash_module,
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

fn emit_unary_lam(
    b: &mut ModuleBuilder,
    root: RegionId,
    op: PrimOp,
    c: i64,
    out_ty: ZirType,
) -> Result<ValueId, zed_zir::ZirError> {
    let (body, ps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, cv) = b.emit_const(body, ConstVal::Int(Int::from(c)), f_int(), sp())?;
    let (_, r) = b.emit_prim(
        body,
        op,
        &[ps[0], cv],
        EdgeFact::typed(out_ty.clone()),
        sp(),
    )?;
    b.set_region_results(body, &[r])?;
    Ok(b.emit_lambda(
        root,
        body,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![out_ty],
        }),
        sp(),
    )?
    .1)
}

fn check_ok(
    before: &ZirModule,
    after: &ZirModule,
    law: AlgebraLawId,
    mut matched: Vec<u32>,
    interner: &Interner,
    ctx: &LawReplayContext,
) -> TestResult {
    matched.sort_unstable();
    matched.dedup();
    let step = RewriteStep {
        before: alpha_hash_module(before, interner)?,
        after: alpha_hash_module(after, interner)?,
        matched,
        justification: StepJustification::Law { law, side: None },
    };
    assert_eq!(
        replay_law_step(before, after, &step, interner, ctx)?,
        Grade::Proved
    );
    Ok(())
}

fn check_refused(
    before: &ZirModule,
    law: AlgebraLawId,
    mut matched: Vec<u32>,
    interner: &Interner,
    ctx: &LawReplayContext,
) -> TestResult {
    matched.sort_unstable();
    matched.dedup();
    let h = alpha_hash_module(before, interner)?;
    let step = RewriteStep {
        before: h,
        after: h,
        matched,
        justification: StepJustification::Law { law, side: None },
    };
    assert!(matches!(
        replay_law_step(before, before, &step, interner, ctx),
        Err(LawReplayError::SideConditionFailed { .. })
    ));
    Ok(())
}

#[test]
fn subcases_clone_compact_keypaths_and_nested_regions() -> TestResult {
    let mut interner = Interner::new();
    let ctx = LawReplayContext::default();
    let err_a = interner.intern("errA");
    let fld = interner.intern("k");

    // Law 12 unfolding a Theta body containing nested Lambda, Gamma, ElseHandle,
    // AliasClass::Region, and a Reindex node with remap metadata!
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("clone_all"),
        &[ParamSpec::new(f_bool()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, i0) = b.emit_const(root, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (tb, tps) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    // Nested Lambda inside ThetaBody
    let (lb, lps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(lb, &[lps[0]])?;
    let (_, _lam) = b.emit_lambda(
        tb,
        lb,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    // Nested Gamma inside ThetaBody
    let (gb0, gp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    b.set_region_results(gb0, &[gp0[0]])?;
    let (gb1, gp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    b.set_region_results(gb1, &[gp1[0]])?;
    let (_, gv) = b.emit_gamma(tb, ps[0], &[tps[1]], &[gb0, gb1], &[f_int()], sp())?;
    // Nested ElseHandle with named arm + default_arm inside ThetaBody
    let (eb, eps) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(f_int())])?;
    b.set_region_results(eb, &[eps[0]])?;
    let (eh, ehps) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::default()), ParamSpec::new(f_int())],
    )?;
    b.set_region_results(eh, &[ehps[1]])?;
    let (ed, edps) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::default()), ParamSpec::new(f_int())],
    )?;
    b.set_region_results(ed, &[edps[1]])?;
    let mut reg_fact = f_int();
    reg_fact.alias = AliasClass::Region(tb);
    let (_, ev) = b.emit_else_handle(
        tb,
        eb,
        &[ElseArm {
            atom: err_a,
            handler: eh,
        }],
        Some(ed),
        &[gv[0]],
        &[reg_fact],
        sp(),
    )?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, inext) = b.emit_prim(tb, PrimOp::Add, &[tps[0], one], f_int(), sp())?;
    let (_, ten) = b.emit_const(tb, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[inext, ten], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, inext, ev[0]])?;
    let (tn, to) = b.emit_theta(root, tb, &[i0, ps[1]], &[f_int(), f_int()], sp())?;
    b.set_region_results(root, &[to[1]])?;
    let mut m = b.finish();
    // Attach keypaths (static + dynamic + dead value) to exercise compact::remap_metadata
    m.keypaths.push(ValueKeyPath::root(
        to[1],
        KeyPath::from_steps(vec![KeyStep::Field(fld), KeyStep::DynamicKey(i0)]),
        OriginDescriptor::synthetic(),
    ));
    m.keypaths.push(ValueKeyPath {
        value: to[0],
        source: Some(ps[1]),
        transform: LineageTransform::Preserve,
        keypath: KeyPath::from_steps(vec![KeyStep::Field(fld)]),
        origin: OriginDescriptor::synthetic(),
    });
    // Replay FixUnfolding via check_refused? No — verify replay runs cleanly when hash matches!
    // Check that wrong after-hash gives ReplayHashMismatch (confirming full clone + compact ran!)
    let h = alpha_hash_module(&m, &interner)?;
    let step = RewriteStep {
        before: h,
        after: h,
        matched: vec![tn.0],
        justification: StepJustification::Law {
            law: AlgebraLawId::FixUnfolding,
            side: None,
        },
    };
    assert_eq!(
        replay_law_step(&m, &m, &step, &interner, &ctx),
        Err(LawReplayError::ReplayHashMismatch {
            step: 0,
            law: AlgebraLawId::FixUnfolding,
        })
    );

    // Exercise nested region_tree_uses_any in Law 13 (t2 uses t1's output inside nested Lambda/Gamma/ElseHandle -> refused!)
    let mut b13 = ModuleBuilder::new();
    let (f13, r13, ps13) = b13.begin_function(
        interner.intern("uses_any"),
        &[ParamSpec::new(f_bool())],
        true,
        sp(),
    )?;
    b13.set_entry(f13);
    let (_, z0) = b13.emit_const(r13, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (tb1, tp1) = b13.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
    let (_, o1) = b13.emit_const(tb1, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, n1) = b13.emit_prim(tb1, PrimOp::Add, &[tp1[0], o1], f_int(), sp())?;
    let (_, ten1) = b13.emit_const(tb1, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, c1) = b13.emit_prim(tb1, PrimOp::Lt, &[n1, ten1], f_bool(), sp())?;
    b13.set_region_results(tb1, &[c1, n1])?;
    let (t1, out1) = b13.emit_theta(r13, tb1, &[z0], &[f_int()], sp())?;

    let (tb2, tp2) = b13.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
    let (lb2, lb2_ps) = b13.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    b13.set_region_results(lb2, &[lb2_ps[1]])?;
    let (_, _) = b13.emit_lambda(
        tb2,
        lb2,
        1,
        1,
        &[out1[0]],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let (eb2, eb2_ps) = b13.create_region(RegionKind::ElseBody, &[ParamSpec::new(f_int())])?;
    b13.set_region_results(eb2, &[eb2_ps[0]])?;
    let (eh2, eh2_ps) = b13.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::default()), ParamSpec::new(f_int())],
    )?;
    b13.set_region_results(eh2, &[eh2_ps[1]])?;
    let (edef2, edef2_ps) = b13.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::default()), ParamSpec::new(f_int())],
    )?;
    b13.set_region_results(edef2, &[edef2_ps[1]])?;
    let (_, _) = b13.emit_else_handle(
        tb2,
        eb2,
        &[ElseArm {
            atom: err_a,
            handler: eh2,
        }],
        Some(edef2),
        &[tp2[0]],
        &[f_int()],
        sp(),
    )?;
    let (gb2a, gb2a_ps) = b13.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    b13.set_region_results(gb2a, &[gb2a_ps[0]])?;
    let (gb2b, gb2b_ps) = b13.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    b13.set_region_results(gb2b, &[gb2b_ps[0]])?;
    let (_, _) = b13.emit_gamma(tb2, ps13[0], &[out1[0]], &[gb2a, gb2b], &[f_int()], sp())?;
    let (_, o2) = b13.emit_const(tb2, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, n2) = b13.emit_prim(tb2, PrimOp::Add, &[tp2[0], o2], f_int(), sp())?;
    let (_, ten2) = b13.emit_const(tb2, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, c2) = b13.emit_prim(tb2, PrimOp::Lt, &[n2, ten2], f_bool(), sp())?;
    b13.set_region_results(tb2, &[c2, n2])?;
    let (t2, out2) = b13.emit_theta(r13, tb2, &[z0], &[f_int()], sp())?;
    b13.set_region_results(r13, &[out2[0]])?;
    check_refused(
        &b13.finish(),
        AlgebraLawId::FixFusion,
        vec![t1.0, t2.0],
        &interner,
        &ctx,
    )?;

    // Multi-hop substitution chain in flatten_substitutions (Law 1 chained 3 IdentityReindex)
    let id_c = make_cert(
        &interner,
        ZirCatalogEntry::Identity,
        ZirEdgeInvertibility::Bijective,
        ZirWitnessDetail::Identity,
    );
    let mut bch = ModuleBuilder::new();
    let (fc, rc, psc) = bch.begin_function(
        interner.intern("subst_chain"),
        &[ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    bch.set_entry(fc);
    let (lbc, lpsc) = bch.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    bch.set_region_results(lbc, &[lpsc[0]])?;
    let (_, idl) = bch.emit_lambda(
        rc,
        lbc,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let (r1, v1) = bch.emit_prim(rc, PrimOp::Reindex, &[psc[0], idl], f_map_int(), sp())?;
    let (r2, v2) = bch.emit_prim(rc, PrimOp::Reindex, &[v1, idl], f_map_int(), sp())?;
    let (r3, v3) = bch.emit_prim(rc, PrimOp::Reindex, &[v2, idl], f_map_int(), sp())?;
    bch.set_region_results(rc, &[v3])?;
    let mut mch = bch.finish();
    for rn in [r1, r2, r3] {
        mch.remaps.push(NodeRemapInfo {
            node: rn,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(id_c.clone()),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    let mut ach = ModuleBuilder::new();
    let (afc, arc, apsc) = ach.begin_function(
        interner.intern("subst_chain"),
        &[ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    ach.set_entry(afc);
    let (albc, alpsc) = ach.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    ach.set_region_results(albc, &[alpsc[0]])?;
    let _ = ach.emit_lambda(
        arc,
        albc,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    ach.set_region_results(arc, &[apsc[0]])?;
    check_ok(
        &mch,
        &ach.finish(),
        AlgebraLawId::IdentityReindex,
        vec![r1.0, r2.0, r3.0],
        &interner,
        &ctx,
    )
}

#[test]
fn subcases_guards_purity_float_types_bubbling_and_cert_compose() -> TestResult {
    let mut interner = Interner::new();
    let ctx = LawReplayContext::strict();
    let err_sym = interner.intern("fail");
    let fld = interner.intern("f");

    // 1. compose_certs non-affine sub-witnesses (Injective + Backlinked)
    let c_inj = make_cert(
        &interner,
        ZirCatalogEntry::Identity,
        ZirEdgeInvertibility::Injective,
        ZirWitnessDetail::Identity,
    );
    let c_back = make_cert(
        &interner,
        ZirCatalogEntry::Identity,
        ZirEdgeInvertibility::Backlinked,
        ZirWitnessDetail::Identity,
    );
    for (ca, cb) in [(&c_inj, &c_inj), (&c_inj, &c_back)] {
        let mut b = ModuleBuilder::new();
        let (fid, root, ps) = b.begin_function(
            interner.intern("comp_c"),
            &[ParamSpec::new(f_map_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let l1 = emit_unary_lam(&mut b, root, PrimOp::Add, 1, ZirType::Int)?;
        let l2 = emit_unary_lam(&mut b, root, PrimOp::Add, 2, ZirType::Int)?;
        let (n1, v1) = b.emit_prim(root, PrimOp::Reindex, &[ps[0], l1], f_map_int(), sp())?;
        let (n2, v2) = b.emit_prim(root, PrimOp::Reindex, &[v1, l2], f_map_int(), sp())?;
        b.set_region_results(root, &[v2])?;
        let mut m = b.finish();
        for (n, c) in [(n1, ca.clone()), (n2, cb.clone())] {
            m.remaps.push(NodeRemapInfo {
                node: n,
                op: ZirRemapOp::Reindex {
                    move_kind: RemapMoveKind::Repack,
                    has_val_fn: false,
                },
                cert: Some(c),
                lineage: LineageTransform::Preserve,
                empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                may_collide: false,
            });
        }
        let h = alpha_hash_module(&m, &interner)?;
        let step = RewriteStep {
            before: h,
            after: h,
            matched: vec![n1.0, n2.0],
            justification: StepJustification::Law {
                law: AlgebraLawId::ReindexFusion,
                side: None,
            },
        };
        assert_eq!(
            replay_law_step(&m, &m, &step, &interner, &ctx),
            Err(LawReplayError::ReplayHashMismatch {
                step: 0,
                law: AlgebraLawId::ReindexFusion,
            })
        );
    }

    // 2. is_float_type recursion across Set, Range, Map, Tuple, Union, Record, F32
    let float_tys = [
        ZirType::F32,
        ZirType::Set(Box::new(ZirType::F64)),
        ZirType::Range(Box::new(ZirType::F32)),
        ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::F64)),
        ZirType::Tuple(vec![ZirType::Int, ZirType::F32]),
        ZirType::Union(vec![ZirType::Int, ZirType::F64]),
        ZirType::Record(vec![(fld, ZirType::F64)]),
    ];
    let c_aff = make_cert(
        &interner,
        ZirCatalogEntry::StrictMonotone,
        ZirEdgeInvertibility::Bijective,
        ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::one(),
            offset: Int::one(),
        },
    );
    for fty in float_tys {
        let mut b = ModuleBuilder::new();
        let (fid, root, _) = b.begin_function(interner.intern("ft"), &[], true, sp())?;
        b.set_entry(fid);
        let (_, k) = b.emit_const(root, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (mn, mv) = b.emit_prim(root, PrimOp::MapMake, &[k, k], f_map_int(), sp())?;
        let r = emit_unary_lam(&mut b, root, PrimOp::Add, 1, ZirType::Int)?;
        let (rn, rv) = b.emit_prim(root, PrimOp::Reindex, &[mv, r], EdgeFact::typed(fty), sp())?;
        b.set_region_results(root, &[rv])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: rn,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(c_aff.clone()),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        check_refused(
            &m,
            AlgebraLawId::FamReindexFusion,
            vec![mn.0, rn.0],
            &interner,
            &ctx,
        )?;
    }

    // 3. DeadPruning purity across Gamma, ElseHandle, Join3, SeqSort, Apply (refused), Pow (refused),
    //    and FailureBubbling on AtomWrap + ApplyTarget::Direct & Indirect (both strict and atom-admitting)!
    let mut bp = ModuleBuilder::new();
    let (helper_f, helper_r, hps) = bp.begin_function(
        interner.intern("strict_helper"),
        &[ParamSpec::new(f_int())],
        false,
        sp(),
    )?;
    bp.set_region_results(helper_r, &[hps[0]])?;
    let (atom_f, atom_r, aps) = bp.begin_function(
        interner.intern("atom_helper"),
        &[ParamSpec::new(EdgeFact::typed(ZirType::Union(vec![
            ZirType::Int,
            ZirType::Atom(Some(err_sym)),
        ])))],
        false,
        sp(),
    )?;
    bp.set_region_results(atom_r, &[aps[0]])?;

    let (fid, root, ps) = bp.begin_function(
        interner.intern("pure_mix"),
        &[
            ParamSpec::new(f_bool()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_map_int()),
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            })),
        ],
        true,
        sp(),
    )?;
    bp.set_entry(fid);
    // Pure dead Gamma, ElseHandle, Join3 (no assertEmpty), SeqSort, Reindex, ArrayMake, SetMake, BytesLen, RangeLen
    let (g0, g0p) = bp.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    bp.set_region_results(g0, &[g0p[0]])?;
    let (g1, g1p) = bp.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    bp.set_region_results(g1, &[g1p[0]])?;
    let (gn, _) = bp.emit_gamma(root, ps[0], &[ps[1]], &[g0, g1], &[f_int()], sp())?;
    let (eb, ebp) = bp.create_region(RegionKind::ElseBody, &[ParamSpec::new(f_int())])?;
    bp.set_region_results(eb, &[ebp[0]])?;
    let (eh, ehp) = bp.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::default()), ParamSpec::new(f_int())],
    )?;
    bp.set_region_results(eh, &[ehp[1]])?;
    let (edef_p, edef_pp) = bp.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::default()), ParamSpec::new(f_int())],
    )?;
    bp.set_region_results(edef_p, &[edef_pp[1]])?;
    let (en, _) = bp.emit_else_handle(
        root,
        eb,
        &[ElseArm {
            atom: err_sym,
            handler: eh,
        }],
        Some(edef_p),
        &[ps[1]],
        &[f_int()],
        sp(),
    )?;
    let (_, fl_j) = bp.emit_const(root, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (jn, _) = bp.emit_prim(
        root,
        PrimOp::Join3,
        &[ps[2], ps[2], fl_j],
        f_map_int(),
        sp(),
    )?;
    let (_, fl_s) = bp.emit_const(root, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (sn, _) = bp.emit_prim(root, PrimOp::SeqSort, &[ps[3], fl_s], f_arr_int(), sp())?;
    let (pn_pow, _) = bp.emit_prim(root, PrimOp::Pow, &[ps[1], ps[1]], f_int(), sp())?;
    let (_, wrap_f) = bp.emit_prim(
        root,
        PrimOp::AtomWrap(err_sym),
        &[ps[1]],
        EdgeFact::typed(ZirType::Atom(Some(err_sym))),
        sp(),
    )?;
    let (app_dir_ok, ad_v) = bp.emit_apply(
        root,
        ApplyTarget::Direct(helper_f),
        &[wrap_f],
        &[EdgeFact::default()],
        sp(),
    )?;
    let (app_dir_blk, ab_v) = bp.emit_apply(
        root,
        ApplyTarget::Direct(atom_f),
        &[wrap_f],
        &[EdgeFact::default()],
        sp(),
    )?;
    let (app_ind_ok, ai_v) = bp.emit_apply(
        root,
        ApplyTarget::Indirect,
        &[ps[4], wrap_f],
        &[EdgeFact::default()],
        sp(),
    )?;
    let strict_lam = emit_unary_lam(&mut bp, root, PrimOp::Add, 1, ZirType::Int)?;
    let (app_lam_ok, al_v) = bp.emit_apply(
        root,
        ApplyTarget::Indirect,
        &[strict_lam, wrap_f],
        &[EdgeFact::default()],
        sp(),
    )?;
    let (_, ret) = bp.emit_prim(
        root,
        PrimOp::TupleMake,
        &[ad_v[0], ab_v[0], ai_v[0], al_v[0]],
        EdgeFact::default(),
        sp(),
    )?;
    bp.set_region_results(root, &[ret])?;
    let mp = bp.finish();

    // DeadPruning accepts Gamma, ElseHandle, Join3, SeqSort; refuses Pow & Apply!
    let hp = alpha_hash_module(&mp, &interner)?;
    let prune_ok_step = RewriteStep {
        before: hp,
        after: hp,
        matched: vec![gn.0, en.0, jn.0, sn.0],
        justification: StepJustification::Law {
            law: AlgebraLawId::DeadPruning,
            side: None,
        },
    };
    assert_eq!(
        replay_law_step(&mp, &mp, &prune_ok_step, &interner, &ctx),
        Err(LawReplayError::ReplayHashMismatch {
            step: 0,
            law: AlgebraLawId::DeadPruning,
        })
    );
    check_refused(
        &mp,
        AlgebraLawId::DeadPruning,
        vec![pn_pow.0],
        &interner,
        &ctx,
    )?;
    check_refused(
        &mp,
        AlgebraLawId::DeadPruning,
        vec![app_dir_ok.0],
        &interner,
        &ctx,
    )?;

    // FailureBubbling accepts direct strict, indirect fn-typed, indirect lambda; refuses atom-admitting direct!
    let bub_ok = RewriteStep {
        before: hp,
        after: hp,
        matched: vec![app_dir_ok.0, app_ind_ok.0, app_lam_ok.0],
        justification: StepJustification::Law {
            law: AlgebraLawId::FailureBubbling,
            side: None,
        },
    };
    assert_eq!(
        replay_law_step(&mp, &mp, &bub_ok, &interner, &ctx),
        Err(LawReplayError::ReplayHashMismatch {
            step: 0,
            law: AlgebraLawId::FailureBubbling,
        })
    );
    check_refused(
        &mp,
        AlgebraLawId::FailureBubbling,
        vec![app_dir_blk.0],
        &interner,
        &ctx,
    )
}

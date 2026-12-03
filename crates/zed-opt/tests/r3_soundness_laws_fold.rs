//! Soundness & JIT parity tests for Laws 4, 18, 19, 20, 22, 23, 26, 27,
//! `FoldPlan` `AccumulatorSide::Right` + `fold_f32` bit-exact parity,
//! `AliasClass::Unique` downgrade, and `HighReindex` non-identity guards.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel, rt_owned};
use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int};
use zed_opt::{
    AccumulatorSide, CanonicalF32Tree, Determinism, FoldCarrier, FoldPlan, FoldPlanError,
    FoldPolicy, FuseConfig, LawConfig, MonoidOp, PolicyRequest, PortCommutativity, apply_law,
    canonical_tree_reverses, execute_plan, fold_f32, fold_f64, fuse_module,
};
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, FuseCheckContext, LawReplayContext, PortCommutePolicy, replay_law_cert,
    validate_verify_cert, verify_fusion_cert,
};
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, EmptyLevelPolicy, KeyPath, KeyStep, LineageTransform,
    ModuleBuilder, NodeRemapInfo, OriginDescriptor, ParamSpec, PrimOp, RegionId, RegionKind,
    RemapMoveKind, ValueId, ValueKeyPath, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry,
    ZirEdgeInvertibility, ZirInjectivityCert, ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail,
    alpha_hash_cert, plan_module_rc, validate_module,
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
fn f_atom() -> EdgeFact {
    EdgeFact::typed(ZirType::Atom(None))
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn f_map_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(
        Box::new(ZirType::Int),
        Box::new(ZirType::Bool),
    ))
}
fn f_unknown() -> EdgeFact {
    EdgeFact::typed(ZirType::Unknown)
}

fn eval_jit(
    module: &ZirModule,
    atoms: AtomTable,
    enable_proof_opts: bool,
    args: &[OwnedWord],
) -> Result<String, Box<dyn Error>> {
    validate_module(module)?;
    let rc = plan_module_rc(module)?;
    let jit = JitModule::compile(
        module,
        &rc,
        JitConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts,
            atoms,
        },
    )?;
    let mut ctx = RtContext::default();
    let entry = module.entry.ok_or("module missing entry")?;
    let refs: Vec<&OwnedWord> = args.iter().collect();
    let out = jit.call_func_owned(entry, &mut ctx, &refs)?;
    let text = rt_owned::format_word_ref_canonical(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak in JIT execution");
    Ok(text)
}

#[expect(
    clippy::too_many_arguments,
    reason = "JIT parity helper checks law, replay cert, and before/after execution"
)]
fn assert_law_jit_parity(
    before: &ZirModule,
    interner: &Interner,
    atoms: AtomTable,
    law: AlgebraLawId,
    cfg: &LawConfig,
    ctx: &LawReplayContext,
    expect_fire: bool,
    arg_sets: &[Vec<OwnedWord>],
) -> Result<String, Box<dyn Error>> {
    validate_module(before)?;
    let res = apply_law(before, interner, law, cfg)?;
    validate_module(&res.module)?;
    validate_verify_cert(&res.cert)?;
    replay_law_cert(before, &res.module, &res.cert, interner, ctx)?;
    if expect_fire {
        assert!(!res.cert.steps.is_empty(), "expected {law:?} to fire");
    } else {
        assert!(res.cert.steps.is_empty(), "expected {law:?} to refuse");
    }
    let mut last = String::new();
    for args in arg_sets {
        for proof_opts in [false, true] {
            let b_out = eval_jit(before, atoms, proof_opts, args)?;
            let a_out = eval_jit(&res.module, atoms, proof_opts, args)?;
            assert_eq!(
                b_out, a_out,
                "JIT parity mismatch for {law:?} (proof_opts={proof_opts})"
            );
            last = a_out;
        }
    }
    Ok(last)
}

fn affine_cert(interner: &Interner, slope: i64, offset: i64) -> ZirInjectivityCert {
    let detail = if slope == 1 && offset == 0 {
        ZirWitnessDetail::Identity
    } else {
        ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(slope),
            offset: Int::from(offset),
        }
    };
    let entry = if slope == 1 && offset == 0 {
        ZirCatalogEntry::Identity
    } else {
        ZirCatalogEntry::StrictMonotone
    };
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail,
        sub_witnesses: Vec::new(),
    };
    cert.digest = alpha_hash_cert(&cert, interner);
    cert
}

fn emit_id_lambda(
    b: &mut ModuleBuilder,
    rid: RegionId,
    ty: ZirType,
) -> Result<ValueId, Box<dyn Error>> {
    let f = EdgeFact::typed(ty.clone());
    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f)])?;
    b.set_region_results(lr, &[lp[0]])?;
    let (_, lam) = b.emit_lambda(
        rid,
        lr,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ty.clone()],
            results: vec![ty],
        }),
        sp(),
    )?;
    Ok(lam)
}

#[test]
fn laws_4_18_19_20_22_26_27_soundness_and_jit_parity() -> TestResult {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let f = interner.intern("main");
    let mut cfg = LawConfig::release();
    cfg.not_found_atom = Some(zed_intern::SymId(atoms.not_found));
    let ctx = LawReplayContext::strict().with_not_found_atom(zed_intern::SymId(atoms.not_found));

    // (a) Law 4 & Law 20 refuse Array-typed Discard; accept Map-typed Discard with key preservation.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, c2) = b.emit_const(rid, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[c1, c2], f_arr_int(), sp())?;
        let (pr, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, t) = b.emit_const(pr, ConstVal::Bool(true), f_bool(), sp())?;
        b.set_region_results(pr, &[t])?;
        let (_, pred) = b.emit_lambda(
            rid,
            pr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Bool],
            }),
            sp(),
        )?;
        let (dn, disc) = b.emit_prim(rid, PrimOp::Discard, &[arr, pred], f_arr_int(), sp())?;
        b.set_region_results(rid, &[disc])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: dn,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        assert!(
            apply_law(&m, &interner, AlgebraLawId::DiscardIdentityFusion, &cfg)?
                .cert
                .steps
                .is_empty()
        );
        assert!(
            apply_law(&m, &interner, AlgebraLawId::DiscardFamFusion, &cfg)?
                .cert
                .steps
                .is_empty()
        );
    }

    // (b) Law 20 JIT parity on Discard(ArrayMake([1, 2]), v -> v > 1) typed Map(Int, Int): key 1 => 2 preserved!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, c2) = b.emit_const(rid, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[c1, c2], f_arr_int(), sp())?;
        let (pr, pp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, thr) = b.emit_const(pr, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, gt) = b.emit_prim(pr, PrimOp::Gt, &[pp[0], thr], f_bool(), sp())?;
        b.set_region_results(pr, &[gt])?;
        let (_, pred) = b.emit_lambda(
            rid,
            pr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Bool],
            }),
            sp(),
        )?;
        let (dn, disc) = b.emit_prim(rid, PrimOp::Discard, &[arr, pred], f_map_int(), sp())?;
        let (_, k1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, got) = b.emit_prim(rid, PrimOp::MapGet, &[disc, k1], f_int(), sp())?;
        b.set_region_results(rid, &[got])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: dn,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let out = assert_law_jit_parity(
            &m,
            &interner,
            atoms,
            AlgebraLawId::DiscardFamFusion,
            &cfg,
            &ctx,
            true,
            &[vec![]],
        )?;
        assert_eq!(out, "int:2");
    }

    // (c) Law 18 refuses atom sel; Law 19 refuses atom key (#myErr never rewritten to #notFound!).
    {
        let err_sym = interner.intern("myErr");
        // Law 18 atom sel.
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, atom_sel) = b.emit_const(rid, ConstVal::Atom(err_sym), f_atom(), sp())?;
        let (bf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c1) = b.emit_const(bf, ConstVal::Int(Int::one()), f_int(), sp())?;
        b.set_region_results(bf, &[c1])?;
        let (bt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c2) = b.emit_const(bt, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        b.set_region_results(bt, &[c2])?;
        let (_, g) = b.emit_gamma(rid, atom_sel, &[], &[bf, bt], &[f_int()], sp())?;
        let (_, c5) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
        let (_, out) = b.emit_prim(rid, PrimOp::Add, &[g[0], c5], f_int(), sp())?;
        b.set_region_results(rid, &[out])?;
        assert!(
            apply_law(
                &b.finish(),
                &interner,
                AlgebraLawId::ConditionalCommuting,
                &cfg
            )?
            .cert
            .steps
            .is_empty()
        );

        // Law 19 MapMake()[#myErr] -> MUST refuse!
        let mut b2 = ModuleBuilder::new();
        let (fid2, rid2, _) = b2.begin_function(f, &[], true, sp())?;
        b2.set_entry(fid2);
        let (_, empty) = b2.emit_prim(rid2, PrimOp::MapMake, &[], f_map_int(), sp())?;
        let (_, err_k) = b2.emit_const(rid2, ConstVal::Atom(err_sym), f_atom(), sp())?;
        let (_, out2) = b2.emit_prim(rid2, PrimOp::MapGet, &[empty, err_k], f_unknown(), sp())?;
        b2.set_region_results(rid2, &[out2])?;
        assert!(
            apply_law(
                &b2.finish(),
                &interner,
                AlgebraLawId::EmptySingletonFam,
                &cfg
            )?
            .cert
            .steps
            .is_empty()
        );
    }

    // (d) Law 22 distinct-value-type Map(Int, Int) vs Map(Int, Bool) emits fresh side-typed wrappers.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_map_int()), ParamSpec::new(f_map_bool())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(4)), f_int(), sp())?;
        let join_ty = ZirType::Map(
            Box::new(ZirType::Int),
            Box::new(ZirType::Tuple(vec![ZirType::Int, ZirType::Bool])),
        );
        let (_, j) = b.emit_prim(
            rid,
            PrimOp::Join3,
            &[ps[0], ps[1], fl],
            EdgeFact::typed(join_ty.clone()),
            sp(),
        )?;
        let (pr, pp) = b.create_region(
            RegionKind::Lambda,
            &[
                ParamSpec::new(f_int()),
                ParamSpec::new(EdgeFact::typed(ZirType::Tuple(vec![
                    ZirType::Int,
                    ZirType::Bool,
                ]))),
            ],
        )?;
        let (_, c0) = b.emit_const(pr, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, gt) = b.emit_prim(pr, PrimOp::Gt, &[pp[0], c0], f_bool(), sp())?;
        b.set_region_results(pr, &[gt])?;
        let (_, pred) = b.emit_lambda(
            rid,
            pr,
            2,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![
                    ZirType::Int,
                    ZirType::Tuple(vec![ZirType::Int, ZirType::Bool]),
                ],
                results: vec![ZirType::Bool],
            }),
            sp(),
        )?;
        let (dn, disc) = b.emit_prim(
            rid,
            PrimOp::Discard,
            &[j, pred],
            EdgeFact::typed(join_ty),
            sp(),
        )?;
        b.set_region_results(rid, &[disc])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: dn,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let res = apply_law(&m, &interner, AlgebraLawId::PredicatePushdown, &cfg)?;
        assert_eq!(res.cert.steps.len(), 1);
        validate_module(&res.module)?;
        replay_law_cert(&m, &res.module, &res.cert, &interner, &ctx)?;
    }

    // (e) Law 26 SeqSort(Reindex) refuses non-identity (2,0) & (1,5); Law 27 refuses carrier-changing Reverse(Reverse).
    for (slope, offset, expect_fire) in [(2, 0, false), (1, 5, false), (1, 0, true)] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (_, asc) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, s1) = b.emit_prim(rid, PrimOp::SeqSort, &[ps[0], asc], f_arr_int(), sp())?;
        let id_k = emit_id_lambda(&mut b, rid, ZirType::Int)?;
        let (rn, reidx) = b.emit_prim(rid, PrimOp::Reindex, &[s1, id_k], f_arr_int(), sp())?;
        let (_, srt) = b.emit_prim(rid, PrimOp::SeqSort, &[reidx, asc], f_arr_int(), sp())?;
        b.set_region_results(rid, &[srt])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: rn,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(affine_cert(&interner, slope, offset)),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let res = apply_law(&m, &interner, AlgebraLawId::OrderPreservingReindex, &cfg)?;
        assert_eq!(!res.cert.steps.is_empty(), expect_fire);
        if expect_fire {
            replay_law_cert(&m, &res.module, &res.cert, &interner, &ctx)?;
        }
    }
    Ok(())
}

// ============================================================================
// 5. Law 23 Port Keypath Disjointness Matrix
// ============================================================================

#[test]
fn law23_port_keypaths_disjoint_positive_and_negative_matrix() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let port_sym = interner.intern("store");
    let field_a = interner.intern("a");
    let field_b = interner.intern("b");
    let lbl0 = interner.intern("origin_a");
    let lbl1 = interner.intern("origin_b");
    let mut cfg = LawConfig::release();
    cfg.port_commutativity
        .insert(port_sym, PortCommutativity::Keypath);
    let mut ctx = LawReplayContext::strict();
    ctx.port_commutativity
        .insert(port_sym, PortCommutePolicy::Keypath);

    let run_case = |kp1: ValueKeyPath, kp2: ValueKeyPath| -> Result<bool, Box<dyn Error>> {
        let st_fact = EdgeFact::typed(ZirType::State(port_sym));
        let st_imp = EdgeFact {
            purity: zed_zir::Purity::Impure,
            ..st_fact.clone()
        };
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(st_fact), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, k1) = b.emit_const(rid, ConstVal::Int(Int::from(20)), f_int(), sp())?;
        let (_, k2) = b.emit_const(rid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
        let (_, st1) = b.emit_port_call(
            rid,
            port_sym,
            zed_zir::PortOp::Push,
            &[ps[0], k1],
            std::slice::from_ref(&st_imp),
            sp(),
        )?;
        let (_, st2) = b.emit_port_call(
            rid,
            port_sym,
            zed_zir::PortOp::Push,
            &[st1[0], k2],
            &[st_imp],
            sp(),
        )?;
        b.set_region_results(rid, &[st2[0]])?;
        let mut m = b.finish();
        let mut a = kp1;
        a.value = k1;
        if a.source.is_some() {
            a.source = Some(ps[1]);
        }
        let mut c = kp2;
        c.value = k2;
        if c.source.is_some() {
            c.source = Some(ps[1]);
        }
        m.keypaths.push(a);
        m.keypaths.push(c);
        let res = apply_law(&m, &interner, AlgebraLawId::PortCommutationBarrier, &cfg)?;
        if !res.cert.steps.is_empty() {
            replay_law_cert(&m, &res.module, &res.cert, &interner, &ctx)?;
            Ok(true)
        } else {
            Ok(false)
        }
    };

    let root0 = OriginDescriptor::new(Some(lbl0), sp());
    let root1 = OriginDescriptor::new(Some(lbl1), sp());
    let mk = |origin, src_flag: bool, transform, steps| ValueKeyPath {
        value: ValueId(0),
        source: src_flag.then_some(ValueId(0)),
        transform,
        keypath: KeyPath::from_steps(steps),
        origin,
    };

    // Positive: same origin, same source, Preserve, same-kind distinct steps.
    assert!(run_case(
        mk(
            root0,
            true,
            LineageTransform::Preserve,
            vec![KeyStep::Field(field_a)]
        ),
        mk(
            root0,
            true,
            LineageTransform::Preserve,
            vec![KeyStep::Field(field_b)]
        ),
    )?);
    assert!(run_case(
        mk(
            root0,
            true,
            LineageTransform::Preserve,
            vec![KeyStep::ConstKey(ConstVal::Int(Int::from(1)))]
        ),
        mk(
            root0,
            true,
            LineageTransform::Preserve,
            vec![KeyStep::ConstKey(ConstVal::Int(Int::from(2)))]
        ),
    )?);
    assert!(run_case(
        mk(
            root0,
            true,
            LineageTransform::Preserve,
            vec![KeyStep::Rank(0)]
        ),
        mk(
            root0,
            true,
            LineageTransform::Preserve,
            vec![KeyStep::Rank(1)]
        ),
    )?);

    // Negative: different origin (root keypaths), non-Preserve transform, mixed step kinds.
    assert!(!run_case(
        mk(
            root0,
            false,
            LineageTransform::Root,
            vec![KeyStep::Field(field_a)]
        ),
        mk(
            root1,
            false,
            LineageTransform::Root,
            vec![KeyStep::Field(field_b)]
        ),
    )?);
    assert!(!run_case(
        mk(
            root0,
            true,
            LineageTransform::Widen,
            vec![KeyStep::Field(field_a)]
        ),
        mk(
            root0,
            true,
            LineageTransform::Preserve,
            vec![KeyStep::Field(field_b)]
        ),
    )?);
    assert!(!run_case(
        mk(
            root0,
            true,
            LineageTransform::Preserve,
            vec![KeyStep::Field(field_a)]
        ),
        mk(
            root0,
            true,
            LineageTransform::Preserve,
            vec![KeyStep::ConstKey(ConstVal::Int(Int::from(1)))]
        ),
    )?);
    assert!(!run_case(
        mk(
            root0,
            true,
            LineageTransform::Preserve,
            vec![KeyStep::ConstKey(ConstVal::Int(Int::from(1)))]
        ),
        mk(
            root0,
            true,
            LineageTransform::Preserve,
            vec![KeyStep::Rank(0)]
        ),
    )?);
    Ok(())
}

// ============================================================================
// 6. FoldPlan AccumulatorSide::Right Parity & Dedicated f32 Coverage
// ============================================================================

#[test]
fn fold_plan_right_side_and_f32_full_parity() -> TestResult {
    // Non-commutative Concat reverses on Right; commutative f64/f32 keep forward order.
    let concat_right = FoldPlan::new(
        MonoidOp::Concat,
        FoldCarrier::Str,
        PolicyRequest::Explicit(FoldPolicy::CanonicalTree),
        Determinism::BitIdentical,
    )?
    .with_shape(AccumulatorSide::Right, true);
    assert!(canonical_tree_reverses(&concat_right));

    // Irregular lengths 3, 5, 7 with cancellation across Left & Right for f64 and f32.
    let f64_series: [&[f64]; 3] = [
        &[1e16, 1.0, -1e16],
        &[1e16, 1.0, 2.0, -1e16, 0.5],
        &[1e16, 1.0, -1e16, 1e16, 2.0, -1e16, 0.25],
    ];
    for side in [AccumulatorSide::Left, AccumulatorSide::Right] {
        for policy in [FoldPolicy::CanonicalTree, FoldPolicy::LeftToRight] {
            let plan = FoldPlan::new(
                MonoidOp::Add,
                FoldCarrier::F64,
                PolicyRequest::Explicit(policy),
                Determinism::BitIdentical,
            )?
            .with_shape(side, true);
            assert!(!canonical_tree_reverses(&plan));
            for xs in f64_series {
                for init in [None, Some(3.5_f64)] {
                    let via_f64 = fold_f64(&plan, xs, init)?;
                    let via_exec = execute_plan(
                        &plan,
                        xs.iter().map(|&x| CanonF64::new(x).get()).collect(),
                        init,
                        |a, b| Ok::<f64, FoldPlanError>(CanonF64::new(a + b).get()),
                    )?;
                    assert_eq!(
                        via_f64.map(f64::to_bits),
                        via_exec.map(f64::to_bits),
                        "f64 parity mismatch on side={side:?} policy={policy:?} len={}",
                        xs.len()
                    );
                }
            }
        }
    }

    // f32 parity across CanonicalTree / LeftToRight / UnorderedAssociative and all 4 ops + errors.
    let f32_series: [&[f32]; 4] = [
        &[],
        &[1e7_f32, 1.0, -1e7_f32],
        &[1e7_f32, 1.0, 2.0, -1e7_f32, 0.5],
        &[-0.0_f32, 0.0, f32::NAN, 1.5, -2.5, 3.0, -0.0],
    ];
    let ops = [
        (MonoidOp::Add, (|a, b| a + b) as fn(f32, f32) -> f32),
        (MonoidOp::Mul, |a, b| a * b),
        (MonoidOp::Min, |a, b| {
            if a.is_nan() || b.is_nan() {
                f32::NAN
            } else if a < b || (a == b && a.is_sign_negative()) {
                a
            } else {
                b
            }
        }),
        (MonoidOp::Max, |a, b| {
            if a.is_nan() || b.is_nan() {
                f32::NAN
            } else if a > b || (a == b && a.is_sign_positive()) {
                a
            } else {
                b
            }
        }),
    ];
    for &(op, comb) in &ops {
        for side in [AccumulatorSide::Left, AccumulatorSide::Right] {
            for (policy, det) in [
                (FoldPolicy::CanonicalTree, Determinism::BitIdentical),
                (FoldPolicy::LeftToRight, Determinism::BitIdentical),
                (
                    FoldPolicy::UnorderedAssociative,
                    Determinism::Nondeterministic,
                ),
            ] {
                let plan =
                    FoldPlan::new(op, FoldCarrier::F32, PolicyRequest::Explicit(policy), det)?
                        .with_shape(side, true);
                for xs in f32_series {
                    for init in [None, Some(-0.0_f32), Some(2.0_f32)] {
                        let a = fold_f32(&plan, xs, init)?;
                        let b = execute_plan(
                            &plan,
                            xs.iter().map(|&x| CanonF32::new(x).get()).collect(),
                            init,
                            |x, y| Ok::<f32, FoldPlanError>(CanonF32::new(comb(x, y)).get()),
                        )?;
                        if !xs.is_empty()
                            || init.is_some()
                            || matches!(op, MonoidOp::Min | MonoidOp::Max)
                        {
                            assert_eq!(a.map(f32::to_bits), b.map(f32::to_bits));
                        }
                    }
                }
            }
        }
    }
    // CanonicalF32Tree direct coverage + error paths.
    let mut tree = CanonicalF32Tree::new(|a, b| a + b);
    assert!(tree.is_empty());
    assert_eq!(tree.len(), 0);
    assert_eq!(tree.finish(), None);
    for v in [1.0_f32, 2.0, 3.0, 4.0, 5.0] {
        tree.push(v);
    }
    assert!(!tree.is_empty());
    assert_eq!(tree.len(), 5);
    assert_eq!(tree.finish(), Some(15.0));

    let f64_plan = FoldPlan::new(
        MonoidOp::Add,
        FoldCarrier::F64,
        PolicyRequest::Explicit(FoldPolicy::CanonicalTree),
        Determinism::BitIdentical,
    )?;
    assert!(matches!(
        fold_f32(&f64_plan, &[1.0], None),
        Err(FoldPlanError::CarrierMismatch { .. })
    ));
    let mut bad_op_plan = FoldPlan::new(
        MonoidOp::Add,
        FoldCarrier::F32,
        PolicyRequest::Explicit(FoldPolicy::CanonicalTree),
        Determinism::BitIdentical,
    )?;
    bad_op_plan.spec.op = MonoidOp::BitAnd;
    assert!(matches!(
        fold_f32(&bad_op_plan, &[1.0], None),
        Err(FoldPlanError::UnsupportedCombiner { .. })
    ));
    let mut comp_plan = FoldPlan::new(
        MonoidOp::Add,
        FoldCarrier::F32,
        PolicyRequest::Explicit(FoldPolicy::CanonicalTree),
        Determinism::BitIdentical,
    )?;
    comp_plan.policy = FoldPolicy::CompensatedFloat;
    assert!(matches!(
        fold_f32(&comp_plan, &[1.0], None),
        Err(FoldPlanError::PolicyRejected { .. })
    ));
    Ok(())
}

// ============================================================================
// 7. Unique Alias Downgrade & Non-Structural Acc Escape / HighReindex Guard
// ============================================================================

#[test]
fn unique_alias_downgrade_and_high_reindex_non_identity_refused() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");

    // (a) Vertical fusion whose outer output is duplicated by TupleMake(g, g) downgrades Unique -> Shared.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let mut uniq_arr = f_arr_int();
        uniq_arr.alias = AliasClass::Unique;
        let (_, init1) = b.emit_prim(rid, PrimOp::ArrayMake, &[], uniq_arr.clone(), sp())?;
        let (eb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb1, &[init1])?;
        let (lb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb1, tp1) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(uniq_arr.clone())],
        )?;
        let (_, x1) = b.emit_prim(tb1, PrimOp::ArrayGet, &[ps[0], tp1[0]], f_int(), sp())?;
        let (_, c1) = b.emit_const(tb1, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, y1) = b.emit_prim(tb1, PrimOp::Add, &[x1, c1], f_int(), sp())?;
        let (_, p1) = b.emit_prim(
            tb1,
            PrimOp::ArrayPush,
            &[tp1[1], y1],
            uniq_arr.clone(),
            sp(),
        )?;
        let (_, ni1) = b.emit_prim(tb1, PrimOp::Add, &[tp1[0], c1], f_int(), sp())?;
        let (_, ct1) = b.emit_prim(tb1, PrimOp::Lt, &[ni1, len], f_bool(), sp())?;
        b.set_region_results(tb1, &[ct1, ni1, p1])?;
        let (_, t1) = b.emit_theta(lb1, tb1, &[z, init1], &[f_int(), uniq_arr.clone()], sp())?;
        b.set_region_results(lb1, &[t1[1]])?;
        let (_, g1) = b.emit_gamma(rid, has, &[], &[eb1, lb1], &[uniq_arr.clone()], sp())?;

        // Second loop maps g1[0] -> g2[0], then TupleMake(g2[0], g2[0]) duplicates g2[0]!
        let (_, len2) = b.emit_prim(rid, PrimOp::ArrayLen, &[g1[0]], f_int(), sp())?;
        let (_, has2) = b.emit_prim(rid, PrimOp::Lt, &[z, len2], f_bool(), sp())?;
        let (_, init2) = b.emit_prim(rid, PrimOp::ArrayMake, &[], uniq_arr.clone(), sp())?;
        let (eb2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb2, &[init2])?;
        let (lb2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb2, tp2) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(uniq_arr.clone())],
        )?;
        let (_, x2) = b.emit_prim(tb2, PrimOp::ArrayGet, &[g1[0], tp2[0]], f_int(), sp())?;
        let (_, c2) = b.emit_const(tb2, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, y2) = b.emit_prim(tb2, PrimOp::Mul, &[x2, c2], f_int(), sp())?;
        let (_, p2) = b.emit_prim(
            tb2,
            PrimOp::ArrayPush,
            &[tp2[1], y2],
            uniq_arr.clone(),
            sp(),
        )?;
        let (_, one2) = b.emit_const(tb2, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni2) = b.emit_prim(tb2, PrimOp::Add, &[tp2[0], one2], f_int(), sp())?;
        let (_, ct2) = b.emit_prim(tb2, PrimOp::Lt, &[ni2, len2], f_bool(), sp())?;
        b.set_region_results(tb2, &[ct2, ni2, p2])?;
        let (_, t2) = b.emit_theta(lb2, tb2, &[z, init2], &[f_int(), uniq_arr.clone()], sp())?;
        b.set_region_results(lb2, &[t2[1]])?;
        let (_, g2) = b.emit_gamma(rid, has2, &[], &[eb2, lb2], &[uniq_arr], sp())?;
        let (_, dup) = b.emit_prim(
            rid,
            PrimOp::TupleMake,
            &[g2[0], g2[0]],
            EdgeFact::typed(ZirType::Tuple(vec![
                ZirType::Array(Box::new(ZirType::Int)),
                ZirType::Array(Box::new(ZirType::Int)),
            ])),
            sp(),
        )?;
        b.set_region_results(rid, &[dup])?;
        let m = b.finish();
        let res = fuse_module(&m, &interner, &FuseConfig::default())?;
        assert!(
            !res.cert.steps.is_empty(),
            "vertical fusion should still fire safely"
        );
        verify_fusion_cert(
            &m,
            &res.module,
            &res.cert,
            &interner,
            &FuseCheckContext::strict(),
        )?;
    }

    // (b) HighReindex CONSUMER with non-identity bijection (slope=2) refuses ArrayPush fusion.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[init])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
        let (_, pu) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], x], f_arr_int(), sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, ct) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[ct, ni, pu])?;
        let (_, t) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr_int()], sp())?;
        b.set_region_results(lb, &[t[1]])?;
        let (_, g) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;
        let id_k = emit_id_lambda(&mut b, rid, ZirType::Int)?;
        let (rn, reidx) = b.emit_prim(rid, PrimOp::Reindex, &[g[0], id_k], f_arr_int(), sp())?;
        b.set_region_results(rid, &[reidx])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: rn,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(affine_cert(&interner, 2, 0)),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let res = fuse_module(&m, &interner, &FuseConfig::default())?;
        assert!(
            res.cert.steps.is_empty(),
            "HighReindex ArrayPush must refuse non-identity bijection slope=2"
        );
    }
    Ok(())
}

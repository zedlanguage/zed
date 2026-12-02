//! Adversarial negative controls for `zed-verify` 28-law structural replay
//! proving ZERO false accepts across every `LawReplayError` variant and every
//! mathematical, IEEE-754, purity, failure-boundary, outer-join, port-barrier,
//! remap-collision, and Farkas linear-witness soundness guard.

use std::error::Error;

use zed_hash::ContentAddress;
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, BuilderKind, CertError, Combine, DomainFactKind, FarkasCert, FarkasStep,
    FusionCert, LawReplayContext, LawReplayError, LinearIneq, LinearProblem, LinearTerm,
    LinearWitness, RewriteRule, RewriteStep, StepJustification, VarDomain, VerifyCert,
    replay_law_cert, replay_law_step, replay_law_trace,
};
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeId, NodeRemapInfo,
    ParamSpec, PortOp, PrimOp, Purity, RegionId, RegionKind, RemapMoveKind, ValueId,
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
fn f_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn f_arr_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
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

fn nonzero_witness(val: i64) -> LinearWitness {
    let n = Int::from(val);
    let (coeff, pb) = if n.is_positive() {
        (Int::from(-1), n.neg())
    } else {
        (Int::one(), n)
    };
    let terms = vec![LinearTerm { var: 0, coeff }];
    LinearWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![LinearIneq {
                terms: terms.clone(),
                bound: pb,
            }],
            goal: Some(LinearIneq {
                terms,
                bound: Int::from(-1),
            }),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::NegatedGoal,
                FarkasStep::Combine(Combine {
                    r1: 0,
                    w1: Int::one(),
                    r2: 1,
                    w2: Int::one(),
                    divisor: None,
                }),
            ],
        },
    }
}

fn valid_id_reindex_pair(
    interner: &mut Interner,
) -> Result<(ZirModule, ZirModule, NodeId), Box<dyn Error>> {
    let fname = interner.intern("id_neg");
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(fname, &[ParamSpec::new(f_map_int())], true, sp())?;
    b.set_entry(fid);
    let id_lam = emit_id_lambda(&mut b, root)?;
    let (rn, rv) = b.emit_prim(root, PrimOp::Reindex, &[ps[0], id_lam], f_map_int(), sp())?;
    let (_, extra) = b.emit_const(root, ConstVal::Int(Int::from(7)), f_int(), sp())?;
    let (_, tup) = b.emit_prim(
        root,
        PrimOp::TupleMake,
        &[rv, extra],
        EdgeFact::default(),
        sp(),
    )?;
    b.set_region_results(root, &[tup])?;
    let mut before = b.finish();
    let mut id_cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail: ZirWitnessDetail::Identity,
        sub_witnesses: Vec::new(),
    };
    id_cert.digest = alpha_hash_cert(&id_cert, interner);
    before.remaps.push(NodeRemapInfo {
        node: rn,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(id_cert),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });

    let mut a = ModuleBuilder::new();
    let (af, ar, aps) = a.begin_function(fname, &[ParamSpec::new(f_map_int())], true, sp())?;
    a.set_entry(af);
    let _ = emit_id_lambda(&mut a, ar)?;
    let (_, aextra) = a.emit_const(ar, ConstVal::Int(Int::from(7)), f_int(), sp())?;
    let (_, atup) = a.emit_prim(
        ar,
        PrimOp::TupleMake,
        &[aps[0], aextra],
        EdgeFact::default(),
        sp(),
    )?;
    a.set_region_results(ar, &[atup])?;
    Ok((before, a.finish(), rn))
}

#[test]
fn rejects_structural_hash_matched_trace_and_justification_tampering() -> TestResult {
    let mut interner = Interner::new();
    let ctx = LawReplayContext::strict();
    let (before, after, rn) = valid_id_reindex_pair(&mut interner)?;
    let bh = alpha_hash_module(&before, &interner)?;
    let ah = alpha_hash_module(&after, &interner)?;
    let bad_hash = ContentAddress::ZERO;

    // 1. InvalidBeforeZir / InvalidAfterZir
    let mut invalid = before.clone();
    invalid.entry = Some(zed_zir::FuncId(99));
    let good_step = RewriteStep {
        before: bh,
        after: ah,
        matched: vec![rn.0],
        justification: StepJustification::Law {
            law: AlgebraLawId::IdentityReindex,
            side: None,
        },
    };
    assert!(matches!(
        replay_law_step(&invalid, &after, &good_step, &interner, &ctx),
        Err(LawReplayError::InvalidBeforeZir(_))
    ));
    assert!(matches!(
        replay_law_step(&before, &invalid, &good_step, &interner, &ctx),
        Err(LawReplayError::InvalidAfterZir(_))
    ));

    // 2. BeforeHashMismatch / AfterHashMismatch / broken cert chain
    let mut bad_before_step = good_step.clone();
    bad_before_step.before = bad_hash;
    assert_eq!(
        replay_law_step(&before, &after, &bad_before_step, &interner, &ctx),
        Err(LawReplayError::BeforeHashMismatch { step: 0 })
    );
    let mut bad_after_step = good_step.clone();
    bad_after_step.after = bad_hash;
    assert_eq!(
        replay_law_step(&before, &after, &bad_after_step, &interner, &ctx),
        Err(LawReplayError::AfterHashMismatch { step: 0 })
    );
    let broken_cert = VerifyCert {
        initial: bh,
        final_addr: ah,
        steps: vec![
            RewriteStep {
                before: bh,
                after: bh,
                matched: vec![rn.0],
                justification: good_step.justification.clone(),
            },
            RewriteStep {
                before: bad_hash,
                after: ah,
                matched: vec![rn.0],
                justification: good_step.justification.clone(),
            },
        ],
    };
    assert_eq!(
        replay_law_cert(&before, &after, &broken_cert, &interner, &ctx),
        Err(LawReplayError::InvalidCert(CertError::BrokenChain {
            index: 1
        }))
    );

    // 3. Cert endpoint mismatches & TraceLengthMismatch
    let wrong_init_cert = VerifyCert {
        initial: bad_hash,
        final_addr: ah,
        steps: vec![bad_before_step],
    };
    assert_eq!(
        replay_law_cert(&before, &after, &wrong_init_cert, &interner, &ctx),
        Err(LawReplayError::BeforeHashMismatch { step: 0 })
    );
    assert_eq!(
        replay_law_trace(&before, &[&after], &wrong_init_cert, &interner, &ctx),
        Err(LawReplayError::BeforeHashMismatch { step: 0 })
    );
    let wrong_final_cert = VerifyCert {
        initial: bh,
        final_addr: bad_hash,
        steps: vec![bad_after_step],
    };
    assert_eq!(
        replay_law_cert(&before, &after, &wrong_final_cert, &interner, &ctx),
        Err(LawReplayError::AfterHashMismatch { step: 1 })
    );
    let valid_cert = VerifyCert {
        initial: bh,
        final_addr: ah,
        steps: vec![good_step.clone()],
    };
    assert_eq!(
        replay_law_trace(&before, &[], &valid_cert, &interner, &ctx),
        Err(LawReplayError::TraceLengthMismatch {
            expected: 1,
            found: 0
        })
    );
    assert_eq!(
        replay_law_trace(&before, &[&before], &valid_cert, &interner, &ctx),
        Err(LawReplayError::AfterHashMismatch { step: 0 })
    );

    // 4. UnsupportedJustification (DomainFact and Fusion)
    let df_step = RewriteStep {
        before: bh,
        after: ah,
        matched: vec![rn.0],
        justification: StepJustification::DomainFact {
            kind: DomainFactKind::BoundsCheck,
            witness: nonzero_witness(3),
        },
    };
    assert_eq!(
        replay_law_step(&before, &after, &df_step, &interner, &ctx),
        Err(LawReplayError::UnsupportedJustification {
            step: 0,
            rule: RewriteRule::DomainFact(DomainFactKind::BoundsCheck),
        })
    );
    let fus_step = RewriteStep {
        before: bh,
        after: ah,
        matched: vec![rn.0],
        justification: StepJustification::Fusion(FusionCert {
            builder: BuilderKind::Appender,
            producers: vec![0],
            consumers: vec![1],
            fused: 0,
        }),
    };
    assert_eq!(
        replay_law_step(&before, &after, &fus_step, &interner, &ctx),
        Err(LawReplayError::UnsupportedJustification {
            step: 0,
            rule: RewriteRule::Fusion(BuilderKind::Appender),
        })
    );

    // 5. Empty, unsorted, and out-of-bounds matched node IDs
    let mut empty_m = good_step.clone();
    empty_m.matched = Vec::new();
    assert_eq!(
        replay_law_step(&before, &after, &empty_m, &interner, &ctx),
        Err(LawReplayError::EmptyMatchedNodes { step: 0 })
    );
    let mut dup_m = good_step.clone();
    dup_m.matched = vec![rn.0, rn.0];
    assert_eq!(
        replay_law_step(&before, &after, &dup_m, &interner, &ctx),
        Err(LawReplayError::UnsortedMatchedNodes { step: 0 })
    );
    let mut oob_m = good_step.clone();
    oob_m.matched = vec![999];
    assert_eq!(
        replay_law_step(&before, &after, &oob_m, &interner, &ctx),
        Err(LawReplayError::MatchedNodeOutOfBounds {
            step: 0,
            node: 999,
            node_count: before.nodes.len(),
        })
    );

    // 6. Wrong law ID label
    let mut wrong_law = good_step.clone();
    wrong_law.justification = StepJustification::Law {
        law: AlgebraLawId::ReindexFusion,
        side: None,
    };
    assert_eq!(
        replay_law_step(&before, &after, &wrong_law, &interner, &ctx),
        Err(LawReplayError::SideConditionFailed {
            step: 0,
            law: AlgebraLawId::ReindexFusion,
            node: rn.0,
        })
    );

    // 7. Extra unmatched node in `step.matched`
    let mut extra_m = good_step.clone();
    extra_m.matched = vec![0, rn.0];
    extra_m.matched.sort_unstable();
    extra_m.matched.dedup();
    assert!(matches!(
        replay_law_step(&before, &after, &extra_m, &interner, &ctx),
        Err(LawReplayError::SideConditionFailed {
            step: 0,
            law: AlgebraLawId::IdentityReindex,
            ..
        })
    ));

    // 8. Tampered unrelated constant `7 -> 999` in `after`
    let mut tampered = after.clone();
    let const_idx = tampered
        .consts
        .iter_enumerated()
        .find_map(|(cid, cv)| matches!(cv, ConstVal::Int(n) if *n == Int::from(7)).then_some(cid))
        .expect("const 7");
    if let Some(slot) = tampered.consts.get_mut(const_idx) {
        *slot = ConstVal::Int(Int::from(999));
    }
    let th = alpha_hash_module(&tampered, &interner)?;
    let tampered_step = RewriteStep {
        before: bh,
        after: th,
        matched: vec![rn.0],
        justification: good_step.justification,
    };
    assert_eq!(
        replay_law_step(&before, &tampered, &tampered_step, &interner, &ctx),
        Err(LawReplayError::ReplayHashMismatch {
            step: 0,
            law: AlgebraLawId::IdentityReindex,
        })
    );
    Ok(())
}

#[test]
fn rejects_strict_float_reassociation_and_bad_identities() -> TestResult {
    let mut interner = Interner::new();
    // Law 9 on f64 Add with -0.0: DENIED under strict(), plus +0.0 DENIED even when relaxed!
    let mut bf = ModuleBuilder::new();
    let (ff, rf, psf) = bf.begin_function(
        interner.intern("neg_f64"),
        &[ParamSpec::new(f_arr_f64()), ParamSpec::new(f_arr_f64())],
        true,
        sp(),
    )?;
    bf.set_entry(ff);
    let (unf, catf) = bf.emit_prim(
        rf,
        PrimOp::ArrayConcat,
        &[psf[0], psf[1]],
        f_arr_f64(),
        sp(),
    )?;
    let (_, flf) = bf.emit_const(rf, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let addf = emit_bin_lam(&mut bf, rf, PrimOp::Add, ZirType::F64)?;
    let (_, zneg) = bf.emit_const(rf, ConstVal::F64(CanonF64::new(-0.0)), f_f64(), sp())?;
    let (snf, svf) = bf.emit_prim(
        rf,
        PrimOp::PrefixScan,
        &[catf, flf, addf, zneg],
        f_f64(),
        sp(),
    )?;
    bf.set_region_results(rf, &[svf])?;
    let before_f = bf.finish();
    let bh = alpha_hash_module(&before_f, &interner)?;
    let mut matched = vec![unf.0, snf.0];
    matched.sort_unstable();
    let forged_step = RewriteStep {
        before: bh,
        after: bh,
        matched: matched.clone(),
        justification: StepJustification::Law {
            law: AlgebraLawId::FoldDisjointUnion,
            side: None,
        },
    };
    assert!(matches!(
        replay_law_step(
            &before_f,
            &before_f,
            &forged_step,
            &interner,
            &LawReplayContext::strict()
        ),
        Err(LawReplayError::SideConditionFailed {
            law: AlgebraLawId::FoldDisjointUnion,
            ..
        })
    ));

    // +0.0 is NOT the IEEE additive identity (-0.0 is!), so even relaxed mode MUST reject it!
    let mut bp = before_f;
    let c_neg = bp
        .consts
        .iter_enumerated()
        .find_map(|(cid, cv)| matches!(cv, ConstVal::F64(_)).then_some(cid))
        .expect("f64 const");
    if let Some(slot) = bp.consts.get_mut(c_neg) {
        *slot = ConstVal::F64(CanonF64::new(0.0));
    }
    let bph = alpha_hash_module(&bp, &interner)?;
    let pos_zero_step = RewriteStep {
        before: bph,
        after: bph,
        matched,
        justification: StepJustification::Law {
            law: AlgebraLawId::FoldDisjointUnion,
            side: None,
        },
    };
    assert!(matches!(
        replay_law_step(
            &bp,
            &bp,
            &pos_zero_step,
            &interner,
            &LawReplayContext::strict().with_determinism_relaxed(true)
        ),
        Err(LawReplayError::SideConditionFailed {
            law: AlgebraLawId::FoldDisjointUnion,
            ..
        })
    ));

    // Law 28 on f64 Mul under strict() MUST reject!
    let mut b28 = ModuleBuilder::new();
    let (f28, r28, ps28) = b28.begin_function(
        interner.intern("neg_l28"),
        &[ParamSpec::new(f_arr_f64())],
        true,
        sp(),
    )?;
    b28.set_entry(f28);
    let (_, flr) = b28.emit_const(r28, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (rn28, rv28) = b28.emit_prim(r28, PrimOp::SeqSort, &[ps28[0], flr], f_arr_f64(), sp())?;
    let (_, fls) = b28.emit_const(r28, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let mulf = emit_bin_lam(&mut b28, r28, PrimOp::Mul, ZirType::F64)?;
    let (_, onef) = b28.emit_const(r28, ConstVal::F64(CanonF64::new(1.0)), f_f64(), sp())?;
    let (sc28, sv28) = b28.emit_prim(
        r28,
        PrimOp::PrefixScan,
        &[rv28, fls, mulf, onef],
        f_f64(),
        sp(),
    )?;
    b28.set_region_results(r28, &[sv28])?;
    let m28 = b28.finish();
    let h28 = alpha_hash_module(&m28, &interner)?;
    let mut m28_ids = vec![rn28.0, sc28.0];
    m28_ids.sort_unstable();
    let step28 = RewriteStep {
        before: h28,
        after: h28,
        matched: m28_ids,
        justification: StepJustification::Law {
            law: AlgebraLawId::OrderReversalDualFold,
            side: None,
        },
    };
    assert!(matches!(
        replay_law_step(&m28, &m28, &step28, &interner, &LawReplayContext::strict()),
        Err(LawReplayError::SideConditionFailed {
            law: AlgebraLawId::OrderReversalDualFold,
            ..
        })
    ));
    Ok(())
}

#[test]
fn rejects_impure_pruning_div_zero_and_missing_forged_mismatched_linear_witnesses() -> TestResult {
    let mut interner = Interner::new();
    let ctx = LawReplayContext::strict();
    let io_port = interner.intern("io");
    let st_f = EdgeFact::typed(ZirType::State(io_port));
    let st_imp = EdgeFact {
        purity: Purity::Impure,
        ..st_f.clone()
    };

    // 1. Impure PortCall dead-pruning DENIED
    let mut bp = ModuleBuilder::new();
    let (fp, rp, psp) = bp.begin_function(
        interner.intern("neg_port_prune"),
        &[ParamSpec::new(st_f), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    bp.set_entry(fp);
    let (pn, _) = bp.emit_port_call(
        rp,
        io_port,
        PortOp::Push,
        &[psp[0], psp[1]],
        &[st_imp],
        sp(),
    )?;
    bp.set_region_results(rp, &[psp[1]])?;
    let mp = bp.finish();
    let hp = alpha_hash_module(&mp, &interner)?;
    let step_p = RewriteStep {
        before: hp,
        after: hp,
        matched: vec![pn.0],
        justification: StepJustification::Law {
            law: AlgebraLawId::DeadPruning,
            side: None,
        },
    };
    assert!(matches!(
        replay_law_step(&mp, &mp, &step_p, &interner, &ctx),
        Err(LawReplayError::SideConditionFailed {
            law: AlgebraLawId::DeadPruning,
            ..
        })
    ));

    // 2. Div(x, 0) dead-pruning DENIED
    let mut bz = ModuleBuilder::new();
    let (fz, rz, psz) = bz.begin_function(
        interner.intern("neg_div0"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    bz.set_entry(fz);
    let (_, zero) = bz.emit_const(rz, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (dn0, _) = bz.emit_prim(rz, PrimOp::Div, &[psz[0], zero], f_int(), sp())?;
    bz.set_region_results(rz, &[psz[0]])?;
    let mz = bz.finish();
    let hz = alpha_hash_module(&mz, &interner)?;
    let step_z = RewriteStep {
        before: hz,
        after: hz,
        matched: vec![dn0.0],
        justification: StepJustification::Law {
            law: AlgebraLawId::DeadPruning,
            side: Some(nonzero_witness(3)),
        },
    };
    assert!(matches!(
        replay_law_step(&mz, &mz, &step_z, &interner, &ctx),
        Err(LawReplayError::SideConditionFailed {
            law: AlgebraLawId::DeadPruning,
            ..
        })
    ));

    // 3. Div(x, 3) dead-pruning:
    //    (a) missing `side: None` -> MissingLinearWitness
    //    (b) invalid Farkas cert -> InvalidLinearWitness
    //    (c) valid Farkas cert for WRONG divisor (5 instead of 3) -> LinearWitnessMismatch
    let mut bd = ModuleBuilder::new();
    let (fd, rd, psd) = bd.begin_function(
        interner.intern("neg_div3"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    bd.set_entry(fd);
    let (_, three) = bd.emit_const(rd, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    let (dn3, _) = bd.emit_prim(rd, PrimOp::Div, &[psd[0], three], f_int(), sp())?;
    bd.set_region_results(rd, &[psd[0]])?;
    let md = bd.finish();

    let mut ad = ModuleBuilder::new();
    let (afd, ard, apsd) = ad.begin_function(
        interner.intern("neg_div3"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    ad.set_entry(afd);
    let _ = ad.emit_const(ard, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    ad.set_region_results(ard, &[apsd[0]])?;
    let mad = ad.finish();
    let hd = alpha_hash_module(&md, &interner)?;
    let had = alpha_hash_module(&mad, &interner)?;

    let step_missing = RewriteStep {
        before: hd,
        after: had,
        matched: vec![dn3.0],
        justification: StepJustification::Law {
            law: AlgebraLawId::DeadPruning,
            side: None,
        },
    };
    assert_eq!(
        replay_law_step(&md, &mad, &step_missing, &interner, &ctx),
        Err(LawReplayError::MissingLinearWitness {
            step: 0,
            law: AlgebraLawId::DeadPruning,
        })
    );

    let mut forged_lw = nonzero_witness(3);
    forged_lw.cert.steps.pop(); // leaves non-contradiction final row!
    let step_forged = RewriteStep {
        before: hd,
        after: had,
        matched: vec![dn3.0],
        justification: StepJustification::Law {
            law: AlgebraLawId::DeadPruning,
            side: Some(forged_lw),
        },
    };
    assert!(matches!(
        replay_law_step(&md, &mad, &step_forged, &interner, &ctx),
        Err(LawReplayError::InvalidLinearWitness { step: 0, .. })
    ));

    let step_wrong_prob = RewriteStep {
        before: hd,
        after: had,
        matched: vec![dn3.0],
        justification: StepJustification::Law {
            law: AlgebraLawId::DeadPruning,
            side: Some(nonzero_witness(5)),
        },
    };
    assert_eq!(
        replay_law_step(&md, &mad, &step_wrong_prob, &interner, &ctx),
        Err(LawReplayError::LinearWitnessMismatch {
            step: 0,
            law: AlgebraLawId::DeadPruning,
        })
    );
    Ok(())
}

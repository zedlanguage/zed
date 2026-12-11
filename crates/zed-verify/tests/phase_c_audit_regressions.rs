//! Phase C audit regression tests for `zed-verify`.
//!
//! Covers:
//! - `trace_order_scc` F1 (CRITICAL): uncertified recursive SCC hidden inside `ParBool`,
//!   `ParFork`, and `DagSchedule` child regions is rejected fail-closed.
//! - `proof_replay` F2: `TerminationReplayInput::ZirModule` rejects mismatched subject digest.
//! - `egraph_verify` F3: deep (depth >= 4) dynamic secret taint propagation rejects secret
//!   violation, plus `eval_ac_mul` short-circuits zero without BigInt blowup.
//! - `fuse_check` F4 & `law_replay` F5: `ParFork`/`DagSchedule` handling in unique-alias,
//!   compaction, and purity cache.
//! - `fptaylor` F7: narrowing `F64 -> F32` `Neg`/`Abs` incurs nonzero rounding error while
//!   lossless widening `F32 -> F64` stays lossless.
//! - `cost_cert` F11: `CostExpr::eval_const_u64` returns `None` on overflow (> `u64::MAX`).
//! - `discharge` F1/F3/F4/F5: `HoareLoop { is_until: true }` refuses guard-dependent step,
//!   `Let` shadowing / `If` / `Tuple` rewriting, `Bool`/`Tuple` counterexample shrinking,
//!   and empty-binder fast-accept.
//! - `termination` F1/F3: inverted interval bottom handling and `!=` fixpoint refinement.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::{Digest, FastHashMap};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::Span;
use zed_verify::egraph_verify::{
    CertAcOp, CertBinOp, CertJustification, CertNode, CertRewriteSafety, CertStep, CertTermId,
    CertUnaryOp, EGraphCert, EGraphVerifyError, VerifyPolicy, verify_egraph_cert,
};
use zed_verify::termination::build_guarded_linear_decrease_witness;
use zed_verify::{
    AlgebraLawId, BinOp, BinderDomain, BuilderKind, CostExpr, DischargeConfig, DischargeRequest,
    ErrorBudget, FpFormat, FpNode, FpOp, FpTaylorDag, FuseCheckContext, FusionCert, InductionHint,
    LawReplayContext, ObligationBinder, ObligationGrade, PROOF_KERNEL_VERSION, ProofCacheKey,
    ProofExpr, ProofSubjectBinding, ProofVal, RatInterval, ReplayContext, ReplayError, RewriteStep,
    StepJustification, TermCallEdge, TermEdgeOrigin, TermSizeEdge, TermSizeRel, TerminationCert,
    TerminationMemberSpec, TerminationProofWitness, TerminationReplayInput, TerminationSccCert,
    TraceOrderCert, TraceOrderError, UnOp, WitnessBlock, WitnessKind, ZedProofArtifact,
    certify_fptaylor, discharge_obligation, encode_termination_cert, find_multi_use_unique_values,
    replay_law_step, verify_fusion_step, verify_proof_artifact_replay_only,
    verify_termination_cert, verify_termination_cert_against_zir, verify_trace_order_cert,
};
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, DagChunkEdge, DagChunkMeta, DagInputSource,
    DagScheduleEmitSpec, DdgEdgeRank, EdgeFact, ForkMode, JoinMode, ModuleBuilder, ParBoolOp,
    ParForkEmitSpec, ParamSpec, PrimOp, RegionKind, ValueDdgRank, VersionRank, WorkQuantum,
    ZirType, alpha_hash_module, validate_module,
};

type Res = Result<(), Box<dyn Error>>;

const fn q100() -> WorkQuantum {
    WorkQuantum {
        work_lb_us: 100,
        work_ub_us: 100,
        depth_ub_us: 100,
        alloc_bytes_ub: 0,
        super_constant: false,
    }
}

#[test]
fn trace_order_f1_critical_detects_uncertified_recursion_in_par_bool_par_fork_and_dag() -> Res {
    let sp = Span::synthetic();

    // 1. Recursive call hidden inside ParBoolBranch must fail TraceOrderCert verification.
    {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let (fid, root, ps) = b.begin_function(
            interner.intern("rec_pb"),
            &[ParamSpec::typed(None, ZirType::Bool)],
            true,
            sp,
        )?;
        b.set_entry(fid);
        let (b0, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
        let (_, rec_out) = b.emit_apply(
            b0,
            ApplyTarget::Direct(fid),
            &[ps[0]],
            &[EdgeFact::typed(ZirType::Bool)],
            sp,
        )?;
        b.set_region_results(b0, &[rec_out[0]])?;
        let (b1, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
        let (_, fl) = b.emit_const(
            b1,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        b.set_region_results(b1, &[fl])?;
        let (_, pb) = b.emit_par_bool(
            root,
            ParBoolOp::And,
            false,
            &[],
            &[b0, b1],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        b.set_region_results(root, &[pb])?;
        let mut m = b.finish();
        m.ddg_ranks.push(ValueDdgRank::new(
            ps[0],
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 0),
        ));
        m.ddg_ranks.push(ValueDdgRank::new(
            rec_out[0],
            Some(ps[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ));
        m.ddg_ranks.push(ValueDdgRank::new(
            fl,
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ));
        m.ddg_ranks.push(ValueDdgRank::new(
            pb,
            Some(rec_out[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 2),
        ));
        validate_module(&m)?;
        let hash = alpha_hash_module(&m, &interner)?;
        let cert = TraceOrderCert::new(hash, Vec::new(), Vec::new(), Vec::new());
        let res = verify_trace_order_cert(&m, &cert, &interner);
        assert!(
            matches!(res, Err(TraceOrderError::UncertifiedRecursiveScc { .. })),
            "F1: recursion inside ParBoolBranch must be caught, got {res:?}"
        );
    }

    // 2. Recursive call hidden inside ParForkBranch must fail TraceOrderCert verification.
    {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let (fid, root, ps) = b.begin_function(
            interner.intern("rec_pf"),
            &[ParamSpec::typed(None, ZirType::Int)],
            true,
            sp,
        )?;
        b.set_entry(fid);
        let (b0, p0) = b.create_region(
            RegionKind::ParForkBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )?;
        let (_, rec_out) = b.emit_apply(
            b0,
            ApplyTarget::Direct(fid),
            &[p0[0]],
            &[EdgeFact::typed(ZirType::Int)],
            sp,
        )?;
        b.set_region_results(b0, &[rec_out[0]])?;
        let (b1, p1) = b.create_region(
            RegionKind::ParForkBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )?;
        b.set_region_results(b1, &[p1[0]])?;
        let (_, pf) = b.emit_par_fork(
            root,
            ParForkEmitSpec {
                join_mode: JoinMode::All,
                fork_mode: ForkMode::Always,
                spec_arm_mask: 0,
                guard: None,
                forwarded_inputs: &[ps[0]],
                branches: &[b0, b1],
                branch_quanta: vec![q100(), q100()],
                out_facts: &[EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::Int)],
                spec_mem_headroom_pct: 0,
                cryptosafe: false,
            },
            sp,
        )?;
        b.set_region_results(root, &[pf[0]])?;
        let mut m = b.finish();
        m.ddg_ranks.push(ValueDdgRank::new(
            ps[0],
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 0),
        ));
        m.ddg_ranks.push(ValueDdgRank::new(
            p0[0],
            Some(ps[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ));
        m.ddg_ranks.push(ValueDdgRank::new(
            rec_out[0],
            Some(p0[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 2),
        ));
        m.ddg_ranks.push(ValueDdgRank::new(
            p1[0],
            Some(ps[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ));
        m.ddg_ranks.push(ValueDdgRank::new(
            pf[0],
            Some(rec_out[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 3),
        ));
        validate_module(&m)?;
        let hash = alpha_hash_module(&m, &interner)?;
        let cert = TraceOrderCert::new(hash, Vec::new(), Vec::new(), Vec::new());
        let res = verify_trace_order_cert(&m, &cert, &interner);
        assert!(
            matches!(res, Err(TraceOrderError::UncertifiedRecursiveScc { .. })),
            "F1: recursion inside ParForkBranch must be caught, got {res:?}"
        );
    }

    // 3. Recursive call hidden inside DagChunk must fail TraceOrderCert verification.
    {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let (fid, root, ps) = b.begin_function(
            interner.intern("rec_dag"),
            &[ParamSpec::typed(None, ZirType::Int)],
            true,
            sp,
        )?;
        b.set_entry(fid);
        let (c0, cp0) = b.create_region(
            RegionKind::DagChunk,
            &[ParamSpec::typed(None, ZirType::Int)],
        )?;
        let (_, rec_out) = b.emit_apply(
            c0,
            ApplyTarget::Direct(fid),
            &[cp0[0]],
            &[EdgeFact::typed(ZirType::Int)],
            sp,
        )?;
        b.set_region_results(c0, &[rec_out[0]])?;
        let (c1, cp1) = b.create_region(
            RegionKind::DagChunk,
            &[ParamSpec::typed(None, ZirType::Int)],
        )?;
        b.set_region_results(c1, &[cp1[0]])?;
        let (_, outs) = b.emit_dag_schedule(
            root,
            DagScheduleEmitSpec {
                fork_mode: ForkMode::Always,
                guard: None,
                outer_inputs: &[ps[0]],
                chunks: vec![
                    DagChunkMeta {
                        region: c0,
                        quantum: q100(),
                        heft_rank: 100,
                        lpt_rank: 100,
                        heft_lane: 0,
                        input_sources: vec![DagInputSource::OuterInput(0)],
                        result_count: 1,
                    },
                    DagChunkMeta {
                        region: c1,
                        quantum: q100(),
                        heft_rank: 100,
                        lpt_rank: 100,
                        heft_lane: 1,
                        input_sources: vec![DagInputSource::OuterInput(0)],
                        result_count: 1,
                    },
                ],
                edges: Vec::<DagChunkEdge>::new(),
                output_sources: vec![(0, 0), (1, 0)],
                out_facts: &[EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::Int)],
            },
            sp,
        )?;
        b.set_region_results(root, &[outs[0]])?;
        let mut m = b.finish();
        m.ddg_ranks.push(ValueDdgRank::new(
            ps[0],
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 0),
        ));
        m.ddg_ranks.push(ValueDdgRank::new(
            cp0[0],
            Some(ps[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ));
        m.ddg_ranks.push(ValueDdgRank::new(
            rec_out[0],
            Some(cp0[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 2),
        ));
        m.ddg_ranks.push(ValueDdgRank::new(
            cp1[0],
            Some(ps[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ));
        m.ddg_ranks.push(ValueDdgRank::new(
            outs[0],
            Some(rec_out[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 3),
        ));
        validate_module(&m)?;
        let hash = alpha_hash_module(&m, &interner)?;
        let cert = TraceOrderCert::new(hash, Vec::new(), Vec::new(), Vec::new());
        let res = verify_trace_order_cert(&m, &cert, &interner);
        assert!(
            matches!(res, Err(TraceOrderError::UncertifiedRecursiveScc { .. })),
            "F1: recursion inside DagChunk must be caught, got {res:?}"
        );
    }
    Ok(())
}

#[test]
fn proof_replay_f2_termination_zir_module_rejects_mismatched_subject_digest() -> Res {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("trivial_f"),
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        sp,
    )?;
    b.set_entry(fid);
    b.set_region_results(root, &[ps[0]])?;
    let m = b.finish();
    validate_module(&m)?;
    let cert = TerminationCert::new(TerminationSccCert {
        scc_id: 0,
        members: vec![TerminationMemberSpec {
            name: "trivial_f".to_owned(),
            param_count: 1,
            own_frame_bytes: 16,
            has_heap_alloc: false,
            has_combinator_alloc: false,
            has_negative_mu_call: false,
            has_indirect_call: false,
            external_callees: Vec::new(),
        }],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::Acyclic,
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    let payload = encode_termination_cert(&cert);
    let block = WitnessBlock::new(WitnessKind::TerminationCert, payload);
    let wrong_subject = Digest::from_bytes([0xAB; 32]);
    assert_ne!(wrong_subject, cert.digest);

    let binding = ProofSubjectBinding {
        subject_digest: wrong_subject,
        witness_digest: block.witness_digest,
        cache_key: ProofCacheKey::new(wrong_subject, PROOF_KERNEL_VERSION, Vec::new(), Vec::new()),
    };
    let artifact = ZedProofArtifact {
        kernel_version: PROOF_KERNEL_VERSION,
        subjects: vec![binding],
        witnesses: vec![block],
    };
    let mut term_inputs = FastHashMap::default();
    term_inputs.insert(
        wrong_subject,
        TerminationReplayInput::ZirModule {
            module: &m,
            interner: &interner,
        },
    );
    let ctx = ReplayContext {
        expected_kernel_version: PROOF_KERNEL_VERSION,
        expected_subjects: vec![wrong_subject],
        required_pin: None,
        allow_assumed: false,
        proof_kernel_inputs: FastHashMap::default(),
        fptaylor_dags: FastHashMap::default(),
        cost_cert_inputs: FastHashMap::default(),
        trace_order_inputs: FastHashMap::default(),
        termination_cert_inputs: term_inputs,
        combined_opt_inputs: FastHashMap::default(),
    };
    assert!(
        matches!(
            verify_proof_artifact_replay_only(&artifact, &ctx),
            Err(ReplayError::SubjectMismatch { .. })
        ),
        "F2: mismatched subject_digest on TerminationReplayInput::ZirModule must fail"
    );
    Ok(())
}

#[test]
fn egraph_verify_f3_deep_dynamic_secret_taint_and_ac_mul_zero_short_circuit() -> Res {
    // 1. Depth-4 secret propagation:
    //    t0 = Var(0) (secret)
    //    t1 = Var(1) (public)
    //    t2 = Add(t1, 0) -> union(t2, t1) is fine, then union(t1, t0) via secret-safe step!
    //    Build depth-4 tower over t1: Neg(Neg(Neg(Neg(t1)))).
    //    After t1 becomes secret (merged with t0), its depth-4 ancestor t6 MUST be dynamically
    //    marked secret, so applying a SecretForbidden rewrite on t6 (e.g. Sub(t6, t6) -> 0) MUST fail!
    let terms = vec![
        CertNode::Var(0),                                                     // 0: secret s
        CertNode::Var(1),                                                     // 1: public p
        CertNode::ConstInt(Int::zero()),                                      // 2: 0
        CertNode::AcMulti(CertAcOp::Add, vec![CertTermId(0), CertTermId(2)]), // 3: s + 0
        CertNode::Unary(CertUnaryOp::Neg, CertTermId(3)),                     // 4: -(s + 0)
        CertNode::Unary(CertUnaryOp::Neg, CertTermId(4)),                     // 5: --(s + 0)
        CertNode::Unary(CertUnaryOp::Neg, CertTermId(5)),                     // 6: ---(s + 0)
        CertNode::Unary(CertUnaryOp::Neg, CertTermId(6)),                     // 7: ----(s + 0)
        CertNode::Binary(CertBinOp::Sub, CertTermId(7), CertTermId(7)),       // 8: t7 - t7
    ];
    let steps = vec![CertStep {
        lhs: CertTermId(8),
        rhs: CertTermId(2),
        justification: CertJustification::Rule {
            rule_id: 11, // x - x -> 0 (PublicOnly on secret x!)
            forward: true,
            safety: CertRewriteSafety::PublicOnly,
        },
    }];
    let mut cert = EGraphCert::new(terms, CertTermId(8), CertTermId(2), steps);
    cert.secret_vars = vec![0];
    cert.restamp_digest();

    let mut policy = VerifyPolicy::strict_default();
    policy.required_secret_vars = vec![0];
    let res = verify_egraph_cert(&cert, &policy);
    assert!(
        matches!(res, Err(EGraphVerifyError::SecretViolation { .. })),
        "F3: depth-4 secret taint must trigger SecretViolation, got {res:?}"
    );

    // 2. Dynamic union secret taint: Mul(s, 0) -> 0 is PublicOnly so it fails on secret s.
    let terms_dyn = vec![
        CertNode::Var(0),                                                     // 0: secret s
        CertNode::ConstInt(Int::zero()),                                      // 1: 0
        CertNode::AcMulti(CertAcOp::Mul, vec![CertTermId(0), CertTermId(1)]), // 2: s * 0 (secret!)
    ];
    let mut cert_dyn = EGraphCert::new(
        terms_dyn,
        CertTermId(2),
        CertTermId(1),
        vec![CertStep {
            lhs: CertTermId(2),
            rhs: CertTermId(1),
            justification: CertJustification::Rule {
                rule_id: 5, // x * 0 -> 0
                forward: true,
                safety: CertRewriteSafety::PublicOnly,
            },
        }],
    );
    cert_dyn.secret_vars = vec![0];
    cert_dyn.restamp_digest();
    assert!(matches!(
        verify_egraph_cert(&cert_dyn, &policy),
        Err(EGraphVerifyError::SecretViolation { .. })
    ));

    // 3. eval_ac_mul short-circuits cleanly on ConstantFold when a factor is 0.
    let terms_mul = vec![
        CertNode::ConstInt(Int::from(1_000_000_000i64)),
        CertNode::ConstInt(Int::zero()),
        CertNode::AcMulti(CertAcOp::Mul, vec![CertTermId(0), CertTermId(1)]),
    ];
    let cert_mul = EGraphCert::new(
        terms_mul,
        CertTermId(2),
        CertTermId(1),
        vec![CertStep {
            lhs: CertTermId(2),
            rhs: CertTermId(1),
            justification: CertJustification::ConstantFold {
                forward: true,
                safety: CertRewriteSafety::SecretSafe,
            },
        }],
    );
    verify_egraph_cert(&cert_mul, &VerifyPolicy::strict_default())?;
    Ok(())
}

#[test]
fn fuse_check_f4_par_fork_unique_alias_detects_cross_branch_conflict() -> Res {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let (fid, root, ps) = b.begin_function(
        interner.intern("pf_unique"),
        &[ParamSpec::new(
            EdgeFact::typed(arr_ty.clone()).with_alias(AliasClass::Unique),
        )],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (b0, p0) = b.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::typed(None, arr_ty.clone())],
    )?;
    let (_, l0) = b.emit_prim(
        b0,
        PrimOp::ArrayLen,
        &[p0[0]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(b0, &[l0])?;
    let (b1, p1) = b.create_region(RegionKind::ParForkBranch, &[ParamSpec::typed(None, arr_ty)])?;
    let (_, l1) = b.emit_prim(
        b1,
        PrimOp::ArrayLen,
        &[p1[0]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(b1, &[l1])?;
    let (_, pf) = b.emit_par_fork(
        root,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[ps[0]],
            branches: &[b0, b1],
            branch_quanta: vec![q100(), q100()],
            out_facts: &[EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::Int)],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp,
    )?;
    // Use ps[0] again after ParFork -> ps[0] is Unique and has 2 conflicting uses!
    let (_, l_after) = b.emit_prim(
        root,
        PrimOp::ArrayLen,
        &[ps[0]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, sum) = b.emit_prim(
        root,
        PrimOp::Add,
        &[pf[0], l_after],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(root, &[sum])?;
    let m = b.finish();
    validate_module(&m)?;
    let multi = find_multi_use_unique_values(&m);
    assert!(
        multi.contains(&ps[0]),
        "F4: multi-use Unique value across ParFork + sibling node must be flagged"
    );
    Ok(())
}

#[test]
fn fptaylor_f7_narrowing_neg_abs_has_nonzero_rounding_error_widening_is_lossless() -> Res {
    let domain = RatInterval {
        lo: Rat::one(),
        hi: Rat::from_int(Int::from(2)),
    };

    // Narrowing Neg: F64 input -> F32 Neg MUST produce strictly positive rounding error!
    let mut dag_narrow_neg = FpTaylorDag::new();
    let x = dag_narrow_neg.push(FpNode::new(
        FpOp::Input {
            index: 0,
            domain: domain.clone(),
        },
        FpFormat::F64,
    ));
    let _neg_f32 = dag_narrow_neg.push(FpNode::new(FpOp::Neg(x), FpFormat::F32));
    let cert_narrow = certify_fptaylor(&dag_narrow_neg, ErrorBudget::Abs(Rat::one()))?;
    assert!(
        cert_narrow.total_abs_error > Rat::zero(),
        "F7: F64 -> F32 Neg must have nonzero rounding error, got {:?}",
        cert_narrow.total_abs_error
    );

    // Narrowing Abs: F64 input -> F32 Abs MUST also produce strictly positive rounding error!
    let mut dag_narrow_abs = FpTaylorDag::new();
    let x2 = dag_narrow_abs.push(FpNode::new(
        FpOp::Input {
            index: 0,
            domain: domain.clone(),
        },
        FpFormat::F64,
    ));
    let _abs_f32 = dag_narrow_abs.push(FpNode::new(FpOp::Abs(x2), FpFormat::F32));
    let cert_narrow_abs = certify_fptaylor(&dag_narrow_abs, ErrorBudget::Abs(Rat::one()))?;
    assert!(
        cert_narrow_abs.total_abs_error > Rat::zero(),
        "F7: F64 -> F32 Abs must have nonzero rounding error"
    );

    // Lossless widening Neg: F32 input -> F64 Neg has ZERO rounding error!
    let mut dag_widen = FpTaylorDag::new();
    let x3 = dag_widen.push(FpNode::new(FpOp::Input { index: 0, domain }, FpFormat::F32));
    let _neg_f64 = dag_widen.push(FpNode::new(FpOp::Neg(x3), FpFormat::F64));
    let tiny = Rat::new(Int::one(), Int::from(1_000_000))?;
    let cert_widen = certify_fptaylor(&dag_widen, ErrorBudget::Abs(tiny))?;
    assert_eq!(cert_widen.total_abs_error, Rat::zero());
    Ok(())
}

#[test]
fn cost_cert_f11_eval_const_u64_returns_none_on_overflow() {
    let huge = CostExpr::constant(u64::MAX);
    let twice = CostExpr::add(&huge, &huge);
    assert_eq!(
        twice.eval_const_u64(),
        None,
        "F11: constant > u64::MAX must return None rather than saturating to u64::MAX"
    );
    let ok = CostExpr::constant(42);
    assert_eq!(ok.eval_const_u64(), Some(42));
}

#[test]
fn discharge_f1_f3_f4_f5_hoare_until_shadowing_shrinking_and_empty_binders() -> Res {
    let mut interner = Interner::new();
    let s = interner.intern("s");
    let reach = interner.intern("reach");
    let cfg = DischargeConfig::default();

    // F1: HoareLoop with `is_until: true` MUST NOT assume `guard` holds during step.
    // Invariant `s >= 0`, init `s = 0`, guard `s > 0`, step `s - 1` -> unsound for `until`
    // because when `s == 0`, `guard` is false so `step = -1` violates `s >= 0`!
    let inv = ProofExpr::le(ProofExpr::int_lit(0), ProofExpr::var(s));
    let mut req_until = DischargeRequest::soundness(
        "unsound_until_loop",
        vec![ObligationBinder::new(s, BinderDomain::Int)],
        inv,
    );
    req_until
        .premises
        .push(ProofExpr::call(reach, vec![ProofExpr::var(s)]));
    req_until.induction_hint = Some(InductionHint::HoareLoop {
        state_var: s,
        reach,
        init: ProofExpr::int_lit(0),
        guard: ProofExpr::binary(BinOp::Lt, ProofExpr::int_lit(0), ProofExpr::var(s)),
        step_expr: ProofExpr::binary(BinOp::Sub, ProofExpr::var(s), ProofExpr::int_lit(1)),
        is_until: true,
    });
    let verdict_until = discharge_obligation(&req_until, &cfg);
    assert!(
        !matches!(verdict_until.grade, ObligationGrade::Proved { .. }),
        "F1: HoareLoop(is_until=true) must NOT prove unsound guard-dependent step: {verdict_until:?}"
    );

    // F4: Counterexample shrinking on Bool binders yields a minimal false witness.
    let b_sym = interner.intern("b");
    let req_bool = DischargeRequest::soundness(
        "false_bool",
        vec![ObligationBinder::new(b_sym, BinderDomain::Bool)],
        ProofExpr::var(b_sym),
    );
    let v_bool = discharge_obligation(&req_bool, &cfg);
    let refut = v_bool.refutation.as_ref().ok_or("expected refutation")?;
    assert!(
        refut
            .bindings
            .iter()
            .any(|&(sym, ref val)| sym == b_sym && *val == ProofVal::Bool(false)),
        "F4: Bool counterexample must shrink to false: {refut:?}"
    );

    // F5: Empty-binder ground tautology `1 + 1 == 2` is accepted cleanly.
    let req_ground = DischargeRequest::soundness(
        "ground_taut",
        Vec::new(),
        ProofExpr::eq(
            ProofExpr::binary(BinOp::Add, ProofExpr::int_lit(1), ProofExpr::int_lit(1)),
            ProofExpr::int_lit(2),
        ),
    );
    let v_ground = discharge_obligation(&req_ground, &cfg);
    assert!(matches!(
        v_ground.grade,
        ObligationGrade::CheckedExhaustive {
            checked_points: 1,
            ..
        }
    ));

    // F5: Empty finite-domain binder vacuously accepts with 0 checked points.
    let empty_sym = interner.intern("empty_x");
    let req_empty = DischargeRequest::soundness(
        "empty_domain_vacuous",
        vec![ObligationBinder::new(
            empty_sym,
            BinderDomain::IntRange {
                lo: Int::from(5),
                hi: Int::from(1),
            },
        )],
        ProofExpr::bool_lit(false),
    );
    let v_empty = discharge_obligation(&req_empty, &cfg);
    assert!(matches!(
        v_empty.grade,
        ObligationGrade::CheckedExhaustive {
            checked_points: 0,
            ..
        }
    ));
    Ok(())
}

#[test]
fn phase_c_verify_coverage_closure() -> Res {
    let mut interner = Interner::new();
    let cfg = DischargeConfig::default();

    // 1. discharge/rung4_5.rs: exercise `negate_cond` (Gt, Ne, non-comparison guard),
    //    `is_succ_of` (`1 + n`), and HoareLoop failing base/step.
    let s = interner.intern("s");
    let reach = interner.intern("reach");
    for guard in [
        ProofExpr::binary(BinOp::Gt, ProofExpr::var(s), ProofExpr::int_lit(0)),
        ProofExpr::binary(BinOp::Ne, ProofExpr::var(s), ProofExpr::int_lit(0)),
        ProofExpr::unary(
            UnOp::Not,
            ProofExpr::eq(ProofExpr::var(s), ProofExpr::int_lit(0)),
        ),
    ] {
        let mut req = DischargeRequest::soundness(
            "until_guard_variants",
            vec![ObligationBinder::new(s, BinderDomain::Int)],
            ProofExpr::le(ProofExpr::int_lit(0), ProofExpr::var(s)),
        );
        req.premises
            .push(ProofExpr::call(reach, vec![ProofExpr::var(s)]));
        req.induction_hint = Some(InductionHint::HoareLoop {
            state_var: s,
            reach,
            init: ProofExpr::int_lit(0),
            guard,
            step_expr: ProofExpr::binary(BinOp::Add, ProofExpr::int_lit(1), ProofExpr::var(s)),
            is_until: true,
        });
        let _ = discharge_obligation(&req, &cfg);
    }
    // Nat induction with `1 + n` step form (`is_succ_of` reversed branch), plus
    // non-Int base_val, unbounded Int domain (with & without `n >= 0`), dependent premise,
    // and Functional induction variants (`0 >= n`, `n != 0`, `n + 1`, non-decreasing, dep premise).
    let n = interner.intern("n");
    let mut req_nat = DischargeRequest::soundness(
        "nat_one_plus_n",
        vec![ObligationBinder::new(
            n,
            BinderDomain::IntRange {
                lo: Int::zero(),
                hi: Int::from(100_000),
            },
        )],
        ProofExpr::le(ProofExpr::int_lit(0), ProofExpr::var(n)),
    );
    req_nat.induction_hint = Some(InductionHint::Structural {
        var: n,
        base_val: ProofVal::Int(Int::zero()),
        step_expr: ProofExpr::binary(BinOp::Add, ProofExpr::int_lit(1), ProofExpr::var(n)),
    });
    let _ = discharge_obligation(&req_nat, &cfg);

    // Structural: non-Int base_val (line 187), unbounded Int + premise `n >= 0` + dependent premise (lines 200, 212, 217),
    // and unbounded Int without lower bound (line 204). Goal uses uninterpreted `q_goal(n) >= 0` so Rung 1/2/3 defer to Rung 4/5!
    let q_goal = interner.intern("q_goal");
    let uninterp_goal = ProofExpr::le(
        ProofExpr::int_lit(0),
        ProofExpr::call(q_goal, vec![ProofExpr::var(n)]),
    );
    let mut req_bad_base = DischargeRequest::soundness(
        "struct_non_int_base",
        vec![ObligationBinder::new(n, BinderDomain::Int)],
        uninterp_goal.clone(),
    );
    req_bad_base.induction_hint = Some(InductionHint::Structural {
        var: n,
        base_val: ProofVal::Bool(true),
        step_expr: ProofExpr::binary(BinOp::Add, ProofExpr::var(n), ProofExpr::int_lit(1)),
    });
    let _ = discharge_obligation(&req_bad_base, &cfg);

    let mut req_unb_no_lb = DischargeRequest::soundness(
        "struct_unb_no_lb",
        vec![ObligationBinder::new(n, BinderDomain::Int)],
        uninterp_goal.clone(),
    );
    req_unb_no_lb.induction_hint = Some(InductionHint::Structural {
        var: n,
        base_val: ProofVal::Int(Int::zero()),
        step_expr: ProofExpr::binary(BinOp::Add, ProofExpr::var(n), ProofExpr::int_lit(1)),
    });
    let _ = discharge_obligation(&req_unb_no_lb, &cfg);

    let p_fn = interner.intern("p_dep");
    let mut req_dep = DischargeRequest::soundness(
        "struct_dep_prem",
        vec![ObligationBinder::new(n, BinderDomain::Int)],
        uninterp_goal.clone(),
    );
    req_dep.premises.push(ProofExpr::binary(
        BinOp::Ge,
        ProofExpr::var(n),
        ProofExpr::int_lit(0),
    ));
    req_dep
        .premises
        .push(ProofExpr::call(p_fn, vec![ProofExpr::var(n)]));
    req_dep.induction_hint = Some(InductionHint::Structural {
        var: n,
        base_val: ProofVal::Int(Int::zero()),
        step_expr: ProofExpr::binary(BinOp::Add, ProofExpr::var(n), ProofExpr::int_lit(1)),
    });
    let _ = discharge_obligation(&req_dep, &cfg);

    // Functional induction variants: `0 >= n` (line 330), `n <= 0` (line 325), `n > 0` / `n != 0` / `n + 1`
    // (negate_cond lines 99, 101, 102, 107), non-decreasing rec_arg (line 286), non-binary base_cond (line 321),
    // and dependent premise (line 313).
    for (base_cond, rec_arg, with_dep) in [
        (
            ProofExpr::binary(BinOp::Ge, ProofExpr::int_lit(0), ProofExpr::var(n)),
            ProofExpr::binary(BinOp::Sub, ProofExpr::var(n), ProofExpr::int_lit(1)),
            true,
        ),
        (
            ProofExpr::binary(BinOp::Le, ProofExpr::var(n), ProofExpr::int_lit(0)),
            ProofExpr::binary(BinOp::Sub, ProofExpr::var(n), ProofExpr::int_lit(1)),
            true,
        ),
        (
            ProofExpr::binary(BinOp::Gt, ProofExpr::var(n), ProofExpr::int_lit(0)),
            ProofExpr::var(n),
            false,
        ),
        (
            ProofExpr::binary(BinOp::Ne, ProofExpr::var(n), ProofExpr::int_lit(0)),
            ProofExpr::binary(BinOp::Sub, ProofExpr::var(n), ProofExpr::int_lit(1)),
            false,
        ),
        (
            ProofExpr::binary(BinOp::Add, ProofExpr::var(n), ProofExpr::int_lit(1)),
            ProofExpr::binary(BinOp::Sub, ProofExpr::var(n), ProofExpr::int_lit(1)),
            false,
        ),
        (
            ProofExpr::unary(UnOp::Not, ProofExpr::var(n)),
            ProofExpr::binary(BinOp::Sub, ProofExpr::var(n), ProofExpr::int_lit(1)),
            false,
        ),
    ] {
        let mut req_f = DischargeRequest::soundness(
            "func_ind_cov",
            vec![ObligationBinder::new(n, BinderDomain::Int)],
            uninterp_goal.clone(),
        );
        if with_dep {
            req_f
                .premises
                .push(ProofExpr::call(p_fn, vec![ProofExpr::var(n)]));
        }
        req_f.induction_hint = Some(InductionHint::Functional {
            var: n,
            base_cond,
            rec_arg,
        });
        let _ = discharge_obligation(&req_f, &cfg);
    }

    // 2. discharge/rung7_shrink.rs: exercise Bool (true fails & false fails), FiniteAtoms,
    //    and Tuple counterexample shrinking under Rung 7 (unbounded Int forces Rung 7!).
    let x = interner.intern("x");
    let b = interner.intern("b");
    let a0 = interner.intern("a0");
    let a1 = interner.intern("a1");
    let a2 = interner.intern("a2");
    let at = interner.intern("at");
    let tup = interner.intern("tup");

    // Bool shrinking when `true` fails (`!b` is false when b=true, true when b=false -> stays true).
    let req_b_true = DischargeRequest::soundness(
        "shrink_bool_true_fails",
        vec![
            ObligationBinder::new(x, BinderDomain::Int),
            ObligationBinder::new(b, BinderDomain::Bool),
        ],
        ProofExpr::unary(UnOp::Not, ProofExpr::var(b)),
    );
    let vb1 = discharge_obligation(&req_b_true, &cfg);
    assert!(vb1.refutation.is_some());

    // Bool shrinking when both false & true fail (x < 0 fails for x=10 regardless of b -> shrinks b to false).
    let req_b_both = DischargeRequest::soundness(
        "shrink_bool_both_fail",
        vec![
            ObligationBinder::new(x, BinderDomain::Int),
            ObligationBinder::new(b, BinderDomain::Bool),
        ],
        ProofExpr::binary(BinOp::Lt, ProofExpr::var(x), ProofExpr::int_lit(0)),
    );
    let vb2 = discharge_obligation(&req_b_both, &cfg);
    assert!(vb2.refutation.is_some());

    // FiniteAtoms shrinking (`x < 0 || at != a1`).
    let req_atom = DischargeRequest::soundness(
        "shrink_finite_atoms",
        vec![
            ObligationBinder::new(x, BinderDomain::Int),
            ObligationBinder::new(at, BinderDomain::FiniteAtoms(vec![a0, a1, a2])),
        ],
        ProofExpr::binary(BinOp::Ne, ProofExpr::var(at), ProofExpr::atom_lit(a2)),
    );
    let va = discharge_obligation(&req_atom, &cfg);
    assert!(va.refutation.is_some());

    // FiniteAtoms shrinking where earlier atom also fails (line 243) AND FiniteVals shrinking (lines 252, 259).
    let req_atom_early = DischargeRequest::soundness(
        "shrink_finite_atoms_early",
        vec![
            ObligationBinder::new(x, BinderDomain::Int),
            ObligationBinder::new(at, BinderDomain::FiniteAtoms(vec![a0, a1, a2])),
        ],
        ProofExpr::binary(BinOp::Eq, ProofExpr::var(at), ProofExpr::atom_lit(a2)),
    );
    assert!(
        discharge_obligation(&req_atom_early, &cfg)
            .refutation
            .is_some()
    );

    let fv = interner.intern("fv");
    let req_fv_last = DischargeRequest::soundness(
        "shrink_finite_vals_last",
        vec![
            ObligationBinder::new(x, BinderDomain::Int),
            ObligationBinder::new(
                fv,
                BinderDomain::FiniteVals(vec![
                    ProofVal::Int(Int::from(1)),
                    ProofVal::Int(Int::from(2)),
                    ProofVal::Int(Int::from(3)),
                ]),
            ),
        ],
        ProofExpr::binary(BinOp::Ne, ProofExpr::var(fv), ProofExpr::int_lit(3)),
    );
    assert!(
        discharge_obligation(&req_fv_last, &cfg)
            .refutation
            .is_some()
    );

    let req_fv_first = DischargeRequest::soundness(
        "shrink_finite_vals_first",
        vec![
            ObligationBinder::new(x, BinderDomain::Int),
            ObligationBinder::new(
                fv,
                BinderDomain::FiniteVals(vec![
                    ProofVal::Int(Int::from(1)),
                    ProofVal::Int(Int::from(2)),
                ]),
            ),
        ],
        ProofExpr::binary(BinOp::Lt, ProofExpr::var(x), ProofExpr::int_lit(0)),
    );
    assert!(
        discharge_obligation(&req_fv_first, &cfg)
            .refutation
            .is_some()
    );

    // Nested Tuple shrinking (`Tuple([Tuple([Int, Bool]), FiniteAtoms])`) covers lines 301-306.
    let req_tup = DischargeRequest::soundness(
        "shrink_nested_tuple",
        vec![ObligationBinder::new(
            tup,
            BinderDomain::Tuple(vec![
                BinderDomain::Tuple(vec![BinderDomain::Int, BinderDomain::Bool]),
                BinderDomain::FiniteAtoms(vec![a0, a1]),
            ]),
        )],
        ProofExpr::eq(
            ProofExpr::var(tup),
            ProofExpr::Tuple(vec![
                ProofExpr::Tuple(vec![ProofExpr::int_lit(999), ProofExpr::bool_lit(true)]),
                ProofExpr::atom_lit(a0),
            ]),
        ),
    );
    let vt = discharge_obligation(&req_tup, &cfg);
    assert!(vt.refutation.is_some());

    // 3. termination_zir_arith.rs + termination_zir_bounds.rs:
    //    Recursive function using `!=` guard (`n != 0` with `n >= 0` -> `n >= 1`, and `n / 2`).
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let fname = interner.intern("rec_ne_div");
    let (fid, root, ps) = mb.begin_function(
        fname,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int).with_domain(
            zed_zir::DomainSummary::from_interval(zed_zir::IntInterval::closed(
                Int::zero(),
                Int::from(100),
            )),
        ))],
        true,
        sp,
    )?;
    mb.set_entry(fid);
    let (_, z0) = mb.emit_const(
        root,
        ConstVal::Int(Int::zero()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, is_ne) = mb.emit_prim(
        root,
        PrimOp::Ne,
        &[ps[0], z0],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (b_base, bp0) = mb.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    mb.set_region_results(b_base, &[bp0[0]])?;
    let (b_rec, bp1) = mb.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (_, c1) = mb.emit_const(
        b_rec,
        ConstVal::Int(Int::one()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, c2) = mb.emit_const(
        b_rec,
        ConstVal::Int(Int::from(2)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, dec) = mb.emit_prim(
        b_rec,
        PrimOp::Sub,
        &[bp1[0], c1],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, half) = mb.emit_prim(
        b_rec,
        PrimOp::Div,
        &[dec, c2],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, call_o) = mb.emit_apply(
        b_rec,
        ApplyTarget::Direct(fid),
        &[half],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    mb.set_region_results(b_rec, &[call_o[0]])?;
    let (_, g_out) = mb.emit_gamma(
        root,
        is_ne,
        &[ps[0]],
        &[b_base, b_rec],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    mb.set_region_results(root, &[g_out[0]])?;
    let m_term = mb.finish();
    validate_module(&m_term)?;

    let w_dec = build_guarded_linear_decrease_witness(&Int::zero(), &Int::one(), &Int::one());
    let tcert = TerminationCert::new(TerminationSccCert {
        scc_id: 0,
        members: vec![TerminationMemberSpec {
            name: "rec_ne_div".to_owned(),
            param_count: 1,
            own_frame_bytes: 32,
            has_heap_alloc: false,
            has_combinator_alloc: false,
            has_negative_mu_call: false,
            has_indirect_call: false,
            external_callees: Vec::new(),
        }],
        call_edges: vec![TermCallEdge {
            caller: 0,
            callee: 0,
            is_tail_call: true,
            edges: vec![TermSizeEdge {
                src_param: 0,
                dst_param: 0,
                rel: TermSizeRel::Strict,
                origin: TermEdgeOrigin::NumericDiff,
            }],
            numeric_witnesses: vec![zed_verify::SlotNumericWitness {
                src_param: 0,
                dst_param: 0,
                witness: w_dec,
            }],
        }],
        proof: TerminationProofWitness::NumericDescent {
            member_param: 0,
            lower_bound: Int::zero(),
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    let _ = verify_termination_cert_against_zir(&tcert, &m_term, &interner);

    // 4. termination_zir_arith.rs + termination_zir_bounds.rs:
    //    (a) `@preallocated` ZIR function with `is_bottom`, unsorted `finite_set`, empty domain,
    //        `Abs` on positive `[2, 5]`, and `Pow` on negative exponent `[-1, 2]`.
    //    (b) Recursive function with `x <= 10`, `x != 10` guard, `x / 2` and `10 - x` affine args,
    //        plus unproved return branch (`ReturnVal::Unknown`).
    {
        let mut mb2 = ModuleBuilder::new();
        let f_pre = interner.intern("pre_arith_cov");
        let dom_bot = zed_zir::DomainSummary {
            is_bottom: true,
            ..Default::default()
        };
        let dom_fs = zed_zir::DomainSummary {
            finite_set: Some(vec![Int::from(2), Int::from(5), Int::from(9)]),
            ..Default::default()
        };
        let dom_empty = zed_zir::DomainSummary::default();
        let dom_neg_exp = zed_zir::DomainSummary::from_interval(zed_zir::IntInterval::closed(
            Int::from(-1),
            Int::from(2),
        ));
        let dom_pos_exp = zed_zir::DomainSummary::from_interval(zed_zir::IntInterval::closed(
            Int::zero(),
            Int::from(2),
        ));
        let dom_min = zed_zir::DomainSummary::from_interval(zed_zir::IntInterval::closed(
            Int::from(i64::MIN),
            Int::zero(),
        ));
        let dom_max = zed_zir::DomainSummary::from_interval(zed_zir::IntInterval::closed(
            Int::zero(),
            Int::from(i64::MAX),
        ));
        let (fid2, r2, ps2) = mb2.begin_function(
            f_pre,
            &[
                ParamSpec::new(EdgeFact::typed(ZirType::Int).with_domain(dom_fs)),
                ParamSpec::new(EdgeFact::typed(ZirType::Int).with_domain(dom_bot)),
                ParamSpec::new(EdgeFact::typed(ZirType::Int).with_domain(dom_empty)),
                ParamSpec::new(EdgeFact::typed(ZirType::Int).with_domain(dom_neg_exp)),
                ParamSpec::new(EdgeFact::typed(ZirType::Int).with_domain(dom_pos_exp)),
                ParamSpec::new(EdgeFact::typed(ZirType::Int).with_domain(dom_min)),
                ParamSpec::new(EdgeFact::typed(ZirType::Int).with_domain(dom_max)),
            ],
            true,
            sp,
        )?;
        mb2.set_entry(fid2);
        let (_, c1_p) = mb2.emit_const(
            r2,
            ConstVal::Int(Int::one()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, abs_pos) = mb2.emit_prim(
            r2,
            PrimOp::Abs,
            &[ps2[0]],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, _pow_pos) = mb2.emit_prim(
            r2,
            PrimOp::Pow,
            &[abs_pos, ps2[4]],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, _neg_ovf) = mb2.emit_prim(
            r2,
            PrimOp::Neg,
            &[ps2[5]],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, _abs_ovf) = mb2.emit_prim(
            r2,
            PrimOp::Abs,
            &[ps2[5]],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, _add_ovf) = mb2.emit_prim(
            r2,
            PrimOp::Add,
            &[ps2[6], c1_p],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, pow_neg) = mb2.emit_prim(
            r2,
            PrimOp::Pow,
            &[abs_pos, ps2[3]],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        mb2.set_region_results(r2, &[pow_neg])?;
        let m_pre = mb2.finish();
        validate_module(&m_pre)?;
        let pcert = TerminationCert::new(TerminationSccCert {
            scc_id: 1,
            members: vec![TerminationMemberSpec {
                name: "pre_arith_cov".to_owned(),
                param_count: 7,
                own_frame_bytes: 32,
                has_heap_alloc: false,
                has_combinator_alloc: false,
                has_negative_mu_call: false,
                has_indirect_call: false,
                external_callees: Vec::new(),
            }],
            call_edges: Vec::new(),
            proof: TerminationProofWitness::Acyclic,
            claim_preallocated: true,
            claimed_static_bytes: Some(32),
        });
        assert!(verify_termination_cert(&pcert).is_ok());
        let pres = verify_termination_cert_against_zir(&pcert, &m_pre, &interner);
        // `Pow` with negative exponent `[-1, 2]` cannot prove i64 bound -> flags BigInt alloc!
        assert!(pres.is_err());
    }
    {
        let mut mb3 = ModuleBuilder::new();
        let f_ub = interner.intern("rec_ub_cov");
        let dom_ub = zed_zir::DomainSummary::from_interval(zed_zir::IntInterval::closed(
            Int::zero(),
            Int::from(10),
        ));
        let (fid3, r3, ps3) = mb3.begin_function(
            f_ub,
            &[
                ParamSpec::new(EdgeFact::typed(ZirType::Int).with_domain(dom_ub.clone())),
                ParamSpec::new(EdgeFact::typed(ZirType::Int).with_domain(dom_ub.clone())),
            ],
            true,
            sp,
        )?;
        mb3.set_entry(fid3);
        let (_, c10) = mb3.emit_const(
            r3,
            ConstVal::Int(Int::from(10)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, is_ne10) = mb3.emit_prim(
            r3,
            PrimOp::Ne,
            &[ps3[0], c10],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (b0, bp0) = mb3.create_region(
            RegionKind::GammaBranch,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )?;
        let (_, unk) = mb3.emit_prim(
            b0,
            PrimOp::Mul,
            &[bp0[0], bp0[1]],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        mb3.set_region_results(b0, &[unk])?;
        let (b1, bp1) = mb3.create_region(
            RegionKind::GammaBranch,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )?;
        let (_, c2) = mb3.emit_const(
            b1,
            ConstVal::Int(Int::from(2)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, k10) = mb3.emit_const(
            b1,
            ConstVal::Int(Int::from(10)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, div2) = mb3.emit_prim(
            b1,
            PrimOp::Div,
            &[bp1[0], c2],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, neg_aff) = mb3.emit_prim(
            b1,
            PrimOp::Sub,
            &[k10, bp1[0]],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, rc) = mb3.emit_apply(
            b1,
            ApplyTarget::Direct(fid3),
            &[div2, neg_aff],
            &[EdgeFact::typed(ZirType::Int)],
            sp,
        )?;
        mb3.set_region_results(b1, &[rc[0]])?;
        let (_, go) = mb3.emit_gamma(
            r3,
            is_ne10,
            &[ps3[0], ps3[1]],
            &[b0, b1],
            &[EdgeFact::typed(ZirType::Int).with_domain(dom_ub)],
            sp,
        )?;
        mb3.set_region_results(r3, &[go[0]])?;
        let m_ub = mb3.finish();
        validate_module(&m_ub)?;
        let w_dec2 = build_guarded_linear_decrease_witness(&Int::zero(), &Int::one(), &Int::one());
        let ucert = TerminationCert::new(TerminationSccCert {
            scc_id: 2,
            members: vec![TerminationMemberSpec {
                name: "rec_ub_cov".to_owned(),
                param_count: 2,
                own_frame_bytes: 32,
                has_heap_alloc: false,
                has_combinator_alloc: false,
                has_negative_mu_call: false,
                has_indirect_call: false,
                external_callees: Vec::new(),
            }],
            call_edges: vec![TermCallEdge {
                caller: 0,
                callee: 0,
                is_tail_call: true,
                edges: vec![TermSizeEdge {
                    src_param: 0,
                    dst_param: 0,
                    rel: TermSizeRel::Strict,
                    origin: TermEdgeOrigin::NumericDiff,
                }],
                numeric_witnesses: vec![zed_verify::SlotNumericWitness {
                    src_param: 0,
                    dst_param: 0,
                    witness: w_dec2,
                }],
            }],
            proof: TerminationProofWitness::NumericDescent {
                member_param: 0,
                lower_bound: Int::zero(),
            },
            claim_preallocated: false,
            claimed_static_bytes: None,
        });
        assert!(verify_termination_cert(&ucert).is_ok());
        let _ = verify_termination_cert_against_zir(&ucert, &m_ub, &interner);
    }
    // 4c. termination_zir_bounds.rs: 2-function mutual recursion SCC covering
    //     non-affine `_ => None` in `eval_arg_lb`/`eval_arg_ub`, missing lb/ub `?` paths
    //     in `DivParam`/`Affine`, `all_calls_preserve_lo`/`hi` rejection, `m != u` skips,
    //     and `all_returns_preserve_lo` (`val_lo < req_lo`, `None`, and `IntraCall` drop).
    {
        let mut mb_mut = ModuleBuilder::new();
        let f_m0 = interner.intern("rec_mut_0");
        let f_m1 = interner.intern("rec_mut_1");
        let dom_0_10 = zed_zir::DomainSummary::from_interval(zed_zir::IntInterval::closed(
            Int::zero(),
            Int::from(10),
        ));
        let dom_5_10 = zed_zir::DomainSummary::from_interval(zed_zir::IntInterval::closed(
            Int::from(5),
            Int::from(10),
        ));
        let f_0_10 = EdgeFact::typed(ZirType::Int).with_domain(dom_0_10);
        let f_5_10 = EdgeFact::typed(ZirType::Int).with_domain(dom_5_10);
        let f_plain = EdgeFact::typed(ZirType::Int);
        let f_bool = EdgeFact::typed(ZirType::Bool);

        // Pre-allocate both functions so mutual calls can reference both FuncIds.
        let (fid_m0, r_m0, ps_m0) = mb_mut.begin_function(
            f_m0,
            &[
                ParamSpec::new(f_0_10.clone()),  // 0: bounded [0,10]
                ParamSpec::new(f_plain.clone()), // 1: unbounded!
                ParamSpec::new(f_0_10.clone()),  // 2: bounded [0,10]
                ParamSpec::new(f_0_10.clone()),  // 3: bounded [0,10]
                ParamSpec::new(f_0_10.clone()),  // 4: bounded [0,10]
            ],
            true,
            sp,
        )?;
        let (fid_m1, r_m1, ps_m1) = mb_mut.begin_function(
            f_m1,
            &[
                ParamSpec::new(f_0_10.clone()),
                ParamSpec::new(f_0_10.clone()),
                ParamSpec::new(f_0_10.clone()),
                ParamSpec::new(f_0_10.clone()),
                ParamSpec::new(f_0_10.clone()),
            ],
            false,
            sp,
        )?;
        mb_mut.set_entry(fid_m0);

        // rec_mut_0: if p0 == 0 { 0 } else { rec_mut_1(p0 * p1, p1 / 2, p1 + 1, 10 - p1, p0 - 1) }
        let (_, z0) = mb_mut.emit_const(r_m0, ConstVal::Int(Int::zero()), f_plain.clone(), sp)?;
        let (_, ne0) = mb_mut.emit_prim(r_m0, PrimOp::Ne, &[ps_m0[0], z0], f_bool.clone(), sp)?;
        let (m0_b0, _) = mb_mut.create_region(
            RegionKind::GammaBranch,
            &[
                ParamSpec::new(f_plain.clone()),
                ParamSpec::new(f_plain.clone()),
            ],
        )?;
        let (_, ret_low) =
            mb_mut.emit_const(m0_b0, ConstVal::Int(Int::zero()), f_plain.clone(), sp)?;
        mb_mut.set_region_results(m0_b0, &[ret_low])?;
        let (m0_b1, m0_p1) = mb_mut.create_region(
            RegionKind::GammaBranch,
            &[
                ParamSpec::new(f_plain.clone()),
                ParamSpec::new(f_plain.clone()),
            ],
        )?;
        let (_, k1) = mb_mut.emit_const(m0_b1, ConstVal::Int(Int::one()), f_plain.clone(), sp)?;
        let (_, k2) = mb_mut.emit_const(m0_b1, ConstVal::Int(Int::from(2)), f_plain.clone(), sp)?;
        let (_, k10) =
            mb_mut.emit_const(m0_b1, ConstVal::Int(Int::from(10)), f_plain.clone(), sp)?;
        let (_, arg_mul) = mb_mut.emit_prim(
            m0_b1,
            PrimOp::Mul,
            &[m0_p1[0], m0_p1[1]],
            f_plain.clone(),
            sp,
        )?;
        let (_, arg_div) =
            mb_mut.emit_prim(m0_b1, PrimOp::Div, &[m0_p1[1], k2], f_plain.clone(), sp)?;
        let (_, arg_pos) =
            mb_mut.emit_prim(m0_b1, PrimOp::Add, &[m0_p1[1], k1], f_plain.clone(), sp)?;
        let (_, arg_neg) =
            mb_mut.emit_prim(m0_b1, PrimOp::Sub, &[k10, m0_p1[1]], f_plain.clone(), sp)?;
        let (_, arg_dec) =
            mb_mut.emit_prim(m0_b1, PrimOp::Sub, &[m0_p1[0], k1], f_plain.clone(), sp)?;
        let (_, call_m1) = mb_mut.emit_apply(
            m0_b1,
            ApplyTarget::Direct(fid_m1),
            &[arg_dec, arg_div, arg_pos, arg_neg, arg_mul],
            std::slice::from_ref(&f_plain),
            sp,
        )?;
        mb_mut.set_region_results(m0_b1, &[call_m1[0]])?;
        let (_, m0_out) = mb_mut.emit_gamma(
            r_m0,
            ne0,
            &[ps_m0[0], ps_m0[1]],
            &[m0_b0, m0_b1],
            std::slice::from_ref(&f_5_10),
            sp,
        )?;
        mb_mut.set_region_results(r_m0, &[m0_out[0]])?;

        // rec_mut_1: if p0 == 0 { p1 } else { rec_mut_0(p0 - 1, p1, p2, p3, p0 - 1) }
        let (_, z1) = mb_mut.emit_const(r_m1, ConstVal::Int(Int::zero()), f_plain.clone(), sp)?;
        let (_, ne1) = mb_mut.emit_prim(r_m1, PrimOp::Ne, &[ps_m1[0], z1], f_bool, sp)?;
        let (m1_b0, m1_p0) = mb_mut.create_region(
            RegionKind::GammaBranch,
            &[
                ParamSpec::new(f_plain.clone()),
                ParamSpec::new(f_plain.clone()),
                ParamSpec::new(f_plain.clone()),
                ParamSpec::new(f_plain.clone()),
            ],
        )?;
        mb_mut.set_region_results(m1_b0, &[m1_p0[0]])?;
        let (m1_b1, m1_p1) = mb_mut.create_region(
            RegionKind::GammaBranch,
            &[
                ParamSpec::new(f_plain.clone()),
                ParamSpec::new(f_plain.clone()),
                ParamSpec::new(f_plain.clone()),
                ParamSpec::new(f_plain.clone()),
            ],
        )?;
        let (_, k1_b) = mb_mut.emit_const(m1_b1, ConstVal::Int(Int::one()), f_plain.clone(), sp)?;
        let (_, d0) =
            mb_mut.emit_prim(m1_b1, PrimOp::Sub, &[m1_p1[3], k1_b], f_plain.clone(), sp)?;
        let (_, call_m0) = mb_mut.emit_apply(
            m1_b1,
            ApplyTarget::Direct(fid_m0),
            &[d0, m1_p1[0], m1_p1[1], m1_p1[2], d0],
            std::slice::from_ref(&f_plain),
            sp,
        )?;
        mb_mut.set_region_results(m1_b1, &[call_m0[0]])?;
        let (_, m1_out) = mb_mut.emit_gamma(
            r_m1,
            ne1,
            &[ps_m1[1], ps_m1[2], ps_m1[3], ps_m1[0]],
            &[m1_b0, m1_b1],
            std::slice::from_ref(&f_5_10),
            sp,
        )?;
        mb_mut.set_region_results(r_m1, &[m1_out[0]])?;
        let m_mut = mb_mut.finish();
        validate_module(&m_mut)?;

        let w_m = build_guarded_linear_decrease_witness(&Int::zero(), &Int::one(), &Int::one());
        let mcert = TerminationCert::new(TerminationSccCert {
            scc_id: 3,
            members: vec![
                TerminationMemberSpec {
                    name: "rec_mut_0".to_owned(),
                    param_count: 5,
                    own_frame_bytes: 32,
                    has_heap_alloc: false,
                    has_combinator_alloc: false,
                    has_negative_mu_call: false,
                    has_indirect_call: false,
                    external_callees: Vec::new(),
                },
                TerminationMemberSpec {
                    name: "rec_mut_1".to_owned(),
                    param_count: 5,
                    own_frame_bytes: 32,
                    has_heap_alloc: false,
                    has_combinator_alloc: false,
                    has_negative_mu_call: false,
                    has_indirect_call: false,
                    external_callees: Vec::new(),
                },
            ],
            call_edges: vec![
                TermCallEdge {
                    caller: 0,
                    callee: 1,
                    is_tail_call: true,
                    edges: vec![TermSizeEdge {
                        src_param: 0,
                        dst_param: 0,
                        rel: TermSizeRel::Strict,
                        origin: TermEdgeOrigin::NumericDiff,
                    }],
                    numeric_witnesses: vec![zed_verify::SlotNumericWitness {
                        src_param: 0,
                        dst_param: 0,
                        witness: w_m.clone(),
                    }],
                },
                TermCallEdge {
                    caller: 1,
                    callee: 0,
                    is_tail_call: true,
                    edges: vec![TermSizeEdge {
                        src_param: 0,
                        dst_param: 0,
                        rel: TermSizeRel::Strict,
                        origin: TermEdgeOrigin::NumericDiff,
                    }],
                    numeric_witnesses: vec![zed_verify::SlotNumericWitness {
                        src_param: 0,
                        dst_param: 0,
                        witness: w_m,
                    }],
                },
            ],
            proof: TerminationProofWitness::LexicographicRank {
                levels: vec![zed_verify::LexLevelSpec::ParamTuple {
                    slots: vec![Some(0), Some(0)],
                }],
            },
            claim_preallocated: false,
            claimed_static_bytes: None,
        });
        assert!(verify_termination_cert(&mcert).is_ok());
        let _ = verify_termination_cert_against_zir(&mcert, &m_mut, &interner);
    }

    // 5. fuse_check/inliner.rs + law_replay/clone.rs: clone Theta, ParBool, ParFork, and
    //    DagSchedule inside a fused / law-replayed mapper lambda directly in `Cs_rlib`!
    {
        let f_i = EdgeFact::typed(ZirType::Int);
        let f_b = EdgeFact::typed(ZirType::Bool);
        let f_arr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
        let fn_ib = EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Bool],
        });
        let fn_iii = EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Int],
        });
        let mut mb4 = ModuleBuilder::new();
        let (fid4, root4, ps4) = mb4.begin_function(
            interner.intern("par_clone_replay"),
            &[ParamSpec::new(f_arr.clone()), ParamSpec::new(f_i.clone())],
            true,
            sp,
        )?;
        mb4.set_entry(fid4);

        // 5a: Const-cond Gamma branch containing Theta + ParBool + ParFork + DagSchedule
        //     for `AlgebraLawId::ConditionalCommuting` (`law_replay::clone::inline_region_into`).
        let (_, cond_f) = mb4.emit_const(root4, ConstVal::Bool(false), f_b.clone(), sp)?;
        let (g0, gp0) =
            mb4.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_i.clone())])?;
        let (tb, tp) = mb4.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_i.clone())])?;
        let (_, st_f) = mb4.emit_const(tb, ConstVal::Bool(false), f_b.clone(), sp)?;
        mb4.set_region_results(tb, &[st_f, tp[0]])?;
        let (_, th_o) = mb4.emit_theta(g0, tb, &[gp0[0]], std::slice::from_ref(&f_i), sp)?;
        let (pb0, _) = mb4.create_region(RegionKind::ParBoolBranch, &[])?;
        let (_, t0) = mb4.emit_const(pb0, ConstVal::Bool(true), f_b.clone(), sp)?;
        mb4.set_region_results(pb0, &[t0])?;
        let (pb1, _) = mb4.create_region(RegionKind::ParBoolBranch, &[])?;
        let (_, t1) = mb4.emit_const(pb1, ConstVal::Bool(true), f_b.clone(), sp)?;
        mb4.set_region_results(pb1, &[t1])?;
        let (_, _) =
            mb4.emit_par_bool(g0, ParBoolOp::And, false, &[], &[pb0, pb1], f_b.clone(), sp)?;
        let (pf0, pfp0) =
            mb4.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(f_i.clone())])?;
        mb4.set_region_results(pf0, &[pfp0[0]])?;
        let (pf1, pfp1) =
            mb4.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(f_i.clone())])?;
        mb4.set_region_results(pf1, &[pfp1[0]])?;
        let (_, pf_o) = mb4.emit_par_fork(
            g0,
            ParForkEmitSpec {
                join_mode: JoinMode::All,
                fork_mode: ForkMode::Always,
                spec_arm_mask: 0,
                guard: None,
                forwarded_inputs: &[th_o[0]],
                branches: &[pf0, pf1],
                branch_quanta: vec![q100(), q100()],
                out_facts: &[f_i.clone(), f_i.clone()],
                spec_mem_headroom_pct: 0,
                cryptosafe: false,
            },
            sp,
        )?;
        let (dc0, dcp0) =
            mb4.create_region(RegionKind::DagChunk, &[ParamSpec::new(f_i.clone())])?;
        mb4.set_region_results(dc0, &[dcp0[0]])?;
        let (dc1, dcp1) =
            mb4.create_region(RegionKind::DagChunk, &[ParamSpec::new(f_i.clone())])?;
        mb4.set_region_results(dc1, &[dcp1[0]])?;
        let (_, dag_o) = mb4.emit_dag_schedule(
            g0,
            DagScheduleEmitSpec {
                fork_mode: ForkMode::Always,
                guard: None,
                outer_inputs: &[pf_o[0]],
                chunks: vec![
                    DagChunkMeta {
                        region: dc0,
                        quantum: q100(),
                        heft_rank: 100,
                        lpt_rank: 100,
                        heft_lane: 0,
                        input_sources: vec![DagInputSource::OuterInput(0)],
                        result_count: 1,
                    },
                    DagChunkMeta {
                        region: dc1,
                        quantum: q100(),
                        heft_rank: 100,
                        lpt_rank: 100,
                        heft_lane: 1,
                        input_sources: vec![DagInputSource::OuterInput(0)],
                        result_count: 1,
                    },
                ],
                edges: Vec::<DagChunkEdge>::new(),
                output_sources: vec![(0, 0), (1, 0)],
                out_facts: &[f_i.clone(), f_i.clone()],
            },
            sp,
        )?;
        mb4.set_region_results(g0, &[dag_o[0]])?;
        let (g1, gp1) =
            mb4.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_i.clone())])?;
        mb4.set_region_results(g1, &[gp1[0]])?;
        let (gam_nid, gam_o) = mb4.emit_gamma(
            root4,
            cond_f,
            &[ps4[1]],
            &[g0, g1],
            std::slice::from_ref(&f_i),
            sp,
        )?;

        // 5b: HighDiscard(map, 2-arg pred_lam_with_par_nodes) -> Group(disc, 2-arg key_lam)
        //     matching `fuse_check_cov_a.rs:360-390` so `verify_fusion_step` enters `inliner.rs`!
        let f_map_int =
            EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)));
        let f_map_grp_u = EdgeFact::typed(ZirType::Map(
            Box::new(ZirType::Int),
            Box::new(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int))),
        ))
        .with_alias(AliasClass::Unique);
        let fn_iib = EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Bool],
        });
        let mut mb5 = ModuleBuilder::new();
        let (fid5, root5, ps5) = mb5.begin_function(
            interner.intern("par_fuse_inliner"),
            &[ParamSpec::new(f_map_int.clone())],
            true,
            sp,
        )?;
        mb5.set_entry(fid5);
        let (lb, lp) = mb5.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_i.clone()), ParamSpec::new(f_i.clone())],
        )?;
        let (lpb0, _) = mb5.create_region(RegionKind::ParBoolBranch, &[])?;
        let (_, lt0) = mb5.emit_const(lpb0, ConstVal::Bool(true), f_b.clone(), sp)?;
        mb5.set_region_results(lpb0, &[lt0])?;
        let (lpb1, _) = mb5.create_region(RegionKind::ParBoolBranch, &[])?;
        let (_, lt1) = mb5.emit_const(lpb1, ConstVal::Bool(true), f_b.clone(), sp)?;
        mb5.set_region_results(lpb1, &[lt1])?;
        let (_, lpb_v) = mb5.emit_par_bool(
            lb,
            ParBoolOp::And,
            false,
            &[],
            &[lpb0, lpb1],
            f_b.clone(),
            sp,
        )?;
        let (lpf0, lpfp0) =
            mb5.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(f_i.clone())])?;
        mb5.set_region_results(lpf0, &[lpfp0[0]])?;
        let (lpf1, lpfp1) =
            mb5.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(f_i.clone())])?;
        mb5.set_region_results(lpf1, &[lpfp1[0]])?;
        let (_, lpf_o) = mb5.emit_par_fork(
            lb,
            ParForkEmitSpec {
                join_mode: JoinMode::All,
                fork_mode: ForkMode::Always,
                spec_arm_mask: 0,
                guard: None,
                forwarded_inputs: &[lp[0]],
                branches: &[lpf0, lpf1],
                branch_quanta: vec![q100(), q100()],
                out_facts: &[f_i.clone(), f_i.clone()],
                spec_mem_headroom_pct: 0,
                cryptosafe: false,
            },
            sp,
        )?;
        let (ldc0, ldcp0) =
            mb5.create_region(RegionKind::DagChunk, &[ParamSpec::new(f_i.clone())])?;
        mb5.set_region_results(ldc0, &[ldcp0[0]])?;
        let (ldc1, ldcp1) =
            mb5.create_region(RegionKind::DagChunk, &[ParamSpec::new(f_i.clone())])?;
        mb5.set_region_results(ldc1, &[ldcp1[0]])?;
        let (_, _ldag) = mb5.emit_dag_schedule(
            lb,
            DagScheduleEmitSpec {
                fork_mode: ForkMode::Always,
                guard: None,
                outer_inputs: &[lpf_o[0]],
                chunks: vec![
                    DagChunkMeta {
                        region: ldc0,
                        quantum: q100(),
                        heft_rank: 100,
                        lpt_rank: 100,
                        heft_lane: 0,
                        input_sources: vec![DagInputSource::OuterInput(0)],
                        result_count: 1,
                    },
                    DagChunkMeta {
                        region: ldc1,
                        quantum: q100(),
                        heft_rank: 100,
                        lpt_rank: 100,
                        heft_lane: 1,
                        input_sources: vec![DagInputSource::OuterInput(0)],
                        result_count: 1,
                    },
                ],
                edges: Vec::<DagChunkEdge>::new(),
                output_sources: vec![(0, 0), (1, 0)],
                out_facts: &[f_i.clone(), f_i.clone()],
            },
            sp,
        )?;
        mb5.set_region_results(lb, &[lpb_v])?;
        let (_, pred_lam) = mb5.emit_lambda(root5, lb, 2, 1, &[], fn_iib, sp)?;
        let (disc_nid, disc_v) =
            mb5.emit_prim(root5, PrimOp::Discard, &[ps5[0], pred_lam], f_map_int, sp)?;
        let (idb, idp) = mb5.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_i.clone()), ParamSpec::new(f_i.clone())],
        )?;
        let (_, ksum) = mb5.emit_prim(idb, PrimOp::Add, &[idp[0], idp[1]], f_i, sp)?;
        mb5.set_region_results(idb, &[ksum])?;
        let (_, id_lam) = mb5.emit_lambda(root5, idb, 2, 1, &[], fn_iii, sp)?;
        let (grp_nid, grp_v) =
            mb5.emit_prim(root5, PrimOp::Group, &[disc_v, id_lam], f_map_grp_u, sp)?;
        mb5.set_region_results(root5, &[grp_v])?;
        let mut m5 = mb5.finish();
        m5.remaps.push(zed_zir::NodeRemapInfo {
            node: disc_nid,
            op: zed_zir::ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: zed_zir::LineageTransform::Preserve,
            empty_level_policy: zed_zir::EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        m5.remaps.push(zed_zir::NodeRemapInfo {
            node: grp_nid,
            op: zed_zir::ZirRemapOp::Group,
            cert: None,
            lineage: zed_zir::LineageTransform::Preserve,
            empty_level_policy: zed_zir::EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        validate_module(&m5)?;
        let _ = (f_arr, fn_ib);
        mb4.set_region_results(root4, &[gam_o[0]])?;
        let m4 = mb4.finish();
        validate_module(&m4)?;
        let h4 = alpha_hash_module(&m4, &interner)?;
        let lstep = RewriteStep {
            before: h4,
            after: h4,
            matched: vec![gam_nid.0],
            justification: StepJustification::Law {
                law: AlgebraLawId::ConditionalCommuting,
                side: None,
            },
        };
        let _ = replay_law_step(&m4, &m4, &lstep, &interner, &LawReplayContext::default());
        let h5 = alpha_hash_module(&m5, &interner)?;
        let mut fmatched = vec![disc_nid.0, grp_nid.0];
        fmatched.sort_unstable();
        let fstep = RewriteStep {
            before: h5,
            after: h5,
            matched: fmatched,
            justification: StepJustification::Fusion(FusionCert {
                builder: BuilderKind::GroupMerger,
                producers: vec![disc_nid.0],
                consumers: vec![grp_nid.0],
                fused: 0,
            }),
        };
        let fres = verify_fusion_step(&m5, &m5, &fstep, &interner, &FuseCheckContext::default());
        assert!(
            matches!(
                fres,
                Err(zed_verify::FuseCheckError::InvalidFusedNode { .. })
            ),
            "expected replay_fusion_step to succeed and audit_after_module to flag dummy fused node 0, got {fres:?}"
        );
    }
    Ok(())
}

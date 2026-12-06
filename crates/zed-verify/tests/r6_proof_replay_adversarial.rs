//! Adversarial zero-false-accept tests for `--replay-only`, `zed.pins` pins,
//! subject mismatches across all 8 witness kinds, and binary/text codec
//! truncation and mutation fuzzing (`R6-03/proof-replay`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::Span;
use zed_verify::{
    BilinearCert, CertError, CombinedOptReplayInput, CombinedReplayContext, CostBoundsSummary,
    CostCert, CostClaim, CostClaimKind, CostExpr, ErrorBudget, FactorEntry, FarkasCert, FarkasStep,
    FpFormat, FpNode, FpOp, FpTaylorDag, Grade, KIND_PROOF_ARTIFACT, LawContext, LinearIneq,
    LinearProblem, LinearTerm, LinearWitness, MemoryContract, PROOF_KERNEL_VERSION, ProofCacheKey,
    ProofExpr, ProofKernelReplayInput, ProofTerm, RatInterval, ReplayContext, ReplayError, SizeVar,
    TensorEntry, TerminationCert, TerminationMemberSpec, TerminationProofWitness,
    TerminationSccCert, TraceOrderCert, TraceOrderReplayInput, VarDomain, VerifyCert, WitnessBlock,
    WitnessKind, ZedProofArtifact, certify_fptaylor, cost_cert_digest, dag_digest,
    decode_proof_artifact, decode_proof_artifact_text, encode_bilinear_cert, encode_cost_cert,
    encode_fptaylor_cert, encode_linear_witness, encode_proof_artifact, encode_proof_artifact_text,
    encode_proof_term, encode_termination_cert, encode_trace_order_cert, encode_verify_cert,
    expr_digest, format_proof_pin, linear_witness_digest, parse_proof_pin, proof_artifact_digest,
    verify_cert_digest, verify_proof_artifact_replay_only,
};
use zed_zir::{
    ConstVal, DdgEdgeRank, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ValueDdgRank, VersionRank,
    ZirModule, ZirType, alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn tag_digest(label: &str) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str("r6.proof_replay.adv");
    h.write_str(label);
    h.finish()
}

fn flip_digest(d: Digest) -> Digest {
    let mut bytes = *d.as_bytes();
    bytes[0] ^= 0x01;
    Digest::from_bytes(bytes)
}

fn make_cost_cert(subject_digest: Digest) -> CostCert {
    let n = CostExpr::var(SizeVar::Param(0));
    CostCert {
        subject_digest,
        unit_cost_required: true,
        summary: CostBoundsSummary {
            work_lb: CostExpr::constant(1),
            work_ub: CostExpr::constant(2).mul(&n).add(&CostExpr::constant(1)),
            depth_ub: CostExpr::constant(1),
            alloc_bytes_ub: CostExpr::zero(),
            stack_bytes_ub: 64,
            fused: true,
            preallocated_bytes: None,
        },
        work_claim: Some(CostClaim {
            kind: CostClaimKind::BigO,
            bound: n,
        }),
        depth_claim: Some(CostClaim {
            kind: CostClaimKind::BigO,
            bound: CostExpr::constant(1),
        }),
        super_linearithmic_reason: None,
        memory_contract: MemoryContract {
            noalloc: true,
            preallocated_bytes: None,
            fused: true,
            stack_bytes_limit: Some(256),
        },
    }
}

fn make_linear_witness() -> LinearWitness {
    LinearWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![
                LinearIneq {
                    terms: vec![LinearTerm {
                        var: 0,
                        coeff: Int::one(),
                    }],
                    bound: Int::from(5),
                },
                LinearIneq {
                    terms: vec![LinearTerm {
                        var: 0,
                        coeff: Int::from(-1),
                    }],
                    bound: Int::from(-10),
                },
            ],
            goal: None,
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::Premise(1),
                FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
            ],
        },
    }
}

fn make_small_bilinear() -> BilinearCert {
    BilinearCert {
        dim_a: 1,
        dim_b: 1,
        dim_c: 1,
        rank_count: 1,
        scale: Int::one(),
        target: vec![TensorEntry::new(0, 0, 0, 1)],
        u: vec![FactorEntry::new(0, 0, 1)],
        v: vec![FactorEntry::new(0, 0, 1)],
        w: vec![FactorEntry::new(0, 0, 1)],
    }
}

fn make_termination_cert() -> TerminationCert {
    TerminationCert::new(TerminationSccCert {
        scc_id: 1,
        members: vec![TerminationMemberSpec {
            name: "leaf".to_owned(),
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
    })
}

fn make_fptaylor_dag() -> Result<FpTaylorDag, Box<dyn Error>> {
    let mut dag = FpTaylorDag::new();
    let domain = RatInterval::new(Rat::from_int(Int::one()), Rat::from_int(Int::from(2)))
        .ok_or("bad interval")?;
    let x = dag.push(FpNode::new(FpOp::Input { index: 0, domain }, FpFormat::F64));
    let c = dag.push(FpNode::new(FpOp::Const(Rat::one()), FpFormat::F64));
    let _sum = dag.push(FpNode::new(FpOp::Add(x, c), FpFormat::F64));
    Ok(dag)
}

fn make_ranked_zir_module() -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let (_, body, params) = b.begin_function(
        interner.intern("inc"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, one) = b.emit_const(body, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, out) = b.emit_prim(body, PrimOp::Add, &[params[0], one], int_f, sp)?;
    b.set_region_results(body, &[out])?;
    let mut module = b.finish();
    module.ddg_ranks = vec![
        ValueDdgRank::new(
            params[0],
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 0),
        ),
        ValueDdgRank::new(
            one,
            Some(params[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ),
        ValueDdgRank::new(
            out,
            Some(one),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 2),
        ),
    ];
    Ok((module, interner))
}

#[test]
fn replay_only_structural_pin_and_grade_rejections() -> TestRes {
    let cost_a = tag_digest("cost_a");
    let cost_b = tag_digest("cost_b");
    let cert_a = make_cost_cert(cost_a);
    let cert_b = make_cost_cert(cost_b);
    let block_a = WitnessBlock::new(WitnessKind::CostCert, encode_cost_cert(&cert_a));
    let block_b = WitnessBlock::new(WitnessKind::CostCert, encode_cost_cert(&cert_b));
    let key_a = ProofCacheKey::new(cost_a, PROOF_KERNEL_VERSION, Vec::new(), Vec::new());
    let key_b = ProofCacheKey::new(cost_b, PROOF_KERNEL_VERSION, Vec::new(), Vec::new());

    let valid = ZedProofArtifact::build(
        PROOF_KERNEL_VERSION,
        vec![
            (cost_a, key_a.clone(), block_a.clone()),
            (cost_b, key_b, block_b),
        ],
    )?;
    let base_ctx = ReplayContext::default().with_cost_cert_inputs(&[
        (cost_a, cost_cert_digest(&cert_a)),
        (cost_b, cost_cert_digest(&cert_b)),
    ]);
    assert_eq!(
        verify_proof_artifact_replay_only(&valid, &base_ctx)?.grade,
        Grade::Proved
    );

    assert!(matches!(
        ZedProofArtifact::build(
            PROOF_KERNEL_VERSION,
            vec![
                (cost_a, key_a.clone(), block_a.clone()),
                (cost_a, key_a, block_a.clone()),
            ]
        ),
        Err(ReplayError::DuplicateSubject { .. })
    ));
    let bad_key = ProofCacheKey {
        obligation_hash: cost_a,
        proof_kernel_version: PROOF_KERNEL_VERSION,
        decides_digests: vec![tag_digest("z"), tag_digest("z")],
        interface_digests: Vec::new(),
    };
    assert!(matches!(
        ZedProofArtifact::build(
            PROOF_KERNEL_VERSION,
            vec![(cost_a, bad_key.clone(), block_a)]
        ),
        Err(ReplayError::NonCanonicalCacheKey { .. })
    ));

    let mut wrong_kv = valid.clone();
    wrong_kv.kernel_version = 99;
    assert!(matches!(
        verify_proof_artifact_replay_only(&wrong_kv, &base_ctx),
        Err(ReplayError::UnsupportedKernelVersion {
            expected: 1,
            found: 99
        })
    ));
    let mut wrong_subj_kv = valid.clone();
    wrong_subj_kv.subjects[0].cache_key.proof_kernel_version = 7;
    assert!(matches!(
        verify_proof_artifact_replay_only(&wrong_subj_kv, &base_ctx),
        Err(ReplayError::UnsupportedKernelVersion {
            expected: 1,
            found: 7
        })
    ));

    let wrong_pin = format_proof_pin(flip_digest(proof_artifact_digest(&valid)), "pkg")?;
    assert!(matches!(
        verify_proof_artifact_replay_only(
            &valid,
            &ReplayContext::new().with_required_pin(&wrong_pin)
        ),
        Err(ReplayError::PinMismatch { .. })
    ));
    assert!(matches!(
        parse_proof_pin("bad format"),
        Err(ReplayError::InvalidPinFormat { .. })
    ));
    assert!(matches!(
        parse_proof_pin(&format!("proof {} pkg", "A".repeat(64))),
        Err(ReplayError::InvalidPinFormat { .. })
    ));
    assert!(matches!(
        format_proof_pin(cost_a, ""),
        Err(ReplayError::InvalidPinFormat { .. })
    ));
    assert!(matches!(
        format_proof_pin(cost_a, "bad pkg"),
        Err(ReplayError::InvalidPinFormat { .. })
    ));

    let mut unsort_w = valid.clone();
    unsort_w.witnesses.swap(0, 1);
    assert!(matches!(
        verify_proof_artifact_replay_only(&unsort_w, &base_ctx),
        Err(ReplayError::UnsortedWitnesses { index: 1 })
    ));
    let mut dup_w = valid.clone();
    dup_w.witnesses[1] = dup_w.witnesses[0].clone();
    assert!(matches!(
        verify_proof_artifact_replay_only(&dup_w, &base_ctx),
        Err(ReplayError::DuplicateWitness { .. })
    ));
    let mut tamp_w = valid.clone();
    tamp_w.witnesses[0].payload[0] ^= 0xff;
    assert!(matches!(
        verify_proof_artifact_replay_only(&tamp_w, &base_ctx),
        Err(ReplayError::WitnessDigestMismatch { .. })
    ));

    let mut unsort_s = valid.clone();
    unsort_s.subjects.swap(0, 1);
    assert!(matches!(
        verify_proof_artifact_replay_only(&unsort_s, &base_ctx),
        Err(ReplayError::UnsortedSubjects { index: 1 })
    ));
    let mut dup_s = valid.clone();
    dup_s.subjects[1].subject_digest = dup_s.subjects[0].subject_digest;
    assert!(matches!(
        verify_proof_artifact_replay_only(&dup_s, &base_ctx),
        Err(ReplayError::DuplicateSubject { .. })
    ));
    let mut noncanon_s = valid.clone();
    noncanon_s.subjects[0].cache_key = bad_key;
    assert!(matches!(
        verify_proof_artifact_replay_only(&noncanon_s, &base_ctx),
        Err(ReplayError::NonCanonicalCacheKey { .. })
    ));

    let mut dangling = valid.clone();
    dangling.subjects[0].witness_digest = flip_digest(dangling.subjects[0].witness_digest);
    assert!(matches!(
        verify_proof_artifact_replay_only(&dangling, &base_ctx),
        Err(ReplayError::MissingWitness { .. })
    ));
    let mut smuggled = valid.clone();
    smuggled.subjects.pop();
    assert!(matches!(
        verify_proof_artifact_replay_only(&smuggled, &base_ctx),
        Err(ReplayError::UnreferencedWitness { .. })
    ));
    let missing_exp = ReplayContext::new().with_expected_subject(tag_digest("absent_subject"));
    assert!(matches!(
        verify_proof_artifact_replay_only(&valid, &missing_exp),
        Err(ReplayError::MissingExpectedSubject { .. })
    ));

    let law_ctx = LawContext::new();
    let assumed_goal = ProofExpr::bool_lit(true);
    let assumed_subj = expr_digest(&assumed_goal);
    let assumed_block = WitnessBlock::new(
        WitnessKind::ProofKernel,
        encode_proof_term(&ProofTerm::Assume {
            why: "unproved waiver".to_owned(),
        }),
    );
    let assumed_art = ZedProofArtifact::build(
        PROOF_KERNEL_VERSION,
        vec![(
            assumed_subj,
            ProofCacheKey::new(assumed_subj, PROOF_KERNEL_VERSION, Vec::new(), Vec::new()),
            assumed_block,
        )],
    )?;
    let mut assumed_ctx = ReplayContext::new().with_proof_kernel_input(
        assumed_subj,
        ProofKernelReplayInput {
            ctx: &law_ctx,
            goal: &assumed_goal,
        },
    );
    assert!(matches!(
        verify_proof_artifact_replay_only(&assumed_art, &assumed_ctx),
        Err(ReplayError::WitnessVerifyFailed {
            kind: WitnessKind::ProofKernel,
            ..
        })
    ));
    assumed_ctx.allow_assumed = true;
    assert_eq!(
        verify_proof_artifact_replay_only(&assumed_art, &assumed_ctx)?.grade,
        Grade::Assumed
    );
    Ok(())
}

#[test]
fn replay_only_rejects_missing_context_subject_mismatch_and_bad_payloads() -> TestRes {
    let law_ctx = LawContext::new();
    let goal = ProofExpr::eq(ProofExpr::int_lit(1), ProofExpr::int_lit(1));
    let other_goal = ProofExpr::eq(ProofExpr::int_lit(2), ProofExpr::int_lit(2));
    let goal_d = expr_digest(&goal);
    let wrong_d = flip_digest(goal_d);
    let mk_art = |subj: Digest, kind: WitnessKind, payload: Vec<u8>| {
        ZedProofArtifact::build(
            PROOF_KERNEL_VERSION,
            vec![(
                subj,
                ProofCacheKey::new(subj, PROOF_KERNEL_VERSION, Vec::new(), Vec::new()),
                WitnessBlock::new(kind, payload),
            )],
        )
    };

    let pk_art = mk_art(
        goal_d,
        WitnessKind::ProofKernel,
        encode_proof_term(&ProofTerm::Eval {
            domains: Vec::new(),
            max_points: 1,
        }),
    )?;
    assert!(matches!(
        verify_proof_artifact_replay_only(&pk_art, &ReplayContext::new()),
        Err(ReplayError::MissingReplayContext {
            kind: WitnessKind::ProofKernel,
            ..
        })
    ));
    assert!(matches!(
        verify_proof_artifact_replay_only(
            &pk_art,
            &ReplayContext::new().with_proof_kernel_input(
                goal_d,
                ProofKernelReplayInput {
                    ctx: &law_ctx,
                    goal: &other_goal
                },
            )
        ),
        Err(ReplayError::SubjectMismatch {
            kind: WitnessKind::ProofKernel,
            ..
        })
    ));
    let pk_bad_decode = mk_art(goal_d, WitnessKind::ProofKernel, vec![1, 2, 3])?;
    assert!(matches!(
        verify_proof_artifact_replay_only(
            &pk_bad_decode,
            &ReplayContext::new().with_proof_kernel_input(
                goal_d,
                ProofKernelReplayInput {
                    ctx: &law_ctx,
                    goal: &goal
                },
            )
        ),
        Err(ReplayError::WitnessDecode {
            kind: WitnessKind::ProofKernel,
            ..
        })
    ));

    let lin = make_linear_witness();
    let lin_mis = mk_art(
        wrong_d,
        WitnessKind::LinearCert,
        encode_linear_witness(&lin),
    )?;
    assert!(matches!(
        verify_proof_artifact_replay_only(&lin_mis, &ReplayContext::new()),
        Err(ReplayError::SubjectMismatch {
            kind: WitnessKind::LinearCert,
            ..
        })
    ));
    let mut bad_lin = lin;
    bad_lin.cert.steps.clear();
    let bad_lin_art = mk_art(
        linear_witness_digest(&bad_lin),
        WitnessKind::LinearCert,
        encode_linear_witness(&bad_lin),
    )?;
    assert!(matches!(
        verify_proof_artifact_replay_only(&bad_lin_art, &ReplayContext::new()),
        Err(ReplayError::WitnessVerifyFailed {
            kind: WitnessKind::LinearCert,
            ..
        })
    ));

    let bil = make_small_bilinear();
    let bil_mis = mk_art(
        wrong_d,
        WitnessKind::BilinearCert,
        encode_bilinear_cert(&bil),
    )?;
    assert!(matches!(
        verify_proof_artifact_replay_only(&bil_mis, &ReplayContext::new()),
        Err(ReplayError::SubjectMismatch {
            kind: WitnessKind::BilinearCert,
            ..
        })
    ));

    let cost = make_cost_cert(goal_d);
    let cost_mis = mk_art(wrong_d, WitnessKind::CostCert, encode_cost_cert(&cost))?;
    assert!(matches!(
        verify_proof_artifact_replay_only(&cost_mis, &ReplayContext::new()),
        Err(ReplayError::MissingReplayContext {
            kind: WitnessKind::CostCert,
            ..
        })
    ));
    assert!(matches!(
        verify_proof_artifact_replay_only(
            &cost_mis,
            &ReplayContext::new().with_cost_cert_input(wrong_d, cost_cert_digest(&cost))
        ),
        Err(ReplayError::SubjectMismatch {
            kind: WitnessKind::CostCert,
            ..
        })
    ));

    let term = make_termination_cert();
    let term_mis = mk_art(
        wrong_d,
        WitnessKind::TerminationCert,
        encode_termination_cert(&term),
    )?;
    assert!(matches!(
        verify_proof_artifact_replay_only(&term_mis, &ReplayContext::new()),
        Err(ReplayError::MissingReplayContext {
            kind: WitnessKind::TerminationCert,
            ..
        })
    ));
    assert!(matches!(
        verify_proof_artifact_replay_only(
            &term_mis,
            &ReplayContext::new().with_termination_cert_inputs(&[(wrong_d, wrong_d)])
        ),
        Err(ReplayError::SubjectMismatch {
            kind: WitnessKind::TerminationCert,
            ..
        })
    ));

    let dag = make_fptaylor_dag()?;
    let fp_cert = certify_fptaylor(&dag, ErrorBudget::Abs(Rat::one()))?;
    let fp_d = dag_digest(&dag);
    let fp_art = mk_art(
        fp_d,
        WitnessKind::FpTaylorCert,
        encode_fptaylor_cert(&fp_cert),
    )?;
    assert!(matches!(
        verify_proof_artifact_replay_only(&fp_art, &ReplayContext::new()),
        Err(ReplayError::MissingReplayContext {
            kind: WitnessKind::FpTaylorCert,
            ..
        })
    ));
    let fp_mis = mk_art(
        wrong_d,
        WitnessKind::FpTaylorCert,
        encode_fptaylor_cert(&fp_cert),
    )?;
    assert!(matches!(
        verify_proof_artifact_replay_only(
            &fp_mis,
            &ReplayContext::new().with_fptaylor_dag(wrong_d, &dag)
        ),
        Err(ReplayError::SubjectMismatch {
            kind: WitnessKind::FpTaylorCert,
            ..
        })
    ));

    let (zir_mod, interner) = make_ranked_zir_module()?;
    let mod_h = alpha_hash_module(&zir_mod, &interner)?;
    let trace_cert = TraceOrderCert::new(mod_h, Vec::new(), Vec::new(), Vec::new());
    let trace_art = mk_art(
        mod_h,
        WitnessKind::TraceOrderCert,
        encode_trace_order_cert(&trace_cert),
    )?;
    assert!(matches!(
        verify_proof_artifact_replay_only(&trace_art, &ReplayContext::new()),
        Err(ReplayError::MissingReplayContext {
            kind: WitnessKind::TraceOrderCert,
            ..
        })
    ));
    let trace_mis = mk_art(
        wrong_d,
        WitnessKind::TraceOrderCert,
        encode_trace_order_cert(&trace_cert),
    )?;
    assert!(matches!(
        verify_proof_artifact_replay_only(
            &trace_mis,
            &ReplayContext::new().with_trace_order_input(
                wrong_d,
                TraceOrderReplayInput {
                    module: &zir_mod,
                    interner: &interner
                },
            )
        ),
        Err(ReplayError::SubjectMismatch {
            kind: WitnessKind::TraceOrderCert,
            ..
        })
    ));

    let comb = VerifyCert {
        initial: mod_h,
        final_addr: mod_h,
        steps: Vec::new(),
    };
    let comb_d = verify_cert_digest(&comb);
    let comb_art = mk_art(
        comb_d,
        WitnessKind::CombinedOptCert,
        encode_verify_cert(&comb),
    )?;
    assert!(matches!(
        verify_proof_artifact_replay_only(&comb_art, &ReplayContext::new()),
        Err(ReplayError::MissingReplayContext {
            kind: WitnessKind::CombinedOptCert,
            ..
        })
    ));
    let comb_mis = mk_art(
        wrong_d,
        WitnessKind::CombinedOptCert,
        encode_verify_cert(&comb),
    )?;
    let comb_ctx = CombinedReplayContext::strict();
    assert!(matches!(
        verify_proof_artifact_replay_only(
            &comb_mis,
            &ReplayContext::new().with_combined_opt_input(
                wrong_d,
                CombinedOptReplayInput {
                    before: &zir_mod,
                    after: &zir_mod,
                    interner: &interner,
                    ctx: &comb_ctx,
                },
            )
        ),
        Err(ReplayError::SubjectMismatch {
            kind: WitnessKind::CombinedOptCert,
            ..
        })
    ));
    Ok(())
}

#[test]
fn binary_and_text_codec_truncation_and_malformed_inputs() -> TestRes {
    let subj = tag_digest("codec_subj");
    let cert = make_cost_cert(subj);
    let art = ZedProofArtifact::build(
        PROOF_KERNEL_VERSION,
        vec![(
            subj,
            ProofCacheKey::new(
                subj,
                PROOF_KERNEL_VERSION,
                vec![tag_digest("dec1"), tag_digest("dec2")],
                vec![tag_digest("if1")],
            ),
            WitnessBlock::new(WitnessKind::CostCert, encode_cost_cert(&cert)),
        )],
    )?;
    let wire = encode_proof_artifact(&art);

    for len in 0..wire.len() {
        assert!(decode_proof_artifact(&wire[..len]).is_err());
    }
    let mut with_trail = wire.clone();
    with_trail.push(0);
    assert!(matches!(
        decode_proof_artifact(&with_trail),
        Err(CertError::TrailingBytes { .. })
    ));

    let mut bad_magic = wire.clone();
    bad_magic[0] ^= 0xff;
    assert_eq!(decode_proof_artifact(&bad_magic), Err(CertError::BadMagic));
    let mut bad_ver = wire.clone();
    bad_ver[8] = 99;
    assert!(matches!(
        decode_proof_artifact(&bad_ver),
        Err(CertError::UnsupportedVersion { .. })
    ));
    let mut bad_kind = wire.clone();
    bad_kind[10] = KIND_PROOF_ARTIFACT + 1;
    assert!(matches!(
        decode_proof_artifact(&bad_kind),
        Err(CertError::WrongKind { .. })
    ));
    // Oversized declared subject count + invalid witness tag in binary wire
    let mut oom_wire = wire[..12].to_vec();
    oom_wire.extend_from_slice(&[0xff, 0xff, 0xff, 0xff, 0x0f]);
    assert!(matches!(
        decode_proof_artifact(&oom_wire),
        Err(CertError::LengthExceedsInput { .. })
    ));
    let mut bad_wtag = encode_proof_artifact(&ZedProofArtifact {
        kernel_version: PROOF_KERNEL_VERSION,
        subjects: Vec::new(),
        witnesses: vec![WitnessBlock::new(WitnessKind::CostCert, vec![0xaa])],
    });
    bad_wtag[11 + 1 + 1 + 1 + 32] = 99;
    assert!(matches!(
        decode_proof_artifact(&bad_wtag),
        Err(CertError::InvalidTag { tag: 99, .. })
    ));

    let text = encode_proof_artifact_text(&art);
    assert_eq!(decode_proof_artifact_text(&text)?, art);
    let d0 = "0".repeat(64);
    let pad64 = "0".repeat(64);
    let pad256 = "0".repeat(256);
    for bad in [
        "",
        "bad header\n",
        "zed.proof v1 kernel=1\n",
        "zed.proof v1 wrong=1 subjects=0 witnesses=0\n",
        "zed.proof v1 kernel=x subjects=0 witnesses=0\n",
        "zed.proof v1 kernel=1 bad=0 witnesses=0\n",
        "zed.proof v1 kernel=1 subjects=x witnesses=0\n",
        "zed.proof v1 kernel=1 subjects=999999 witnesses=0\n",
        "zed.proof v1 kernel=1 subjects=65536 witnesses=0\n",
        "zed.proof v1 kernel=1 subjects=0 witnesses=65536\n",
        "zed.proof v1 kernel=1 subjects=65536 witnesses=65536\n",
        "zed.proof v1 kernel=1 subjects=0 witnesses=1\n",
        "zed.proof v1 kernel=1 subjects=1 witnesses=0\n",
    ] {
        assert!(decode_proof_artifact_text(bad).is_err(), "accepted: {bad}");
    }
    assert!(decode_proof_artifact_text(&format!("{text}extra line\n")).is_err());
    for bad in [
        format!("zed.proof v1 kernel=1 subjects=0 witnesses=2\nwitness cost_cert {d0} {pad64}\n"),
        format!(
            "zed.proof v1 kernel=1 subjects=2 witnesses=0\nsubject {d0} {d0} 1 decides=[{d0}] interfaces=[{d0}] -> {d0}\n"
        ),
        format!("zed.proof v1 kernel=1 subjects=0 witnesses=1\nwitness bad {pad64}\n"),
        format!("zed.proof v1 kernel=1 subjects=0 witnesses=1\nwitness nope {d0} 00\n"),
        format!("zed.proof v1 kernel=1 subjects=0 witnesses=1\nwitness cost_cert short {pad64}\n"),
        format!("zed.proof v1 kernel=1 subjects=0 witnesses=1\nwitness cost_cert {d0} z\n"),
        format!("zed.proof v1 kernel=1 subjects=0 witnesses=1\nwitness cost_cert {d0} zz\n"),
        format!("zed.proof v1 kernel=1 subjects=0 witnesses=1\nwitness cost_cert {d0} AA\n"),
        format!("zed.proof v1 kernel=1 subjects=1 witnesses=0\nsubject bad {pad256}\n"),
        format!(
            "zed.proof v1 kernel=1 subjects=1 witnesses=0\nsubject bad {d0} 1 decides=[] interfaces=[] -> {d0}\n"
        ),
        format!(
            "zed.proof v1 kernel=1 subjects=1 witnesses=0\nsubject {d0} bad 1 decides=[] interfaces=[] -> {d0}\n"
        ),
        format!(
            "zed.proof v1 kernel=1 subjects=1 witnesses=0\nsubject {d0} {d0} x decides=[] interfaces=[] -> {d0}\n"
        ),
        format!(
            "zed.proof v1 kernel=1 subjects=1 witnesses=0\nsubject {d0} {d0} 1 bad=[] interfaces=[] -> {d0}\n"
        ),
        format!(
            "zed.proof v1 kernel=1 subjects=1 witnesses=0\nsubject {d0} {d0} 1 decides=[unclosed interfaces=[] -> {d0}\n"
        ),
        format!(
            "zed.proof v1 kernel=1 subjects=1 witnesses=0\nsubject {d0} {d0} 1 decides=[bad] interfaces=[] -> {d0}\n"
        ),
        format!(
            "zed.proof v1 kernel=1 subjects=1 witnesses=0\nsubject {d0} {d0} 1 decides=[] interfaces=[] -> bad\n"
        ),
    ] {
        assert!(decode_proof_artifact_text(&bad).is_err(), "accepted: {bad}");
    }
    Ok(())
}

#[test]
fn all_eight_kinds_witness_decode_and_verify_failure_paths() -> TestRes {
    let bad = vec![0xde, 0xad, 0xbe, 0xef];
    let subj = tag_digest("dec_err_subj");
    let mk = |s: Digest, k: WitnessKind, p: Vec<u8>| {
        ZedProofArtifact::build(
            PROOF_KERNEL_VERSION,
            vec![(
                s,
                ProofCacheKey::new(s, PROOF_KERNEL_VERSION, Vec::new(), Vec::new()),
                WitnessBlock::new(k, p),
            )],
        )
    };
    let dec_ctx = ReplayContext::new()
        .with_cost_cert_input(subj, subj)
        .with_termination_cert_inputs(&[(subj, subj)]);
    for kind in [
        WitnessKind::LinearCert,
        WitnessKind::BilinearCert,
        WitnessKind::CostCert,
        WitnessKind::TerminationCert,
    ] {
        assert!(matches!(
            verify_proof_artifact_replay_only(&mk(subj, kind, bad.clone())?, &dec_ctx),
            Err(ReplayError::WitnessDecode { kind: k, .. }) if k == kind
        ));
    }

    let mut bad_bil = make_small_bilinear();
    bad_bil.scale = Int::zero();
    assert!(matches!(
        verify_proof_artifact_replay_only(
            &mk(
                zed_verify::bilinear_cert_digest(&bad_bil),
                WitnessKind::BilinearCert,
                encode_bilinear_cert(&bad_bil)
            )?,
            &ReplayContext::new()
        ),
        Err(ReplayError::WitnessVerifyFailed {
            kind: WitnessKind::BilinearCert,
            ..
        })
    ));

    let mut bad_cost = make_cost_cert(subj);
    bad_cost.summary.depth_ub = CostExpr::constant(99);
    assert!(matches!(
        verify_proof_artifact_replay_only(
            &mk(subj, WitnessKind::CostCert, encode_cost_cert(&bad_cost))?,
            &ReplayContext::new().with_cost_cert_input(subj, cost_cert_digest(&bad_cost))
        ),
        Err(ReplayError::WitnessVerifyFailed {
            kind: WitnessKind::CostCert,
            ..
        })
    ));

    let mut bad_term = make_termination_cert();
    bad_term.scc.members.clear();
    let bad_term = TerminationCert::new(bad_term.scc);
    assert!(matches!(
        verify_proof_artifact_replay_only(
            &mk(
                bad_term.digest,
                WitnessKind::TerminationCert,
                encode_termination_cert(&bad_term)
            )?,
            &ReplayContext::new()
                .with_termination_cert_inputs(&[(bad_term.digest, bad_term.digest)])
        ),
        Err(ReplayError::WitnessVerifyFailed {
            kind: WitnessKind::TerminationCert,
            ..
        })
    ));

    let dag = make_fptaylor_dag()?;
    let fp_d = dag_digest(&dag);
    let mut bad_fp = certify_fptaylor(&dag, ErrorBudget::Abs(Rat::one()))?;
    bad_fp.total_abs_error = Rat::zero();
    let fp_ctx = ReplayContext::new().with_fptaylor_dag(fp_d, &dag);
    assert!(matches!(
        verify_proof_artifact_replay_only(
            &mk(fp_d, WitnessKind::FpTaylorCert, bad.clone())?,
            &fp_ctx
        ),
        Err(ReplayError::WitnessDecode {
            kind: WitnessKind::FpTaylorCert,
            ..
        })
    ));
    assert!(matches!(
        verify_proof_artifact_replay_only(
            &mk(
                fp_d,
                WitnessKind::FpTaylorCert,
                encode_fptaylor_cert(&bad_fp)
            )?,
            &fp_ctx
        ),
        Err(ReplayError::WitnessVerifyFailed {
            kind: WitnessKind::FpTaylorCert,
            ..
        })
    ));

    let (zir_mod, interner) = make_ranked_zir_module()?;
    let mod_h = alpha_hash_module(&zir_mod, &interner)?;
    let trace_ctx = ReplayContext::new().with_trace_order_input(
        mod_h,
        TraceOrderReplayInput {
            module: &zir_mod,
            interner: &interner,
        },
    );
    assert!(matches!(
        verify_proof_artifact_replay_only(
            &mk(mod_h, WitnessKind::TraceOrderCert, bad.clone())?,
            &trace_ctx
        ),
        Err(ReplayError::WitnessDecode {
            kind: WitnessKind::TraceOrderCert,
            ..
        })
    ));
    let mut bad_trace = TraceOrderCert::new(mod_h, Vec::new(), Vec::new(), Vec::new());
    bad_trace.cert_digest = flip_digest(bad_trace.cert_digest);
    assert!(matches!(
        verify_proof_artifact_replay_only(
            &mk(
                mod_h,
                WitnessKind::TraceOrderCert,
                encode_trace_order_cert(&bad_trace)
            )?,
            &trace_ctx
        ),
        Err(ReplayError::WitnessVerifyFailed {
            kind: WitnessKind::TraceOrderCert,
            ..
        })
    ));

    let comb_ctx_pol = CombinedReplayContext::strict();
    let bad_comb = VerifyCert {
        initial: flip_digest(mod_h),
        final_addr: flip_digest(mod_h),
        steps: Vec::new(),
    };
    let bad_comb_d = verify_cert_digest(&bad_comb);
    let comb_ctx = ReplayContext::new().with_combined_opt_input(
        bad_comb_d,
        CombinedOptReplayInput {
            before: &zir_mod,
            after: &zir_mod,
            interner: &interner,
            ctx: &comb_ctx_pol,
        },
    );
    assert!(matches!(
        verify_proof_artifact_replay_only(
            &mk(bad_comb_d, WitnessKind::CombinedOptCert, bad)?,
            &comb_ctx
        ),
        Err(ReplayError::WitnessDecode {
            kind: WitnessKind::CombinedOptCert,
            ..
        })
    ));
    assert!(matches!(
        verify_proof_artifact_replay_only(
            &mk(
                bad_comb_d,
                WitnessKind::CombinedOptCert,
                encode_verify_cert(&bad_comb)
            )?,
            &comb_ctx
        ),
        Err(ReplayError::WitnessVerifyFailed {
            kind: WitnessKind::CombinedOptCert,
            ..
        })
    ));
    Ok(())
}

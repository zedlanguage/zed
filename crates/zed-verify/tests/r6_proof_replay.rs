//! End-to-end 8-kind `zed.proof` replay, witness deduplication, `zed.pins`
//! verification, interface-pinned `LinearMap` vs `PamMap` provider-swap reuse,
//! and Lean 4 conformance vectors (`R6-03/proof-replay`, `design/04-06 §4.3`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::Span;
use zed_verify::{
    BilinearCert, BinOp, CombinedOptReplayInput, CombinedReplayContext, CostBoundsSummary,
    CostCert, CostClaim, CostClaimKind, CostExpr, ErrorBudget, FactorEntry, FarkasCert, FarkasStep,
    FpFormat, FpNode, FpOp, FpTaylorDag, Grade, LawContext, LinearIneq, LinearProblem, LinearTerm,
    LinearWitness, MemoryContract, PROOF_KERNEL_VERSION, ProofArtifactCache, ProofCacheKey,
    ProofExpr, ProofKernelReplayInput, ProofTerm, RatInterval, ReplayContext, RingScope, SizeVar,
    TensorEntry, TerminationCert, TerminationMemberSpec, TerminationProofWitness,
    TerminationReplayInput, TerminationSccCert, TraceOrderCert, TraceOrderReplayInput, VarDomain,
    VerifyCert, WitnessBlock, WitnessKind, ZedProofArtifact, bilinear_cert_digest,
    certify_fptaylor, cost_cert_digest, dag_digest, decode_proof_artifact,
    decode_proof_artifact_text, encode_bilinear_cert, encode_cost_cert, encode_fptaylor_cert,
    encode_linear_witness, encode_proof_artifact, encode_proof_artifact_text, encode_proof_term,
    encode_termination_cert, encode_trace_order_cert, encode_verify_cert, expr_digest,
    format_proof_pin, linear_witness_digest, parse_proof_pin, proof_artifact_digest,
    verify_bilinear_cert, verify_cert_digest, verify_proof_artifact_replay_only, verify_proof_pin,
};
use zed_zir::{
    ConstVal, DdgEdgeRank, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ValueDdgRank, VersionRank,
    ZirModule, ZirType, alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn tag_digest(label: &str) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str("r6.proof_replay.test");
    h.write_str(label);
    h.finish()
}

fn flip_digest(d: Digest) -> Digest {
    let mut bytes = *d.as_bytes();
    bytes[0] ^= 0x01;
    Digest::from_bytes(bytes)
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

fn strassen_2x2_cert() -> BilinearCert {
    BilinearCert {
        dim_a: 4,
        dim_b: 4,
        dim_c: 4,
        rank_count: 7,
        scale: Int::one(),
        target: vec![
            TensorEntry::new(0, 0, 0, 1),
            TensorEntry::new(0, 1, 1, 1),
            TensorEntry::new(1, 2, 0, 1),
            TensorEntry::new(1, 3, 1, 1),
            TensorEntry::new(2, 0, 2, 1),
            TensorEntry::new(2, 1, 3, 1),
            TensorEntry::new(3, 2, 2, 1),
            TensorEntry::new(3, 3, 3, 1),
        ],
        u: vec![
            FactorEntry::new(0, 0, 1),
            FactorEntry::new(0, 3, 1),
            FactorEntry::new(1, 2, 1),
            FactorEntry::new(1, 3, 1),
            FactorEntry::new(2, 0, 1),
            FactorEntry::new(3, 3, 1),
            FactorEntry::new(4, 0, 1),
            FactorEntry::new(4, 1, 1),
            FactorEntry::new(5, 0, -1),
            FactorEntry::new(5, 2, 1),
            FactorEntry::new(6, 1, 1),
            FactorEntry::new(6, 3, -1),
        ],
        v: vec![
            FactorEntry::new(0, 0, 1),
            FactorEntry::new(0, 3, 1),
            FactorEntry::new(1, 0, 1),
            FactorEntry::new(2, 1, 1),
            FactorEntry::new(2, 3, -1),
            FactorEntry::new(3, 0, -1),
            FactorEntry::new(3, 2, 1),
            FactorEntry::new(4, 3, 1),
            FactorEntry::new(5, 0, 1),
            FactorEntry::new(5, 1, 1),
            FactorEntry::new(6, 2, 1),
            FactorEntry::new(6, 3, 1),
        ],
        w: vec![
            FactorEntry::new(0, 0, 1),
            FactorEntry::new(0, 3, 1),
            FactorEntry::new(1, 2, 1),
            FactorEntry::new(1, 3, -1),
            FactorEntry::new(2, 1, 1),
            FactorEntry::new(2, 3, 1),
            FactorEntry::new(3, 0, 1),
            FactorEntry::new(3, 2, 1),
            FactorEntry::new(4, 0, -1),
            FactorEntry::new(4, 1, 1),
            FactorEntry::new(5, 3, 1),
            FactorEntry::new(6, 0, 1),
        ],
    }
}

fn scaled_poly_cert() -> BilinearCert {
    BilinearCert {
        dim_a: 2,
        dim_b: 2,
        dim_c: 3,
        rank_count: 3,
        scale: Int::from(2),
        target: vec![
            TensorEntry::new(0, 0, 0, 1),
            TensorEntry::new(0, 1, 1, 1),
            TensorEntry::new(1, 0, 1, 1),
            TensorEntry::new(1, 1, 2, 1),
        ],
        u: vec![
            FactorEntry::new(0, 0, 1),
            FactorEntry::new(1, 0, 1),
            FactorEntry::new(1, 1, 1),
            FactorEntry::new(2, 0, 1),
            FactorEntry::new(2, 1, -1),
        ],
        v: vec![
            FactorEntry::new(0, 0, 1),
            FactorEntry::new(1, 0, 1),
            FactorEntry::new(1, 1, 1),
            FactorEntry::new(2, 0, 1),
            FactorEntry::new(2, 1, -1),
        ],
        w: vec![
            FactorEntry::new(0, 0, 2),
            FactorEntry::new(0, 2, -2),
            FactorEntry::new(1, 1, 1),
            FactorEntry::new(1, 2, 1),
            FactorEntry::new(2, 1, -1),
            FactorEntry::new(2, 2, 1),
        ],
    }
}

fn make_fptaylor_dag() -> Result<FpTaylorDag, Box<dyn Error>> {
    let mut dag = FpTaylorDag::new();
    let domain = RatInterval::new(Rat::from_int(Int::one()), Rat::from_int(Int::from(2)))
        .ok_or("bad interval")?;
    let x = dag.push(FpNode::new(FpOp::Input { index: 0, domain }, FpFormat::F64));
    let c = dag.push(FpNode::new(
        FpOp::Const(Rat::from_int(Int::from(3))),
        FpFormat::F64,
    ));
    let _sum = dag.push(FpNode::new(FpOp::Add(x, c), FpFormat::F64));
    Ok(dag)
}

fn make_cost_cert(subject_digest: Digest) -> CostCert {
    let n = CostExpr::var(SizeVar::Param(0));
    CostCert {
        subject_digest,
        unit_cost_required: true,
        summary: CostBoundsSummary {
            work_lb: CostExpr::constant(1),
            work_ub: CostExpr::constant(2).mul(&n).add(&CostExpr::constant(3)),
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

fn make_termination_cert() -> TerminationCert {
    TerminationCert::new(TerminationSccCert {
        scc_id: 1,
        members: vec![TerminationMemberSpec {
            name: "leaf_add".to_owned(),
            param_count: 1,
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
    })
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
fn all_eight_certificate_kinds_replay_dedup_codecs_and_pins() -> TestRes {
    let law_ctx = LawContext::new();
    let goal_a = ProofExpr::eq(
        ProofExpr::binary(BinOp::Add, ProofExpr::int_lit(2), ProofExpr::int_lit(3)),
        ProofExpr::int_lit(5),
    );
    let goal_b = ProofExpr::eq(
        ProofExpr::binary(BinOp::Mul, ProofExpr::int_lit(4), ProofExpr::int_lit(5)),
        ProofExpr::int_lit(20),
    );
    let eval_term = ProofTerm::Eval {
        domains: Vec::new(),
        max_points: 1,
    };
    let pk_block = WitnessBlock::new(WitnessKind::ProofKernel, encode_proof_term(&eval_term));
    assert!(pk_block.verify_digest());

    let lin = make_linear_witness();
    let lin_subj = linear_witness_digest(&lin);
    let lin_block = WitnessBlock::new(WitnessKind::LinearCert, encode_linear_witness(&lin));

    let bil = strassen_2x2_cert();
    let bil_subj = bilinear_cert_digest(&bil);
    let bil_block = WitnessBlock::new(WitnessKind::BilinearCert, encode_bilinear_cert(&bil));

    let dag = make_fptaylor_dag()?;
    let fp_cert = certify_fptaylor(&dag, ErrorBudget::Abs(Rat::one()))?;
    let fp_subj = dag_digest(&dag);
    let fp_block = WitnessBlock::new(WitnessKind::FpTaylorCert, encode_fptaylor_cert(&fp_cert));

    let cost_subj = tag_digest("cost_fn_subject");
    let cost_cert = make_cost_cert(cost_subj);
    let cost_block = WitnessBlock::new(WitnessKind::CostCert, encode_cost_cert(&cost_cert));

    let (zir_mod, interner) = make_ranked_zir_module()?;
    let mod_hash = alpha_hash_module(&zir_mod, &interner)?;
    let trace_cert = TraceOrderCert::new(mod_hash, Vec::new(), Vec::new(), Vec::new());
    let trace_block = WitnessBlock::new(
        WitnessKind::TraceOrderCert,
        encode_trace_order_cert(&trace_cert),
    );

    let comb_cert = VerifyCert {
        initial: mod_hash,
        final_addr: mod_hash,
        steps: Vec::new(),
    };
    let comb_subj = verify_cert_digest(&comb_cert);
    let comb_block =
        WitnessBlock::new(WitnessKind::CombinedOptCert, encode_verify_cert(&comb_cert));

    let term_cert = make_termination_cert();
    let term_subj = term_cert.digest;
    let term_block = WitnessBlock::new(
        WitnessKind::TerminationCert,
        encode_termination_cert(&term_cert),
    );

    let iface_sig = tag_digest("interface::Map");
    let decides_sig = tag_digest("decides::key_eq");
    let key_for = |subj: Digest| {
        ProofCacheKey::new(
            subj,
            PROOF_KERNEL_VERSION,
            vec![decides_sig, decides_sig],
            vec![iface_sig],
        )
    };

    let artifact = ZedProofArtifact::build(
        PROOF_KERNEL_VERSION,
        vec![
            (
                expr_digest(&goal_a),
                key_for(expr_digest(&goal_a)),
                pk_block.clone(),
            ),
            (
                expr_digest(&goal_b),
                key_for(expr_digest(&goal_b)),
                pk_block,
            ),
            (lin_subj, key_for(lin_subj), lin_block),
            (bil_subj, key_for(bil_subj), bil_block),
            (fp_subj, key_for(fp_subj), fp_block),
            (cost_subj, key_for(cost_subj), cost_block),
            (mod_hash, key_for(mod_hash), trace_block),
            (term_subj, key_for(term_subj), term_block),
            (comb_subj, key_for(comb_subj), comb_block),
        ],
    )?;

    assert_eq!(artifact.subjects.len(), 9);
    assert_eq!(artifact.witnesses.len(), 8);

    let bin_wire = encode_proof_artifact(&artifact);
    let from_bin = decode_proof_artifact(&bin_wire)?;
    assert_eq!(from_bin, artifact);
    assert_eq!(encode_proof_artifact(&from_bin), bin_wire);

    let text_wire = encode_proof_artifact_text(&artifact);
    let from_text = decode_proof_artifact_text(&text_wire)?;
    assert_eq!(from_text, artifact);
    assert_eq!(encode_proof_artifact_text(&from_text), text_wire);

    let art_digest = proof_artifact_digest(&artifact);
    let pin_line = format_proof_pin(art_digest, "zed-std/collections")?;
    let parsed_pin = parse_proof_pin(&format!("{pin_line}\n"))?;
    assert_eq!(parsed_pin.digest, art_digest);
    assert_eq!(parsed_pin.package, "zed-std/collections");
    assert_eq!(verify_proof_pin(&artifact, &pin_line)?, parsed_pin);

    let comb_ctx = CombinedReplayContext::strict();
    let replay_ctx = ReplayContext::new()
        .with_required_pin(&pin_line)
        .with_expected_subject(expr_digest(&goal_a))
        .with_expected_subject(bil_subj)
        .with_expected_subject(cost_subj)
        .with_proof_kernel_input(
            expr_digest(&goal_a),
            ProofKernelReplayInput {
                ctx: &law_ctx,
                goal: &goal_a,
            },
        )
        .with_proof_kernel_input(
            expr_digest(&goal_b),
            ProofKernelReplayInput {
                ctx: &law_ctx,
                goal: &goal_b,
            },
        )
        .with_fptaylor_dag(fp_subj, &dag)
        .with_cost_cert_inputs(&[(cost_subj, cost_cert_digest(&cost_cert))])
        .with_termination_cert_inputs(&[(term_subj, term_cert.digest)])
        .with_trace_order_input(
            mod_hash,
            TraceOrderReplayInput {
                module: &zir_mod,
                interner: &interner,
            },
        )
        .with_combined_opt_input(
            comb_subj,
            CombinedOptReplayInput {
                before: &zir_mod,
                after: &zir_mod,
                interner: &interner,
                ctx: &comb_ctx,
            },
        );

    let report = verify_proof_artifact_replay_only(&from_bin, &replay_ctx)?;
    assert_eq!(report.grade, Grade::Proved);
    assert_eq!(report.artifact_digest, art_digest);
    assert_eq!(report.verified_subjects.len(), 9);
    assert_eq!(report.verified_witnesses, 8);
    assert_eq!(report.reused_witness_blocks, 1);

    for tag in 1..=8u8 {
        let kind = WitnessKind::from_tag(tag).ok_or("expected valid kind tag")?;
        assert_eq!(kind.to_tag(), tag);
        assert_eq!(WitnessKind::parse_str(kind.as_str()), Some(kind));
    }
    assert_eq!(WitnessKind::from_tag(0), None);
    assert_eq!(WitnessKind::from_tag(9), None);
    assert_eq!(WitnessKind::parse_str("unknown"), None);
    Ok(())
}

#[test]
fn interface_pinned_provider_swap_reuses_caller_proof_with_zero_recheck() -> TestRes {
    let map_interface_digest = tag_digest("interface::Map(K,V)::laws+erased_preds");
    let decides_eq_digest = tag_digest("decides::Eq(K)");
    let linear_map_impl_digest = tag_digest("provider::LinearMap::impl_v1");
    let pam_map_impl_digest = tag_digest("provider::PamMap::impl_v2_weight_balanced");
    assert_ne!(linear_map_impl_digest, pam_map_impl_digest);

    let caller_goal = ProofExpr::eq(
        ProofExpr::binary(BinOp::Add, ProofExpr::int_lit(7), ProofExpr::int_lit(8)),
        ProofExpr::int_lit(15),
    );
    let goal_hash = expr_digest(&caller_goal);

    let key_linear = ProofCacheKey::from_interface_provider(
        goal_hash,
        vec![decides_eq_digest],
        vec![map_interface_digest],
        linear_map_impl_digest,
    );
    let key_pam = ProofCacheKey::from_interface_provider(
        goal_hash,
        vec![decides_eq_digest],
        vec![map_interface_digest],
        pam_map_impl_digest,
    );
    assert_eq!(key_linear, key_pam);
    assert_eq!(key_linear.key_digest(), key_pam.key_digest());

    let key_diff_iface = ProofCacheKey::from_interface_provider(
        goal_hash,
        vec![decides_eq_digest],
        vec![tag_digest("interface::Map::v2_changed_law")],
        pam_map_impl_digest,
    );
    assert_ne!(key_linear.key_digest(), key_diff_iface.key_digest());

    let key_diff_decides = ProofCacheKey::from_interface_provider(
        goal_hash,
        vec![tag_digest("decides::Eq(K)::v2")],
        vec![map_interface_digest],
        pam_map_impl_digest,
    );
    assert_ne!(key_linear.key_digest(), key_diff_decides.key_digest());

    let key_diff_kv = ProofCacheKey::new(
        goal_hash,
        PROOF_KERNEL_VERSION + 1,
        vec![decides_eq_digest],
        vec![map_interface_digest],
    );
    assert_ne!(key_linear.key_digest(), key_diff_kv.key_digest());

    let law_ctx = LawContext::new();
    let term = ProofTerm::Eval {
        domains: Vec::new(),
        max_points: 1,
    };
    let block = WitnessBlock::new(WitnessKind::ProofKernel, encode_proof_term(&term));
    let artifact = ZedProofArtifact::build(
        PROOF_KERNEL_VERSION,
        vec![(goal_hash, key_linear, block.clone())],
    )?;
    let ctx = ReplayContext::new().with_proof_kernel_input(
        goal_hash,
        ProofKernelReplayInput {
            ctx: &law_ctx,
            goal: &caller_goal,
        },
    );
    let (cache, report) = ProofArtifactCache::from_verified(artifact, &ctx)?;
    assert_eq!(report.grade, Grade::Proved);
    assert_eq!(cache.len(), 1);
    assert!(!cache.is_empty());

    let (hit_binding, hit_witness) = cache
        .lookup_key(&key_pam)
        .ok_or("expected interface-pinned cache hit after provider swap")?;
    assert_eq!(hit_binding.subject_digest, goal_hash);
    assert_eq!(hit_witness.witness_digest, block.witness_digest);
    assert!(cache.lookup_key(&key_diff_iface).is_none());
    Ok(())
}

#[test]
fn lean4_conformance_vectors_bilinear_b1_to_b6_and_proof_replay_p1_to_p6() -> TestRes {
    let b1 = strassen_2x2_cert();
    let rep1 = verify_bilinear_cert(&b1)?;
    assert_eq!(rep1.grade, Grade::Proved);
    assert_eq!(rep1.ring_scope, RingScope::AllCommutativeRings);

    let b2 = scaled_poly_cert();
    let rep2 = verify_bilinear_cert(&b2)?;
    assert_eq!(rep2.grade, Grade::Proved);
    assert_eq!(
        rep2.ring_scope,
        RingScope::RequiresInvertibleScale(Int::from(2))
    );

    let mut b3 = b2.clone();
    b3.target[0].value = Int::from(2);
    assert!(verify_bilinear_cert(&b3).is_err());

    let mut b4 = b2.clone();
    b4.scale = Int::zero();
    assert!(verify_bilinear_cert(&b4).is_err());

    let mut b5 = b2.clone();
    b5.u.swap(0, 1);
    assert!(verify_bilinear_cert(&b5).is_err());

    let mut b6 = b2;
    b6.target.pop();
    assert!(verify_bilinear_cert(&b6).is_err());

    let law_ctx = LawContext::new();
    let g1 = ProofExpr::eq(ProofExpr::int_lit(10), ProofExpr::int_lit(10));
    let g2 = ProofExpr::eq(ProofExpr::int_lit(20), ProofExpr::int_lit(20));
    let d1 = expr_digest(&g1);
    let d2 = expr_digest(&g2);
    let term = ProofTerm::Eval {
        domains: Vec::new(),
        max_points: 1,
    };
    let block = WitnessBlock::new(WitnessKind::ProofKernel, encode_proof_term(&term));

    let k1 = ProofCacheKey::from_interface_provider(
        d1,
        vec![tag_digest("dec1"), tag_digest("dec2")],
        vec![tag_digest("if1"), tag_digest("if2")],
        tag_digest("impl1"),
    );
    let k1_swapped = ProofCacheKey::from_interface_provider(
        d1,
        vec![tag_digest("dec1"), tag_digest("dec2")],
        vec![tag_digest("if1"), tag_digest("if2")],
        tag_digest("impl2"),
    );
    assert_eq!(k1, k1_swapped);
    let k2 = ProofCacheKey::from_interface_provider(
        d2,
        vec![tag_digest("dec1"), tag_digest("dec2")],
        vec![tag_digest("if1"), tag_digest("if2")],
        tag_digest("impl2"),
    );

    let p1 = ZedProofArtifact::build(
        PROOF_KERNEL_VERSION,
        vec![(d1, k1, block.clone()), (d2, k2, block)],
    )?;
    let p_ctx = ReplayContext::new()
        .with_proof_kernel_input(
            d1,
            ProofKernelReplayInput {
                ctx: &law_ctx,
                goal: &g1,
            },
        )
        .with_proof_kernel_input(
            d2,
            ProofKernelReplayInput {
                ctx: &law_ctx,
                goal: &g2,
            },
        );
    let rep = verify_proof_artifact_replay_only(&p1, &p_ctx)?;
    assert_eq!(rep.grade, Grade::Proved);
    assert_eq!(rep.reused_witness_blocks, 1);

    let mut p2 = p1.clone();
    p2.kernel_version = 2;
    assert!(verify_proof_artifact_replay_only(&p2, &p_ctx).is_err());

    let mut p3 = p1.clone();
    p3.witnesses[0].witness_digest = flip_digest(p3.witnesses[0].witness_digest);
    assert!(verify_proof_artifact_replay_only(&p3, &p_ctx).is_err());

    let mut p4 = p1.clone();
    p4.subjects.swap(0, 1);
    assert!(verify_proof_artifact_replay_only(&p4, &p_ctx).is_err());

    let mut p5 = p1.clone();
    p5.subjects[0].witness_digest = tag_digest("dangling");
    assert!(verify_proof_artifact_replay_only(&p5, &p_ctx).is_err());

    let mut p6 = p1.clone();
    let extra = WitnessBlock::new(
        WitnessKind::CostCert,
        encode_cost_cert(&make_cost_cert(tag_digest("x"))),
    );
    p6.witnesses.push(extra);
    p6.witnesses.sort_unstable_by_key(|w| w.witness_digest);
    assert!(verify_proof_artifact_replay_only(&p6, &p_ctx).is_err());

    // P7: Cache-poisoning / obligation-substitution (`obligation_hash != subject_digest`)
    let false_goal = ProofExpr::eq(ProofExpr::int_lit(1), ProofExpr::int_lit(99));
    let false_d = expr_digest(&false_goal);
    let poisoned_key = ProofCacheKey::from_interface_provider(
        false_d,
        Vec::new(),
        vec![tag_digest("if1")],
        tag_digest("impl1"),
    );
    assert!(
        ZedProofArtifact::build(
            PROOF_KERNEL_VERSION,
            vec![(
                d1,
                poisoned_key.clone(),
                WitnessBlock::new(
                    WitnessKind::ProofKernel,
                    encode_proof_term(&ProofTerm::Eval {
                        domains: Vec::new(),
                        max_points: 1,
                    }),
                ),
            )],
        )
        .is_err()
    );
    let mut p7 = p1;
    p7.subjects[0].cache_key = poisoned_key;
    assert!(verify_proof_artifact_replay_only(&p7, &p_ctx).is_err());
    assert!(ProofArtifactCache::from_verified(p7, &p_ctx).is_err());

    let bad_goal = false_goal;
    let bad_d = false_d;
    let p6b = ZedProofArtifact::build(
        PROOF_KERNEL_VERSION,
        vec![(
            bad_d,
            ProofCacheKey::new(bad_d, PROOF_KERNEL_VERSION, Vec::new(), Vec::new()),
            WitnessBlock::new(
                WitnessKind::ProofKernel,
                encode_proof_term(&ProofTerm::Eval {
                    domains: Vec::new(),
                    max_points: 1,
                }),
            ),
        )],
    )?;
    assert!(
        verify_proof_artifact_replay_only(
            &p6b,
            &ReplayContext::new().with_proof_kernel_input(
                bad_d,
                ProofKernelReplayInput {
                    ctx: &law_ctx,
                    goal: &bad_goal
                },
            )
        )
        .is_err()
    );
    Ok(())
}

#[test]
fn forged_cost_cert_and_termination_cert_rejected_without_or_with_mismatched_context() -> TestRes {
    // Regression: attacker fabricates a self-consistent `O(1) @noalloc` CostCert
    // for an arbitrary victim digest without matching caller-supplied trusted context.
    let victim = Digest::from_bytes([0xAB; 32]);
    let forged_cost = CostCert {
        subject_digest: victim,
        unit_cost_required: true,
        summary: CostBoundsSummary {
            work_lb: CostExpr::constant(1),
            work_ub: CostExpr::constant(1),
            depth_ub: CostExpr::constant(1),
            alloc_bytes_ub: CostExpr::zero(),
            stack_bytes_ub: 0,
            fused: true,
            preallocated_bytes: None,
        },
        work_claim: Some(CostClaim {
            kind: CostClaimKind::AtMost,
            bound: CostExpr::constant(1),
        }),
        depth_claim: Some(CostClaim {
            kind: CostClaimKind::AtMost,
            bound: CostExpr::constant(1),
        }),
        super_linearithmic_reason: None,
        memory_contract: MemoryContract {
            noalloc: true,
            preallocated_bytes: None,
            fused: true,
            stack_bytes_limit: Some(0),
        },
    };
    let forged_art = ZedProofArtifact::build(
        PROOF_KERNEL_VERSION,
        vec![(
            victim,
            ProofCacheKey::new(victim, PROOF_KERNEL_VERSION, Vec::new(), Vec::new()),
            WitnessBlock::new(WitnessKind::CostCert, encode_cost_cert(&forged_cost)),
        )],
    )?;
    // 1. Without caller-supplied trusted `cost_cert_inputs`, MUST fail closed with MissingReplayContext.
    assert!(matches!(
        verify_proof_artifact_replay_only(
            &forged_art,
            &ReplayContext::new().with_expected_subject(victim)
        ),
        Err(zed_verify::ReplayError::MissingReplayContext {
            subject,
            kind: WitnessKind::CostCert,
        }) if subject == victim
    ));
    // 2. With trusted context pinning the real O(n) cost cert digest, forged cert MUST fail SubjectMismatch.
    let honest_cost = make_cost_cert(victim);
    let honest_ctx = ReplayContext::new()
        .with_expected_subject(victim)
        .with_cost_cert_input(victim, cost_cert_digest(&honest_cost));
    assert!(matches!(
        verify_proof_artifact_replay_only(&forged_art, &honest_ctx),
        Err(zed_verify::ReplayError::SubjectMismatch {
            subject,
            kind: WitnessKind::CostCert,
            ..
        }) if subject == victim
    ));
    // 3. Honest cert matching the caller-supplied trusted digest passes at Grade::Proved.
    let honest_art = ZedProofArtifact::build(
        PROOF_KERNEL_VERSION,
        vec![(
            victim,
            ProofCacheKey::new(victim, PROOF_KERNEL_VERSION, Vec::new(), Vec::new()),
            WitnessBlock::new(WitnessKind::CostCert, encode_cost_cert(&honest_cost)),
        )],
    )?;
    assert_eq!(
        verify_proof_artifact_replay_only(&honest_art, &honest_ctx)?.grade,
        Grade::Proved
    );

    // 4. Symmetric TerminationCert binding: fail closed without context, reject forged cert
    //    under mismatched TrustedDigest AND under live ZirModule verification!
    let term_cert = make_termination_cert();
    let term_art = ZedProofArtifact::build(
        PROOF_KERNEL_VERSION,
        vec![(
            term_cert.digest,
            ProofCacheKey::new(
                term_cert.digest,
                PROOF_KERNEL_VERSION,
                Vec::new(),
                Vec::new(),
            ),
            WitnessBlock::new(
                WitnessKind::TerminationCert,
                encode_termination_cert(&term_cert),
            ),
        )],
    )?;
    assert!(matches!(
        verify_proof_artifact_replay_only(&term_art, &ReplayContext::new()),
        Err(zed_verify::ReplayError::MissingReplayContext {
            kind: WitnessKind::TerminationCert,
            ..
        })
    ));
    let wrong_term_ctx = ReplayContext::new().with_termination_cert_input(
        term_cert.digest,
        TerminationReplayInput::TrustedDigest(flip_digest(term_cert.digest)),
    );
    assert!(matches!(
        verify_proof_artifact_replay_only(&term_art, &wrong_term_ctx),
        Err(zed_verify::ReplayError::SubjectMismatch {
            kind: WitnessKind::TerminationCert,
            ..
        })
    ));

    // Live ZIR-bound termination replay: matching ZIR (`inc`) passes, mismatched ZIR (`leaf` not in `inc`) fails!
    let (zir_mod, interner) = make_ranked_zir_module()?;
    let bad_zir_ctx =
        ReplayContext::new().with_termination_zir_input(term_cert.digest, &zir_mod, &interner);
    assert!(matches!(
        verify_proof_artifact_replay_only(&term_art, &bad_zir_ctx),
        Err(zed_verify::ReplayError::WitnessVerifyFailed {
            kind: WitnessKind::TerminationCert,
            ..
        })
    ));
    let inc_term = TerminationCert::new(TerminationSccCert {
        scc_id: 0,
        members: vec![TerminationMemberSpec {
            name: "inc".to_owned(),
            param_count: 1,
            own_frame_bytes: 32,
            has_heap_alloc: true,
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
    let inc_art = ZedProofArtifact::build(
        PROOF_KERNEL_VERSION,
        vec![(
            inc_term.digest,
            ProofCacheKey::new(
                inc_term.digest,
                PROOF_KERNEL_VERSION,
                Vec::new(),
                Vec::new(),
            ),
            WitnessBlock::new(
                WitnessKind::TerminationCert,
                encode_termination_cert(&inc_term),
            ),
        )],
    )?;
    let ok_zir_ctx =
        ReplayContext::new().with_termination_zir_input(inc_term.digest, &zir_mod, &interner);
    assert_eq!(
        verify_proof_artifact_replay_only(&inc_art, &ok_zir_ctx)?.grade,
        Grade::Proved
    );
    Ok(())
}

//! End-to-end Layer-4 bridge and 4-way differential parity tests for
//! `R7-03b/theories`:
//! 1. Algebraic `theory`/`model` conformance (`Semigroup -> Monoid -> NonCommRing
//!    -> CommRing -> Field`) with two distinct conforming providers (`ProviderA`
//!    and `ProviderB`) sharing an identical interface-pinned `CallerProofBoundary`
//!    and executing bit-identically across all 4 engines:
//!    `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!    `0` compiler symbols, `live_objects() == 0`.
//! 2. Multi-step `#chain` equational derivation verified in BOTH Layer-2
//!    `zed-check::theories::verify_chain_derivation` and Layer-3
//!    `zed-stage::decides::verify_chain_in_proof_kernel` (`zed-verify::ProofKernel`).
//! 3. Post-`mix` quiescence certification (`MixQuiescenceProof::from_staged_unit`)
//!    gating metered `@decides` reflection (`NormalizedPolyEq` and witness-producing
//!    `CommMonoidSort`), sealed into a canonical `ZedProofArtifact` (`zed.proof`),
//!    round-tripped through binary + text codecs, verified cold-cache under
//!    `--replay-only`, and reused in `O(1)` across a provider swap!

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::facet::{CheckerStageProfile, ProofGrade};
use zed_check::theories::{
    CarrierAxiomStatus, ChainDerivation, ChainLinkKind, ChainRelation, ChainStep, ModelDecl,
    ModelLawProof, ModelOpImpl, TheoryEvidenceGrade, TheoryExpr, TheoryId, TheoryPath,
    TheoryPathStep, TheoryRegistry, TheoryRewriteDir, comm_ring_theory, field_theory,
    monoid_theory, non_comm_ring_theory, semigroup_theory, verify_chain_derivation,
};
use zed_driver::{MAX_STANDALONE_AOT_BYTES, OracleConfig, verify_differential};
use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::{Interner, SymId};
use zed_span::{FileId, Span};
use zed_stage::decides::{
    DecidesError, DecidesNormalizerKind, DecidesRegistry, DecidesSpec, MixQuiescenceProof,
    ReflectRequest, SoundnessLawSpec, register_theory_laws_in_kernel, run_decides_reflection,
    verify_chain_in_proof_kernel,
};
use zed_stage::{StageLimits, compile_unit_interleaved};
use zed_types::{TypeArena, TypeId, TypeNode};
use zed_verify::{
    BinOp, Grade, LawContext, LawId, PROOF_KERNEL_VERSION, ProofArtifactCache, ProofExpr,
    ProofKernel, ProofKernelReplayInput, ProofTerm, ReflectProc, ReplayContext, WitnessBlock,
    WitnessKind, ZedProofArtifact, decode_proof_artifact, decode_proof_artifact_text,
    encode_proof_artifact, encode_proof_artifact_text, encode_proof_term, expr_digest,
    verify_proof_artifact_replay_only,
};

type TestRes = Result<(), Box<dyn Error>>;

fn tag_digest(tag: &str) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str("r7.theories.parity");
    h.write_str(tag);
    h.finish()
}

fn make_provider_model(
    reg: &TheoryRegistry,
    tid: TheoryId,
    name: SymId,
    carrier_ty: TypeId,
    carrier_name: SymId,
    impl_tag: &str,
) -> Result<ModelDecl, Box<dyn Error>> {
    let exp = reg.expanded(tid).ok_or("missing expanded theory")?;
    let sp = Span::synthetic();
    let ops = exp
        .ops
        .iter()
        .map(|o| ModelOpImpl {
            name: o.name,
            arrows: o.arrows.clone(),
            via_ufcs: false,
            impl_digest: tag_digest(&format!("{impl_tag}.op.{:?}", o.name)),
            span: sp,
        })
        .collect();
    let erased_preds = exp
        .erased_predicates
        .iter()
        .map(|p| (p.name, true, sp))
        .collect();
    let law_proofs = exp
        .laws
        .iter()
        .map(|l| ModelLawProof {
            law_name: l.name,
            grade: TheoryEvidenceGrade::Proved,
            waiver_reason: None,
            is_refuted: false,
            counterexample: None,
            witness_digest: tag_digest(&format!("{impl_tag}.law.{:?}", l.name)),
            span: sp,
        })
        .collect();
    Ok(ModelDecl {
        name,
        carrier_ty,
        carrier_name,
        carrier_axioms: vec![CarrierAxiomStatus::Valid],
        impl_digest: tag_digest(impl_tag),
        ops,
        erased_preds,
        law_proofs,
        span: sp,
    })
}

fn clean_stage_profile(name: &str) -> CheckerStageProfile {
    CheckerStageProfile {
        name: name.to_owned(),
        is_evidence: true,
        uses_fuel: false,
        has_unproved_cycle: false,
        reaches_ports: false,
        has_residual_dynamic_branch: false,
        claims_axiom: false,
        soundness_grade: ProofGrade::Proved,
        span: Span::synthetic(),
    }
}

fn reg_soundness(
    ctx: &mut LawContext,
    interner: &mut Interner,
    dec: &str,
    ev: &str,
    proc_opt: Option<ReflectProc>,
) -> Result<SoundnessLawSpec, Box<dyn Error>> {
    let decide_sym = interner.intern(dec);
    let eval_sym = interner.intern(ev);
    let f_var = interner.intern("f");
    let env_var = interner.intern("env");
    let prop = ProofExpr::implies(
        ProofExpr::call(decide_sym, vec![ProofExpr::var(f_var)]),
        ProofExpr::call(
            eval_sym,
            vec![ProofExpr::var(f_var), ProofExpr::var(env_var)],
        ),
    );
    let ax_id = ctx.register_axiom(vec![f_var, env_var], prop.clone())?;
    let law_id = if let Some(p) = proc_opt {
        ctx.bind_reflect_proc(ax_id, p)?;
        ax_id
    } else {
        let thm = ProofKernel::verify(
            ctx,
            &prop,
            &ProofTerm::Use {
                rule: ax_id,
                args: vec![ProofExpr::var(f_var), ProofExpr::var(env_var)],
            },
        )?;
        assert_eq!(thm.grade(), Grade::Proved);
        ctx.register_theorem(vec![f_var, env_var], &thm)?
    };
    Ok(SoundnessLawSpec {
        law_id,
        decide_sym,
        eval_sym,
        formula_var: f_var,
        env_var,
    })
}

#[test]
fn theories_provider_swap_4way_differential_parity_and_aot_hygiene() -> TestRes {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let sp = Span::synthetic();
    let int_ty = arena.int_ty;
    let div_zero = arena.intern(TypeNode::Atom(interner.intern("divByZero")));

    // 1. Register algebraic theory hierarchy & confirm two distinct providers share one boundary.
    let mut reg = TheoryRegistry::new();
    let sg = reg
        .register_theory(
            semigroup_theory(int_ty, &mut interner, sp),
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;
    let _mon = reg
        .register_theory(
            monoid_theory(sg, int_ty, &mut interner, sp),
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;
    let ncr = reg
        .register_theory(
            non_comm_ring_theory(int_ty, &mut interner, sp),
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;
    let cr = reg
        .register_theory(comm_ring_theory(ncr, &mut interner, sp), &arena, &interner)
        .map_err(|e| format!("{e:?}"))?;
    let _fld = reg
        .register_theory(
            field_theory(cr, int_ty, div_zero, &mut interner, sp),
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;

    let int_sym = interner.intern("int");
    let m_a = make_provider_model(
        &reg,
        cr,
        interner.intern("IntRingDirect"),
        int_ty,
        int_sym,
        "provider.direct.v1",
    )?;
    let m_b = make_provider_model(
        &reg,
        cr,
        interner.intern("IntRingReassoc"),
        int_ty,
        int_sym,
        "provider.reassoc.v2",
    )?;
    let rep_a = reg
        .check_model_conformance(cr, &m_a, &arena, &interner)
        .map_err(|e| format!("{e:?}"))?;
    let rep_b = reg
        .check_model_conformance(cr, &m_b, &arena, &interner)
        .map_err(|e| format!("{e:?}"))?;
    assert_eq!(rep_a.caller_boundary, rep_b.caller_boundary);
    assert_ne!(rep_a.model_cache_key_digest, rep_b.model_cache_key_digest);

    // 2. Run both conforming CommRing provider programs through full 4-way differential parity:
    //    `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, 0 compiler symbols,
    //    `live_objects() == 0`.
    let src_provider_a = r#"
add(a: int, b: int) -> int = a + b;
sub(a: int, b: int) -> int = a - b;
mul(a: int, b: int) -> int = a * b;
zero() -> int = 0;

ring_poly(x: int, y: int) -> int = mul(add(x, y), sub(x, y));
fold3(a: int, b: int, c: int) -> int = add(add(zero(), a), add(b, c));

main() -> (int, int) = (ring_poly(13, 5), fold3(10, 20, 12));
"#;
    let src_provider_b = r#"
add(a: int, b: int) -> int = (b + a) + 0;
sub(a: int, b: int) -> int = a - b;
mul(a: int, b: int) -> int = b * a;
zero() -> int = 0;

ring_poly(x: int, y: int) -> int = sub(mul(x, x), mul(y, y));
fold3(a: int, b: int, c: int) -> int = add(a, add(b, add(c, zero())));

main() -> (int, int) = (ring_poly(13, 5), fold3(10, 20, 12));
"#;

    let cfg = OracleConfig::default();
    let diff_a = verify_differential("r7_theories_provider_a", src_provider_a, &cfg)?;
    let diff_b = verify_differential("r7_theories_provider_b", src_provider_b, &cfg)?;
    let expected = "tuple:(int:144,int:42)";
    eprintln!(
        "r7_theories_parity: ProviderA ELF={} B, ProviderB ELF={} B (< {MAX_STANDALONE_AOT_BYTES} B)",
        diff_a.aot_size_bytes, diff_b.aot_size_bytes
    );
    assert_eq!(diff_a.kernel_canonical, expected);
    assert_eq!(diff_a.jit_pre_pe_canonical, expected);
    assert_eq!(diff_a.jit_post_pe_canonical, expected);
    assert_eq!(diff_a.aot_canonical, expected);
    assert_eq!(diff_b.kernel_canonical, expected);
    assert_eq!(diff_b.jit_pre_pe_canonical, expected);
    assert_eq!(diff_b.jit_post_pe_canonical, expected);
    assert_eq!(diff_b.aot_canonical, expected);
    assert!(diff_a.max_check_executions <= 1);
    assert!(diff_b.max_check_executions <= 1);
    assert!(
        diff_a.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "ProviderA stripped AOT ELF {} >= {MAX_STANDALONE_AOT_BYTES}",
        diff_a.aot_size_bytes
    );
    assert!(
        diff_b.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "ProviderB stripped AOT ELF {} >= {MAX_STANDALONE_AOT_BYTES}",
        diff_b.aot_size_bytes
    );
    Ok(())
}

#[test]
fn chain_and_post_mix_decides_bridge_to_replay_only_artifact_and_provider_swap() -> TestRes {
    let mut interner = Interner::new();
    let arena = TypeArena::new();
    let sp = Span::synthetic();

    // 1. Interleaved compile -> post-mix quiescence proof.
    let src = "k = 13 * 13 - 5 * 5;\nmain() -> int = k;\n";
    let staged = compile_unit_interleaved(FileId(0), src, &mut interner, StageLimits::default())?;
    let post_mix = MixQuiescenceProof::from_staged_unit(&staged)?;

    // 2. Register CommRing in Layer-2 TheoryRegistry and Layer-3 LawContext.
    let mut th_reg = TheoryRegistry::new();
    let ncr = th_reg
        .register_theory(
            non_comm_ring_theory(arena.int_ty, &mut interner, sp),
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;
    let cr = th_reg
        .register_theory(comm_ring_theory(ncr, &mut interner, sp), &arena, &interner)
        .map_err(|e| format!("{e:?}"))?;
    let cr_exp = th_reg.expanded(cr).ok_or("missing CommRing")?;

    let mut law_ctx = LawContext::new();
    let cr_laws = register_theory_laws_in_kernel(&mut law_ctx, cr_exp, false)?;
    let poly_sound = reg_soundness(
        &mut law_ctx,
        &mut interner,
        "polyDec",
        "polyEv",
        Some(ReflectProc::NormalizedPolyEq),
    )?;
    let ac_sound = reg_soundness(&mut law_ctx, &mut interner, "acDec", "acEv", None)?;
    let taut_sound = reg_soundness(
        &mut law_ctx,
        &mut interner,
        "tautDec",
        "tautEv",
        Some(ReflectProc::Tautology),
    )?;

    // 3. Verify `#chain` equational derivation in BOTH Layer-2 and Layer-3 ProofKernel!
    let (add, zero, a, b) = (
        interner.intern("add"),
        interner.intern("zero"),
        interner.intern("a"),
        interner.intern("b"),
    );
    let (va, vb) = (TheoryExpr::var(a), TheoryExpr::var(b));
    let zc = TheoryExpr::call(zero, Vec::new());
    let c0 = TheoryExpr::call(
        add,
        vec![TheoryExpr::call(add, vec![zc, va.clone()]), vb.clone()],
    );
    let c1 = TheoryExpr::call(add, vec![va.clone(), vb.clone()]);
    let c2 = TheoryExpr::call(add, vec![vb.clone(), va.clone()]);
    let deriv = ChainDerivation {
        theory: Some(cr),
        hypotheses: Vec::new(),
        claims: vec![c0, c1, c2],
        steps: vec![
            ChainStep {
                relation: ChainRelation::Eq,
                justification: ChainLinkKind::LawRewrite {
                    law_name: interner.intern("add_zero"),
                    direction: TheoryRewriteDir::LeftToRight,
                    at: TheoryPath(vec![TheoryPathStep::CallArg(0)]),
                    rewrite_rhs: false,
                    bindings: vec![(a, va.clone())],
                },
                span: sp,
            },
            ChainStep {
                relation: ChainRelation::Eq,
                justification: ChainLinkKind::LawRewrite {
                    law_name: interner.intern("add_comm"),
                    direction: TheoryRewriteDir::LeftToRight,
                    at: TheoryPath::default(),
                    rewrite_rhs: false,
                    bindings: vec![(a, va), (b, vb)],
                },
                span: sp,
            },
        ],
        span: sp,
    };
    let v2 = verify_chain_derivation(&th_reg, &FastHashMap::default(), &deriv, false, &interner)?;
    assert_eq!(v2.grade, TheoryEvidenceGrade::Proved);
    let empty_refl: FastHashMap<SymId, LawId> = FastHashMap::default();
    let thm_chain = verify_chain_in_proof_kernel(
        &law_ctx,
        &deriv,
        &cr_laws,
        &empty_refl,
        Some(taut_sound.law_id),
    )?;
    assert_eq!(thm_chain.grade(), Grade::Proved);

    // 4. Register `@decides` normalizers, run metered reflection, seal `zed.proof`, cold-cache replay!
    let mut dec_reg = DecidesRegistry::new();
    let poly_id = dec_reg.register(
        DecidesSpec {
            name: interner.intern("ringPoly"),
            theory_interface_digest: cr_exp.interface_digest,
            soundness: poly_sound,
            stage_profile: clean_stage_profile("ringPoly"),
            kind: DecidesNormalizerKind::KernelReflect(ReflectProc::NormalizedPolyEq),
            span: sp,
        },
        &law_ctx,
        &interner,
    )?;
    // Negative check: raw `Grade::Axiom` soundness law MUST be rejected for `CommMonoidSort`.
    let raw_dec = interner.intern("rawAcDec");
    let raw_ev = interner.intern("rawAcEv");
    let raw_f = interner.intern("f");
    let raw_env = interner.intern("env");
    let raw_prop = ProofExpr::implies(
        ProofExpr::call(raw_dec, vec![ProofExpr::var(raw_f)]),
        ProofExpr::call(raw_ev, vec![ProofExpr::var(raw_f), ProofExpr::var(raw_env)]),
    );
    let raw_ax_id = law_ctx.register_axiom(vec![raw_f, raw_env], raw_prop)?;
    let raw_ac_reject = dec_reg.register(
        DecidesSpec {
            name: interner.intern("ringAddAcRawAxiom"),
            theory_interface_digest: cr_exp.interface_digest,
            soundness: SoundnessLawSpec {
                law_id: raw_ax_id,
                decide_sym: raw_dec,
                eval_sym: raw_ev,
                formula_var: raw_f,
                env_var: raw_env,
            },
            stage_profile: clean_stage_profile("ringAddAcRawAxiom"),
            kind: DecidesNormalizerKind::CommMonoidSort {
                op: add,
                identity: Some(zero),
                assoc_law: cr_laws[&interner.intern("add_assoc")],
                comm_law: cr_laws[&interner.intern("add_comm")],
                left_id_law: Some(cr_laws[&interner.intern("add_zero")]),
                right_id_law: None,
                tautology_law: Some(taut_sound.law_id),
            },
            span: sp,
        },
        &law_ctx,
        &interner,
    );
    assert!(matches!(
        raw_ac_reject,
        Err(DecidesError::SoundnessLawInvalid { .. })
    ));

    let ac_id = dec_reg.register(
        DecidesSpec {
            name: interner.intern("ringAddAc"),
            theory_interface_digest: cr_exp.interface_digest,
            soundness: ac_sound,
            stage_profile: clean_stage_profile("ringAddAc"),
            kind: DecidesNormalizerKind::CommMonoidSort {
                op: add,
                identity: Some(zero),
                assoc_law: cr_laws[&interner.intern("add_assoc")],
                comm_law: cr_laws[&interner.intern("add_comm")],
                left_id_law: Some(cr_laws[&interner.intern("add_zero")]),
                right_id_law: None,
                tautology_law: Some(taut_sound.law_id),
            },
            span: sp,
        },
        &law_ctx,
        &interner,
    )?;

    let (x, y) = (interner.intern("x"), interner.intern("y"));
    let poly_goal = ProofExpr::eq(
        ProofExpr::binary(
            BinOp::Mul,
            ProofExpr::binary(BinOp::Add, ProofExpr::var(x), ProofExpr::var(y)),
            ProofExpr::binary(BinOp::Sub, ProofExpr::var(x), ProofExpr::var(y)),
        ),
        ProofExpr::binary(
            BinOp::Sub,
            ProofExpr::binary(BinOp::Mul, ProofExpr::var(x), ProofExpr::var(x)),
            ProofExpr::binary(BinOp::Mul, ProofExpr::var(y), ProofExpr::var(y)),
        ),
    );
    let ac_goal = ProofExpr::eq(
        ProofExpr::call(
            add,
            vec![
                ProofExpr::call(
                    add,
                    vec![ProofExpr::call(zero, Vec::new()), ProofExpr::var(x)],
                ),
                ProofExpr::var(y),
            ],
        ),
        ProofExpr::call(add, vec![ProofExpr::var(y), ProofExpr::var(x)]),
    );
    let v_poly_a = run_decides_reflection(
        &dec_reg,
        &post_mix,
        &law_ctx,
        &ReflectRequest {
            normalizer: poly_id,
            expected_theory_digest: cr_exp.interface_digest,
            goal: &poly_goal,
            reified_formula: &poly_goal,
            declared_formula_digest: expr_digest(&poly_goal),
            provider_impl_digest: tag_digest("provider.direct.v1"),
        },
        &interner,
        StageLimits::default(),
    )?;
    let v_poly_b = run_decides_reflection(
        &dec_reg,
        &post_mix,
        &law_ctx,
        &ReflectRequest {
            normalizer: poly_id,
            expected_theory_digest: cr_exp.interface_digest,
            goal: &poly_goal,
            reified_formula: &poly_goal,
            declared_formula_digest: expr_digest(&poly_goal),
            provider_impl_digest: tag_digest("provider.reassoc.v2"),
        },
        &interner,
        StageLimits::default(),
    )?;
    let v_ac = run_decides_reflection(
        &dec_reg,
        &post_mix,
        &law_ctx,
        &ReflectRequest {
            normalizer: ac_id,
            expected_theory_digest: cr_exp.interface_digest,
            goal: &ac_goal,
            reified_formula: &ac_goal,
            declared_formula_digest: expr_digest(&ac_goal),
            provider_impl_digest: tag_digest("provider.direct.v1"),
        },
        &interner,
        StageLimits::default(),
    )?;
    assert_eq!(v_poly_a.cache_key, v_poly_b.cache_key);
    assert_eq!(v_ac.grade, Grade::Proved);

    let poly_term = v_poly_a.proof_term.as_ref().ok_or("missing poly proof")?;
    let ac_term = v_ac.proof_term.as_ref().ok_or("missing ac proof")?;
    let art = ZedProofArtifact::build(
        PROOF_KERNEL_VERSION,
        vec![
            (
                expr_digest(&poly_goal),
                v_poly_a.cache_key.clone(),
                WitnessBlock::new(WitnessKind::ProofKernel, encode_proof_term(poly_term)),
            ),
            (
                expr_digest(&ac_goal),
                v_ac.cache_key.clone(),
                WitnessBlock::new(WitnessKind::ProofKernel, encode_proof_term(ac_term)),
            ),
        ],
    )?;
    // Round-trip binary & text codecs, verify cold-cache `--replay-only`, check O(1) provider-swap hit!
    let art_bin = decode_proof_artifact(&encode_proof_artifact(&art))?;
    let art_txt = decode_proof_artifact_text(&encode_proof_artifact_text(&art_bin))?;
    assert_eq!(art, art_txt);
    let rctx = ReplayContext::new()
        .with_proof_kernel_input(
            expr_digest(&poly_goal),
            ProofKernelReplayInput {
                ctx: &law_ctx,
                goal: &poly_goal,
            },
        )
        .with_proof_kernel_input(
            expr_digest(&ac_goal),
            ProofKernelReplayInput {
                ctx: &law_ctx,
                goal: &ac_goal,
            },
        );
    let replay = verify_proof_artifact_replay_only(&art_txt, &rctx)?;
    assert_eq!(replay.verified_subjects.len(), 2);
    let (cache, _) = ProofArtifactCache::from_verified(art_txt, &rctx)?;
    assert!(
        cache
            .lookup_by_key_digest(v_poly_b.cache_key.key_digest())
            .is_some()
    );
    Ok(())
}

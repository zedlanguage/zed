//! Unit and integration tests for `zed_stage::decides` (`R7-03b/theories`):
//! strict post-`mix` quiescence ordering, `CompileDag` cycle refusal, checker-
//! stage extension rules, proof-grade `decide(f).implies(eval(f, env))`
//! soundness checks, metered `StageLimits(W, M)` reflection execution,
//! `ProofKernel` `#chain` lowering & verification, and interface-pinned
//! `ProofArtifactCache` provider-swap reuse.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::facet::{CheckerStageProfile, ProofGrade};
use zed_check::theories::{
    ChainDerivation, ChainLinkKind, ChainRelation, ChainStep, TheoryExpr, TheoryPath,
    TheoryPathStep, TheoryRegistry, TheoryRewriteDir, TheoryUnOp, TheoryVal, comm_ring_theory,
    field_theory, monoid_theory, non_comm_ring_theory, semigroup_theory,
};
use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::{Interner, SymId};
use zed_kernel::{Term, TermArena, Value};
use zed_num::Int;
use zed_span::{FileId, Span};
use zed_stage::decides::{
    DecidesError, DecidesId, DecidesNormalizerKind, DecidesRegistry, DecidesSpec,
    MixQuiescenceProof, ReflectRequest, SoundnessLawSpec, lower_theory_expr, lower_theory_val,
    register_theory_laws_in_kernel, run_decides_reflection, verify_chain_in_proof_kernel,
    verify_decides_dag_ordering,
};
use zed_stage::{
    BtaConfig, BtaSeeds, CompileDag, CompileNodeKind, EdgeKind, NodeStatus, StageLimits,
    analyze_bta, compile_unit_interleaved,
};
use zed_types::{TypeArena, TypeNode};
use zed_verify::{
    BinOp, Grade, LawContext, LawId, PROOF_KERNEL_VERSION, ProofArtifactCache, ProofExpr,
    ProofKernel, ProofKernelReplayInput, ProofTerm, ReflectProc, ReplayContext, WitnessBlock,
    WitnessKind, ZedProofArtifact, encode_proof_term, expr_digest,
};
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, ZirType};

type TestRes = Result<(), Box<dyn Error>>;

fn fake_digest(tag: &str) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(tag);
    h.finish()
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

fn register_soundness_axiom(
    ctx: &mut LawContext,
    interner: &mut Interner,
    decide_name: &str,
    eval_name: &str,
    bind_proc: Option<ReflectProc>,
) -> Result<SoundnessLawSpec, Box<dyn Error>> {
    let decide_sym = interner.intern(decide_name);
    let eval_sym = interner.intern(eval_name);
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
    let law_id = if let Some(proc) = bind_proc {
        ctx.bind_reflect_proc(ax_id, proc)?;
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

fn build_post_mix_proof(interner: &mut Interner) -> Result<MixQuiescenceProof, Box<dyn Error>> {
    let src = "c = 2 + 3;\nmain() = c + 1;\n";
    let staged = compile_unit_interleaved(FileId(0), src, interner, StageLimits::default())?;
    Ok(MixQuiescenceProof::from_staged_unit(&staged)?)
}

#[test]
fn post_mix_quiescence_and_dag_ordering_fail_closed() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();

    // 1. Valid quiescence from completed `StagedUnit`.
    let q_staged = build_post_mix_proof(&mut interner)?;
    assert!(q_staged.residual_digest().is_some());

    // 2. BTA + CompileDag quiescence check rejects pending PE and accepts settled PE.
    let mut mb = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let (_, rid, _) = mb.begin_function(
        interner.intern("f"),
        &[ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, c) = mb.emit_const(rid, ConstVal::Int(Int::from(7)), int_f, sp)?;
    mb.set_region_results(rid, &[c])?;
    let zmod = mb.finish();
    let bta = analyze_bta(&zmod, &BtaSeeds::default(), &interner, BtaConfig::default())?;

    let mut dag = CompileDag::new();
    let pe = dag.add_node(
        CompileNodeKind::EvalPe {
            expr: zed_syntax::ast::ExprId(0),
            def: None,
            key_hash: fake_digest("pe.0"),
        },
        "mix_pe",
        sp,
    );
    let dec = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: zed_syntax::ast::DeclId(0),
            def: None,
        },
        "decides_node",
        sp,
    );
    dag.add_edge(pe, dec, EdgeKind::PeOutcome);

    // Unsettled PE node fails closed!
    let err_pend = MixQuiescenceProof::from_bta_and_dag(
        &dag,
        &bta,
        &[NodeStatus::InReadyPe, NodeStatus::Pending],
    );
    assert!(matches!(
        err_pend,
        Err(DecidesError::MixNotQuiescent {
            pending_pe_nodes: 1,
            ..
        })
    ));

    // Wrong status vector length fails closed!
    assert!(matches!(
        MixQuiescenceProof::from_bta_and_dag(&dag, &bta, &[NodeStatus::FinalDynamic]),
        Err(DecidesError::MixNotQuiescent { .. })
    ));

    // Settled PE node succeeds!
    let q_bta = MixQuiescenceProof::from_bta_and_dag(
        &dag,
        &bta,
        &[
            NodeStatus::FinalStatic(ConstVal::Int(Int::from(7))),
            NodeStatus::FinalDynamic,
        ],
    )?;
    assert_eq!(q_bta.settled_pe_nodes(), 1);
    assert_eq!(q_bta.residual_digest(), Some(bta.digest()));

    // Valid DAG order `mix -> decides` accepted.
    verify_decides_dag_ordering(&dag, &[pe], &[dec])?;

    // Inverted/cyclic edge `decides -> mix` rejected with `CycleWithMix`!
    dag.add_edge(dec, pe, EdgeKind::HardDep);
    let cyc_err = verify_decides_dag_ordering(&dag, &[pe], &[dec]);
    assert!(matches!(cyc_err, Err(DecidesError::CycleWithMix { .. })));

    // Unordered independent node at equal topo rank rejected with `MixNotQuiescent`.
    let mut flat = CompileDag::new();
    let m0 = flat.add_node(
        CompileNodeKind::EvalPe {
            expr: zed_syntax::ast::ExprId(0),
            def: None,
            key_hash: fake_digest("m0"),
        },
        "m0",
        sp,
    );
    let d0 = flat.add_node(
        CompileNodeKind::CheckDecl {
            decl: zed_syntax::ast::DeclId(0),
            def: None,
        },
        "d0",
        sp,
    );
    assert!(matches!(
        verify_decides_dag_ordering(&flat, &[m0], &[d0]),
        Err(DecidesError::MixNotQuiescent { .. })
    ));
    // Orphan unsynchronized `mix` node rejected even when another `mix` feeds `@decides`.
    let m1 = flat.add_node(
        CompileNodeKind::EvalPe {
            expr: zed_syntax::ast::ExprId(1),
            def: None,
            key_hash: fake_digest("m1"),
        },
        "m1",
        sp,
    );
    flat.add_edge(m0, d0, EdgeKind::PeOutcome);
    assert!(matches!(
        verify_decides_dag_ordering(&flat, &[m0, m1], &[d0]),
        Err(DecidesError::MixNotQuiescent {
            pending_pe_nodes: 1,
            ..
        })
    ));
    Ok(())
}

#[test]
fn decides_registration_enforces_soundness_law_shape_and_proof_grade() -> TestRes {
    let mut interner = Interner::new();
    let mut law_ctx = LawContext::new();
    let mut reg = DecidesRegistry::new();
    let th_dig = fake_digest("theory.CommRing");
    let sp = Span::synthetic();

    // 1. Checked (below proof grade) soundness law is REJECTED!
    let decide_sym = interner.intern("polyDecide");
    let eval_sym = interner.intern("polyEval");
    let f_var = interner.intern("f");
    let env_var = interner.intern("env");
    let sound_prop = ProofExpr::implies(
        ProofExpr::call(decide_sym, vec![ProofExpr::var(f_var)]),
        ProofExpr::call(
            eval_sym,
            vec![ProofExpr::var(f_var), ProofExpr::var(env_var)],
        ),
    );
    let weak_law = law_ctx.register_checked_law(vec![f_var, env_var], sound_prop.clone())?;
    let spec_weak = DecidesSpec {
        name: interner.intern("weakPoly"),
        theory_interface_digest: th_dig,
        soundness: SoundnessLawSpec {
            law_id: weak_law,
            decide_sym,
            eval_sym,
            formula_var: f_var,
            env_var,
        },
        stage_profile: clean_stage_profile("weakPoly"),
        kind: DecidesNormalizerKind::KernelReflect(ReflectProc::NormalizedPolyEq),
        span: sp,
    };
    assert!(matches!(
        reg.register(spec_weak, &law_ctx, &interner),
        Err(DecidesError::SoundnessLawInvalid { .. })
    ));

    // 2. Wrong syntactic shape (not `decide(f).implies(eval(f, env))`) is REJECTED!
    let bad_shape_law = law_ctx.register_axiom(vec![f_var, env_var], ProofExpr::bool_lit(true))?;
    let spec_bad = DecidesSpec {
        name: interner.intern("badShape"),
        theory_interface_digest: th_dig,
        soundness: SoundnessLawSpec {
            law_id: bad_shape_law,
            decide_sym,
            eval_sym,
            formula_var: f_var,
            env_var,
        },
        stage_profile: clean_stage_profile("badShape"),
        kind: DecidesNormalizerKind::KernelReflect(ReflectProc::Tautology),
        span: sp,
    };
    assert!(matches!(
        reg.register(spec_bad, &law_ctx, &interner),
        Err(DecidesError::SoundnessLawInvalid { .. })
    ));

    // 3. Checker-stage extension violations (`@fuel`, ports, `Axiom` claim) REJECTED!
    let sound = register_soundness_axiom(
        &mut law_ctx,
        &mut interner,
        "ringDecide",
        "ringEval",
        Some(ReflectProc::NormalizedPolyEq),
    )?;
    let mut bad_prof = clean_stage_profile("fuelDecide");
    bad_prof.uses_fuel = true;
    bad_prof.reaches_ports = true;
    bad_prof.claims_axiom = true;
    let spec_prof = DecidesSpec {
        name: interner.intern("fuelDecide"),
        theory_interface_digest: th_dig,
        soundness: sound,
        stage_profile: bad_prof,
        kind: DecidesNormalizerKind::KernelReflect(ReflectProc::NormalizedPolyEq),
        span: sp,
    };
    assert!(matches!(
        reg.register(spec_prof, &law_ctx, &interner),
        Err(DecidesError::StageProfileRejected { diagnostics, .. }) if diagnostics.len() == 3
    ));

    // 4. Valid registration succeeds and duplicate name fails closed!
    let good_name = interner.intern("ringPoly");
    let spec_good = DecidesSpec {
        name: good_name,
        theory_interface_digest: th_dig,
        soundness: sound,
        stage_profile: clean_stage_profile("ringPoly"),
        kind: DecidesNormalizerKind::KernelReflect(ReflectProc::NormalizedPolyEq),
        span: sp,
    };
    let id = reg.register(spec_good.clone(), &law_ctx, &interner)?;
    assert_eq!(reg.len(), 1);
    assert!(!reg.is_empty());
    assert_eq!(reg.lookup_by_name(good_name), Some(id));
    assert_eq!(reg.for_theory(th_dig), &[id]);
    assert!(matches!(
        reg.register(spec_good, &law_ctx, &interner),
        Err(DecidesError::DuplicateNormalizer { .. })
    ));
    Ok(())
}

#[test]
fn reflect_poly_monoid_comm_monoid_kernel_term_and_provider_swap_cache_reuse() -> TestRes {
    let mut interner = Interner::new();
    let arena = TypeArena::new();
    let sp = Span::synthetic();
    let post_mix = build_post_mix_proof(&mut interner)?;

    // Build Semigroup -> Monoid -> NonCommRing -> CommRing theories.
    let mut th_reg = TheoryRegistry::new();
    let sg = th_reg
        .register_theory(
            semigroup_theory(arena.int_ty, &mut interner, sp),
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;
    let mon = th_reg
        .register_theory(
            monoid_theory(sg, arena.int_ty, &mut interner, sp),
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;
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

    let mon_exp = th_reg.expanded(mon).ok_or("missing Monoid")?.clone();
    let cr_exp = th_reg.expanded(cr).ok_or("missing CommRing")?.clone();

    let mut law_ctx = LawContext::new();
    let mon_law_ids = register_theory_laws_in_kernel(&mut law_ctx, &mon_exp, false)?;
    let cr_law_ids = register_theory_laws_in_kernel(&mut law_ctx, &cr_exp, false)?;

    let poly_sound = register_soundness_axiom(
        &mut law_ctx,
        &mut interner,
        "polyDecide",
        "polyEval",
        Some(ReflectProc::NormalizedPolyEq),
    )?;
    let taut_sound = register_soundness_axiom(
        &mut law_ctx,
        &mut interner,
        "tautDecide",
        "tautEval",
        Some(ReflectProc::Tautology),
    )?;
    let mon_sound =
        register_soundness_axiom(&mut law_ctx, &mut interner, "monDecide", "monEval", None)?;
    let ac_sound =
        register_soundness_axiom(&mut law_ctx, &mut interner, "acDecide", "acEval", None)?;
    let kt_sound =
        register_soundness_axiom(&mut law_ctx, &mut interner, "kernelTrue", "ktEval", None)?;

    let mut dec_reg = DecidesRegistry::new();
    let poly_id = dec_reg.register(
        DecidesSpec {
            name: interner.intern("ringPolyNorm"),
            theory_interface_digest: cr_exp.interface_digest,
            soundness: poly_sound,
            stage_profile: clean_stage_profile("ringPolyNorm"),
            kind: DecidesNormalizerKind::KernelReflect(ReflectProc::NormalizedPolyEq),
            span: sp,
        },
        &law_ctx,
        &interner,
    )?;

    let mon_id = dec_reg.register(
        DecidesSpec {
            name: interner.intern("monoidNorm"),
            theory_interface_digest: mon_exp.interface_digest,
            soundness: mon_sound,
            stage_profile: clean_stage_profile("monoidNorm"),
            kind: DecidesNormalizerKind::MonoidFlatten {
                op: interner.intern("combine"),
                identity: Some(interner.intern("empty")),
                assoc_law: mon_law_ids[&interner.intern("combine_assoc")],
                left_id_law: Some(mon_law_ids[&interner.intern("left_identity")]),
                right_id_law: Some(mon_law_ids[&interner.intern("right_identity")]),
                tautology_law: Some(taut_sound.law_id),
            },
            span: sp,
        },
        &law_ctx,
        &interner,
    )?;

    let ac_id = dec_reg.register(
        DecidesSpec {
            name: interner.intern("commAddNorm"),
            theory_interface_digest: cr_exp.interface_digest,
            soundness: ac_sound,
            stage_profile: clean_stage_profile("commAddNorm"),
            kind: DecidesNormalizerKind::CommMonoidSort {
                op: interner.intern("add"),
                identity: Some(interner.intern("zero")),
                assoc_law: cr_law_ids[&interner.intern("add_assoc")],
                comm_law: cr_law_ids[&interner.intern("add_comm")],
                left_id_law: Some(cr_law_ids[&interner.intern("add_zero")]),
                right_id_law: None,
                tautology_law: Some(taut_sound.law_id),
            },
            span: sp,
        },
        &law_ctx,
        &interner,
    )?;

    // 1. KernelReflect(NormalizedPolyEq): `(x + y) * (x - y) == x * x - y * y`
    let x = interner.intern("x");
    let y = interner.intern("y");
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
    let poly_dig = expr_digest(&poly_goal);
    let v_prov_a = run_decides_reflection(
        &dec_reg,
        &post_mix,
        &law_ctx,
        &ReflectRequest {
            normalizer: poly_id,
            expected_theory_digest: cr_exp.interface_digest,
            goal: &poly_goal,
            reified_formula: &poly_goal,
            declared_formula_digest: poly_dig,
            provider_impl_digest: fake_digest("provider.LinearRing"),
        },
        &interner,
        StageLimits::default(),
    )?;
    let v_prov_b = run_decides_reflection(
        &dec_reg,
        &post_mix,
        &law_ctx,
        &ReflectRequest {
            normalizer: poly_id,
            expected_theory_digest: cr_exp.interface_digest,
            goal: &poly_goal,
            reified_formula: &poly_goal,
            declared_formula_digest: poly_dig,
            provider_impl_digest: fake_digest("provider.PamRing"),
        },
        &interner,
        StageLimits::default(),
    )?;
    assert_eq!(v_prov_a.grade, Grade::Proved);
    assert!(v_prov_a.sealed_theorem.is_some());
    assert_eq!(v_prov_a.cache_key, v_prov_b.cache_key);
    assert_eq!(
        v_prov_a.cache_key.key_digest(),
        v_prov_b.cache_key.key_digest()
    );

    // Seal into `zed.proof` + `ProofArtifactCache` and verify O(1) hit across provider swap!
    let p_term = v_prov_a.proof_term.as_ref().ok_or("missing proof_term")?;
    let block = WitnessBlock::new(WitnessKind::ProofKernel, encode_proof_term(p_term));
    let artifact = ZedProofArtifact::build(
        PROOF_KERNEL_VERSION,
        vec![(poly_dig, v_prov_a.cache_key.clone(), block)],
    )?;
    let rctx = ReplayContext::new().with_proof_kernel_input(
        poly_dig,
        ProofKernelReplayInput {
            ctx: &law_ctx,
            goal: &poly_goal,
        },
    );
    let (cache, report) = ProofArtifactCache::from_verified(artifact, &rctx)?;
    assert_eq!(report.grade, Grade::Proved);
    assert!(cache.lookup_key(&v_prov_b.cache_key).is_some());

    // 2. Witness-producing `MonoidFlatten` normalizer verified inside `ProofKernel`!
    let combine = interner.intern("combine");
    let empty = interner.intern("empty");
    let (a, b, c) = (
        interner.intern("a"),
        interner.intern("b"),
        interner.intern("c"),
    );
    let mon_goal = ProofExpr::eq(
        ProofExpr::call(
            combine,
            vec![
                ProofExpr::call(
                    combine,
                    vec![
                        ProofExpr::call(
                            combine,
                            vec![ProofExpr::call(empty, Vec::new()), ProofExpr::var(a)],
                        ),
                        ProofExpr::var(b),
                    ],
                ),
                ProofExpr::var(c),
            ],
        ),
        ProofExpr::call(
            combine,
            vec![
                ProofExpr::var(a),
                ProofExpr::call(
                    combine,
                    vec![
                        ProofExpr::var(b),
                        ProofExpr::call(
                            combine,
                            vec![ProofExpr::var(c), ProofExpr::call(empty, Vec::new())],
                        ),
                    ],
                ),
            ],
        ),
    );
    let mon_verdict = run_decides_reflection(
        &dec_reg,
        &post_mix,
        &law_ctx,
        &ReflectRequest {
            normalizer: mon_id,
            expected_theory_digest: mon_exp.interface_digest,
            goal: &mon_goal,
            reified_formula: &mon_goal,
            declared_formula_digest: expr_digest(&mon_goal),
            provider_impl_digest: fake_digest("provider.Monoid"),
        },
        &interner,
        StageLimits::default(),
    )?;
    assert_eq!(mon_verdict.grade, Grade::Proved);
    assert!(mon_verdict.sealed_theorem.is_some());

    // Zero-step identical goal via tautology/identity witness
    let eq_same = ProofExpr::eq(ProofExpr::var(a), ProofExpr::var(a));
    let same_v = run_decides_reflection(
        &dec_reg,
        &post_mix,
        &law_ctx,
        &ReflectRequest {
            normalizer: mon_id,
            expected_theory_digest: mon_exp.interface_digest,
            goal: &eq_same,
            reified_formula: &eq_same,
            declared_formula_digest: expr_digest(&eq_same),
            provider_impl_digest: fake_digest("provider.Monoid"),
        },
        &interner,
        StageLimits::default(),
    )?;
    assert!(same_v.sealed_theorem.is_some());

    // 3. Witness-producing `CommMonoidSort` normalizer verified inside `ProofKernel`!
    let add = interner.intern("add");
    let zero = interner.intern("zero");
    let ac_goal_l = ProofExpr::eq(
        ProofExpr::call(
            add,
            vec![
                ProofExpr::call(
                    add,
                    vec![ProofExpr::call(zero, Vec::new()), ProofExpr::var(c)],
                ),
                ProofExpr::call(add, vec![ProofExpr::var(a), ProofExpr::var(b)]),
            ],
        ),
        ProofExpr::call(
            add,
            vec![
                ProofExpr::var(b),
                ProofExpr::call(add, vec![ProofExpr::var(c), ProofExpr::var(a)]),
            ],
        ),
    );
    let ac_verdict = run_decides_reflection(
        &dec_reg,
        &post_mix,
        &law_ctx,
        &ReflectRequest {
            normalizer: ac_id,
            expected_theory_digest: cr_exp.interface_digest,
            goal: &ac_goal_l,
            reified_formula: &ac_goal_l,
            declared_formula_digest: expr_digest(&ac_goal_l),
            provider_impl_digest: fake_digest("provider.CommRing"),
        },
        &interner,
        StageLimits::default(),
    )?;
    assert_eq!(ac_verdict.grade, Grade::Proved);
    assert!(ac_verdict.sealed_theorem.is_some());

    // 4. Metered `StagedKernelTerm` pure `zed-kernel` normalizer + budget enforcement!
    let mut k_arena = TermArena::new();
    let in_var = interner.intern("formula");
    let true_root = k_arena.alloc(Term::Lit(Value::Bool(true)));
    let kt_kind =
        DecidesNormalizerKind::staged_kernel_term(k_arena, true_root, in_var, &mut interner);
    let kt_id = dec_reg.register(
        DecidesSpec {
            name: interner.intern("kernelTrue"),
            theory_interface_digest: cr_exp.interface_digest,
            soundness: kt_sound,
            stage_profile: clean_stage_profile("kernelTrue"),
            kind: kt_kind,
            span: sp,
        },
        &law_ctx,
        &interner,
    )?;
    let kt_v = run_decides_reflection(
        &dec_reg,
        &post_mix,
        &law_ctx,
        &ReflectRequest {
            normalizer: kt_id,
            expected_theory_digest: cr_exp.interface_digest,
            goal: &poly_goal,
            reified_formula: &poly_goal,
            declared_formula_digest: poly_dig,
            provider_impl_digest: fake_digest("provider.A"),
        },
        &interner,
        StageLimits::default(),
    )?;
    assert_eq!(kt_v.grade, Grade::Checked);
    assert!(kt_v.sealed_theorem.is_none());

    // 5. Negative controls: tight W, tight M, tampered digest, theory mismatch, unknown id, false eq.
    let run_req = |normalizer, th_dig, goal: &ProofExpr, dig, limits| {
        run_decides_reflection(
            &dec_reg,
            &post_mix,
            &law_ctx,
            &ReflectRequest {
                normalizer,
                expected_theory_digest: th_dig,
                goal,
                reified_formula: goal,
                declared_formula_digest: dig,
                provider_impl_digest: fake_digest("p"),
            },
            &interner,
            limits,
        )
    };
    let mon_d = mon_exp.interface_digest;
    let cr_d = cr_exp.interface_digest;
    let mon_g_d = expr_digest(&mon_goal);
    assert!(matches!(
        run_req(
            mon_id,
            mon_d,
            &mon_goal,
            mon_g_d,
            StageLimits {
                work_limit: 2,
                mem_limit_bytes: 1_000_000
            }
        ),
        Err(DecidesError::WorkLimitExceeded { .. })
    ));
    assert!(matches!(
        run_req(
            mon_id,
            mon_d,
            &mon_goal,
            mon_g_d,
            StageLimits {
                work_limit: 100_000,
                mem_limit_bytes: 32
            }
        ),
        Err(DecidesError::MemoryLimitExceeded { .. })
    ));
    assert!(matches!(
        run_req(
            poly_id,
            cr_d,
            &poly_goal,
            fake_digest("tampered"),
            StageLimits::default()
        ),
        Err(DecidesError::ReificationMismatch { .. })
    ));
    assert!(matches!(
        run_req(
            poly_id,
            fake_digest("wrong.theory"),
            &poly_goal,
            poly_dig,
            StageLimits::default()
        ),
        Err(DecidesError::TheoryMismatch { .. })
    ));
    assert!(matches!(
        run_req(
            DecidesId(999),
            cr_d,
            &poly_goal,
            poly_dig,
            StageLimits::default()
        ),
        Err(DecidesError::UnknownNormalizer { .. })
    ));
    let bad_eq = ProofExpr::eq(ProofExpr::var(a), ProofExpr::var(b));
    assert!(matches!(
        run_req(
            mon_id,
            mon_d,
            &bad_eq,
            expr_digest(&bad_eq),
            StageLimits::default()
        ),
        Err(DecidesError::NormalizerRefuted { .. })
    ));
    // Zero-step identical goal & non-equality goal on monoid normalizer.
    let id_goal = ProofExpr::eq(ProofExpr::var(a), ProofExpr::var(a));
    assert_eq!(
        run_req(
            mon_id,
            mon_d,
            &id_goal,
            expr_digest(&id_goal),
            StageLimits::default()
        )?
        .grade,
        Grade::Proved
    );
    let non_eq = ProofExpr::binary(BinOp::Lt, ProofExpr::var(a), ProofExpr::var(b));
    assert!(matches!(
        run_req(
            mon_id,
            mon_d,
            &non_eq,
            expr_digest(&non_eq),
            StageLimits::default()
        ),
        Err(DecidesError::NormalizerRefuted { .. })
    ));
    // Rich formula encoding through StagedKernelTerm hits all `ProofExpr`/`ProofVal` encoders.
    let rich_f = ProofExpr::If {
        cond: Box::new(ProofExpr::Val(zed_verify::ProofVal::Tuple(vec![
            zed_verify::ProofVal::Bool(true),
            zed_verify::ProofVal::Int(Int::from(5)),
            zed_verify::ProofVal::Atom(a),
        ]))),
        then_branch: Box::new(ProofExpr::Tuple(vec![ProofExpr::Let {
            name: b,
            value: Box::new(ProofExpr::unary(zed_verify::UnOp::Neg, ProofExpr::var(a))),
            body: Box::new(ProofExpr::call(combine, vec![ProofExpr::var(b)])),
        }])),
        else_branch: Box::new(ProofExpr::var(a)),
    };
    assert_eq!(
        run_req(
            kt_id,
            cr_d,
            &rich_f,
            expr_digest(&rich_f),
            StageLimits::default()
        )?
        .grade,
        Grade::Checked
    );
    Ok(())
}

#[test]
fn chain_bridge_verifies_field_derivation_in_proof_kernel_and_rejects_tampering() -> TestRes {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let sp = Span::synthetic();
    let rat_ty = arena.rat_ty;
    let div_zero = arena.intern(TypeNode::Atom(interner.intern("divByZero")));

    let mut reg = TheoryRegistry::new();
    let ncr = reg
        .register_theory(
            non_comm_ring_theory(rat_ty, &mut interner, sp),
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;
    let cr = reg
        .register_theory(comm_ring_theory(ncr, &mut interner, sp), &arena, &interner)
        .map_err(|e| format!("{e:?}"))?;
    let fld = reg
        .register_theory(
            field_theory(cr, rat_ty, div_zero, &mut interner, sp),
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;
    let fld_exp = reg.expanded(fld).ok_or("missing Field")?;

    let mut law_ctx = LawContext::new();
    let law_ids = register_theory_laws_in_kernel(&mut law_ctx, fld_exp, false)?;
    let taut_sound = register_soundness_axiom(
        &mut law_ctx,
        &mut interner,
        "tautDec",
        "tautEv",
        Some(ReflectProc::Tautology),
    )?;

    // Under hypothesis `a != zero()`, prove `mul(one(), mul(a, inv(a))) == one()` via `#chain`!
    let (a, mul, inv, one, zero) = (
        interner.intern("a"),
        interner.intern("mul"),
        interner.intern("inv"),
        interner.intern("one"),
        interner.intern("zero"),
    );
    let va = TheoryExpr::var(a);
    let one_c = TheoryExpr::call(one, Vec::new());
    let zero_c = TheoryExpr::call(zero, Vec::new());
    let a_inv_a = TheoryExpr::call(
        mul,
        vec![va.clone(), TheoryExpr::call(inv, vec![va.clone()])],
    );
    let c0 = TheoryExpr::call(mul, vec![one_c.clone(), a_inv_a.clone()]);
    let c1 = a_inv_a.clone();
    let c2 = one_c.clone();

    let deriv = ChainDerivation {
        theory: Some(fld),
        hypotheses: vec![TheoryExpr::ne(va.clone(), zero_c)],
        claims: vec![c0, c1, c2],
        steps: vec![
            ChainStep {
                relation: ChainRelation::Eq,
                justification: ChainLinkKind::LawRewrite {
                    law_name: interner.intern("mul_one"),
                    direction: TheoryRewriteDir::LeftToRight,
                    at: TheoryPath::default(),
                    rewrite_rhs: false,
                    bindings: vec![(a, a_inv_a)],
                },
                span: sp,
            },
            ChainStep {
                relation: ChainRelation::Eq,
                justification: ChainLinkKind::LawUse {
                    law_name: interner.intern("mul_inv"),
                    args: vec![va],
                },
                span: sp,
            },
        ],
        span: sp,
    };

    let empty_refl: FastHashMap<SymId, LawId> = FastHashMap::default();
    let thm = verify_chain_in_proof_kernel(
        &law_ctx,
        &deriv,
        &law_ids,
        &empty_refl,
        Some(taut_sound.law_id),
    )?;
    assert_eq!(thm.grade(), Grade::Proved);

    // Dropping the hypothesis `a != zero()` MUST cause `ProofKernel::verify` to fail closed!
    let mut no_hyp = deriv.clone();
    no_hyp.hypotheses.clear();
    let err_no_hyp = verify_chain_in_proof_kernel(
        &law_ctx,
        &no_hyp,
        &law_ids,
        &empty_refl,
        Some(taut_sound.law_id),
    );
    assert!(matches!(err_no_hyp, Err(DecidesError::KernelProof(_))));

    // Deep iterative lowering stress test (2,000 depth).
    let mut deep_e = TheoryExpr::var(a);
    let mut deep_v = TheoryVal::Int(Int::from(42));
    for _ in 0..2_000 {
        deep_e = TheoryExpr::unary(TheoryUnOp::Neg, deep_e);
        deep_v = TheoryVal::Tuple(vec![deep_v]);
    }
    let lowered_e = lower_theory_expr(&deep_e);
    let lowered_v = lower_theory_val(&deep_v);
    assert_ne!(expr_digest(&lowered_e), Digest::ZERO);
    assert_eq!(lowered_v, lower_theory_val(&deep_v));
    let all_steps = TheoryPath(vec![
        TheoryPathStep::UnaryArg,
        TheoryPathStep::BinaryLhs,
        TheoryPathStep::BinaryRhs,
        TheoryPathStep::IfCond,
        TheoryPathStep::IfThen,
        TheoryPathStep::IfElse,
        TheoryPathStep::TupleElem(0),
        TheoryPathStep::CallArg(0),
        TheoryPathStep::LetValue,
        TheoryPathStep::LetBody,
    ]);
    assert_eq!(
        zed_stage::decides::lower_theory_path(&all_steps).0.len(),
        10
    );
    assert_eq!(
        zed_stage::decides::lower_rewrite_dir(TheoryRewriteDir::RightToLeft),
        zed_verify::RewriteDir::RightToLeft
    );
    Ok(())
}

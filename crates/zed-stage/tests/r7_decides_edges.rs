//! Exhaustive edge-case and branch-coverage tests for `zed_stage::decides`
//! (`R7-03b/theories`): exercises every lowering arm, kernel-exec failure mode,
//! monoid zero-step proof branch, DAG reachability path, and registration error.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::facet::{CheckerStageProfile, ProofGrade};
use zed_check::theories::{
    ChainDerivation, ChainLinkKind, ChainRelation, ChainStep, TheoryBinOp, TheoryExpr, TheoryPath,
    TheoryRegistry, TheoryRewriteDir, TheoryUnOp, TheoryVal, monoid_theory, semigroup_theory,
};
use zed_ds::Id as _;
use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::Interner;
use zed_kernel::{Term, TermArena, Value};
use zed_num::Int;
use zed_span::{FileId, Span};
use zed_stage::decides::{
    DecidesError, DecidesId, DecidesNormalizerKind, DecidesRegistry, DecidesSpec,
    MixQuiescenceProof, ReflectRequest, SoundnessLawSpec, lower_chain_to_proof_term,
    lower_theory_expr, lower_theory_val, register_theory_laws_in_kernel, run_decides_reflection,
    verify_chain_in_proof_kernel, verify_decides_dag_ordering,
};
use zed_stage::{
    CompileDag, CompileNodeKind, CycleWitness, EdgeKind, StageLimits, compile_unit_interleaved,
};
use zed_types::TypeArena;
use zed_verify::{
    BinOp, Grade, LawContext, LawId, ProofExpr, ProofKernel, ProofTerm, ProofVal, ReflectProc,
    expr_digest,
};

type TestRes = Result<(), Box<dyn Error>>;

fn mk_dig(tag: &str) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(tag);
    h.finish()
}

fn clean_prof(name: &str) -> CheckerStageProfile {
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

fn reg_sound(
    ctx: &mut LawContext,
    interner: &mut Interner,
    dec: &str,
    ev: &str,
    proc: Option<ReflectProc>,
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
    let law_id = if let Some(p) = proc {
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
fn bridge_all_expr_variants_and_chain_conversion_edges() -> TestRes {
    let mut interner = Interner::new();
    let arena = TypeArena::new();
    let sp = Span::synthetic();
    let (a, b, f) = (
        interner.intern("a"),
        interner.intern("b"),
        interner.intern("f"),
    );

    // Lower every TheoryVal, TheoryUnOp, TheoryBinOp, If, Tuple, Call, Let variant
    let tv = TheoryVal::Tuple(vec![
        TheoryVal::Bool(true),
        TheoryVal::Int(Int::from(11)),
        TheoryVal::Atom(a),
    ]);
    assert!(matches!(lower_theory_val(&tv), ProofVal::Tuple(_)));
    let mut expr = TheoryExpr::Val(tv);
    for op in [
        TheoryBinOp::Add,
        TheoryBinOp::Sub,
        TheoryBinOp::Mul,
        TheoryBinOp::DivEuclid,
        TheoryBinOp::ModEuclid,
        TheoryBinOp::Eq,
        TheoryBinOp::Ne,
        TheoryBinOp::Lt,
        TheoryBinOp::Le,
        TheoryBinOp::Gt,
        TheoryBinOp::Ge,
        TheoryBinOp::And,
        TheoryBinOp::Or,
        TheoryBinOp::Implies,
    ] {
        expr = TheoryExpr::binary(
            op,
            expr,
            TheoryExpr::unary(TheoryUnOp::Abs, TheoryExpr::var(a)),
        );
    }
    let full = TheoryExpr::If {
        cond: Box::new(TheoryExpr::unary(
            TheoryUnOp::Not,
            TheoryExpr::bool_lit(false),
        )),
        then_branch: Box::new(TheoryExpr::Tuple(vec![expr])),
        else_branch: Box::new(TheoryExpr::Let {
            name: b,
            value: Box::new(TheoryExpr::unary(TheoryUnOp::Neg, TheoryExpr::var(a))),
            body: Box::new(TheoryExpr::call(f, vec![TheoryExpr::var(b)])),
        }),
    };
    assert_ne!(expr_digest(&lower_theory_expr(&full)), Digest::ZERO);

    // Register theory laws with `as_checked_only = true`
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
    let mon_exp = th_reg.expanded(mon).ok_or("missing mon")?;
    let mut law_ctx = LawContext::new();
    let checked_ids = register_theory_laws_in_kernel(&mut law_ctx, mon_exp, true)?;
    let taut = reg_sound(
        &mut law_ctx,
        &mut interner,
        "td",
        "te",
        Some(ReflectProc::Tautology),
    )?;

    let va = TheoryExpr::var(a);
    let vb = TheoryExpr::var(b);
    let norm_sym = interner.intern("tautNorm");
    let mut refl_ids = FastHashMap::default();
    refl_ids.insert(norm_sym, taut.law_id);
    let mk_s = |relation, justification| ChainStep {
        relation,
        justification,
        span: sp,
    };

    // Implication chain with Reflexivity + ReflectHint
    let imp_d = ChainDerivation {
        theory: None,
        hypotheses: Vec::new(),
        claims: vec![va.clone(), va.clone(), va.clone()],
        steps: vec![
            mk_s(ChainRelation::Implies, ChainLinkKind::Reflexivity),
            mk_s(
                ChainRelation::Implies,
                ChainLinkKind::ReflectHint {
                    normalizer: norm_sym,
                    formula_digest: mk_dig("unused"),
                },
            ),
        ],
        span: sp,
    };
    let imp_thm =
        verify_chain_in_proof_kernel(&law_ctx, &imp_d, &checked_ids, &refl_ids, Some(taut.law_id))?;
    assert_eq!(imp_thm.grade(), zed_verify::Grade::Proved);

    // LawRewrite with `rewrite_rhs: true`
    let combine = interner.intern("combine");
    let empty = interner.intern("empty");
    let rhs_rw = ChainDerivation {
        theory: Some(mon),
        hypotheses: Vec::new(),
        claims: vec![
            va.clone(),
            TheoryExpr::call(
                combine,
                vec![TheoryExpr::call(empty, Vec::new()), va.clone()],
            ),
        ],
        steps: vec![mk_s(
            ChainRelation::Eq,
            ChainLinkKind::LawRewrite {
                law_name: interner.intern("left_identity"),
                direction: TheoryRewriteDir::LeftToRight,
                at: TheoryPath::default(),
                rewrite_rhs: true,
                bindings: vec![(a, va.clone())],
            },
        )],
        span: sp,
    };
    assert!(lower_chain_to_proof_term(&rhs_rw, &checked_ids, &refl_ids, Some(taut.law_id)).is_ok());

    // `#assume` lowers to `ProofTerm::Assume` but fails `verify_chain_in_proof_kernel` (< Checked)
    let ass_d = ChainDerivation {
        theory: None,
        hypotheses: Vec::new(),
        claims: vec![va.clone(), vb.clone()],
        steps: vec![mk_s(
            ChainRelation::Eq,
            ChainLinkKind::Assume {
                why: "waived".into(),
            },
        )],
        span: sp,
    };
    assert!(lower_chain_to_proof_term(&ass_d, &checked_ids, &refl_ids, None).is_ok());
    assert!(matches!(
        verify_chain_in_proof_kernel(&law_ctx, &ass_d, &checked_ids, &refl_ids, None),
        Err(DecidesError::ChainConversion { .. })
    ));

    // All ChainConversion error branches
    let bad_chains = vec![
        // Empty steps
        ChainDerivation {
            theory: None,
            hypotheses: vec![],
            claims: vec![va.clone()],
            steps: vec![],
            span: sp,
        },
        // Unsupported relation `Lt`
        ChainDerivation {
            theory: None,
            hypotheses: vec![],
            claims: vec![va.clone(), vb.clone()],
            steps: vec![mk_s(ChainRelation::Lt, ChainLinkKind::Hypothesis)],
            span: sp,
        },
        // Mixed relations
        ChainDerivation {
            theory: None,
            hypotheses: vec![],
            claims: vec![va.clone(), va.clone(), va.clone()],
            steps: vec![
                mk_s(ChainRelation::Eq, ChainLinkKind::Reflexivity),
                mk_s(ChainRelation::Implies, ChainLinkKind::Reflexivity),
            ],
            span: sp,
        },
        // Reflexivity without tautology law
        ChainDerivation {
            theory: None,
            hypotheses: vec![],
            claims: vec![va.clone(), va.clone()],
            steps: vec![mk_s(ChainRelation::Eq, ChainLinkKind::Reflexivity)],
            span: sp,
        },
        // Unmapped LawUse, ReflectHint, LawRewrite, and unsupported Hypothesis/SymmetryHyp
        ChainDerivation {
            theory: None,
            hypotheses: vec![],
            claims: vec![va.clone(), vb.clone()],
            steps: vec![mk_s(
                ChainRelation::Eq,
                ChainLinkKind::LawUse {
                    law_name: interner.intern("unmapped_l"),
                    args: vec![],
                },
            )],
            span: sp,
        },
        ChainDerivation {
            theory: None,
            hypotheses: vec![],
            claims: vec![va.clone(), vb.clone()],
            steps: vec![mk_s(
                ChainRelation::Eq,
                ChainLinkKind::ReflectHint {
                    normalizer: interner.intern("unmapped_n"),
                    formula_digest: mk_dig("x"),
                },
            )],
            span: sp,
        },
        ChainDerivation {
            theory: None,
            hypotheses: vec![],
            claims: vec![va.clone(), vb.clone()],
            steps: vec![mk_s(
                ChainRelation::Eq,
                ChainLinkKind::LawRewrite {
                    law_name: interner.intern("unmapped_rw"),
                    direction: TheoryRewriteDir::LeftToRight,
                    at: TheoryPath::default(),
                    rewrite_rhs: false,
                    bindings: vec![],
                },
            )],
            span: sp,
        },
        ChainDerivation {
            theory: None,
            hypotheses: vec![],
            claims: vec![va.clone(), vb.clone()],
            steps: vec![mk_s(ChainRelation::Eq, ChainLinkKind::Hypothesis)],
            span: sp,
        },
    ];
    for bc in &bad_chains {
        assert!(matches!(
            lower_chain_to_proof_term(bc, &checked_ids, &refl_ids, None),
            Err(DecidesError::ChainConversion { .. })
        ));
    }
    Ok(())
}

#[test]
fn kernel_exec_monoid_phase_and_registry_error_edges() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    assert_eq!(DecidesId::from_u32(3), DecidesId(3));

    // 1. Phase edges: refused cycles, absent residual, empty mix/decides, multi-hop cycle & path
    let mut staged = compile_unit_interleaved(
        FileId(0),
        "c = 1 + 2;\nmain() = c;\n",
        &mut interner,
        StageLimits::default(),
    )?;
    let post_mix = MixQuiescenceProof::from_staged_unit(&staged)?;

    staged.residual = None;
    assert!(matches!(
        MixQuiescenceProof::from_staged_unit(&staged),
        Err(DecidesError::MixNotQuiescent { .. })
    ));
    staged.metrics.refused_cycles.push(CycleWitness {
        once_node: zed_stage::CompileNodeId(0),
        cycle_nodes: vec![zed_stage::CompileNodeId(0)],
    });
    assert!(matches!(
        MixQuiescenceProof::from_staged_unit(&staged),
        Err(DecidesError::MixNotQuiescent { .. })
    ));

    let mut dag = CompileDag::new();
    let m0 = dag.add_node(
        CompileNodeKind::EvalPe {
            expr: zed_syntax::ast::ExprId(0),
            def: None,
            key_hash: mk_dig("m0"),
        },
        "m0",
        sp,
    );
    let mid = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: zed_syntax::ast::DeclId(0),
            def: None,
        },
        "mid",
        sp,
    );
    let d0 = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: zed_syntax::ast::DeclId(1),
            def: None,
        },
        "d0",
        sp,
    );
    assert!(verify_decides_dag_ordering(&dag, &[], &[d0]).is_ok());
    dag.add_edge(m0, mid, EdgeKind::PeOutcome);
    dag.add_edge(mid, d0, EdgeKind::HardDep);
    assert!(verify_decides_dag_ordering(&dag, &[m0], &[d0]).is_ok());
    // Multi-hop back path `d0 -> mid2 -> m0` triggers `CycleWithMix` + `reconstruct_path` loop
    let mid2 = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: zed_syntax::ast::DeclId(2),
            def: None,
        },
        "mid2",
        sp,
    );
    dag.add_edge(d0, mid2, EdgeKind::HardDep);
    dag.add_edge(mid2, m0, EdgeKind::HardDep);
    assert!(matches!(
        verify_decides_dag_ordering(&dag, &[m0], &[d0]),
        Err(DecidesError::CycleWithMix { .. })
    ));

    // 2. Registry error edges: missing law_id, missing binder, unbound ReflectProc, Tautology digest
    let mut law_ctx = LawContext::new();
    let th_dig = mk_dig("th.edges");
    let taut_s = reg_sound(
        &mut law_ctx,
        &mut interner,
        "td",
        "te",
        Some(ReflectProc::Tautology),
    )?;
    let unbound_s = reg_sound(&mut law_ctx, &mut interner, "ud", "ue", None)?;
    let f_var = interner.intern("f");
    let env_var = interner.intern("env");
    let bad_bind_id = law_ctx.register_axiom(
        vec![f_var],
        ProofExpr::implies(
            ProofExpr::call(interner.intern("bd"), vec![ProofExpr::var(f_var)]),
            ProofExpr::call(
                interner.intern("be"),
                vec![ProofExpr::var(f_var), ProofExpr::var(env_var)],
            ),
        ),
    )?;
    let mut reg = DecidesRegistry::new();
    let _taut_id = reg.register(
        DecidesSpec {
            name: interner.intern("tautOk"),
            theory_interface_digest: th_dig,
            soundness: taut_s,
            stage_profile: clean_prof("tautOk"),
            kind: DecidesNormalizerKind::KernelReflect(ReflectProc::Tautology),
            span: sp,
        },
        &law_ctx,
        &interner,
    )?;
    // Missing law_id
    let mut miss_s = taut_s;
    miss_s.law_id = LawId(999);
    assert!(matches!(
        reg.register(
            DecidesSpec {
                name: interner.intern("missLaw"),
                theory_interface_digest: th_dig,
                soundness: miss_s,
                stage_profile: clean_prof("missLaw"),
                kind: DecidesNormalizerKind::KernelReflect(ReflectProc::Tautology),
                span: sp,
            },
            &law_ctx,
            &interner,
        ),
        Err(DecidesError::SoundnessLawInvalid { .. })
    ));
    // Missing env binder
    assert!(matches!(
        reg.register(
            DecidesSpec {
                name: interner.intern("missBinder"),
                theory_interface_digest: th_dig,
                soundness: SoundnessLawSpec {
                    law_id: bad_bind_id,
                    decide_sym: interner.intern("bd"),
                    eval_sym: interner.intern("be"),
                    formula_var: f_var,
                    env_var,
                },
                stage_profile: clean_prof("missBinder"),
                kind: DecidesNormalizerKind::KernelReflect(ReflectProc::Tautology),
                span: sp,
            },
            &law_ctx,
            &interner,
        ),
        Err(DecidesError::SoundnessLawInvalid { .. })
    ));
    // Unbound ReflectProc
    assert!(matches!(
        reg.register(
            DecidesSpec {
                name: interner.intern("unboundProc"),
                theory_interface_digest: th_dig,
                soundness: unbound_s,
                stage_profile: clean_prof("unboundProc"),
                kind: DecidesNormalizerKind::KernelReflect(ReflectProc::NormalizedPolyEq),
                span: sp,
            },
            &law_ctx,
            &interner,
        ),
        Err(DecidesError::SoundnessLawInvalid { .. })
    ));

    // 3. StagedKernelTerm failure modes: Bool(false), non-bool Int, OutOfFuel, unbound Var error
    let in_v = interner.intern("in_f");
    let goal_eq = ProofExpr::eq(ProofExpr::var(f_var), ProofExpr::var(f_var));
    let goal_dig = expr_digest(&goal_eq);
    let make_kt = |name_s: &str,
                   build_term: fn(&mut TermArena, &mut Interner) -> zed_kernel::TermId,
                   reg: &mut DecidesRegistry,
                   law_ctx: &mut LawContext,
                   interner: &mut Interner|
     -> Result<DecidesId, Box<dyn Error>> {
        let mut ka = TermArena::new();
        let root = build_term(&mut ka, interner);
        let kind = DecidesNormalizerKind::staged_kernel_term(ka, root, in_v, interner);
        let name_sym = interner.intern(name_s);
        let ev_sym = interner.intern("kt_ev");
        let prop = ProofExpr::implies(
            ProofExpr::call(name_sym, vec![ProofExpr::var(f_var)]),
            ProofExpr::call(ev_sym, vec![ProofExpr::var(f_var), ProofExpr::var(env_var)]),
        );
        let ax_id = law_ctx.register_axiom(vec![f_var, env_var], prop.clone())?;
        let thm = ProofKernel::verify(
            law_ctx,
            &prop,
            &ProofTerm::Use {
                rule: ax_id,
                args: vec![ProofExpr::var(f_var), ProofExpr::var(env_var)],
            },
        )?;
        assert_eq!(thm.grade(), Grade::Proved);
        let law_id = law_ctx.register_theorem(vec![f_var, env_var], &thm)?;
        let sound = SoundnessLawSpec {
            law_id,
            decide_sym: name_sym,
            eval_sym: ev_sym,
            formula_var: f_var,
            env_var,
        };
        Ok(reg.register(
            DecidesSpec {
                name: name_sym,
                theory_interface_digest: th_dig,
                soundness: sound,
                stage_profile: clean_prof(name_s),
                kind,
                span: sp,
            },
            law_ctx,
            interner,
        )?)
    };
    let id_false = make_kt(
        "ktFalse",
        |ka, _| ka.alloc(Term::Lit(Value::Bool(false))),
        &mut reg,
        &mut law_ctx,
        &mut interner,
    )?;
    let id_int = make_kt(
        "ktInt",
        |ka, _| ka.alloc(Term::Lit(Value::Int(Int::from(7)))),
        &mut reg,
        &mut law_ctx,
        &mut interner,
    )?;
    let id_err = make_kt(
        "ktUnbound",
        |ka, int| {
            let u = int.intern("unbound_var_xyz");
            ka.alloc(Term::Var(u))
        },
        &mut reg,
        &mut law_ctx,
        &mut interner,
    )?;
    // Chain of 8 lets exceeds tiny remaining fuel (`OutOfFuel`)!
    let id_fuel = make_kt(
        "ktFuel",
        |ka, int| {
            let t = int.intern("t");
            let mut cur = ka.alloc(Term::Lit(Value::Bool(true)));
            for _ in 0..32 {
                let v = ka.alloc(Term::Lit(Value::Int(Int::from(1))));
                cur = ka.alloc(Term::Let {
                    name: t,
                    value: v,
                    body: cur,
                });
            }
            cur
        },
        &mut reg,
        &mut law_ctx,
        &mut interner,
    )?;

    let run_kt = |id, limits| {
        run_decides_reflection(
            &reg,
            &post_mix,
            &law_ctx,
            &ReflectRequest {
                normalizer: id,
                expected_theory_digest: th_dig,
                goal: &goal_eq,
                reified_formula: &goal_eq,
                declared_formula_digest: goal_dig,
                provider_impl_digest: mk_dig("p"),
            },
            &interner,
            limits,
        )
    };
    assert!(matches!(
        run_kt(id_false, StageLimits::default()),
        Err(DecidesError::NormalizerRefuted { .. })
    ));
    assert!(matches!(
        run_kt(id_int, StageLimits::default()),
        Err(DecidesError::NormalizerRefuted { .. })
    ));
    assert!(matches!(
        run_kt(id_err, StageLimits::default()),
        Err(DecidesError::NormalizerRefuted { .. })
    ));
    assert!(matches!(
        run_kt(
            id_fuel,
            StageLimits {
                work_limit: 12,
                mem_limit_bytes: 1_000_000
            }
        ),
        Err(DecidesError::WorkLimitExceeded { .. })
    ));
    // Hit encoding-phase tick & byte-budget exhaustion inside `kernel_exec.rs`!
    assert!(matches!(
        run_kt(
            id_false,
            StageLimits {
                work_limit: 4,
                mem_limit_bytes: 1_000_000
            }
        ),
        Err(DecidesError::WorkLimitExceeded { .. })
    ));
    assert!(matches!(
        run_kt(
            id_false,
            StageLimits {
                work_limit: 100_000,
                mem_limit_bytes: 16
            }
        ),
        Err(DecidesError::MemoryLimitExceeded { .. })
    ));

    // 4. Monoid/CommMonoid edge paths: missing rewrite law, wrong binder count, left-id zero-step,
    //    no-id zero-step error, and non-op call spine in CommMonoidSort!
    let (op, id_sym, x, y, z, other_f) = (
        interner.intern("op"),
        interner.intern("e"),
        interner.intern("x"),
        interner.intern("y"),
        interner.intern("z"),
        interner.intern("other_f"),
    );
    let assoc_id = law_ctx.register_axiom(
        vec![x, y, z],
        ProofExpr::eq(
            ProofExpr::call(
                op,
                vec![
                    ProofExpr::call(op, vec![ProofExpr::var(x), ProofExpr::var(y)]),
                    ProofExpr::var(z),
                ],
            ),
            ProofExpr::call(
                op,
                vec![
                    ProofExpr::var(x),
                    ProofExpr::call(op, vec![ProofExpr::var(y), ProofExpr::var(z)]),
                ],
            ),
        ),
    )?;
    let comm_id = law_ctx.register_axiom(
        vec![x, y],
        ProofExpr::eq(
            ProofExpr::call(op, vec![ProofExpr::var(x), ProofExpr::var(y)]),
            ProofExpr::call(op, vec![ProofExpr::var(y), ProofExpr::var(x)]),
        ),
    )?;
    let lid_id = law_ctx.register_axiom(
        vec![x],
        ProofExpr::eq(
            ProofExpr::call(
                op,
                vec![ProofExpr::call(id_sym, Vec::new()), ProofExpr::var(x)],
            ),
            ProofExpr::var(x),
        ),
    )?;
    let mk_mon = |name_s: &str,
                  kind,
                  reg: &mut DecidesRegistry,
                  interner: &mut Interner|
     -> Result<DecidesId, Box<dyn Error>> {
        Ok(reg.register(
            DecidesSpec {
                name: interner.intern(name_s),
                theory_interface_digest: th_dig,
                soundness: unbound_s,
                stage_profile: clean_prof(name_s),
                kind,
                span: sp,
            },
            &law_ctx,
            interner,
        )?)
    };
    let m_miss = mk_mon(
        "mMiss",
        DecidesNormalizerKind::MonoidFlatten {
            op,
            identity: None,
            assoc_law: LawId(888),
            left_id_law: None,
            right_id_law: None,
            tautology_law: None,
        },
        &mut reg,
        &mut interner,
    )?;
    let m_bad_b = mk_mon(
        "mBadB",
        DecidesNormalizerKind::MonoidFlatten {
            op,
            identity: None,
            assoc_law: comm_id,
            left_id_law: None,
            right_id_law: None,
            tautology_law: None,
        },
        &mut reg,
        &mut interner,
    )?;
    let m_lid_only = mk_mon(
        "mLidOnly",
        DecidesNormalizerKind::MonoidFlatten {
            op,
            identity: Some(id_sym),
            assoc_law: assoc_id,
            left_id_law: Some(lid_id),
            right_id_law: None,
            tautology_law: None,
        },
        &mut reg,
        &mut interner,
    )?;
    let m_no_zero = mk_mon(
        "mNoZero",
        DecidesNormalizerKind::MonoidFlatten {
            op,
            identity: None,
            assoc_law: assoc_id,
            left_id_law: None,
            right_id_law: None,
            tautology_law: None,
        },
        &mut reg,
        &mut interner,
    )?;
    let m_ac_other = mk_mon(
        "mAcOther",
        DecidesNormalizerKind::CommMonoidSort {
            op,
            identity: Some(id_sym),
            assoc_law: assoc_id,
            comm_law: comm_id,
            left_id_law: Some(lid_id),
            right_id_law: None,
            tautology_law: Some(taut_s.law_id),
        },
        &mut reg,
        &mut interner,
    )?;

    let run_m = |id, goal: &ProofExpr| {
        run_decides_reflection(
            &reg,
            &post_mix,
            &law_ctx,
            &ReflectRequest {
                normalizer: id,
                expected_theory_digest: th_dig,
                goal,
                reified_formula: goal,
                declared_formula_digest: expr_digest(goal),
                provider_impl_digest: mk_dig("p"),
            },
            &interner,
            StageLimits::default(),
        )
    };
    assert!(matches!(
        run_m(m_miss, &goal_eq),
        Err(DecidesError::SoundnessLawInvalid { .. })
    ));
    assert!(matches!(
        run_m(m_bad_b, &goal_eq),
        Err(DecidesError::SoundnessLawInvalid { .. })
    ));
    assert_eq!(
        run_m(m_lid_only, &goal_eq)?.grade,
        zed_verify::Grade::Proved
    );
    assert!(matches!(
        run_m(m_no_zero, &goal_eq),
        Err(DecidesError::ChainConversion { .. })
    ));
    // Non-`op` call hits `find_out_of_order_pair` early break cleanly!
    let other_eq = ProofExpr::eq(
        ProofExpr::call(other_f, vec![ProofExpr::var(x), ProofExpr::var(y)]),
        ProofExpr::call(other_f, vec![ProofExpr::var(x), ProofExpr::var(y)]),
    );
    assert_eq!(
        run_m(m_ac_other, &other_eq)?.grade,
        zed_verify::Grade::Proved
    );
    // Sweep tight work & memory limits across a 3-way AC sort to exercise swap metering branches!
    let ac3 = ProofExpr::eq(
        ProofExpr::call(
            op,
            vec![
                ProofExpr::var(z),
                ProofExpr::call(op, vec![ProofExpr::var(y), ProofExpr::var(x)]),
            ],
        ),
        ProofExpr::call(
            op,
            vec![
                ProofExpr::var(x),
                ProofExpr::call(op, vec![ProofExpr::var(y), ProofExpr::var(z)]),
            ],
        ),
    );
    for wl in 10..26u64 {
        let _ = run_decides_reflection(
            &reg,
            &post_mix,
            &law_ctx,
            &ReflectRequest {
                normalizer: m_ac_other,
                expected_theory_digest: th_dig,
                goal: &ac3,
                reified_formula: &ac3,
                declared_formula_digest: expr_digest(&ac3),
                provider_impl_digest: mk_dig("p"),
            },
            &interner,
            StageLimits {
                work_limit: wl,
                mem_limit_bytes: 1_000_000,
            },
        );
    }
    for ml in [400usize, 800, 1200, 1600, 2000] {
        let _ = run_decides_reflection(
            &reg,
            &post_mix,
            &law_ctx,
            &ReflectRequest {
                normalizer: m_ac_other,
                expected_theory_digest: th_dig,
                goal: &ac3,
                reified_formula: &ac3,
                declared_formula_digest: expr_digest(&ac3),
                provider_impl_digest: mk_dig("p"),
            },
            &interner,
            StageLimits {
                work_limit: 100_000,
                mem_limit_bytes: ml,
            },
        );
    }
    let _ = BinOp::Eq;
    Ok(())
}

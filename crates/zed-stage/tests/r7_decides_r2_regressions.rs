//! Round-2 regression suite for `zed_stage::decides` (`R7-03b/theories`):
//! - P0-1: Lossless encoding of all `UnOp` (3) and `BinOp` (14) discriminants
//!   in `StagedKernelTerm` plus full work/byte metering of `encode_proof_val`
//!   on nested `ProofVal::Tuple`.
//! - P0-5: Global `∀m ∈ M, ∀d ∈ D` causal synchronization, OOB node ID fail-closed
//!   checks, overlap (`m == d`) cycle detection, and multi-word (`> 64`) mix bitsets
//!   in `verify_decides_dag_ordering`.
//! - P0-6: Incremental right-spine flattening (`MonoidFlatten`, including step-back
//!   cursor on `op(a, op(id(), id()))`) and one-pass leaf-key hashing in
//!   `CommMonoidSort` producing `ProofKernel::verify`-certified `Grade::Proved` theorems.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::facet::{CheckerStageProfile, ProofGrade};
use zed_check::theories::{
    TheoryRegistry, comm_ring_theory, monoid_theory, non_comm_ring_theory, semigroup_theory,
};
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_kernel::{MatchArm, Pattern, Prim, Term, TermArena, Value};
use zed_num::Int;
use zed_span::{FileId, Span};
use zed_stage::dag::{CompileDag, CompileNodeId, CompileNodeKind, EdgeKind};
use zed_stage::decides::{
    DecidesError, DecidesNormalizerKind, DecidesRegistry, DecidesSpec, MixQuiescenceProof,
    ReflectRequest, SoundnessLawSpec, register_theory_laws_in_kernel, run_decides_reflection,
    verify_decides_dag_ordering,
};
use zed_stage::{StageLimits, compile_unit_interleaved};
use zed_types::TypeArena;
use zed_verify::{
    BinOp, Grade, LawContext, ProofExpr, ProofKernel, ProofTerm, ProofVal, UnOp, expr_digest,
};

type TestRes = Result<(), Box<dyn Error>>;

fn mk_dig(tag: &str) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(tag);
    h.finish()
}

fn clean_profile(name: &str) -> CheckerStageProfile {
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

fn build_post_mix(interner: &mut Interner) -> Result<MixQuiescenceProof, Box<dyn Error>> {
    let staged = compile_unit_interleaved(
        FileId(0),
        "c = 1 + 2;\nmain() -> int = c;\n",
        interner,
        StageLimits::default(),
    )?;
    Ok(MixQuiescenceProof::from_staged_unit(&staged)?)
}

fn reg_soundness(
    ctx: &mut LawContext,
    interner: &mut Interner,
    dec: &str,
    ev: &str,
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
    let thm = ProofKernel::verify(
        ctx,
        &prop,
        &ProofTerm::Use {
            rule: ax_id,
            args: vec![ProofExpr::var(f_var), ProofExpr::var(env_var)],
        },
    )?;
    assert_eq!(thm.grade(), Grade::Proved);
    let law_id = ctx.register_theorem(vec![f_var, env_var], &thm)?;
    Ok(SoundnessLawSpec {
        law_id,
        decide_sym,
        eval_sym,
        formula_var: f_var,
        env_var,
    })
}

#[test]
fn p0_1_staged_kernel_distinguishes_all_ops_and_meters_nested_proof_vals() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let post_mix = build_post_mix(&mut interner)?;
    let th_dig = mk_dig("theory.KernelOpDistinction");
    let mut law_ctx = LawContext::new();
    let sound = reg_soundness(&mut law_ctx, &mut interner, "reflEq", "eqEv")?;

    // Build a genuine user-written `@decides` normalizer in `zed-kernel` IR:
    // matches `Atom("binary", [Atom("bin_eq"), lhs, rhs]) => lhs == rhs`, else `false`.
    let in_f = interner.intern("in_formula");
    let bin_tag = interner.intern("binary");
    let bin_eq_tag = interner.intern("bin_eq");
    let lhs_v = interner.intern("lhs_v");
    let rhs_v = interner.intern("rhs_v");

    let mut ka = TermArena::new();
    let scrut = ka.alloc(Term::Var(in_f));
    let l_term = ka.alloc(Term::Var(lhs_v));
    let r_term = ka.alloc(Term::Var(rhs_v));
    let eq_body = ka.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![l_term, r_term],
    });
    let false_body = ka.alloc(Term::Lit(Value::Bool(false)));
    let root = ka.alloc(Term::Match {
        scrutinee: scrut,
        arms: vec![
            MatchArm {
                pattern: Pattern::Atom {
                    name: bin_tag,
                    payload: vec![
                        Pattern::Atom {
                            name: bin_eq_tag,
                            payload: Vec::new(),
                        },
                        Pattern::Bind(lhs_v),
                        Pattern::Bind(rhs_v),
                    ],
                },
                body: eq_body,
            },
            MatchArm {
                pattern: Pattern::Wildcard,
                body: false_body,
            },
        ],
    });

    let mut reg = DecidesRegistry::new();
    let kind = DecidesNormalizerKind::staged_kernel_term(ka, root, in_f, &mut interner);
    let dec_id = reg.register(
        DecidesSpec {
            name: interner.intern("reflEq"),
            theory_interface_digest: th_dig,
            soundness: sound,
            stage_profile: clean_profile("reflEq"),
            kind,
            span: sp,
        },
        &law_ctx,
        &interner,
    )?;

    let x = interner.intern("x");
    let vx = ProofExpr::var(x);

    let run = |goal: &ProofExpr, limits: StageLimits| {
        run_decides_reflection(
            &reg,
            &post_mix,
            &law_ctx,
            &ReflectRequest {
                normalizer: dec_id,
                expected_theory_digest: th_dig,
                goal,
                reified_formula: goal,
                declared_formula_digest: expr_digest(goal),
                provider_impl_digest: mk_dig("prov"),
            },
            &interner,
            limits,
        )
    };

    // 1. Reflexive equality `x == x` MUST be accepted (`Grade::Checked`, unsealed).
    let eq_xx = ProofExpr::eq(vx.clone(), vx.clone());
    assert_eq!(run(&eq_xx, StageLimits::default())?.grade, Grade::Checked);

    // 2. Non-Eq binary ops (`!=`, `<`, `<=`, `>`, `>=`, `+`, `-`, `*`, `/`, `%`, `&&`, `||`, `==>`)
    //    on identical operands `(x, x)` MUST ALL be rejected (never confused with `==`)!
    for non_eq in [
        BinOp::Add,
        BinOp::Sub,
        BinOp::Mul,
        BinOp::DivEuclid,
        BinOp::ModEuclid,
        BinOp::Ne,
        BinOp::Lt,
        BinOp::Le,
        BinOp::Gt,
        BinOp::Ge,
        BinOp::And,
        BinOp::Or,
        BinOp::Implies,
    ] {
        let g = ProofExpr::binary(non_eq, vx.clone(), vx.clone());
        assert!(
            matches!(
                run(&g, StageLimits::default()),
                Err(DecidesError::NormalizerRefuted { .. })
            ),
            "non-Eq binary op {non_eq:?} must not alias BinOp::Eq"
        );
    }

    // 3. Distinct unary ops (`Neg`, `Not`, `Abs`) MUST NOT alias one another!
    let neg_x = ProofExpr::unary(UnOp::Neg, vx.clone());
    let not_x = ProofExpr::unary(UnOp::Not, vx.clone());
    let abs_x = ProofExpr::unary(UnOp::Abs, vx.clone());
    assert_eq!(
        run(
            &ProofExpr::eq(neg_x.clone(), neg_x.clone()),
            StageLimits::default()
        )?
        .grade,
        Grade::Checked
    );
    assert_eq!(
        run(
            &ProofExpr::eq(not_x.clone(), not_x.clone()),
            StageLimits::default()
        )?
        .grade,
        Grade::Checked
    );
    assert_eq!(
        run(
            &ProofExpr::eq(abs_x.clone(), abs_x.clone()),
            StageLimits::default()
        )?
        .grade,
        Grade::Checked
    );
    for (u1, u2) in [(&neg_x, &not_x), (&neg_x, &abs_x), (&not_x, &abs_x)] {
        assert!(matches!(
            run(
                &ProofExpr::eq(u1.clone(), u2.clone()),
                StageLimits::default()
            ),
            Err(DecidesError::NormalizerRefuted { .. })
        ));
    }

    // 4. Deeply nested `ProofVal::Tuple` inside `ProofExpr::Val` MUST be metered for BOTH work and bytes!
    let mut nested = ProofVal::Tuple(vec![
        ProofVal::Bool(true),
        ProofVal::Int(Int::from(42)),
        ProofVal::Atom(x),
    ]);
    for _ in 0..40 {
        nested = ProofVal::Tuple(vec![nested]);
    }
    let val_goal = ProofExpr::eq(ProofExpr::Val(nested.clone()), ProofExpr::Val(nested));
    assert_eq!(
        run(&val_goal, StageLimits::default())?.grade,
        Grade::Checked
    );
    assert!(matches!(
        run(
            &val_goal,
            StageLimits {
                work_limit: 20,
                mem_limit_bytes: 1_000_000,
            }
        ),
        Err(DecidesError::WorkLimitExceeded { .. })
    ));
    assert!(matches!(
        run(
            &val_goal,
            StageLimits {
                work_limit: 100_000,
                mem_limit_bytes: 256,
            }
        ),
        Err(DecidesError::MemoryLimitExceeded { .. })
    ));

    // Exercise tight byte-limit error exits INSIDE `kernel_exec.rs` (after runner's
    // initial `estimate_expr_bytes` charge) across every `ProofExpr` & `ProofVal` arm.
    let tight_cases: Vec<(ProofExpr, usize)> = vec![
        (ProofExpr::bool_lit(true), 48),
        (ProofExpr::bool_lit(true), 72),
        (ProofExpr::int_lit(7), 48),
        (ProofExpr::Val(ProofVal::Atom(x)), 48),
        (
            ProofExpr::Val(ProofVal::Tuple(vec![ProofVal::Bool(true)])),
            72,
        ),
        (ProofExpr::var(x), 48),
        (ProofExpr::unary(UnOp::Neg, vx.clone()), 96),
        (ProofExpr::unary(UnOp::Neg, vx.clone()), 144),
        (ProofExpr::eq(vx.clone(), vx.clone()), 144),
        (ProofExpr::call(x, vec![vx.clone()]), 120),
        (
            ProofExpr::Let {
                name: x,
                value: Box::new(vx.clone()),
                body: Box::new(vx),
            },
            144,
        ),
    ];
    for (e, mem_lim) in &tight_cases {
        assert!(matches!(
            run(
                e,
                StageLimits {
                    work_limit: 100_000,
                    mem_limit_bytes: *mem_lim,
                }
            ),
            Err(DecidesError::MemoryLimitExceeded { .. })
        ));
    }
    Ok(())
}

#[test]
fn p0_5_global_mix_dominance_oob_ids_overlap_and_multiword_bitset() -> TestRes {
    let sp = Span::synthetic();
    let mk_mix = |dag: &mut CompileDag, idx: u32| {
        dag.add_node(
            CompileNodeKind::EvalPe {
                expr: zed_syntax::ast::ExprId(idx),
                def: None,
                key_hash: mk_dig(&format!("mix.{idx}")),
            },
            format!("m{idx}"),
            sp,
        )
    };
    let mk_dec = |dag: &mut CompileDag, idx: u32| {
        dag.add_node(
            CompileNodeKind::CheckDecl {
                decl: zed_syntax::ast::DeclId(idx),
                def: None,
            },
            format!("d{idx}"),
            sp,
        )
    };

    // 1. Out-of-bounds mix OR decides IDs fail closed with `MixNotQuiescent`!
    let mut dag = CompileDag::new();
    let m0 = mk_mix(&mut dag, 0);
    let d0 = mk_dec(&mut dag, 0);
    dag.add_edge(m0, d0, EdgeKind::PeOutcome);
    assert!(matches!(
        verify_decides_dag_ordering(&dag, &[CompileNodeId(99)], &[d0]),
        Err(DecidesError::MixNotQuiescent { .. })
    ));
    assert!(matches!(
        verify_decides_dag_ordering(&dag, &[m0], &[CompileNodeId(99)]),
        Err(DecidesError::MixNotQuiescent { .. })
    ));
    // Overlap (`m == d`) rejected with `CycleWithMix`!
    assert!(matches!(
        verify_decides_dag_ordering(&dag, &[m0], &[m0]),
        Err(DecidesError::CycleWithMix { .. })
    ));

    // 2. Disconnected components `M1 -> D1` and `M2 -> D2` MUST fail global dominance!
    let mut disc = CompileDag::new();
    let m1 = mk_mix(&mut disc, 1);
    let d1 = mk_dec(&mut disc, 1);
    let m2 = mk_mix(&mut disc, 2);
    let d2 = mk_dec(&mut disc, 2);
    disc.add_edge(m1, d1, EdgeKind::PeOutcome);
    disc.add_edge(m2, d2, EdgeKind::PeOutcome);
    assert!(matches!(
        verify_decides_dag_ordering(&disc, &[m1, m2], &[d1, d2]),
        Err(DecidesError::MixNotQuiescent {
            pending_pe_nodes: 1,
            ..
        })
    ));

    // 3. Global quiescence barrier `M1 -> B`, `M2 -> B`, `B -> D1`, `B -> D2` passes cleanly!
    let barrier = mk_dec(&mut disc, 99);
    disc.add_edge(m1, barrier, EdgeKind::PeOutcome);
    disc.add_edge(m2, barrier, EdgeKind::PeOutcome);
    disc.add_edge(barrier, d1, EdgeKind::HardDep);
    disc.add_edge(barrier, d2, EdgeKind::HardDep);
    verify_decides_dag_ordering(&disc, &[m1, m2], &[d1, d2])?;

    // 4. Multi-word bitset (`70` mix nodes > 64 bits) synchronized through a barrier passes,
    //    and dropping 1 edge from mix #69 fails with `pending_pe_nodes: 1`!
    let mut big = CompileDag::new();
    let mut mixes = Vec::with_capacity(70);
    for i in 0..70u32 {
        mixes.push(mk_mix(&mut big, i));
    }
    let bar = mk_dec(&mut big, 100);
    let dec = mk_dec(&mut big, 101);
    for &m in &mixes[..69] {
        big.add_edge(m, bar, EdgeKind::PeOutcome);
    }
    big.add_edge(bar, dec, EdgeKind::HardDep);
    assert!(matches!(
        verify_decides_dag_ordering(&big, &mixes, &[dec]),
        Err(DecidesError::MixNotQuiescent {
            pending_pe_nodes: 1,
            ..
        })
    ));
    big.add_edge(mixes[69], bar, EdgeKind::PeOutcome);
    verify_decides_dag_ordering(&big, &mixes, &[dec])?;
    Ok(())
}

#[test]
fn p0_6_incremental_monoid_stepback_and_comm_monoid_sort_verify_in_kernel() -> TestRes {
    let mut interner = Interner::new();
    let arena = TypeArena::new();
    let sp = Span::synthetic();
    let post_mix = build_post_mix(&mut interner)?;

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
    let mon_laws = register_theory_laws_in_kernel(&mut law_ctx, &mon_exp, false)?;
    let cr_laws = register_theory_laws_in_kernel(&mut law_ctx, &cr_exp, false)?;
    let mon_sound = reg_soundness(&mut law_ctx, &mut interner, "mDec", "mEv")?;
    let ac_sound = reg_soundness(&mut law_ctx, &mut interner, "acDec", "acEv")?;

    let combine = interner.intern("combine");
    let empty = interner.intern("empty");
    let add = interner.intern("add");
    let zero = interner.intern("zero");

    let mut dec_reg = DecidesRegistry::new();
    let mon_id = dec_reg.register(
        DecidesSpec {
            name: interner.intern("monFlat"),
            theory_interface_digest: mon_exp.interface_digest,
            soundness: mon_sound,
            stage_profile: clean_profile("monFlat"),
            kind: DecidesNormalizerKind::MonoidFlatten {
                op: combine,
                identity: Some(empty),
                assoc_law: mon_laws[&interner.intern("combine_assoc")],
                left_id_law: Some(mon_laws[&interner.intern("left_identity")]),
                right_id_law: Some(mon_laws[&interner.intern("right_identity")]),
                tautology_law: None,
            },
            span: sp,
        },
        &law_ctx,
        &interner,
    )?;
    let ac_id = dec_reg.register(
        DecidesSpec {
            name: interner.intern("addAc"),
            theory_interface_digest: cr_exp.interface_digest,
            soundness: ac_sound,
            stage_profile: clean_profile("addAc"),
            kind: DecidesNormalizerKind::CommMonoidSort {
                op: add,
                identity: Some(zero),
                assoc_law: cr_laws[&interner.intern("add_assoc")],
                comm_law: cr_laws[&interner.intern("add_comm")],
                left_id_law: Some(cr_laws[&interner.intern("add_zero")]),
                right_id_law: Some(cr_laws[&interner.intern("add_zero_right")]),
                tautology_law: None,
            },
            span: sp,
        },
        &law_ctx,
        &interner,
    )?;

    // 1. Step-back cursor regression: `combine(a, combine(empty(), empty())) == a`!
    let a = ProofExpr::var(interner.intern("a"));
    let id_c = ProofExpr::call(empty, Vec::new());
    let stepback_lhs = ProofExpr::call(
        combine,
        vec![
            a.clone(),
            ProofExpr::call(combine, vec![id_c.clone(), id_c]),
        ],
    );
    let stepback_goal = ProofExpr::eq(stepback_lhs, a);
    let v_step = run_decides_reflection(
        &dec_reg,
        &post_mix,
        &law_ctx,
        &ReflectRequest {
            normalizer: mon_id,
            expected_theory_digest: mon_exp.interface_digest,
            goal: &stepback_goal,
            reified_formula: &stepback_goal,
            declared_formula_digest: expr_digest(&stepback_goal),
            provider_impl_digest: mk_dig("p.mon"),
        },
        &interner,
        StageLimits::default(),
    )?;
    assert_eq!(v_step.grade, Grade::Proved);
    assert!(v_step.sealed_theorem.is_some());

    // 2. 6-leaf commutative-monoid reversal verified end-to-end by `ProofKernel::verify`!
    let vars: Vec<ProofExpr> = ["v0", "v1", "v2", "v3", "v4", "v5"]
        .into_iter()
        .map(|s| ProofExpr::var(interner.intern(s)))
        .collect();
    let mut lhs = vars[0].clone();
    for v in &vars[1..] {
        lhs = ProofExpr::call(add, vec![lhs, v.clone()]);
    }
    let mut rhs = vars[vars.len() - 1].clone();
    for v in vars[..vars.len() - 1].iter().rev() {
        rhs = ProofExpr::call(add, vec![v.clone(), rhs]);
    }
    let ac_goal = ProofExpr::eq(lhs, rhs);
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
            provider_impl_digest: mk_dig("p.ac"),
        },
        &interner,
        StageLimits::default(),
    )?;
    assert_eq!(v_ac.grade, Grade::Proved);
    assert!(v_ac.sealed_theorem.is_some());
    Ok(())
}

#[test]
fn r2_p0_2_rejects_diagonal_soundness_law_formula_eq_env() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let th_dig = mk_dig("theory.DiagSound");
    let dec_sym = interner.intern("diagDec");
    let ev_sym = interner.intern("diagEv");
    let f_var = interner.intern("f");

    // Diagonal-only law `forall f. diagDec(f) ==> diagEv(f, f)` MUST be rejected when
    // `formula_var == env_var == f`!
    let mut law_ctx = LawContext::new();
    let diag_prop = ProofExpr::implies(
        ProofExpr::call(dec_sym, vec![ProofExpr::var(f_var)]),
        ProofExpr::call(ev_sym, vec![ProofExpr::var(f_var), ProofExpr::var(f_var)]),
    );
    let diag_law_id = law_ctx.register_axiom(vec![f_var], diag_prop)?;
    law_ctx.bind_reflect_proc(diag_law_id, zed_verify::ReflectProc::Tautology)?;

    let mut reg = DecidesRegistry::new();
    let res = reg.register(
        DecidesSpec {
            name: interner.intern("diagNorm"),
            theory_interface_digest: th_dig,
            soundness: SoundnessLawSpec {
                law_id: diag_law_id,
                decide_sym: dec_sym,
                eval_sym: ev_sym,
                formula_var: f_var,
                env_var: f_var,
            },
            stage_profile: clean_profile("diagNorm"),
            kind: DecidesNormalizerKind::KernelReflect(zed_verify::ReflectProc::Tautology),
            span: sp,
        },
        &law_ctx,
        &interner,
    );
    assert!(matches!(res, Err(DecidesError::SoundnessLawInvalid { .. })));
    Ok(())
}

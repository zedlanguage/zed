//! Targeted regressions for `@decides` soundness, structural body digests,
//! user-normalizer axiom rejection, and fail-closed `CommMonoidSort` work
//! metering.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::facet::{CheckerStageProfile, ProofGrade};
use zed_check::theories::{
    TheoryRegistry, comm_ring_theory, monoid_theory, non_comm_ring_theory, semigroup_theory,
};
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_kernel::{Prim, Term, TermArena, Value};
use zed_num::Int;
use zed_span::{FileId, Span};
use zed_stage::decides::{
    DecidesError, DecidesNormalizerKind, DecidesRegistry, DecidesSpec, MixQuiescenceProof,
    ReflectRequest, SoundnessLawSpec, register_theory_laws_in_kernel, run_decides_reflection,
};
use zed_stage::{StageLimits, compile_unit_interleaved};
use zed_types::TypeArena;
use zed_verify::{
    BinOp, Grade, LawContext, ProofExpr, ProofKernel, ProofTerm, ProofVal, expr_digest,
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

fn reg_proved_soundness(
    ctx: &mut LawContext,
    interner: &mut Interner,
    dec: &str,
    ev: &str,
) -> Result<(SoundnessLawSpec, SoundnessLawSpec), Box<dyn Error>> {
    let (decide_sym, eval_sym, f_var, env_var) = (
        interner.intern(dec),
        interner.intern(ev),
        interner.intern("f"),
        interner.intern("env"),
    );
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
    let proved_id = ctx.register_theorem(vec![f_var, env_var], &thm)?;
    let ax_spec = SoundnessLawSpec {
        law_id: ax_id,
        decide_sym,
        eval_sym,
        formula_var: f_var,
        env_var,
    };
    let proved_spec = SoundnessLawSpec {
        law_id: proved_id,
        decide_sym,
        eval_sym,
        formula_var: f_var,
        env_var,
    };
    Ok((ax_spec, proved_spec))
}

#[test]
fn staged_constant_true_on_false_goal_is_not_proved() -> TestRes {
    let mut interner = Interner::new();
    let post_mix = build_post_mix(&mut interner)?;
    let th_dig = mk_dig("theory.A11FalseGoal");
    let mut law_ctx = LawContext::new();
    let (_, sound) = reg_proved_soundness(&mut law_ctx, &mut interner, "constTrue", "ev")?;

    let in_f = interner.intern("f");
    let mut ka = TermArena::new();
    let root = ka.alloc(Term::Lit(Value::Bool(true)));
    let kind = DecidesNormalizerKind::staged_kernel_term(ka, root, in_f, &mut interner);

    let mut reg = DecidesRegistry::new();
    let id = reg.register(
        DecidesSpec {
            name: interner.intern("constTrue"),
            theory_interface_digest: th_dig,
            soundness: sound,
            stage_profile: clean_profile("constTrue"),
            kind,
            span: Span::synthetic(),
        },
        &law_ctx,
        &interner,
    )?;

    let false_goal = ProofExpr::binary(
        BinOp::Eq,
        ProofExpr::Val(ProofVal::Int(Int::from(1))),
        ProofExpr::Val(ProofVal::Int(Int::from(2))),
    );
    let verdict = run_decides_reflection(
        &reg,
        &post_mix,
        &law_ctx,
        &ReflectRequest {
            normalizer: id,
            expected_theory_digest: th_dig,
            goal: &false_goal,
            reified_formula: &false_goal,
            declared_formula_digest: expr_digest(&false_goal),
            provider_impl_digest: mk_dig("provider.a11"),
        },
        &interner,
        StageLimits::default(),
    )?;
    assert_eq!(verdict.grade, Grade::Checked);
    assert!(verdict.sealed_theorem.is_none());
    Ok(())
}

#[test]
fn staged_body_digest_derived_from_arena() -> TestRes {
    let mut interner = Interner::new();
    let th_dig = mk_dig("theory.A11BodyDigest");
    let mut law_ctx = LawContext::new();
    let (_, sound) = reg_proved_soundness(&mut law_ctx, &mut interner, "decBody", "ev")?;
    let name = interner.intern("decBody");
    let x1 = interner.intern("x1");
    let x2 = interner.intern("x2");

    let register_body = |arena: TermArena,
                         root,
                         input_var,
                         interner: &mut Interner|
     -> Result<Digest, Box<dyn Error>> {
        let mut reg = DecidesRegistry::new();
        let kind = DecidesNormalizerKind::staged_kernel_term(arena, root, input_var, interner);
        let id = reg.register(
            DecidesSpec {
                name,
                theory_interface_digest: th_dig,
                soundness: sound,
                stage_profile: clean_profile("decBody"),
                kind,
                span: Span::synthetic(),
            },
            &law_ctx,
            interner,
        )?;
        Ok(reg
            .get(id)
            .ok_or("missing registered decides")?
            .decides_digest)
    };

    let mut a_true = TermArena::new();
    let r_true = a_true.alloc(Term::Lit(Value::Bool(true)));
    let d_true = register_body(a_true, r_true, x1, &mut interner)?;

    let mut a_false = TermArena::new();
    let r_false = a_false.alloc(Term::Lit(Value::Bool(false)));
    let d_false = register_body(a_false, r_false, x1, &mut interner)?;
    assert_ne!(d_true, d_false);

    // Equivalent bodies across different arena allocation layouts get identical digests.
    let mut a_layout1 = TermArena::new();
    let v1 = a_layout1.alloc(Term::Var(x1));
    let r_layout1 = a_layout1.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![v1, v1],
    });
    let d_layout1 = register_body(a_layout1, r_layout1, x1, &mut interner)?;

    let mut a_layout2 = TermArena::new();
    let _dead_padding = a_layout2.alloc(Term::Lit(Value::Int(Int::from(999))));
    let v2 = a_layout2.alloc(Term::Var(x1));
    let r_layout2 = a_layout2.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![v2, v2],
    });
    let d_layout2 = register_body(a_layout2, r_layout2, x1, &mut interner)?;
    assert_eq!(d_layout1, d_layout2);

    // Distinct variable name (`x2`) yields a distinct digest.
    let mut a_other = TermArena::new();
    let v3 = a_other.alloc(Term::Var(x2));
    let r_other = a_other.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![v3, v3],
    });
    let d_other = register_body(a_other, r_other, x2, &mut interner)?;
    assert_ne!(d_layout1, d_other);
    Ok(())
}

#[test]
fn forged_staged_body_digest_is_rejected() -> TestRes {
    let mut interner = Interner::new();
    let th_dig = mk_dig("theory.A11ForgedDigest");
    let mut law_ctx = LawContext::new();
    let (_, sound) = reg_proved_soundness(&mut law_ctx, &mut interner, "decForged", "ev")?;
    let name = interner.intern("decForged");
    let x = interner.intern("x");
    let mut arena = TermArena::new();
    let root = arena.alloc(Term::Lit(Value::Bool(true)));
    let mut forged = DecidesNormalizerKind::staged_kernel_term(arena, root, x, &mut interner);
    if let DecidesNormalizerKind::StagedKernelTerm { body_digest, .. } = &mut forged {
        *body_digest = Digest::ZERO;
    }
    let mut reg = DecidesRegistry::new();
    assert!(
        reg.register(
            DecidesSpec {
                name,
                theory_interface_digest: th_dig,
                soundness: sound,
                stage_profile: clean_profile("decForged"),
                kind: forged,
                span: Span::synthetic(),
            },
            &law_ctx,
            &interner,
        )
        .is_err()
    );
    Ok(())
}

fn mk_decides_spec(
    name: &str,
    theory_digest: Digest,
    soundness: SoundnessLawSpec,
    kind: DecidesNormalizerKind,
    interner: &mut Interner,
) -> DecidesSpec {
    DecidesSpec {
        name: interner.intern(name),
        theory_interface_digest: theory_digest,
        soundness,
        stage_profile: clean_profile(name),
        kind,
        span: Span::synthetic(),
    }
}

#[test]
fn user_normalizer_rejects_axiom_soundness_law() -> TestRes {
    let mut interner = Interner::new();
    let arena = TypeArena::new();
    let sp = Span::synthetic();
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
    let mon_exp = th_reg.expanded(mon).ok_or("missing monoid")?.clone();

    let mut law_ctx = LawContext::new();
    let mon_laws = register_theory_laws_in_kernel(&mut law_ctx, &mon_exp, false)?;
    let (ax_staged, proved_staged) =
        reg_proved_soundness(&mut law_ctx, &mut interner, "stDec", "stEv")?;
    let (ax_mon, proved_mon) = reg_proved_soundness(&mut law_ctx, &mut interner, "mDec", "mEv")?;

    let mut ka = TermArena::new();
    let r = ka.alloc(Term::Lit(Value::Bool(true)));
    let in_f = interner.intern("f");
    let staged_kind = DecidesNormalizerKind::staged_kernel_term(ka, r, in_f, &mut interner);
    let mon_kind = DecidesNormalizerKind::MonoidFlatten {
        op: interner.intern("combine"),
        identity: Some(interner.intern("empty")),
        assoc_law: mon_laws[&interner.intern("combine_assoc")],
        left_id_law: Some(mon_laws[&interner.intern("left_identity")]),
        right_id_law: Some(mon_laws[&interner.intern("right_identity")]),
        tautology_law: None,
    };

    let mut reg = DecidesRegistry::new();
    let td = mon_exp.interface_digest;
    for (n, s, k) in [
        ("stDec", ax_staged, staged_kind.clone()),
        ("mDec", ax_mon, mon_kind.clone()),
    ] {
        let spec = mk_decides_spec(n, td, s, k, &mut interner);
        assert!(matches!(
            reg.register(spec, &law_ctx, &interner),
            Err(DecidesError::SoundnessLawInvalid { .. })
        ));
    }
    for (n, s, k) in [
        ("stDec", proved_staged, staged_kind),
        ("mDec", proved_mon, mon_kind),
    ] {
        let spec = mk_decides_spec(n, td, s, k, &mut interner);
        assert!(reg.register(spec, &law_ctx, &interner).is_ok());
    }
    Ok(())
}

#[test]
fn comm_monoid_sort_oversized_goal_hits_work_limit() -> TestRes {
    let mut interner = Interner::new();
    let arena = TypeArena::new();
    let sp = Span::synthetic();
    let post_mix = build_post_mix(&mut interner)?;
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
    let cr_exp = th_reg.expanded(cr).ok_or("missing comm ring")?.clone();

    let mut law_ctx = LawContext::new();
    let cr_laws = register_theory_laws_in_kernel(&mut law_ctx, &cr_exp, false)?;
    let (_, sound) = reg_proved_soundness(&mut law_ctx, &mut interner, "acLim", "acEv")?;
    let (add, zero) = (interner.intern("add"), interner.intern("zero"));
    let mut reg = DecidesRegistry::new();
    let ac_id = reg.register(
        DecidesSpec {
            name: interner.intern("acLim"),
            theory_interface_digest: cr_exp.interface_digest,
            soundness: sound,
            stage_profile: clean_profile("acLim"),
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

    let vars: Vec<ProofExpr> = (0..12)
        .map(|i| ProofExpr::var(interner.intern(&format!("x{i:02}"))))
        .collect();
    let lhs = vars[1..].iter().fold(vars[0].clone(), |acc, v| {
        ProofExpr::call(add, vec![acc, v.clone()])
    });
    let rhs = vars[..11].iter().rev().fold(vars[11].clone(), |acc, v| {
        ProofExpr::call(add, vec![v.clone(), acc])
    });
    let goal = ProofExpr::eq(lhs, rhs);
    let tight = StageLimits {
        work_limit: 80,
        ..StageLimits::default()
    };
    let req = ReflectRequest {
        normalizer: ac_id,
        expected_theory_digest: cr_exp.interface_digest,
        goal: &goal,
        reified_formula: &goal,
        declared_formula_digest: expr_digest(&goal),
        provider_impl_digest: mk_dig("p.lim"),
    };
    assert!(matches!(
        run_decides_reflection(&reg, &post_mix, &law_ctx, &req, &interner, tight),
        Err(DecidesError::WorkLimitExceeded { .. })
    ));
    Ok(())
}

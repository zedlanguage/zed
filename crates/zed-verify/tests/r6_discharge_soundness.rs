//! Adversarial soundness regressions for `zed_verify::discharge` covering
//! every Round-2 soundness audit counterexample (`P0-1A..C`, `P0-2A..C`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    BinOp, BinderDomain, BuildPolicy, DecisionClause, DecisionListClaim, DecisionListSpec,
    DischargeConfig, DischargeRequest, InductionHint, LawContext, LawId, ObligationBinder,
    ObligationCategory, ObligationGrade, OperatorSyms, ProofExpr, ProofTerm, ProofVal,
    RefusalClass, RewriteLawSpec, RungId, StirlingCongruenceResult, TierAction, UnOp, WaiverKind,
    WaiverRecord, build_witness_artifact, decide_stirling_congruence, discharge_obligation,
};

type TestRes = Result<(), Box<dyn Error>>;

fn v(s: SymId) -> ProofExpr {
    ProofExpr::var(s)
}
fn lit(n: i64) -> ProofExpr {
    ProofExpr::int_lit(n)
}
fn add(a: ProofExpr, b: ProofExpr) -> ProofExpr {
    ProofExpr::binary(BinOp::Add, a, b)
}
fn sub(a: ProofExpr, b: ProofExpr) -> ProofExpr {
    ProofExpr::binary(BinOp::Sub, a, b)
}
fn mul(a: ProofExpr, b: ProofExpr) -> ProofExpr {
    ProofExpr::binary(BinOp::Mul, a, b)
}
fn mod_e(a: ProofExpr, b: ProofExpr) -> ProofExpr {
    ProofExpr::binary(BinOp::ModEuclid, a, b)
}
fn ge(a: ProofExpr, b: ProofExpr) -> ProofExpr {
    ProofExpr::binary(BinOp::Ge, a, b)
}
fn le(a: ProofExpr, b: ProofExpr) -> ProofExpr {
    ProofExpr::binary(BinOp::Le, a, b)
}
fn lt(a: ProofExpr, b: ProofExpr) -> ProofExpr {
    ProofExpr::binary(BinOp::Lt, a, b)
}
fn gt(a: ProofExpr, b: ProofExpr) -> ProofExpr {
    ProofExpr::binary(BinOp::Gt, a, b)
}
fn ib(s: SymId) -> ObligationBinder {
    ObligationBinder::new(s, BinderDomain::Int)
}

#[test]
fn p0_1_rung2_soundness_subst_crt_refutation_validation_and_work_bounds() -> TestRes {
    let mut interner = Interner::new();
    let (x, y, a, pow_sym) = (
        interner.intern("x"),
        interner.intern("y"),
        interner.intern("a"),
        interner.intern("pow"),
    );
    let cfg = DischargeConfig {
        op_syms: OperatorSyms {
            pow: Some(pow_sym),
            min: None,
            max: None,
        },
        ..DischargeConfig::default()
    };

    // P0-1A: `premises = [x % 2 == 0, y == x], goal = (x == 2 * y)` is FALSE at `x = 2, y = 2`!
    let mut col_req = DischargeRequest::soundness(
        "p0_1a_no_symid_collision",
        vec![ib(x), ib(y)],
        ProofExpr::eq(v(x), mul(lit(2), v(y))),
    );
    col_req.premises = vec![
        ProofExpr::eq(mod_e(v(x), lit(2)), lit(0)),
        ProofExpr::eq(v(y), v(x)),
    ];
    let v_col = discharge_obligation(&col_req, &cfg);
    assert!(!v_col.is_proved(), "MUST NOT prove false obligation");
    assert!(v_col.is_refuted(), "MUST refute false obligation");

    // P0-1A/1B: Multi-residue CRT `(x % 2 == 0 && x % 3 == 0) => x % 6 == 0` is PROVED!
    let crt_ok = DischargeRequest::soundness(
        "p0_1a_crt_mod6",
        vec![ib(x)],
        ProofExpr::implies(
            ProofExpr::and(
                ProofExpr::eq(mod_e(v(x), lit(2)), lit(0)),
                ProofExpr::eq(mod_e(v(x), lit(3)), lit(0)),
            ),
            ProofExpr::eq(mod_e(v(x), lit(6)), lit(0)),
        ),
    );
    let v_crt = discharge_obligation(&crt_ok, &cfg);
    assert!(v_crt.is_proved() && v_crt.achieved_rung == Some(RungId::Rung2));

    // Contradictory residues `(x % 2 == 0 && x % 4 == 1) => false` vacuously PROVED!
    let crt_contra = DischargeRequest::soundness(
        "p0_1a_crt_contra",
        vec![ib(x)],
        ProofExpr::implies(
            ProofExpr::and(
                ProofExpr::eq(mod_e(v(x), lit(2)), lit(0)),
                ProofExpr::eq(mod_e(v(x), lit(4)), lit(1)),
            ),
            ProofExpr::bool_lit(false),
        ),
    );
    assert!(discharge_obligation(&crt_contra, &cfg).is_proved());

    // P0-1B: No false refutations on constrained domains / unsatisfiable premises!
    let zero_only_prem = DischargeRequest::soundness(
        "p0_1b_zero_prem",
        vec![ib(x)],
        ProofExpr::implies(
            ProofExpr::and(ge(v(x), lit(0)), le(v(x), lit(0))),
            ProofExpr::eq(mod_e(mul(lit(2), v(x)), lit(4)), lit(0)),
        ),
    );
    assert!(!discharge_obligation(&zero_only_prem, &cfg).is_refuted());

    let no_r1 = DischargeConfig {
        max_eval_points: 0,
        ..cfg
    };
    let zero_range = DischargeRequest::soundness(
        "p0_1b_zero_range",
        vec![ObligationBinder::new(
            x,
            BinderDomain::IntRange {
                lo: Int::zero(),
                hi: Int::zero(),
            },
        )],
        ProofExpr::eq(mod_e(mul(lit(2), v(x)), lit(4)), lit(0)),
    );
    assert!(!discharge_obligation(&zero_range, &no_r1).is_refuted());

    let vacuous_ineq = DischargeRequest::soundness(
        "p0_1b_vacuous_ineq",
        vec![ib(x)],
        ProofExpr::implies(
            ProofExpr::and(gt(v(x), lit(0)), lt(v(x), lit(0))),
            ProofExpr::eq(v(x), add(v(x), lit(1))),
        ),
    );
    assert!(!discharge_obligation(&vacuous_ineq, &cfg).is_refuted());

    // P0-1B: Rung 2 GF(2) ANF must emit VALID witness `a = true` for `(a == true) => (a == false)`.
    let mut anf_req = DischargeRequest::soundness(
        "p0_1b_anf_witness",
        vec![ObligationBinder::new(a, BinderDomain::Bool)],
        ProofExpr::eq(v(a), ProofExpr::bool_lit(false)),
    );
    anf_req.premises = vec![ProofExpr::eq(v(a), ProofExpr::bool_lit(true))];
    let v_anf = discharge_obligation(&anf_req, &no_r1);
    let ce_anf = v_anf.refutation.ok_or("expected valid ANF refutation")?;
    assert_eq!(ce_anf.bindings, vec![(a, ProofVal::Bool(true))]);

    // P0-1C: Nested huge `pow` exponents do not overflow `u128` in `collect_power_factors`.
    let big_e = lit(1i64 << 60);
    let inner_pow = ProofExpr::call(pow_sym, vec![add(lit(1), v(x)), big_e.clone()]);
    let outer_pow = ProofExpr::call(pow_sym, vec![inner_pow, big_e]);
    let ovf_req = DischargeRequest::soundness(
        "p0_1c_pow_ovf",
        vec![ib(x)],
        ProofExpr::eq(outer_pow.clone(), mul(outer_pow, add(lit(1), v(x)))),
    );
    assert!(!discharge_obligation(&ovf_req, &cfg).is_proved());
    Ok(())
}

#[test]
fn p0_2_rung4_induction_parametric_bmc_rung3_rung5_and_rung7_soundness() -> TestRes {
    let mut interner = Interner::new();
    let (n, x, t_var, f, g, o1, o2) = (
        interner.intern("n"),
        interner.intern("x"),
        interner.intern("T"),
        interner.intern("f"),
        interner.intern("g"),
        interner.intern("o1"),
        interner.intern("o2"),
    );
    let cfg = DischargeConfig::default();

    // P0-2A Counterexample 1: `forall n: Int. n >= 0` MUST NOT be proved by Structural induction!
    for (name, goal, step) in [
        ("ce1_ge0", ge(v(n), lit(0)), add(v(n), lit(1))),
        ("ce1_eq0", ProofExpr::eq(v(n), lit(0)), v(n)),
        (
            "ce1_even",
            ProofExpr::eq(mod_e(v(n), lit(2)), lit(0)),
            add(v(n), lit(2)),
        ),
    ] {
        let mut req = DischargeRequest::soundness(name, vec![ib(n)], goal);
        req.induction_hint = Some(InductionHint::Structural {
            var: n,
            base_val: ProofVal::Int(Int::zero()),
            step_expr: step,
        });
        let ver = discharge_obligation(&req, &cfg);
        assert!(!ver.is_proved(), "{name} MUST NOT be proved");
        assert!(ver.is_refuted(), "{name} MUST be refuted");
    }

    // P0-2A Counterexample 2: `forall n: Int. (n >= 1) => (n >= 2)` MUST NOT be proved by ANY schema!
    for hint in [
        InductionHint::Structural {
            var: n,
            base_val: ProofVal::Int(Int::zero()),
            step_expr: add(v(n), lit(1)),
        },
        InductionHint::ParkFixpoint {
            state_var: n,
            reach: f,
            bottom: lit(0),
            step_expr: add(v(n), lit(1)),
        },
        InductionHint::HoareLoop {
            state_var: n,
            reach: f,
            init: lit(0),
            guard: lt(v(n), lit(10)),
            step_expr: add(v(n), lit(1)),
            is_until: false,
        },
    ] {
        let mut req = DischargeRequest::soundness("ce2_imp", vec![ib(n)], ge(v(n), lit(2)));
        req.premises = vec![ge(v(n), lit(1))];
        req.induction_hint = Some(hint);
        let ver = discharge_obligation(&req, &cfg);
        assert!(!ver.is_proved(), "false implication MUST NOT be proved");
        assert!(ver.is_refuted(), "false implication MUST be refuted");
    }

    // P0-2A Counterexample 3: `Functional { base_cond: false, rec_arg: n }` MUST NOT prove `false`!
    let mut ce3 =
        DischargeRequest::soundness("ce3_func_false", vec![ib(n)], ProofExpr::bool_lit(false));
    ce3.induction_hint = Some(InductionHint::Functional {
        var: n,
        base_cond: ProofExpr::bool_lit(false),
        rec_arg: v(n),
    });
    let v_ce3 = discharge_obligation(&ce3, &cfg);
    assert!(!v_ce3.is_proved() && v_ce3.is_refuted());

    // Valid bounded `Structural` induction on `IntRange{0..=1000}` STILL succeeds at Rung 4!
    let mut valid_struct = DischargeRequest::soundness(
        "valid_struct_nat",
        vec![ObligationBinder::new(
            n,
            BinderDomain::IntRange {
                lo: Int::zero(),
                hi: Int::from(10_000),
            },
        )],
        ge(v(n), lit(0)),
    );
    valid_struct.induction_hint = Some(InductionHint::Structural {
        var: n,
        base_val: ProofVal::Int(Int::zero()),
        step_expr: add(v(n), lit(1)),
    });
    let v_vs = discharge_obligation(&valid_struct, &cfg);
    assert!(v_vs.is_proved() && v_vs.achieved_rung == Some(RungId::Rung4));

    // P0-2B: Nested `Tuple([ParametricShape])` respects `parametric_naturality_safe = false` in Rung 1 & Rung 6!
    let tup_param = BinderDomain::Tuple(vec![BinderDomain::ParametricShape {
        type_var: t_var,
        arity: 2,
    }]);
    let mut r6_param = DischargeRequest::soundness(
        "p0_2b_r6_param_unsafe",
        vec![
            ObligationBinder::new(x, tup_param),
            ib(n).with_explicit_bmc_bound(Int::zero(), Int::one()),
        ],
        ProofExpr::eq(v(x), v(x)),
    );
    r6_param.parametric_naturality_safe = false;
    // Use non-trivial goal so Rung 2 doesn't close by syntactic `lhs == rhs`:
    r6_param.goal = ProofExpr::eq(v(x), ProofExpr::Tuple(vec![lit(0)]));
    let v_r6p = discharge_obligation(&r6_param, &cfg);
    assert!(!v_r6p.is_proved() && !v_r6p.is_refuted());

    // P0-2B: Rung 6 intersects `explicit_bmc_bound(-5, 15)` with `IntRange{0..=10}` (NO false refutation at -5!).
    let bmc_inter = DischargeRequest::soundness(
        "p0_2b_bmc_intersect",
        vec![
            ObligationBinder::new(
                x,
                BinderDomain::IntRange {
                    lo: Int::zero(),
                    hi: Int::from(10),
                },
            )
            .with_explicit_bmc_bound(Int::from(-5), Int::from(15)),
            ib(n).with_explicit_bmc_bound(Int::zero(), Int::one()),
        ],
        ge(add(mul(v(n), v(n)), v(x)), lit(0)),
    );
    let v_bi = discharge_obligation(&bmc_inter, &cfg);
    assert!(!v_bi.is_refuted());
    assert!(matches!(v_bi.grade, ObligationGrade::Bounded { .. }));

    // P0-2C: `collect_vars` does NOT hide free `x` in `let x = x + 1 in x`.
    let let_free = DischargeRequest::soundness(
        "p0_2c_let_free",
        vec![ib(x)],
        ProofExpr::eq(
            ProofExpr::Let {
                name: x,
                value: Box::new(add(v(x), lit(1))),
                body: Box::new(v(x)),
            },
            lit(1),
        ),
    );
    assert!(discharge_obligation(&let_free, &cfg).is_refuted());

    // P0-2C: Rung 3 rejects equal-size non-Call Binary 2-cycles (`x + y <-> x - y`).
    let mut r3_bin_cyc = DischargeRequest::soundness(
        "p0_2c_r3_bin_cycle",
        vec![ib(x), ib(n)],
        ProofExpr::call(f, vec![add(v(x), v(n))]),
    );
    r3_bin_cyc.rewrite_laws = vec![
        RewriteLawSpec {
            id: LawId(1),
            binders: vec![x, n],
            lhs: add(v(x), v(n)),
            rhs: sub(v(x), v(n)),
        },
        RewriteLawSpec {
            id: LawId(2),
            binders: vec![x, n],
            lhs: sub(v(x), v(n)),
            rhs: add(v(x), v(n)),
        },
    ];
    assert_eq!(
        discharge_obligation(&r3_bin_cyc, &cfg)
            .refusal
            .as_ref()
            .map(|r| &r.class),
        Some(&RefusalClass::CyclicRewriteSystem)
    );

    // P0-2C / PB21-P0-2: Rung 5 `Identity { identity_rank: 2 }` with clause rank == 2 stays Open (never Proved or witness-free Refuted)!
    let mut dl_id_tie = DischargeRequest::soundness(
        "p0_2c_dl_id_tie",
        vec![ib(x)],
        ProofExpr::eq(ProofExpr::call(g, vec![lit(0), v(x)]), v(x)),
    );
    dl_id_tie.decision_list = Some(DecisionListSpec {
        op: g,
        clauses: vec![
            DecisionClause {
                key_rank: 1,
                outcome: o1,
            },
            DecisionClause {
                key_rank: 2,
                outcome: o2,
            },
        ],
        claim: DecisionListClaim::Identity { identity_rank: 2 },
    });
    let v_id_tie = discharge_obligation(&dl_id_tie, &cfg);
    assert!(!v_id_tie.is_proved() && !v_id_tie.is_refuted());

    // P0-2C: Rung 7 empty finite domains do NOT fabricate bogus values or falsely refute!
    let no_r1 = DischargeConfig {
        max_eval_points: 0,
        ..cfg
    };
    for dom in [
        BinderDomain::FiniteAtoms(Vec::new()),
        BinderDomain::FiniteVals(Vec::new()),
        BinderDomain::IntRange {
            lo: Int::from(5),
            hi: Int::zero(),
        },
    ] {
        let req = DischargeRequest::soundness(
            "p0_2c_empty_dom",
            vec![ObligationBinder::new(x, dom)],
            ProofExpr::bool_lit(false),
        );
        let ver = discharge_obligation(&req, &no_r1);
        assert!(!ver.is_refuted() && ver.is_proved());
    }

    // P0-2C: Rung 7 shrinks strictly inside `IntRange{10..=20}` and preserves fixed `Tuple` arity!
    let r7_range = DischargeRequest::soundness(
        "p0_2c_r7_range_shrink",
        vec![ObligationBinder::new(
            x,
            BinderDomain::IntRange {
                lo: Int::from(10),
                hi: Int::from(20),
            },
        )],
        lt(v(x), lit(12)),
    );
    let v_r7r = discharge_obligation(&r7_range, &no_r1);
    let ce_r7r = v_r7r.refutation.ok_or("expected Rung 7 range refutation")?;
    assert_eq!(ce_r7r.bindings, vec![(x, ProofVal::Int(Int::from(12)))]);

    let r7_tup = DischargeRequest::soundness(
        "p0_2c_r7_tuple_arity",
        vec![ObligationBinder::new(
            x,
            BinderDomain::Tuple(vec![BinderDomain::Int, BinderDomain::Int]),
        )],
        ProofExpr::eq(v(x), ProofExpr::Tuple(vec![lit(999), lit(999)])),
    );
    let v_r7t = discharge_obligation(&r7_tup, &no_r1);
    let ce_r7t = v_r7t.refutation.ok_or("expected Rung 7 tuple refutation")?;
    assert!(matches!(
        &ce_r7t.bindings[0].1,
        ProofVal::Tuple(es) if es.len() == 2
    ));
    Ok(())
}

#[test]
fn discharge_engine_verdict_types_eval_and_rung1_coverage() -> TestRes {
    let mut interner = Interner::new();
    let x = interner.intern("x");
    let y = interner.intern("y");
    let a1 = interner.intern("a1");
    let a2 = interner.intern("a2");
    let f = interner.intern("opaque_f");
    let cfg = DischargeConfig::default();

    assert_eq!(BinderDomain::Int.finite_cardinality(), None);
    assert!(BinderDomain::FiniteAtoms(Vec::new()).is_empty_domain());
    assert!(BinderDomain::FiniteVals(Vec::new()).is_empty_domain());
    assert!(
        BinderDomain::IntRange {
            lo: Int::from(5),
            hi: Int::from(2),
        }
        .is_empty_domain()
    );

    let mut law_ctx = LawContext::new();
    let opaque_goal = ProofExpr::call(f, vec![]);
    let ax_id = law_ctx.register_axiom(Vec::new(), opaque_goal.clone())?;
    let mut req_ax = DischargeRequest::soundness("ax_r8_only", vec![], opaque_goal.clone());
    req_ax.rung8_proof = Some(ProofTerm::Use {
        rule: ax_id,
        args: Vec::new(),
    });
    req_ax.law_ctx = Some(&law_ctx);
    let v_ax = discharge_obligation(&req_ax, &cfg);
    assert!(v_ax.is_proved() && v_ax.achieved_rung == Some(RungId::Rung8));
    assert_eq!(
        v_ax.policy_action(BuildPolicy::DEFAULT, ObligationCategory::SoundnessOrSafety),
        TierAction::Silent
    );

    let mut v_no_wit = v_ax.clone();
    v_no_wit.witness_term = None;
    assert!(build_witness_artifact(&v_no_wit, &req_ax)?.is_none());

    let mut req_fg = DischargeRequest::soundness("fg_waiver", vec![], opaque_goal);
    req_fg.waiver = Some(WaiverRecord {
        kind: WaiverKind::ForeignGranted,
        reason: "foreign contract".to_owned(),
        site: Span::synthetic(),
    });
    let v_fg = discharge_obligation(&req_fg, &cfg);
    assert_eq!(
        v_fg.policy_action(BuildPolicy::DEFAULT, ObligationCategory::SoundnessOrSafety),
        TierAction::Note
    );

    let mut r8_refl =
        DischargeRequest::soundness("r8_refl_only", vec![], ProofExpr::eq(lit(1), lit(1)));
    r8_refl.rung8_proof = Some(ProofTerm::Eval {
        domains: Vec::new(),
        max_points: 1,
    });
    r8_refl.law_ctx = Some(&law_ctx);
    let _ = discharge_obligation(&r8_refl, &cfg);

    let abs_ok = DischargeRequest::soundness(
        "eval_abs_sub_ne",
        vec![ObligationBinder::new(
            x,
            BinderDomain::IntRange {
                lo: Int::from(-2),
                hi: Int::from(2),
            },
        )],
        ProofExpr::binary(
            BinOp::And,
            ge(ProofExpr::unary(UnOp::Abs, sub(v(x), lit(0))), lit(0)),
            ProofExpr::binary(BinOp::Ne, add(v(x), lit(1)), v(x)),
        ),
    );
    assert!(discharge_obligation(&abs_ok, &cfg).is_proved());

    // Nested shadowing `Let` exercises `UnbindLet` restoring previous binding.
    let shadow_let = DischargeRequest::soundness(
        "eval_shadow_let",
        vec![],
        ProofExpr::Let {
            name: x,
            value: Box::new(lit(1)),
            body: Box::new(ProofExpr::Let {
                name: x,
                value: Box::new(lit(2)),
                body: Box::new(ProofExpr::eq(v(x), lit(2))),
            }),
        },
    );
    assert!(discharge_obligation(&shadow_let, &cfg).is_proved());

    let err_inner = ProofExpr::unary(UnOp::Not, lit(1));
    let bad_evals = vec![
        err_inner.clone(),
        ProofExpr::unary(UnOp::Neg, err_inner.clone()),
        ProofExpr::binary(BinOp::Add, lit(1), err_inner.clone()),
        ProofExpr::binary(BinOp::Add, err_inner.clone(), lit(1)),
        ProofExpr::Tuple(vec![err_inner.clone()]),
        ProofExpr::Let {
            name: x,
            value: Box::new(err_inner.clone()),
            body: Box::new(v(x)),
        },
        ProofExpr::If {
            cond: Box::new(err_inner),
            then_branch: Box::new(ProofExpr::Val(ProofVal::Bool(true))),
            else_branch: Box::new(ProofExpr::Val(ProofVal::Bool(false))),
        },
        ProofExpr::If {
            cond: Box::new(lit(1)),
            then_branch: Box::new(ProofExpr::Val(ProofVal::Bool(true))),
            else_branch: Box::new(ProofExpr::Val(ProofVal::Bool(false))),
        },
        ProofExpr::binary(BinOp::And, lit(1), ProofExpr::Val(ProofVal::Bool(true))),
        ProofExpr::binary(BinOp::Or, lit(1), ProofExpr::Val(ProofVal::Bool(true))),
        ProofExpr::binary(
            BinOp::Implies,
            lit(1),
            ProofExpr::Val(ProofVal::Bool(false)),
        ),
        ProofExpr::binary(BinOp::And, ProofExpr::Val(ProofVal::Bool(true)), lit(1)),
        ProofExpr::binary(BinOp::Or, ProofExpr::Val(ProofVal::Bool(false)), lit(1)),
        ProofExpr::binary(BinOp::Implies, ProofExpr::Val(ProofVal::Bool(true)), lit(1)),
        ProofExpr::binary(BinOp::Add, ProofExpr::Val(ProofVal::Bool(true)), lit(1)),
        ProofExpr::binary(BinOp::DivEuclid, lit(1), lit(0)),
        ProofExpr::unary(UnOp::Neg, ProofExpr::Val(ProofVal::Bool(true))),
        lit(7),
    ];
    for (i, g) in bad_evals.into_iter().enumerate() {
        let mut req = DischargeRequest::soundness(
            format!("bad_eval_{i}"),
            vec![ObligationBinder::new(x, BinderDomain::Bool)],
            g,
        );
        req.premises = if i == 0 { vec![lit(1)] } else { vec![] };
        assert!(!discharge_obligation(&req, &cfg).is_proved());
    }

    let mut mixed_ref = DischargeRequest::soundness(
        "r1_mixed_param_refute",
        vec![
            ObligationBinder::new(x, BinderDomain::FiniteAtoms(vec![a1, a2])),
            ObligationBinder::new(
                y,
                BinderDomain::ParametricShape {
                    type_var: y,
                    arity: 2,
                },
            ),
        ],
        ProofExpr::eq(v(x), ProofExpr::Val(ProofVal::Atom(a1))),
    );
    mixed_ref.parametric_naturality_safe = true;
    assert!(discharge_obligation(&mixed_ref, &cfg).is_refuted());

    let unbound_ground =
        DischargeRequest::soundness("eval_unbound", vec![], ProofExpr::eq(v(x), lit(1)));
    assert!(!discharge_obligation(&unbound_ground, &cfg).is_proved());

    let tup_int_req = DischargeRequest::soundness(
        "r1_tup_int",
        vec![ObligationBinder::new(
            x,
            BinderDomain::Tuple(vec![BinderDomain::Int]),
        )],
        ProofExpr::call(f, vec![v(x)]),
    );
    let _ = discharge_obligation(&tup_int_req, &cfg);
    Ok(())
}

#[test]
fn discharge_rung2_norm_poly_stirling_and_expr_util_coverage() -> TestRes {
    let mut interner = Interner::new();
    let x = interner.intern("x");
    let y = interner.intern("y");
    let z = interner.intern("z");
    let b = interner.intern("b");
    let a_sym = interner.intern("a_sym");
    let t_sym = interner.intern("t_sym");
    let pow_s = interner.intern("pow");
    let min_s = interner.intern("min");
    let max_s = interner.intern("max");
    let cfg = DischargeConfig {
        op_syms: OperatorSyms {
            pow: Some(pow_s),
            min: Some(min_s),
            max: Some(max_s),
        },
        ..DischargeConfig::default()
    };

    // `rung2.rs` + `expr_util.rs`: default_domain_val across Bool, Int, FiniteAtoms,
    // FiniteVals, IntRange (spanning 0, positive), ParametricShape, Tuple;
    // plus `validate_refutation` with residues + eq_steps + nonzero const diff.
    let mut multi_with_eq = DischargeRequest::soundness(
        "r2_multi_dom_refute",
        vec![
            ib(x),
            ib(y),
            ObligationBinder::new(b, BinderDomain::Bool),
            ObligationBinder::new(a_sym, BinderDomain::FiniteAtoms(vec![a_sym])),
            ObligationBinder::new(
                z,
                BinderDomain::FiniteVals(vec![ProofVal::Int(Int::from(3))]),
            ),
            ObligationBinder::new(
                t_sym,
                BinderDomain::Tuple(vec![
                    BinderDomain::IntRange {
                        lo: Int::from(-1),
                        hi: Int::from(1),
                    },
                    BinderDomain::IntRange {
                        lo: Int::from(5),
                        hi: Int::from(8),
                    },
                    BinderDomain::Int,
                    BinderDomain::ParametricShape {
                        type_var: t_sym,
                        arity: 2,
                    },
                ]),
            ),
        ],
        ProofExpr::eq(mod_e(sub(mul(v(x), v(x)), v(x)), lit(2)), lit(1)),
    );
    multi_with_eq.premises = vec![
        ProofExpr::eq(v(y), add(v(x), lit(2))),
        ProofExpr::eq(mod_e(v(x), lit(2)), lit(1)),
    ];
    assert!(discharge_obligation(&multi_with_eq, &cfg).is_refuted());

    // Also exercise `default_domain_val` returning None on empty IntRange inside unbounded Tuple!
    let empty_tup_ref = DischargeRequest::soundness(
        "r2_empty_tup_ref",
        vec![
            ib(x),
            ObligationBinder::new(
                t_sym,
                BinderDomain::Tuple(vec![
                    BinderDomain::Int,
                    BinderDomain::IntRange {
                        lo: Int::from(5),
                        hi: Int::from(2),
                    },
                ]),
            ),
        ],
        ProofExpr::eq(add(v(x), lit(1)), v(x)),
    );
    let _ = discharge_obligation(&empty_tup_ref, &cfg);

    // Also hit `try_poly_and_bilinear` nonzero constant refutation on pure Int binders!
    let poly_const_ref = DischargeRequest::soundness(
        "r2_poly_const_ref",
        vec![ib(x)],
        ProofExpr::eq(add(v(x), lit(1)), v(x)),
    );
    assert!(discharge_obligation(&poly_const_ref, &cfg).is_refuted());

    // `rung2.rs`: poly_const_ineq (`x + 5 >= x + 2`), BinOp::Gt (`x + 2 > x + 1`),
    // Unary(Neg) in normalize_poly & contains_nonlinear_poly.
    assert!(
        discharge_obligation(
            &DischargeRequest::soundness(
                "r2_const_ineq",
                vec![ib(x)],
                ge(add(v(x), lit(5)), add(v(x), lit(2))),
            ),
            &cfg
        )
        .is_proved()
    );
    assert!(
        discharge_obligation(
            &DischargeRequest::soundness(
                "r2_gt",
                vec![ib(x)],
                gt(add(v(x), lit(2)), add(v(x), lit(1))),
            ),
            &cfg
        )
        .is_proved()
    );
    assert!(
        discharge_obligation(
            &DischargeRequest::soundness(
                "r2_neg",
                vec![ib(x)],
                ProofExpr::eq(
                    ProofExpr::unary(UnOp::Neg, ProofExpr::unary(UnOp::Neg, v(x))),
                    v(x),
                ),
            ),
            &cfg
        )
        .is_proved()
    );
    assert!(
        discharge_obligation(
            &DischargeRequest::soundness(
                "r2_nonlin_un",
                vec![ib(x)],
                ProofExpr::eq(ProofExpr::unary(UnOp::Neg, mul(v(x), v(x))), lit(1)),
            ),
            &cfg
        )
        .is_refuted()
    );

    // `rung2_norm.rs`: CRT `TooLarge` (> 2^30) + blocked subsequent residue;
    // `is_factor_preserved_eq` overflow & symbolic pow; `predict_expansion_work` symbolic pow & base 1;
    // `try_lattice_normal_form` mismatched min/max, RHS poly shift, unequal sets.
    let mut crt_big = DischargeRequest::soundness(
        "r2_crt_too_large",
        vec![ib(x)],
        ProofExpr::eq(mod_e(v(x), lit(2)), lit(0)),
    );
    crt_big.premises = vec![
        ProofExpr::eq(mod_e(v(x), lit(1_000_003)), lit(1)),
        ProofExpr::eq(mod_e(v(x), lit(1_000_033)), lit(2)),
        ProofExpr::eq(mod_e(v(x), lit(7)), lit(3)),
    ];
    let _ = discharge_obligation(&crt_big, &cfg);

    let big_exp = ProofExpr::Val(ProofVal::Int(Int::from(i64::MAX)));
    let pow_ovf = ProofExpr::call(
        pow_s,
        vec![
            ProofExpr::call(
                pow_s,
                vec![
                    ProofExpr::call(pow_s, vec![v(x), big_exp.clone()]),
                    big_exp.clone(),
                ],
            ),
            big_exp,
        ],
    );
    let _ = discharge_obligation(
        &DischargeRequest::soundness("r2_pow_ovf", vec![ib(x)], ProofExpr::eq(pow_ovf, lit(1))),
        &cfg,
    );
    let sym_pow = ProofExpr::call(pow_s, vec![v(x), v(y)]);
    let _ = discharge_obligation(
        &DischargeRequest::soundness(
            "r2_sym_pow",
            vec![ib(x), ib(y)],
            ProofExpr::eq(sym_pow, ProofExpr::call(pow_s, vec![lit(1), lit(5)])),
        ),
        &cfg,
    );
    let lat_rhs = DischargeRequest::soundness(
        "r2_lat_rhs_shift",
        vec![ib(x), ib(y), ib(z)],
        ProofExpr::eq(
            add(ProofExpr::call(min_s, vec![v(x), v(y)]), v(z)),
            ProofExpr::call(min_s, vec![add(v(x), v(z)), add(v(y), v(z))]),
        ),
    );
    assert!(discharge_obligation(&lat_rhs, &cfg).is_proved());
    let lat_mix = DischargeRequest::soundness(
        "r2_lat_mix_mismatch",
        vec![ib(x), ib(y)],
        ProofExpr::eq(
            ProofExpr::call(min_s, vec![ProofExpr::call(max_s, vec![v(x), v(y)]), v(x)]),
            ProofExpr::call(min_s, vec![v(x), add(v(y), lit(1))]),
        ),
    );
    let _ = discharge_obligation(&lat_mix, &cfg);

    let lat_uneq = DischargeRequest::soundness(
        "r2_lat_uneq",
        vec![ib(x), ib(y), ib(z)],
        ProofExpr::eq(
            ProofExpr::call(min_s, vec![v(x), v(y)]),
            ProofExpr::call(min_s, vec![v(x), v(z)]),
        ),
    );
    let _ = discharge_obligation(&lat_uneq, &cfg);

    // `rung2_poly.rs`: `poly_mul` cancellation, tight `expansion_work_bound` limits in
    // `poly_add`/`poly_sub`/`poly_mul`/`check_bilinear_discharge`, and 7-var GF(2) ANF `And`/`Or`.
    let cancel = DischargeRequest::soundness(
        "r2_poly_cancel",
        vec![ib(x)],
        ProofExpr::eq(
            mul(add(v(x), lit(1)), sub(v(x), lit(1))),
            sub(mul(v(x), v(x)), lit(1)),
        ),
    );
    assert!(discharge_obligation(&cancel, &cfg).is_proved());

    for limit in [5u64, 60, 120, 130] {
        let mut tight = cfg;
        tight.expansion_work_bound = limit;
        let mut bil = DischargeRequest::soundness(
            format!("r2_bil_lim_{limit}"),
            vec![ib(x), ib(y), ib(z)],
            ge(add(add(v(x), v(y)), v(z)), lit(100)),
        );
        bil.premises = vec![
            ge(v(x), lit(0)),
            ge(v(y), lit(0)),
            ge(v(z), lit(0)),
            ge(add(v(x), v(y)), lit(0)),
        ];
        let _ = discharge_obligation(&bil, &tight);
    }

    // Trigger `poly_add`/`poly_sub`/`poly_mul` exceeding `limit = 3` via premises!
    let p_a = interner.intern("pa");
    let p_b = interner.intern("pb");
    let mut lim3 = cfg;
    lim3.expansion_work_bound = 3;
    let mut poly_lim = DischargeRequest::soundness(
        "r2_poly_ops_lim",
        vec![ib(x), ib(y), ib(z), ib(p_a), ib(p_b)],
        ge(v(x), lit(100)),
    );
    poly_lim.premises = vec![
        ge(add(add(add(v(x), v(y)), v(z)), v(p_a)), lit(0)),
        ge(sub(sub(sub(v(x), v(y)), v(z)), v(p_a)), lit(0)),
        ge(mul(add(v(x), v(y)), add(v(z), v(p_a))), lit(0)),
    ];
    let _ = discharge_obligation(&poly_lim, &lim3);

    // Force Rung 2 `try_bool_anf` (bypassing Rung 1 via `max_eval_points = 4` on 4 Bool vars!).
    let mut cfg_anf = cfg;
    cfg_anf.max_eval_points = 4;
    let bvars: Vec<SymId> = (0..4)
        .map(|i| interner.intern(&format!("bv_{i}")))
        .collect();
    let bbinders: Vec<ObligationBinder> = bvars
        .iter()
        .map(|&s| ObligationBinder::new(s, BinderDomain::Bool))
        .collect();
    let and_xy = ProofExpr::binary(BinOp::And, v(bvars[0]), v(bvars[1]));
    let anf_req = DischargeRequest::soundness(
        "r2_anf_4var_and_or",
        bbinders.clone(),
        ProofExpr::binary(
            BinOp::Or,
            and_xy.clone(),
            ProofExpr::unary(UnOp::Not, and_xy),
        ),
    );
    assert!(discharge_obligation(&anf_req, &cfg_anf).is_proved());
    let anf_bad_op = DischargeRequest::soundness(
        "r2_anf_bad_op",
        bbinders,
        ProofExpr::binary(BinOp::Add, v(bvars[0]), v(bvars[1])),
    );
    let _ = discharge_obligation(&anf_bad_op, &cfg_anf);

    // `stirling.rs`: explicit zero coeff, `var_syms: &[]` with non-empty kappa (`x % 2 == 0`),
    // exp > MAX_STIRLING_DEGREE (33), best_deg update, and out.len() > work_bound.
    let mut poly = std::collections::BTreeMap::new();
    poly.insert(vec![(x.raw(), 2u32)], Int::one());
    poly.insert(vec![(x.raw(), 1u32)], Int::from(-1));
    poly.insert(vec![(y.raw(), 1u32)], Int::zero());
    assert!(matches!(
        decide_stirling_congruence(&poly, &Int::from(2), &Int::one(), &[], 1024),
        StirlingCongruenceResult::Refuted { .. }
    ));
    let mut x_only = std::collections::BTreeMap::new();
    x_only.insert(vec![(x.raw(), 1u32)], Int::one());
    assert!(matches!(
        decide_stirling_congruence(&x_only, &Int::from(2), &Int::zero(), &[], 1024),
        StirlingCongruenceResult::Refuted { .. }
    ));
    let mut deg13 = std::collections::BTreeMap::new();
    deg13.insert(vec![(x.raw(), 33u32)], Int::one());
    assert_eq!(
        decide_stirling_congruence(&deg13, &Int::from(2), &Int::zero(), &[x], 1024),
        StirlingCongruenceResult::ExceedsBound
    );
    let mut best_poly = std::collections::BTreeMap::new();
    best_poly.insert(vec![(x.raw(), 1u32), (y.raw(), 1u32)], Int::one());
    best_poly.insert(vec![(y.raw(), 1u32)], Int::one());
    assert!(matches!(
        decide_stirling_congruence(&best_poly, &Int::from(2), &Int::zero(), &[x, y], 1024),
        StirlingCongruenceResult::Refuted { .. }
    ));
    let mut out_lim = std::collections::BTreeMap::new();
    out_lim.insert(vec![(x.raw(), 1u32)], Int::one());
    out_lim.insert(vec![(y.raw(), 1u32)], Int::one());
    out_lim.insert(vec![(z.raw(), 1u32)], Int::one());
    assert_eq!(
        decide_stirling_congruence(&out_lim, &Int::from(2), &Int::zero(), &[x, y, z], 2),
        StirlingCongruenceResult::ExceedsBound
    );
    let stir_exceed = DischargeRequest::soundness(
        "r2_stir_exceed",
        vec![ib(x)],
        ProofExpr::eq(mod_e(mul(v(x), v(x)), lit(2)), lit(0)),
    );
    let mut tight_s = cfg;
    tight_s.expansion_work_bound = 2;
    let _ = discharge_obligation(&stir_exceed, &tight_s);

    // `expr_util.rs`: subst_expr (shadowed + unshadowed Let) + collect_vars over Let/If/Unary/Tuple.
    let mut subst_req = DischargeRequest::soundness(
        "r2_subst_tuple_let_if",
        vec![ib(x), ib(y), ib(z)],
        ProofExpr::eq(
            ProofExpr::Let {
                name: x,
                value: Box::new(ProofExpr::Tuple(vec![v(x), v(y)])),
                body: Box::new(ProofExpr::Let {
                    name: z,
                    value: Box::new(v(y)),
                    body: Box::new(ProofExpr::If {
                        cond: Box::new(ProofExpr::eq(v(z), v(y))),
                        then_branch: Box::new(v(x)),
                        else_branch: Box::new(ProofExpr::Tuple(vec![
                            ProofExpr::unary(UnOp::Neg, v(y)),
                            v(z),
                        ])),
                    }),
                }),
            },
            ProofExpr::Tuple(vec![lit(0), v(y)]),
        ),
    );
    subst_req.premises = vec![
        ProofExpr::eq(v(x), lit(0)),
        ProofExpr::eq(
            v(z),
            ProofExpr::Let {
                name: b,
                value: Box::new(v(y)),
                body: Box::new(ProofExpr::Let {
                    name: b,
                    value: Box::new(v(b)),
                    body: Box::new(ProofExpr::If {
                        cond: Box::new(ProofExpr::Val(ProofVal::Bool(true))),
                        then_branch: Box::new(v(b)),
                        else_branch: Box::new(v(y)),
                    }),
                }),
            },
        ),
    ];
    assert!(!discharge_obligation(&subst_req, &cfg).is_refuted());
    Ok(())
}

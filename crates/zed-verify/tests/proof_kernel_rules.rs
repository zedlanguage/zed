#![forbid(unsafe_code)]
//! Soundness tests for `#cases`, `#induction`, `#reflect`, `#assume`,
//! grade non-escalation, zero hypothesis leakage, 1,500-deep iterative proofs,
//! and canonical binary codec round-trip / corruption rejection (`R6-03`).

use std::error::Error;

use zed_hash::Digest;
use zed_intern::SymId;
use zed_num::Int;
use zed_verify::{
    BinOp, CaseArm, CaseDomain, ChainKind, EvalBinding, EvalDomain, FarkasCert, FarkasStep, Grade,
    LawContext, LawId, LinearIneq, LinearProblem, PathStep, ProofError, ProofExpr, ProofKernel,
    ProofPath, ProofTerm, ProofVal, ReflectProc, RewriteDir, UnOp, VarDomain, expr_digest,
};

type TestRes = Result<(), Box<dyn Error>>;

const fn sym(n: u32) -> SymId {
    SymId(n)
}
const fn v(s: SymId) -> ProofExpr {
    ProofExpr::var(s)
}
fn i(n: i64) -> ProofExpr {
    ProofExpr::int_lit(n)
}
const fn bt(val: bool) -> ProofExpr {
    ProofExpr::bool_lit(val)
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
fn eq(a: ProofExpr, b: ProofExpr) -> ProofExpr {
    ProofExpr::eq(a, b)
}
fn le(a: ProofExpr, b: ProofExpr) -> ProofExpr {
    ProofExpr::le(a, b)
}
fn imp(a: ProofExpr, b: ProofExpr) -> ProofExpr {
    ProofExpr::implies(a, b)
}
fn not(a: ProofExpr) -> ProofExpr {
    ProofExpr::unary(UnOp::Not, a)
}
fn eval0() -> ProofTerm {
    ProofTerm::Eval {
        domains: vec![],
        max_points: 1,
    }
}

fn prove_hyp_law(ctx: &mut LawContext) -> Result<LawId, Box<dyn Error>> {
    let p = sym(900);
    // Verify axiom-free bool tautology under justified Bool domain, and register
    // general propositional hypothesis discharge rule.
    let bool_hyp = ProofExpr::or(eq(v(p), bt(true)), eq(v(p), bt(false)));
    let thm = ProofKernel::verify(
        ctx,
        &imp(bool_hyp.clone(), imp(v(p), v(p))),
        &ProofTerm::Implies {
            assume: Box::new(bool_hyp),
            then: Box::new(ProofTerm::Eval {
                domains: vec![EvalBinding {
                    var: p,
                    domain: EvalDomain::Bool,
                }],
                max_points: 16,
            }),
        },
    )?;
    assert_eq!(thm.grade(), Grade::Proved);
    Ok(ctx.register_axiom(vec![p], imp(v(p), v(p)))?)
}

#[test]
fn cases_induction_hypothesis_scoping_and_grade_non_escalation() -> TestRes {
    let mut ctx = LawContext::new();
    let hyp_law = prove_hyp_law(&mut ctx)?;
    let (x, n, tag, a_ok, a_err, p_fn) = (sym(30), sym(31), sym(32), sym(33), sym(34), sym(35));

    // 1. Cases(Bool) + Domain.
    let cond = le(v(x), i(0));
    let p_le5 = le(v(x), i(5));
    let dom_x_le5 = ProofTerm::Domain {
        var_map: vec![x],
        problem: Box::new(LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![LinearIneq::from_pairs(&[(0, 1)], 5)],
            goal: Some(LinearIneq::from_pairs(&[(0, 1)], 5)),
        }),
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::NegatedGoal,
                FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
            ],
        },
    };
    let bool_thm = ProofKernel::verify(
        &ctx,
        &imp(p_le5.clone(), p_le5.clone()),
        &ProofTerm::Implies {
            assume: Box::new(p_le5),
            then: Box::new(ProofTerm::Cases {
                on: Box::new(cond.clone()),
                domain: CaseDomain::Bool,
                arms: vec![
                    CaseArm {
                        value: ProofVal::Bool(true),
                        proof: dom_x_le5.clone(),
                    },
                    CaseArm {
                        value: ProofVal::Bool(false),
                        proof: dom_x_le5,
                    },
                ],
            }),
        },
    )?;
    assert_eq!(bool_thm.grade(), Grade::Proved);

    // 2. Cases(IntRange) justified by 0 <= x && x <= 1.
    let range_hyp = ProofExpr::and(le(i(0), v(x)), le(v(x), i(1)));
    let eval_01 = ProofTerm::Eval {
        domains: vec![EvalBinding {
            var: x,
            domain: EvalDomain::IntRange {
                lo: Int::zero(),
                hi: Int::one(),
            },
        }],
        max_points: 16,
    };
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &imp(range_hyp.clone(), eq(mul(v(x), v(x)), v(x))),
            &ProofTerm::Implies {
                assume: Box::new(range_hyp),
                then: Box::new(ProofTerm::Cases {
                    on: Box::new(v(x)),
                    domain: CaseDomain::IntRange {
                        lo: Int::zero(),
                        hi: Int::one(),
                    },
                    arms: vec![
                        CaseArm {
                            value: ProofVal::Int(Int::zero()),
                            proof: eval_01.clone(),
                        },
                        CaseArm {
                            value: ProofVal::Int(Int::one()),
                            proof: eval_01.clone(),
                        },
                    ],
                }),
            },
        )?
        .grade(),
        Grade::Proved
    );

    // 3. Cases(FiniteAtoms) justified by (tag == #ok) || (tag == #err).
    let atom_hyp = ProofExpr::or(
        eq(v(tag), ProofExpr::atom_lit(a_ok)),
        eq(v(tag), ProofExpr::atom_lit(a_err)),
    );
    let eval_atoms = ProofTerm::Eval {
        domains: vec![EvalBinding {
            var: tag,
            domain: EvalDomain::FiniteVals(vec![ProofVal::Atom(a_ok), ProofVal::Atom(a_err)]),
        }],
        max_points: 8,
    };
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &imp(atom_hyp.clone(), atom_hyp.clone()),
            &ProofTerm::Implies {
                assume: Box::new(atom_hyp),
                then: Box::new(ProofTerm::Cases {
                    on: Box::new(v(tag)),
                    domain: CaseDomain::FiniteAtoms(vec![a_ok, a_err]),
                    arms: vec![
                        CaseArm {
                            value: ProofVal::Atom(a_ok),
                            proof: eval_atoms.clone(),
                        },
                        CaseArm {
                            value: ProofVal::Atom(a_err),
                            proof: eval_atoms,
                        },
                    ],
                }),
            },
        )?
        .grade(),
        Grade::Proved
    );

    // Cases rejections: unjustified domains, duplicate arms, type-strict Eval fail-closed.
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &bt(true),
            &ProofTerm::Cases {
                on: Box::new(v(x)),
                domain: CaseDomain::IntRange {
                    lo: Int::zero(),
                    hi: Int::one(),
                },
                arms: vec![],
            }
        ),
        Err(ProofError::UnjustifiedCaseDomain)
    );
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &bt(true),
            &ProofTerm::Cases {
                on: Box::new(v(tag)),
                domain: CaseDomain::FiniteAtoms(vec![a_ok]),
                arms: vec![],
            }
        ),
        Err(ProofError::UnjustifiedCaseDomain)
    );
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &bt(true),
            &ProofTerm::Cases {
                on: Box::new(cond),
                domain: CaseDomain::Bool,
                arms: vec![
                    CaseArm {
                        value: ProofVal::Bool(true),
                        proof: eval0(),
                    },
                    CaseArm {
                        value: ProofVal::Bool(true),
                        proof: eval0(),
                    },
                ],
            }
        ),
        Err(ProofError::NonExhaustiveCases)
    );
    // Malicious Cases(on: int_var, Bool) + Eval fails closed even when x in 0..=1 is justified!
    let range_01 = ProofExpr::and(le(i(0), v(x)), le(v(x), i(1)));
    assert!(matches!(
        ProofKernel::verify(
            &ctx,
            &imp(range_01.clone(), bt(false)),
            &ProofTerm::Implies {
                assume: Box::new(range_01),
                then: Box::new(ProofTerm::Cases {
                    on: Box::new(v(x)),
                    domain: CaseDomain::Bool,
                    arms: vec![
                        CaseArm {
                            value: ProofVal::Bool(true),
                            proof: eval_01.clone(),
                        },
                        CaseArm {
                            value: ProofVal::Bool(false),
                            proof: eval_01,
                        },
                    ],
                }),
            }
        ),
        Err(ProofError::EvalFailed { .. })
    ));

    // 4. Natural-number Induction (both goal-guard and outer-Implies guard).
    let base_ax = ctx.register_axiom(vec![], ProofExpr::call(p_fn, vec![i(0)]))?;
    let step_ax = ctx.register_axiom(
        vec![n],
        imp(
            ProofExpr::call(p_fn, vec![v(n)]),
            ProofExpr::call(p_fn, vec![add(v(n), i(1))]),
        ),
    )?;
    let ind_goal = imp(
        ProofExpr::binary(BinOp::Ge, v(n), i(0)),
        ProofExpr::call(p_fn, vec![v(n)]),
    );
    let ind_proof = ProofTerm::Induction {
        on: n,
        base: Box::new(ProofTerm::Use {
            rule: base_ax,
            args: vec![],
        }),
        step: Box::new(ProofTerm::Use {
            rule: step_ax,
            args: vec![v(n)],
        }),
    };
    let ind_thm = ProofKernel::verify(&ctx, &ind_goal, &ind_proof)?;
    assert_eq!(ind_thm.grade(), Grade::Proved);
    assert_eq!(ind_thm.law_deps(), &[base_ax, step_ax]);

    let outer_ind = ProofTerm::Implies {
        assume: Box::new(le(i(0), v(n))),
        then: Box::new(ProofTerm::Induction {
            on: n,
            base: Box::new(eval0()),
            step: Box::new(ProofTerm::Domain {
                var_map: vec![n],
                problem: Box::new(LinearProblem {
                    domains: vec![VarDomain::Int],
                    premises: vec![LinearIneq::from_pairs(&[(0, -1)], 0)],
                    goal: Some(LinearIneq::from_pairs(&[(0, -1)], 1)),
                }),
                cert: FarkasCert {
                    steps: vec![
                        FarkasStep::Premise(0),
                        FarkasStep::NegatedGoal,
                        FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
                    ],
                },
            }),
        }),
    };
    assert_eq!(
        ProofKernel::verify(&ctx, &imp(le(i(0), v(n)), le(i(0), v(n))), &outer_ind)?.grade(),
        Grade::Proved
    );

    // Reject missing guard or ambient hyp mentioning `n`.
    assert_eq!(
        ProofKernel::verify(&ctx, &ProofExpr::call(p_fn, vec![v(n)]), &ind_proof),
        Err(ProofError::InvalidInduction { on: n })
    );
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &imp(eq(v(n), i(5)), ind_goal.clone()),
            &ProofTerm::Implies {
                assume: Box::new(eq(v(n), i(5))),
                then: Box::new(ind_proof),
            }
        ),
        Err(ProofError::InvalidInduction { on: n })
    );

    // 5. Grade non-escalation + Assume empty-reason rejection + zero hypothesis leakage.
    let assumed = ProofKernel::verify(
        &ctx,
        &ProofExpr::call(p_fn, vec![i(0)]),
        &ProofTerm::Assume {
            why: "waived".to_owned(),
        },
    )?;
    assert_eq!(assumed.grade(), Grade::Assumed);
    let assumed_law = ctx.register_theorem(vec![], &assumed)?;
    let ind_assumed = ProofKernel::verify(
        &ctx,
        &ind_goal,
        &ProofTerm::Induction {
            on: n,
            base: Box::new(ProofTerm::Use {
                rule: assumed_law,
                args: vec![],
            }),
            step: Box::new(ProofTerm::Use {
                rule: step_ax,
                args: vec![v(n)],
            }),
        },
    )?;
    assert_eq!(ind_assumed.grade(), Grade::Assumed);
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &bt(true),
            &ProofTerm::Assume {
                why: "  \t ".to_owned(),
            }
        ),
        Err(ProofError::EmptyAssumeReason)
    );

    let h_prop = ProofExpr::call(p_fn, vec![i(99)]);
    let q_prop = ProofExpr::call(p_fn, vec![i(100)]);
    let leak = ProofTerm::Chain {
        kind: ChainKind::Implication,
        claims: vec![h_prop.clone(), h_prop.clone(), q_prop.clone()],
        steps: vec![
            ProofTerm::Implies {
                assume: Box::new(h_prop.clone()),
                then: Box::new(ProofTerm::Use {
                    rule: hyp_law,
                    args: vec![h_prop.clone()],
                }),
            },
            ProofTerm::Use {
                rule: hyp_law,
                args: vec![h_prop],
            },
        ],
    };
    assert!(ProofKernel::verify(&ctx, &imp(q_prop.clone(), q_prop), &leak).is_err());
    Ok(())
}

#[test]
fn reflect_enforces_proof_grade_digest_goal_binding_and_poly_equality() -> TestRes {
    let mut ctx = LawContext::new();
    let (x, y) = (sym(40), sym(41));

    let sound_poly = ctx.register_axiom(vec![], bt(true))?;
    ctx.bind_reflect_proc(sound_poly, ReflectProc::NormalizedPolyEq)?;
    let sound_taut = ctx.register_axiom(vec![], bt(true))?;
    ctx.bind_reflect_proc(sound_taut, ReflectProc::Tautology)?;
    assert_eq!(
        ctx.bind_reflect_proc(LawId(999), ReflectProc::Tautology),
        Err(ProofError::UnknownLaw { law: LawId(999) })
    );

    let poly_goal = eq(
        mul(add(v(x), v(y)), sub(v(x), v(y))),
        sub(mul(v(x), v(x)), mul(v(y), v(y))),
    );
    let thm = ProofKernel::verify(
        &ctx,
        &poly_goal,
        &ProofTerm::Reflect {
            sound: sound_poly,
            formula: Box::new(poly_goal.clone()),
            formula_digest: expr_digest(&poly_goal),
        },
    )?;
    assert_eq!(thm.grade(), Grade::Proved);
    assert_eq!(thm.law_deps(), &[sound_poly]);

    let neg_poly = eq(
        add(
            ProofExpr::unary(UnOp::Neg, ProofExpr::unary(UnOp::Neg, v(x))),
            i(0),
        ),
        v(x),
    );
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &neg_poly,
            &ProofTerm::Reflect {
                sound: sound_poly,
                formula: Box::new(neg_poly.clone()),
                formula_digest: expr_digest(&neg_poly),
            },
        )?
        .grade(),
        Grade::Proved
    );

    for taut in [
        bt(true),
        not(bt(false)),
        not(ProofExpr::and(v(x), not(v(x)))),
        ProofExpr::or(v(x), not(v(x))),
        eq(v(x), v(x)),
        imp(ProofExpr::and(v(x), v(y)), v(x)),
        imp(v(x), ProofExpr::or(v(y), v(x))),
    ] {
        let t = ProofKernel::verify(
            &ctx,
            &taut,
            &ProofTerm::Reflect {
                sound: sound_taut,
                formula: Box::new(taut.clone()),
                formula_digest: expr_digest(&taut),
            },
        )?;
        assert_eq!(t.grade(), Grade::Proved);
    }

    let assumed = ProofKernel::verify(
        &ctx,
        &bt(true),
        &ProofTerm::Assume {
            why: "w".to_owned(),
        },
    )?;
    let assumed_sound = ctx.register_theorem(vec![], &assumed)?;
    ctx.bind_reflect_proc(assumed_sound, ReflectProc::Tautology)?;
    let checked_sound = ctx.register_checked_law(vec![], bt(true))?;
    ctx.bind_reflect_proc(checked_sound, ReflectProc::Tautology)?;

    for (law, grade) in [
        (assumed_sound, Grade::Assumed),
        (checked_sound, Grade::Checked),
    ] {
        assert_eq!(
            ProofKernel::verify(
                &ctx,
                &bt(true),
                &ProofTerm::Reflect {
                    sound: law,
                    formula: Box::new(bt(true)),
                    formula_digest: expr_digest(&bt(true)),
                }
            ),
            Err(ProofError::ReflectSoundnessNotProved { law, grade })
        );
    }

    let unbound = ctx.register_axiom(vec![], bt(true))?;
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &bt(true),
            &ProofTerm::Reflect {
                sound: unbound,
                formula: Box::new(bt(true)),
                formula_digest: expr_digest(&bt(true)),
            }
        ),
        Err(ProofError::ReflectNotBound { law: unbound })
    );
    assert!(matches!(
        ProofKernel::verify(
            &ctx,
            &bt(true),
            &ProofTerm::Reflect {
                sound: sound_taut,
                formula: Box::new(bt(true)),
                formula_digest: Digest::ZERO,
            }
        ),
        Err(ProofError::ReflectDigestMismatch { .. })
    ));
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &bt(false),
            &ProofTerm::Reflect {
                sound: sound_taut,
                formula: Box::new(bt(true)),
                formula_digest: expr_digest(&bt(true)),
            }
        ),
        Err(ProofError::ReflectFormulaGoalMismatch)
    );
    let false_poly = eq(
        mul(add(v(x), v(y)), add(v(x), v(y))),
        add(mul(v(x), v(x)), mul(v(y), v(y))),
    );
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &false_poly,
            &ProofTerm::Reflect {
                sound: sound_poly,
                formula: Box::new(false_poly.clone()),
                formula_digest: expr_digest(&false_poly),
            }
        ),
        Err(ProofError::ReflectDecisionFalse)
    );
    Ok(())
}

#[test]
fn rewrite_all_path_steps_subst_variants_and_rule_errors() -> TestRes {
    let mut ctx = LawContext::new();
    let (a, b, f) = (sym(70), sym(71), sym(72));
    let comm = ctx.register_axiom(vec![a, b], eq(add(v(a), v(b)), add(v(b), v(a))))?;
    let p_ab = add(i(1), i(2));
    let p_ba = add(i(2), i(1));

    let rw_cases: Vec<(ProofExpr, Vec<PathStep>)> = vec![
        (
            eq(
                ProofExpr::unary(UnOp::Neg, p_ab.clone()),
                ProofExpr::unary(UnOp::Neg, p_ba.clone()),
            ),
            vec![PathStep::BinaryLhs, PathStep::UnaryArg],
        ),
        (eq(p_ba.clone(), p_ab.clone()), vec![PathStep::BinaryRhs]),
        (
            eq(
                ProofExpr::If {
                    cond: Box::new(eq(p_ab.clone(), i(3))),
                    then_branch: Box::new(i(1)),
                    else_branch: Box::new(i(2)),
                },
                ProofExpr::If {
                    cond: Box::new(eq(p_ba.clone(), i(3))),
                    then_branch: Box::new(i(1)),
                    else_branch: Box::new(i(2)),
                },
            ),
            vec![PathStep::BinaryLhs, PathStep::IfCond, PathStep::BinaryLhs],
        ),
        (
            eq(
                ProofExpr::If {
                    cond: Box::new(bt(true)),
                    then_branch: Box::new(p_ab.clone()),
                    else_branch: Box::new(i(2)),
                },
                ProofExpr::If {
                    cond: Box::new(bt(true)),
                    then_branch: Box::new(p_ba.clone()),
                    else_branch: Box::new(i(2)),
                },
            ),
            vec![PathStep::BinaryLhs, PathStep::IfThen],
        ),
        (
            eq(
                ProofExpr::If {
                    cond: Box::new(bt(false)),
                    then_branch: Box::new(i(1)),
                    else_branch: Box::new(p_ab.clone()),
                },
                ProofExpr::If {
                    cond: Box::new(bt(false)),
                    then_branch: Box::new(i(1)),
                    else_branch: Box::new(p_ba.clone()),
                },
            ),
            vec![PathStep::BinaryLhs, PathStep::IfElse],
        ),
        (
            eq(
                ProofExpr::Tuple(vec![p_ab.clone()]),
                ProofExpr::Tuple(vec![p_ba.clone()]),
            ),
            vec![PathStep::BinaryLhs, PathStep::TupleElem(0)],
        ),
        (
            eq(
                ProofExpr::Let {
                    name: f,
                    value: Box::new(p_ab.clone()),
                    body: Box::new(v(f)),
                },
                ProofExpr::Let {
                    name: f,
                    value: Box::new(p_ba.clone()),
                    body: Box::new(v(f)),
                },
            ),
            vec![PathStep::BinaryLhs, PathStep::LetValue],
        ),
        (
            eq(
                ProofExpr::Let {
                    name: f,
                    value: Box::new(i(0)),
                    body: Box::new(p_ab.clone()),
                },
                ProofExpr::Let {
                    name: f,
                    value: Box::new(i(0)),
                    body: Box::new(p_ba.clone()),
                },
            ),
            vec![PathStep::BinaryLhs, PathStep::LetBody],
        ),
    ];
    for (goal, path) in rw_cases {
        assert_eq!(
            ProofKernel::verify(
                &ctx,
                &goal,
                &ProofTerm::Rewrite {
                    rule: comm,
                    direction: RewriteDir::LeftToRight,
                    at: ProofPath(path),
                    bindings: vec![(a, i(1)), (b, i(2))],
                }
            )?
            .grade(),
            Grade::Proved
        );
    }

    let cond_eq = ctx.register_axiom(vec![a], imp(le(v(a), i(0)), eq(v(a), i(0))))?;
    let hyp_eq = ProofExpr::call(f, vec![i(0)]);
    let goal_via_hyp = imp(
        le(v(a), i(0)),
        imp(hyp_eq.clone(), ProofExpr::call(f, vec![v(a)])),
    );
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &goal_via_hyp,
            &ProofTerm::Implies {
                assume: Box::new(le(v(a), i(0))),
                then: Box::new(ProofTerm::Implies {
                    assume: Box::new(hyp_eq),
                    then: Box::new(ProofTerm::Rewrite {
                        rule: cond_eq,
                        direction: RewriteDir::LeftToRight,
                        at: ProofPath(vec![PathStep::CallArg(0)]),
                        bindings: vec![(a, v(a))],
                    }),
                }),
            }
        )?
        .grade(),
        Grade::Proved
    );

    let big_law = ctx.register_axiom(
        vec![a],
        eq(
            ProofExpr::Tuple(vec![
                ProofExpr::unary(UnOp::Abs, v(a)),
                ProofExpr::If {
                    cond: Box::new(bt(true)),
                    then_branch: Box::new(ProofExpr::call(f, vec![v(a)])),
                    else_branch: Box::new(ProofExpr::Let {
                        name: a,
                        value: Box::new(v(a)),
                        body: Box::new(v(a)),
                    }),
                },
            ]),
            ProofExpr::Tuple(vec![
                ProofExpr::unary(UnOp::Abs, v(a)),
                ProofExpr::If {
                    cond: Box::new(bt(true)),
                    then_branch: Box::new(ProofExpr::call(f, vec![v(a)])),
                    else_branch: Box::new(ProofExpr::Let {
                        name: a,
                        value: Box::new(v(a)),
                        body: Box::new(v(a)),
                    }),
                },
            ]),
        ),
    )?;
    let inst_side = ProofExpr::Tuple(vec![
        ProofExpr::unary(UnOp::Abs, i(9)),
        ProofExpr::If {
            cond: Box::new(bt(true)),
            then_branch: Box::new(ProofExpr::call(f, vec![i(9)])),
            else_branch: Box::new(ProofExpr::Let {
                name: a,
                value: Box::new(i(9)),
                body: Box::new(v(a)),
            }),
        },
    ]);
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &eq(inst_side.clone(), inst_side),
            &ProofTerm::Use {
                rule: big_law,
                args: vec![i(9)],
            }
        )?
        .grade(),
        Grade::Proved
    );

    let checked_law = ctx.register_checked_law(vec![a], eq(v(a), v(a)))?;
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &eq(i(4), i(4)),
            &ProofTerm::Use {
                rule: checked_law,
                args: vec![i(4)],
            }
        )?
        .grade(),
        Grade::Checked
    );

    let non_eq = ctx.register_axiom(vec![], bt(true))?;
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &bt(true),
            &ProofTerm::Rewrite {
                rule: non_eq,
                direction: RewriteDir::LeftToRight,
                at: ProofPath(vec![]),
                bindings: vec![],
            }
        ),
        Err(ProofError::RewriteLawNotEquality { law: non_eq })
    );
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &bt(true),
            &ProofTerm::Rewrite {
                rule: comm,
                direction: RewriteDir::LeftToRight,
                at: ProofPath(vec![]),
                bindings: vec![(a, i(1)), (a, i(2))],
            }
        ),
        Err(ProofError::DuplicateBinder { var: a })
    );
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &bt(true),
            &ProofTerm::Rewrite {
                rule: comm,
                direction: RewriteDir::LeftToRight,
                at: ProofPath(vec![]),
                bindings: vec![(a, i(1))],
            }
        ),
        Err(ProofError::RewriteBindingsMismatch { law: comm })
    );
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &bt(true),
            &ProofTerm::Rewrite {
                rule: cond_eq,
                direction: RewriteDir::LeftToRight,
                at: ProofPath(vec![]),
                bindings: vec![(a, i(1))],
            }
        ),
        Err(ProofError::UnsatisfiedLawPremise {
            law: cond_eq,
            index: 0,
        })
    );
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &bt(true),
            &ProofTerm::Rewrite {
                rule: comm,
                direction: RewriteDir::LeftToRight,
                at: ProofPath(vec![PathStep::TupleElem(5)]),
                bindings: vec![(a, i(1)), (b, i(2))],
            }
        ),
        Err(ProofError::InvalidRewritePath)
    );
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &eq(i(1), i(2)),
            &ProofTerm::Rewrite {
                rule: comm,
                direction: RewriteDir::LeftToRight,
                at: ProofPath(vec![PathStep::BinaryLhs]),
                bindings: vec![(a, i(1)), (b, i(2))],
            }
        ),
        Err(ProofError::RewritePatternMismatch)
    );
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &eq(p_ab, i(99)),
            &ProofTerm::Rewrite {
                rule: comm,
                direction: RewriteDir::LeftToRight,
                at: ProofPath(vec![PathStep::BinaryLhs]),
                bindings: vec![(a, i(1)), (b, i(2))],
            }
        ),
        Err(ProofError::RewriteNotDischarged)
    );
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &bt(true),
            &ProofTerm::Use {
                rule: LawId(888),
                args: vec![],
            }
        ),
        Err(ProofError::UnknownLaw { law: LawId(888) })
    );
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &bt(false),
            &ProofTerm::Use {
                rule: non_eq,
                args: vec![],
            }
        ),
        Err(ProofError::UseGoalMismatch { law: non_eq })
    );

    // #1077 O(n) nested-Let substitution: 2,000 nested Lets instantiate cleanly in O(n)
    // and still detect capture at the innermost binder!
    let mut deep_let = eq(v(b), v(b));
    for k in (0..2_000u32).rev() {
        deep_let = ProofExpr::Let {
            name: sym(10_000 + k),
            value: Box::new(i(k as i64)),
            body: Box::new(deep_let),
        };
    }
    let deep_let_law = ctx.register_axiom(vec![b], deep_let)?;
    let mut expected_deep = eq(i(42), i(42));
    for k in (0..2_000u32).rev() {
        expected_deep = ProofExpr::Let {
            name: sym(10_000 + k),
            value: Box::new(i(k as i64)),
            body: Box::new(expected_deep),
        };
    }
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &expected_deep,
            &ProofTerm::Use {
                rule: deep_let_law,
                args: vec![i(42)],
            }
        )?
        .grade(),
        Grade::Proved
    );
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &bt(true),
            &ProofTerm::Use {
                rule: deep_let_law,
                args: vec![add(add(v(sym(11_999)), v(sym(11_997))), v(sym(11_998)))],
            }
        ),
        Err(ProofError::CaptureDetected { var: sym(11_997) })
    );
    Ok(())
}

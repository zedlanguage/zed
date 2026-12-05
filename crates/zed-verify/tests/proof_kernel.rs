#![forbid(unsafe_code)]
//! Soundness tests for `#eval`, `#domain`, `#rewrite`, `#chain`, `#use`,
//! `#implies`, and capture-avoiding substitution in [`zed_verify::proof_kernel`]
//! (`R6-03`).

use std::error::Error;

use zed_intern::SymId;
use zed_num::Int;
use zed_verify::{
    BinOp, CaseDomain, ChainKind, EvalBinding, EvalDomain, FarkasCert, FarkasStep, Grade,
    LawContext, LawId, LinearIneq, LinearProblem, PathStep, ProofError, ProofExpr, ProofKernel,
    ProofPath, ProofTerm, ProofVal, RewriteDir, UnOp, VarDomain,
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

#[test]
fn eval_constructor_ground_short_circuit_finite_domains_and_errors() -> TestRes {
    let ctx = LawContext::new();
    let (x, y, b) = (sym(1), sym(2), sym(3));

    let ground = eq(
        ProofExpr::Let {
            name: x,
            value: Box::new(i(-7)),
            body: Box::new(ProofExpr::If {
                cond: Box::new(ProofExpr::binary(BinOp::Lt, v(x), i(0))),
                then_branch: Box::new(ProofExpr::Tuple(vec![
                    ProofExpr::unary(UnOp::Abs, v(x)),
                    ProofExpr::binary(BinOp::DivEuclid, ProofExpr::unary(UnOp::Neg, v(x)), i(3)),
                    ProofExpr::binary(BinOp::ModEuclid, ProofExpr::unary(UnOp::Neg, v(x)), i(3)),
                ])),
                else_branch: Box::new(ProofExpr::Tuple(vec![])),
            }),
        },
        ProofExpr::Val(ProofVal::Tuple(vec![
            ProofVal::Int(Int::from(7)),
            ProofVal::Int(Int::from(2)),
            ProofVal::Int(Int::from(1)),
        ])),
    );
    let thm = ProofKernel::verify(&ctx, &ground, &eval0())?;
    assert_eq!(thm.grade(), Grade::Proved);
    assert_eq!(thm.prop(), &ground);
    assert!(thm.law_deps().is_empty());

    let dz = eq(ProofExpr::binary(BinOp::DivEuclid, i(1), i(0)), i(1));
    let sc = ProofExpr::and(
        imp(bt(false), dz.clone()),
        ProofExpr::and(
            not(ProofExpr::and(bt(false), dz.clone())),
            ProofExpr::or(bt(true), dz),
        ),
    );
    assert_eq!(
        ProofKernel::verify(&ctx, &sc, &eval0())?.grade(),
        Grade::Proved
    );

    let prod_hyp = ProofExpr::and(
        ProofExpr::and(le(i(-2), v(x)), le(v(x), i(2))),
        ProofExpr::and(
            ProofExpr::or(eq(v(b), bt(false)), eq(v(b), bt(true))),
            ProofExpr::or(
                eq(v(y), ProofExpr::atom_lit(sym(10))),
                eq(v(y), ProofExpr::atom_lit(sym(11))),
            ),
        ),
    );
    let prod_goal = imp(
        prod_hyp.clone(),
        imp(v(b), ProofExpr::binary(BinOp::Ne, mul(v(x), v(x)), i(-1))),
    );
    let prod_proof = ProofTerm::Implies {
        assume: Box::new(prod_hyp),
        then: Box::new(ProofTerm::Eval {
            domains: vec![
                EvalBinding {
                    var: x,
                    domain: EvalDomain::IntRange {
                        lo: Int::from(-2),
                        hi: Int::from(2),
                    },
                },
                EvalBinding {
                    var: b,
                    domain: EvalDomain::Bool,
                },
                EvalBinding {
                    var: y,
                    domain: EvalDomain::FiniteVals(vec![
                        ProofVal::Atom(sym(10)),
                        ProofVal::Atom(sym(11)),
                    ]),
                },
            ],
            max_points: 100,
        }),
    };
    assert_eq!(
        ProofKernel::verify(&ctx, &prod_goal, &prod_proof)?.grade(),
        Grade::Proved
    );

    let bad_hyp = ProofExpr::and(le(i(-1), v(x)), le(v(x), i(2)));
    let bad_goal = ProofExpr::binary(BinOp::Gt, v(x), i(0));
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &imp(bad_hyp.clone(), bad_goal.clone()),
            &ProofTerm::Implies {
                assume: Box::new(bad_hyp),
                then: Box::new(ProofTerm::Eval {
                    domains: vec![EvalBinding {
                        var: x,
                        domain: EvalDomain::IntRange {
                            lo: Int::from(-1),
                            hi: Int::from(2),
                        },
                    }],
                    max_points: 16,
                }),
            },
        ),
        Err(ProofError::EvalCounterexample {
            bindings: vec![(x, ProofVal::Int(Int::from(-1)))],
        })
    );

    // #1077 Eval soundness regressions: unjustified finite domains MUST be rejected!
    // Exploit A: (x >= 0) => (x == 0) via Eval(x in 0..=0).
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &imp(ProofExpr::binary(BinOp::Ge, v(x), i(0)), eq(v(x), i(0))),
            &ProofTerm::Implies {
                assume: Box::new(ProofExpr::binary(BinOp::Ge, v(x), i(0))),
                then: Box::new(ProofTerm::Eval {
                    domains: vec![EvalBinding {
                        var: x,
                        domain: EvalDomain::IntRange {
                            lo: Int::zero(),
                            hi: Int::zero(),
                        },
                    }],
                    max_points: 1,
                }),
            }
        ),
        Err(ProofError::UnjustifiedEvalDomain { var: x })
    );
    // Exploit B: x == 0 from empty LawContext via Eval(x in 0..=0) (would forge 1 == 0 via Use).
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &eq(v(x), i(0)),
            &ProofTerm::Eval {
                domains: vec![EvalBinding {
                    var: x,
                    domain: EvalDomain::IntRange {
                        lo: Int::zero(),
                        hi: Int::zero(),
                    },
                }],
                max_points: 1,
            }
        ),
        Err(ProofError::UnjustifiedEvalDomain { var: x })
    );
    // Exploit C: unjustified EvalDomain::Bool on unconstrained var.
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &ProofExpr::or(eq(v(b), bt(true)), eq(v(b), bt(false))),
            &ProofTerm::Eval {
                domains: vec![EvalBinding {
                    var: b,
                    domain: EvalDomain::Bool,
                }],
                max_points: 2,
            }
        ),
        Err(ProofError::UnjustifiedEvalDomain { var: b })
    );
    // Exploit D: partial FiniteVals omitting a disjunct from active hypothesis.
    let two_atoms = ProofExpr::or(
        eq(v(y), ProofExpr::atom_lit(sym(10))),
        eq(v(y), ProofExpr::atom_lit(sym(11))),
    );
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &imp(two_atoms.clone(), eq(v(y), ProofExpr::atom_lit(sym(10)))),
            &ProofTerm::Implies {
                assume: Box::new(two_atoms),
                then: Box::new(ProofTerm::Eval {
                    domains: vec![EvalBinding {
                        var: y,
                        domain: EvalDomain::FiniteVals(vec![ProofVal::Atom(sym(10))]),
                    }],
                    max_points: 2,
                }),
            }
        ),
        Err(ProofError::UnjustifiedEvalDomain { var: y })
    );

    for fail_expr in [
        eq(ProofExpr::binary(BinOp::DivEuclid, i(5), i(0)), i(0)),
        eq(ProofExpr::binary(BinOp::ModEuclid, i(5), i(0)), i(0)),
        ProofExpr::call(sym(50), vec![i(1)]),
        i(42),
        not(i(1)),
        add(bt(true), i(1)),
        ProofExpr::and(i(1), bt(true)),
        ProofExpr::or(i(1), bt(false)),
        imp(i(1), bt(true)),
        ProofExpr::and(bt(true), i(1)),
        ProofExpr::If {
            cond: Box::new(i(1)),
            then_branch: Box::new(bt(true)),
            else_branch: Box::new(bt(false)),
        },
    ] {
        assert!(matches!(
            ProofKernel::verify(&ctx, &fail_expr, &eval0()),
            Err(ProofError::EvalFailed { .. })
        ));
    }

    assert_eq!(
        ProofKernel::verify(&ctx, &bad_goal, &eval0()),
        Err(ProofError::UnboundEvalVar { var: x })
    );
    let dup = ProofTerm::Eval {
        domains: vec![
            EvalBinding {
                var: x,
                domain: EvalDomain::Bool,
            },
            EvalBinding {
                var: x,
                domain: EvalDomain::Bool,
            },
        ],
        max_points: 16,
    };
    assert_eq!(
        ProofKernel::verify(&ctx, &bt(true), &dup),
        Err(ProofError::DuplicateBinder { var: x })
    );
    let empty_r = ProofTerm::Eval {
        domains: vec![EvalBinding {
            var: x,
            domain: EvalDomain::IntRange {
                lo: Int::from(5),
                hi: Int::from(2),
            },
        }],
        max_points: 16,
    };
    assert_eq!(
        ProofKernel::verify(&ctx, &bt(true), &empty_r),
        Err(ProofError::EmptyEvalDomain { var: x })
    );
    let empty_f = ProofTerm::Eval {
        domains: vec![EvalBinding {
            var: x,
            domain: EvalDomain::FiniteVals(vec![]),
        }],
        max_points: 16,
    };
    assert_eq!(
        ProofKernel::verify(&ctx, &bt(true), &empty_f),
        Err(ProofError::EmptyEvalDomain { var: x })
    );
    let big = ProofTerm::Eval {
        domains: vec![EvalBinding {
            var: x,
            domain: EvalDomain::IntRange {
                lo: Int::zero(),
                hi: Int::from(100),
            },
        }],
        max_points: 10,
    };
    assert!(matches!(
        ProofKernel::verify(&ctx, &bt(true), &big),
        Err(ProofError::EvalDomainTooLarge { .. })
    ));
    let zero_lim = ProofTerm::Eval {
        domains: vec![],
        max_points: 0,
    };
    assert!(matches!(
        ProofKernel::verify(&ctx, &bt(true), &zero_lim),
        Err(ProofError::EvalDomainTooLarge { .. })
    ));
    Ok(())
}

#[test]
fn domain_constructor_farkas_gomory_cut_and_anti_forgery_binding() -> TestRes {
    let ctx = LawContext::new();
    let (x, y) = (sym(10), sym(11));

    let hyp = ProofExpr::and(le(v(x), i(5)), le(v(y), v(x)));
    let problem = LinearProblem {
        domains: vec![VarDomain::Int, VarDomain::Int],
        premises: vec![
            LinearIneq::from_pairs(&[(0, 1)], 5),
            LinearIneq::from_pairs(&[(0, -1), (1, 1)], 0),
        ],
        goal: Some(LinearIneq::from_pairs(&[(1, 1)], 5)),
    };
    let cert = FarkasCert {
        steps: vec![
            FarkasStep::Premise(0),
            FarkasStep::Premise(1),
            FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
            FarkasStep::NegatedGoal,
            FarkasStep::add_scaled(Int::one(), 2, Int::one(), 3),
        ],
    };
    let dom_proof = ProofTerm::Implies {
        assume: Box::new(hyp.clone()),
        then: Box::new(ProofTerm::Domain {
            var_map: vec![x, y],
            problem: Box::new(problem),
            cert,
        }),
    };
    assert_eq!(
        ProofKernel::verify(&ctx, &imp(hyp.clone(), le(v(y), i(5))), &dom_proof)?.grade(),
        Grade::Proved
    );

    // Gomory-Chvatal integer cut: (2*x <= 5) => (x <= 2).
    let gc_hyp = le(mul(i(2), v(x)), i(5));
    let gc_thm = ProofKernel::verify(
        &ctx,
        &imp(gc_hyp.clone(), le(v(x), i(2))),
        &ProofTerm::Implies {
            assume: Box::new(gc_hyp),
            then: Box::new(ProofTerm::Domain {
                var_map: vec![x],
                problem: Box::new(LinearProblem {
                    domains: vec![VarDomain::Int],
                    premises: vec![LinearIneq::from_pairs(&[(0, 2)], 5)],
                    goal: Some(LinearIneq::from_pairs(&[(0, 1)], 2)),
                }),
                cert: FarkasCert {
                    steps: vec![
                        FarkasStep::Premise(0),
                        FarkasStep::gomory_cut(0, Int::from(2)),
                        FarkasStep::NegatedGoal,
                        FarkasStep::add_scaled(Int::one(), 1, Int::one(), 2),
                    ],
                },
            }),
        },
    )?;
    assert_eq!(gc_thm.grade(), Grade::Proved);

    // Infeasible contradictory active hypotheses with negated comparison + equality.
    let inf_hyp = ProofExpr::and(not(le(v(x), i(2))), eq(v(x), i(2)));
    let inf_thm = ProofKernel::verify(
        &ctx,
        &imp(inf_hyp.clone(), bt(false)),
        &ProofTerm::Implies {
            assume: Box::new(inf_hyp),
            then: Box::new(ProofTerm::Domain {
                var_map: vec![x],
                problem: Box::new(LinearProblem {
                    domains: vec![VarDomain::Int],
                    premises: vec![
                        LinearIneq::from_pairs(&[(0, -1)], -3),
                        LinearIneq::from_pairs(&[(0, 1)], 2),
                    ],
                    goal: None,
                }),
                cert: FarkasCert {
                    steps: vec![
                        FarkasStep::Premise(0),
                        FarkasStep::Premise(1),
                        FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
                    ],
                },
            }),
        },
    )?;
    assert_eq!(inf_thm.grade(), Grade::Proved);

    // Anti-forgery: fabricated dummy contradiction without active hypotheses rejected.
    let dummy = ProofTerm::Domain {
        var_map: vec![x],
        problem: Box::new(LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![
                LinearIneq::from_pairs(&[(0, 1)], 0),
                LinearIneq::from_pairs(&[(0, -1)], -1),
            ],
            goal: None,
        }),
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::Premise(1),
                FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
            ],
        },
    };
    assert_eq!(
        ProofKernel::verify(&ctx, &bt(false), &dummy),
        Err(ProofError::DomainUnboundPremise { index: 0 })
    );
    assert_eq!(
        ProofKernel::verify(&ctx, &imp(hyp, le(v(y), i(4))), &dom_proof),
        Err(ProofError::DomainGoalMismatch)
    );
    let bad_var = ProofTerm::Domain {
        var_map: vec![x],
        problem: Box::new(LinearProblem {
            domains: vec![VarDomain::Rat],
            premises: vec![],
            goal: None,
        }),
        cert: FarkasCert { steps: vec![] },
    };
    assert_eq!(
        ProofKernel::verify(&ctx, &bt(false), &bad_var),
        Err(ProofError::DomainInvalidVarMap)
    );
    Ok(())
}

#[test]
fn rewrite_chain_use_and_capture_avoidance() -> TestRes {
    let mut ctx = LawContext::new();
    let (a, b, f) = (sym(20), sym(21), sym(22));

    let add_comm = ctx.register_axiom(vec![a, b], eq(add(v(a), v(b)), add(v(b), v(a))))?;
    let rec = ctx.get(add_comm).ok_or("missing law")?;
    assert_eq!(rec.id(), add_comm);
    assert_eq!(rec.grade(), Grade::Axiom);
    assert_eq!(
        ctx.register_axiom(vec![a, a], bt(true)),
        Err(ProofError::DuplicateBinder { var: a })
    );

    let e1 = ProofExpr::call(f, vec![add(i(1), i(2))]);
    let e2 = ProofExpr::call(f, vec![add(i(2), i(1))]);
    let rw_ltr = ProofTerm::Rewrite {
        rule: add_comm,
        direction: RewriteDir::LeftToRight,
        at: ProofPath(vec![PathStep::BinaryLhs, PathStep::CallArg(0)]),
        bindings: vec![(a, i(1)), (b, i(2))],
    };
    let rw_rtl = ProofTerm::Rewrite {
        rule: add_comm,
        direction: RewriteDir::RightToLeft,
        at: ProofPath(vec![PathStep::BinaryLhs, PathStep::CallArg(0)]),
        bindings: vec![(a, i(1)), (b, i(2))],
    };
    let rw_thm = ProofKernel::verify(&ctx, &eq(e1.clone(), e2.clone()), &rw_ltr)?;
    assert_eq!(rw_thm.grade(), Grade::Proved);
    assert_eq!(rw_thm.law_deps(), &[add_comm]);

    let chain_thm = ProofKernel::verify(
        &ctx,
        &eq(e1.clone(), e1.clone()),
        &ProofTerm::Chain {
            kind: ChainKind::Equality,
            claims: vec![e1.clone(), e2, e1],
            steps: vec![rw_ltr, rw_rtl],
        },
    )?;
    assert_eq!(chain_thm.grade(), Grade::Proved);

    let step_law = ctx.register_axiom(
        vec![a],
        imp(
            ProofExpr::call(f, vec![v(a)]),
            ProofExpr::call(f, vec![add(v(a), i(1))]),
        ),
    )?;
    let c0 = ProofExpr::call(f, vec![i(0)]);
    let c1 = ProofExpr::call(f, vec![add(i(0), i(1))]);
    let c2 = ProofExpr::call(f, vec![add(add(i(0), i(1)), i(1))]);
    let imp_chain = ProofTerm::Chain {
        kind: ChainKind::Implication,
        claims: vec![c0.clone(), c1.clone(), c2.clone()],
        steps: vec![
            ProofTerm::Use {
                rule: step_law,
                args: vec![i(0)],
            },
            ProofTerm::Use {
                rule: step_law,
                args: vec![add(i(0), i(1))],
            },
        ],
    };
    assert_eq!(
        ProofKernel::verify(&ctx, &imp(c0.clone(), c2), &imp_chain)?.grade(),
        Grade::Proved
    );
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &imp(c0.clone(), c1.clone()),
            &ProofTerm::Implies {
                assume: Box::new(c0),
                then: Box::new(ProofTerm::Use {
                    rule: step_law,
                    args: vec![i(0)],
                }),
            },
        )?
        .grade(),
        Grade::Proved
    );
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &c1,
            &ProofTerm::Use {
                rule: step_law,
                args: vec![i(0)],
            }
        ),
        Err(ProofError::UnsatisfiedLawPremise {
            law: step_law,
            index: 0
        })
    );

    // Capture detection in Rewrite (LetBody) and Use (subst_expr into Let).
    let cap_goal = eq(
        ProofExpr::Let {
            name: a,
            value: Box::new(i(0)),
            body: Box::new(add(v(a), i(1))),
        },
        ProofExpr::Let {
            name: a,
            value: Box::new(i(0)),
            body: Box::new(add(i(1), v(a))),
        },
    );
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &cap_goal,
            &ProofTerm::Rewrite {
                rule: add_comm,
                direction: RewriteDir::LeftToRight,
                at: ProofPath(vec![PathStep::BinaryLhs, PathStep::LetBody]),
                bindings: vec![(a, v(a)), (b, i(1))],
            }
        ),
        Err(ProofError::CaptureDetected { var: a })
    );
    let let_law = ctx.register_axiom(
        vec![b],
        ProofExpr::Let {
            name: a,
            value: Box::new(i(1)),
            body: Box::new(eq(v(b), v(b))),
        },
    )?;
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &bt(true),
            &ProofTerm::Use {
                rule: let_law,
                args: vec![v(a)],
            }
        ),
        Err(ProofError::CaptureDetected { var: a })
    );

    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &bt(true),
            &ProofTerm::Rewrite {
                rule: LawId(999),
                direction: RewriteDir::LeftToRight,
                at: ProofPath(vec![]),
                bindings: vec![],
            }
        ),
        Err(ProofError::UnknownLaw { law: LawId(999) })
    );
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &bt(true),
            &ProofTerm::Chain {
                kind: ChainKind::Equality,
                claims: vec![i(0)],
                steps: vec![],
            }
        ),
        Err(ProofError::InvalidChainStructure)
    );
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &bt(true),
            &ProofTerm::Use {
                rule: add_comm,
                args: vec![i(1)],
            }
        ),
        Err(ProofError::LawArityMismatch {
            law: add_comm,
            expected: 2,
            found: 1
        })
    );
    Ok(())
}

#[test]
fn eval_and_linear_bind_complete_operators_and_edge_cases() -> TestRes {
    let ctx = LawContext::new();
    let (x, y) = (sym(60), sym(61));

    // Eval: Let shadowing an already-bound variable, If else-branch, Or(false,true),
    // Implies(true,true), Sub, Ge, Le, and huge BigInt IntRange ceiling.
    let shadow_expr = ProofExpr::Let {
        name: x,
        value: Box::new(i(10)),
        body: Box::new(ProofExpr::and(
            ProofExpr::Let {
                name: x,
                value: Box::new(i(3)),
                body: Box::new(ProofExpr::If {
                    cond: Box::new(ProofExpr::binary(BinOp::Ge, v(x), i(5))),
                    then_branch: Box::new(bt(false)),
                    else_branch: Box::new(eq(ProofExpr::binary(BinOp::Sub, i(10), v(x)), i(7))),
                }),
            },
            ProofExpr::and(
                eq(v(x), i(10)),
                ProofExpr::and(
                    ProofExpr::or(bt(false), bt(true)),
                    imp(bt(true), le(v(x), i(10))),
                ),
            ),
        )),
    };
    assert_eq!(
        ProofKernel::verify(&ctx, &shadow_expr, &eval0())?.grade(),
        Grade::Proved
    );

    let huge = Int::from(i64::MAX).add(&Int::from(100));
    assert!(matches!(
        ProofKernel::verify(
            &ctx,
            &bt(true),
            &ProofTerm::Eval {
                domains: vec![EvalBinding {
                    var: x,
                    domain: EvalDomain::IntRange {
                        lo: Int::zero(),
                        hi: huge,
                    },
                }],
                max_points: 16,
            }
        ),
        Err(ProofError::EvalDomainTooLarge { .. })
    ));

    // Linear bind: Lt, Ge, Gt, Not(Lt/Ge/Gt), unary Neg, Sub, 0*x, x*2, and non-linear x*y refusal.
    let rich_hyp = ProofExpr::and(
        ProofExpr::and(
            ProofExpr::binary(BinOp::Lt, v(x), i(5)),
            ProofExpr::binary(BinOp::Ge, v(x), i(0)),
        ),
        ProofExpr::and(
            ProofExpr::and(
                ProofExpr::binary(BinOp::Gt, v(y), i(0)),
                not(ProofExpr::binary(BinOp::Lt, v(y), i(1))),
            ),
            ProofExpr::and(
                ProofExpr::and(
                    not(ProofExpr::binary(
                        BinOp::Ge,
                        ProofExpr::unary(UnOp::Neg, v(x)),
                        i(1),
                    )),
                    not(ProofExpr::binary(
                        BinOp::Gt,
                        ProofExpr::binary(BinOp::Sub, mul(v(x), i(2)), mul(i(0), v(y))),
                        i(10),
                    )),
                ),
                ProofExpr::and(not(eq(v(x), i(99))), le(mul(v(x), v(y)), i(100))),
            ),
        ),
    );
    // Premises in rich_hyp include x <= 4 (from x < 5), -x <= 0 (from x >= 0),
    // -y <= -1 (from y > 0), 2x <= 10 (from !(2x - 0*y > 10)).
    // Prove x - y <= 3 via Farkas: (x <= 4) + (-y <= -1) -> x - y <= 3.
    let goal_sub = le(ProofExpr::binary(BinOp::Sub, v(x), v(y)), i(3));
    let dom_rich = ProofTerm::Implies {
        assume: Box::new(rich_hyp.clone()),
        then: Box::new(ProofTerm::Domain {
            var_map: vec![x, y],
            problem: Box::new(LinearProblem {
                domains: vec![VarDomain::Int, VarDomain::Int],
                premises: vec![
                    LinearIneq::from_pairs(&[(0, 1)], 4),
                    LinearIneq::from_pairs(&[(1, -1)], -1),
                    LinearIneq::from_pairs(&[(0, -1)], 0),
                    LinearIneq::from_pairs(&[(0, 2)], 10),
                ],
                goal: Some(LinearIneq::from_pairs(&[(0, 1), (1, -1)], 3)),
            }),
            cert: FarkasCert {
                steps: vec![
                    FarkasStep::Premise(0),
                    FarkasStep::Premise(1),
                    FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
                    FarkasStep::NegatedGoal,
                    FarkasStep::add_scaled(Int::one(), 2, Int::one(), 3),
                ],
            },
        }),
    };
    assert_eq!(
        ProofKernel::verify(&ctx, &imp(rich_hyp.clone(), goal_sub), &dom_rich)?.grade(),
        Grade::Proved
    );
    // Reject non-single-ineq goal (Eq) and non-linear goal.
    assert_eq!(
        ProofKernel::verify(&ctx, &imp(rich_hyp.clone(), eq(v(x), i(1))), &dom_rich),
        Err(ProofError::DomainGoalMismatch)
    );

    // Cover remaining linear_bind branches: var_map mismatch/duplicate, Farkas error,
    // cancelling affine terms (x + (-x) <= 0), unbound var/non-affine ops in hyps,
    // and atom-membership disjunction rejection paths.
    let extra_hyp = ProofExpr::and(
        ProofExpr::and(
            le(add(v(x), ProofExpr::unary(UnOp::Neg, v(x))), i(0)),
            ProofExpr::and(
                ProofExpr::binary(BinOp::Ne, v(x), i(1)),
                ProofExpr::and(
                    bt(true),
                    ProofExpr::and(
                        not(v(x)),
                        ProofExpr::and(
                            le(v(sym(999)), i(1)),
                            le(ProofExpr::binary(BinOp::DivEuclid, v(x), i(2)), i(1)),
                        ),
                    ),
                ),
            ),
        ),
        ProofExpr::and(
            eq(v(y), ProofExpr::atom_lit(sym(500))),
            ProofExpr::and(eq(v(x), i(5)), eq(v(x), ProofExpr::atom_lit(sym(501)))),
        ),
    );
    assert!(matches!(
        ProofKernel::verify(
            &ctx,
            &imp(extra_hyp.clone(), le(v(x), i(0))),
            &ProofTerm::Implies {
                assume: Box::new(extra_hyp.clone()),
                then: Box::new(ProofTerm::Domain {
                    var_map: vec![x],
                    problem: Box::new(LinearProblem {
                        domains: vec![VarDomain::Int],
                        premises: vec![LinearIneq::from_pairs(&[], 0)],
                        goal: Some(LinearIneq::from_pairs(&[(0, 1)], 0)),
                    }),
                    cert: FarkasCert { steps: vec![] },
                }),
            }
        ),
        Err(ProofError::Farkas(_))
    ));
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &bt(false),
            &ProofTerm::Domain {
                var_map: vec![x, y],
                problem: Box::new(LinearProblem {
                    domains: vec![VarDomain::Int],
                    premises: vec![],
                    goal: None,
                }),
                cert: FarkasCert { steps: vec![] },
            }
        ),
        Err(ProofError::DomainInvalidVarMap)
    );
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &bt(false),
            &ProofTerm::Domain {
                var_map: vec![x, x],
                problem: Box::new(LinearProblem {
                    domains: vec![VarDomain::Int, VarDomain::Int],
                    premises: vec![],
                    goal: None,
                }),
                cert: FarkasCert { steps: vec![] },
            }
        ),
        Err(ProofError::DomainInvalidVarMap)
    );
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &imp(extra_hyp.clone(), bt(true)),
            &ProofTerm::Implies {
                assume: Box::new(extra_hyp),
                then: Box::new(ProofTerm::Cases {
                    on: Box::new(v(x)),
                    domain: CaseDomain::FiniteAtoms(vec![sym(500)]),
                    arms: vec![],
                }),
            }
        ),
        Err(ProofError::UnjustifiedCaseDomain)
    );
    Ok(())
}

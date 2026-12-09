#![forbid(unsafe_code)]
//! Regression tests for hypothesis scoping across `#induction` (`R6-03`, `R6-R1-U1`).
//!
//! `#induction` temporarily hides the active `on >= 0` guards. They must be
//! restored at their original stack positions: restoring them on top lets an
//! enclosing scope's `PopHyps` discard the guard instead of its own
//! hypothesis, which then stays visible after its scope has ended.

use std::error::Error;

use zed_intern::SymId;
use zed_num::Int;
use zed_verify::{
    BinOp, CaseArm, CaseDomain, FarkasCert, FarkasStep, Grade, LawContext, LinearIneq,
    LinearProblem, ProofError, ProofExpr, ProofKernel, ProofTerm, ProofVal, UnOp, VarDomain,
};

type TestRes = Result<(), Box<dyn Error>>;

fn i(n: i64) -> ProofExpr {
    ProofExpr::int_lit(n)
}

fn ge(a: ProofExpr, b: ProofExpr) -> ProofExpr {
    ProofExpr::binary(BinOp::Ge, a, b)
}

/// `#domain` step that refutes the single premise row `0 <= -1` (the linear
/// form of the hypothesis `0 >= 1`) and ignores the goal.
fn refute_zero_ge_one() -> ProofTerm {
    ProofTerm::Domain {
        var_map: vec![],
        problem: Box::new(LinearProblem {
            domains: vec![],
            premises: vec![LinearIneq::from_pairs(&[], -1)],
            goal: None,
        }),
        cert: FarkasCert {
            steps: vec![FarkasStep::Premise(0)],
        },
    }
}

/// `#domain` step deriving `n >= 0` directly from an in-scope `n >= 0` guard.
fn prove_guard(n: SymId) -> ProofTerm {
    ProofTerm::Domain {
        var_map: vec![n],
        problem: Box::new(LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![LinearIneq::from_pairs(&[(0, -1)], 0)],
            goal: Some(LinearIneq::from_pairs(&[(0, -1)], 0)),
        }),
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::NegatedGoal,
                FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
            ],
        },
    }
}

/// Proof of `(n >= 0) => (0 == 1)` that is valid only if the case hypothesis
/// `0 >= 1` survives into the sibling arm `!(0 >= 1)`.
fn forged_proof(n: SymId) -> (ProofExpr, ProofTerm) {
    let guard = ge(ProofExpr::var(n), i(0));
    let absurd = ge(i(0), i(1));
    let goal = ProofExpr::implies(guard.clone(), ProofExpr::eq(i(0), i(1)));
    let proof = ProofTerm::Implies {
        assume: Box::new(guard),
        then: Box::new(ProofTerm::Cases {
            on: Box::new(absurd),
            domain: CaseDomain::Bool,
            arms: vec![
                CaseArm {
                    value: ProofVal::Bool(true),
                    proof: ProofTerm::Induction {
                        on: n,
                        base: Box::new(refute_zero_ge_one()),
                        step: Box::new(refute_zero_ge_one()),
                    },
                },
                CaseArm {
                    value: ProofVal::Bool(false),
                    proof: refute_zero_ge_one(),
                },
            ],
        }),
    };
    (goal, proof)
}

#[test]
fn induction_does_not_leak_case_hypothesis_into_sibling_arm() {
    let ctx = LawContext::new();
    let (goal, proof) = forged_proof(SymId(1));
    // The `false` arm holds only `n >= 0` and `!(0 >= 1)`; the cited premise
    // `0 >= 1` is out of scope there and must be rejected.
    assert_eq!(
        ProofKernel::verify(&ctx, &goal, &proof).map(|t| t.grade()),
        Err(ProofError::DomainUnboundPremise { index: 0 })
    );
}

#[test]
fn induction_restores_hidden_guard_for_later_steps() -> TestRes {
    // `(n >= 0) => (n >= 0)` via `#cases` whose `true` arm runs `#induction`
    // and whose `false` arm still relies on the outer guard `n >= 0`.
    let ctx = LawContext::new();
    let n = SymId(1);
    let guard = ge(ProofExpr::var(n), i(0));
    let absurd = ge(i(0), i(1));
    let goal = ProofExpr::implies(guard.clone(), guard.clone());
    let proof = ProofTerm::Implies {
        assume: Box::new(guard),
        then: Box::new(ProofTerm::Cases {
            on: Box::new(absurd),
            domain: CaseDomain::Bool,
            arms: vec![
                CaseArm {
                    value: ProofVal::Bool(true),
                    proof: ProofTerm::Induction {
                        on: n,
                        base: Box::new(refute_zero_ge_one()),
                        step: Box::new(refute_zero_ge_one()),
                    },
                },
                CaseArm {
                    value: ProofVal::Bool(false),
                    proof: prove_guard(n),
                },
            ],
        }),
    };
    let thm = ProofKernel::verify(&ctx, &goal, &proof)?;
    assert_eq!(thm.grade(), Grade::Proved);
    assert_ne!(
        ProofExpr::unary(UnOp::Not, ge(i(0), i(1))),
        ProofExpr::bool_lit(true)
    );
    Ok(())
}

#[test]
fn induction_restores_multiple_interleaved_hidden_guards_in_order() -> TestRes {
    // Stack before induction: `[n >= 0, H1 (0 == 0), n >= 0, H2 (0 >= 1)]`.
    // Both `n >= 0` guards are hidden around `#induction` and must merge back
    // at indices 0 and 2 so `Cases` pops `H2` (index 3) and never leaks it.
    let ctx = LawContext::new();
    let n = SymId(1);
    let guard = ge(ProofExpr::var(n), i(0));
    let h1 = ProofExpr::eq(i(0), i(0));
    let absurd = ge(i(0), i(1));
    let goal = ProofExpr::implies(
        guard.clone(),
        ProofExpr::implies(h1.clone(), ProofExpr::implies(guard.clone(), guard.clone())),
    );
    let proof = ProofTerm::Implies {
        assume: Box::new(guard.clone()),
        then: Box::new(ProofTerm::Implies {
            assume: Box::new(h1),
            then: Box::new(ProofTerm::Implies {
                assume: Box::new(guard),
                then: Box::new(ProofTerm::Cases {
                    on: Box::new(absurd),
                    domain: CaseDomain::Bool,
                    arms: vec![
                        CaseArm {
                            value: ProofVal::Bool(true),
                            proof: ProofTerm::Induction {
                                on: n,
                                base: Box::new(refute_zero_ge_one()),
                                step: Box::new(refute_zero_ge_one()),
                            },
                        },
                        CaseArm {
                            value: ProofVal::Bool(false),
                            proof: prove_guard(n),
                        },
                    ],
                }),
            }),
        }),
    };
    let thm = ProofKernel::verify(&ctx, &goal, &proof)?;
    assert_eq!(thm.grade(), Grade::Proved);
    Ok(())
}

#[test]
fn cases_int_range_rejects_u32_wrap_count_without_truncation() {
    let ctx = LawContext::new();
    let x = SymId(7);
    let lo_n: i64 = 0;
    let hi_n: i64 = 1_i64 << 32;
    let lo = Int::from(lo_n);
    let hi = Int::from(hi_n);
    let g_lo = ge(ProofExpr::var(x), i(lo_n));
    let g_hi = ge(i(hi_n), ProofExpr::var(x));
    let goal = ProofExpr::implies(
        g_lo.clone(),
        ProofExpr::implies(g_hi.clone(), ProofExpr::eq(i(0), i(1))),
    );
    let proof = ProofTerm::Implies {
        assume: Box::new(g_lo),
        then: Box::new(ProofTerm::Implies {
            assume: Box::new(g_hi),
            then: Box::new(ProofTerm::Cases {
                on: Box::new(ProofExpr::var(x)),
                domain: CaseDomain::IntRange { lo, hi },
                arms: vec![CaseArm {
                    value: ProofVal::Int(Int::zero()),
                    proof: refute_zero_ge_one(),
                }],
            }),
        }),
    };
    assert_eq!(
        ProofKernel::verify(&ctx, &goal, &proof),
        Err(ProofError::UnjustifiedCaseDomain)
    );
}

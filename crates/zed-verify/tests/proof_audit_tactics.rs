//! Functional & adversarial tests for the `R6-03/tactics-audit` certificate-
//! producing Omega/Presburger linear integer tactic and checked-in 5-scheme
//! `BilinearCert` conformance catalog.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_verify::{
    BILINEAR_CATALOG_PACKAGE, BilinearCatalogError, BinOp, FarkasConclusion, Grade,
    KernelOmegaOutcome, LawContext, LinearIneq, LinearProblem, OmegaRefusal, OmegaVerdict,
    OmegaWorkBudget, ProofExpr, ProofVal, ReplayContext, UnOp, VarDomain,
    all_bilinear_catalog_certs, bilinear_catalog_cert, build_bilinear_catalog_proof_artifact,
    de_groote_quat_8mul_cert, decode_bilinear_cert, decode_proof_artifact,
    decode_proof_artifact_text, encode_bilinear_cert, encode_proof_artifact,
    encode_proof_artifact_text, encode_proof_term, eval_bilinear_cert_exact,
    gauss_complex_3mul_cert, karatsuba_2limb_cert, prove_omega_contradiction,
    prove_presburger_linear, prove_presburger_with_kernel, strassen_winograd_2x2_cert,
    toom_cook_3way_cert, verify_bilinear_catalog, verify_farkas, verify_integer_assignment,
    verify_proof_artifact_replay_only, verify_proof_pin,
};

type TestRes = Result<(), Box<dyn Error>>;

fn make_chain_problem(n: usize, entail_goal: bool) -> LinearProblem {
    let mut premises = Vec::with_capacity(n + 1);
    premises.push(LinearIneq::from_pairs(&[(0, -1)], -10));
    for i in 0..(n - 1) {
        premises.push(LinearIneq::from_pairs(
            &[(i as u32, 1), ((i + 1) as u32, -1)],
            0,
        ));
    }
    let goal = if entail_goal {
        Some(LinearIneq::from_pairs(&[((n - 1) as u32, -1)], -10))
    } else {
        premises.push(LinearIneq::from_pairs(&[((n - 1) as u32, 1)], 9));
        None
    };
    LinearProblem {
        domains: vec![VarDomain::Int; n],
        premises,
        goal,
    }
}

#[test]
fn omega_presburger_tactic_proves_refutes_and_refuses_cleanly() -> TestRes {
    let def = OmegaWorkBudget::default();

    // 1. Chain contradiction & entailment (N = 64) produce compact verified FarkasCerts.
    let chain_unsat = make_chain_problem(64, false);
    match prove_presburger_linear(&chain_unsat, def) {
        OmegaVerdict::Proved {
            cert,
            conclusion,
            steps_used,
        } => {
            assert_eq!(conclusion, FarkasConclusion::Infeasible);
            assert!(steps_used <= 200);
            assert_eq!(
                verify_farkas(&chain_unsat, &cert)?,
                FarkasConclusion::Infeasible
            );
        }
        other => return Err(format!("expected Proved, got {other:?}").into()),
    }

    let chain_entail = make_chain_problem(64, true);
    match prove_presburger_linear(&chain_entail, def) {
        OmegaVerdict::Proved {
            cert, conclusion, ..
        } => {
            assert_eq!(conclusion, FarkasConclusion::EntailsGoal);
            assert_eq!(
                verify_farkas(&chain_entail, &cert)?,
                FarkasConclusion::EntailsGoal
            );
        }
        other => return Err(format!("expected Proved entailment, got {other:?}").into()),
    }

    // 2. Gomory-Chvatal GCD parity contradictions (2x == 1, 2x + 4y == 3, 6x + 9y == 7)
    let parity_cases = [
        (
            vec![VarDomain::Int],
            vec![
                LinearIneq::from_pairs(&[(0, 2)], 1),
                LinearIneq::from_pairs(&[(0, -2)], -1),
            ],
        ),
        (
            vec![VarDomain::Int, VarDomain::Int],
            vec![
                LinearIneq::from_pairs(&[(0, 2), (1, 4)], 3),
                LinearIneq::from_pairs(&[(0, -2), (1, -4)], -3),
            ],
        ),
        (
            vec![VarDomain::Int, VarDomain::Int],
            vec![
                LinearIneq::from_pairs(&[(0, 6), (1, 9)], 7),
                LinearIneq::from_pairs(&[(0, -6), (1, -9)], -7),
            ],
        ),
    ];
    for (doms, prems) in parity_cases {
        match prove_omega_contradiction(&prems, &doms, def) {
            OmegaVerdict::Proved {
                cert, conclusion, ..
            } => {
                assert_eq!(conclusion, FarkasConclusion::Infeasible);
                let prob = LinearProblem {
                    domains: doms,
                    premises: prems,
                    goal: None,
                };
                assert_eq!(verify_farkas(&prob, &cert)?, FarkasConclusion::Infeasible);
            }
            other => return Err(format!("expected parity Proved, got {other:?}").into()),
        }
    }

    // 3. Pugh's Omega gray-shadow diamond: 2x + y <= 2, -2x + y <= 0, y >= 1
    let gray_unsat = LinearProblem {
        domains: vec![VarDomain::Int, VarDomain::Int],
        premises: vec![
            LinearIneq::from_pairs(&[(0, 2), (1, 1)], 2),
            LinearIneq::from_pairs(&[(0, -2), (1, 1)], 0),
            LinearIneq::from_pairs(&[(1, -1)], -1),
        ],
        goal: None,
    };
    match prove_presburger_linear(&gray_unsat, def) {
        OmegaVerdict::Proved {
            cert, conclusion, ..
        } => {
            assert_eq!(conclusion, FarkasConclusion::Infeasible);
            assert_eq!(
                verify_farkas(&gray_unsat, &cert)?,
                FarkasConclusion::Infeasible
            );
        }
        other => return Err(format!("expected gray-shadow Proved, got {other:?}").into()),
    }

    // 4. Gray-shadow satisfiable Diophantine (2x + 3y == 5, y in [0, 3]) -> verified integer witness!
    let gray_sat = LinearProblem {
        domains: vec![VarDomain::Int, VarDomain::Int],
        premises: vec![
            LinearIneq::from_pairs(&[(0, 2), (1, 3)], 5),
            LinearIneq::from_pairs(&[(0, -2), (1, -3)], -5),
            LinearIneq::from_pairs(&[(1, -1)], 0),
            LinearIneq::from_pairs(&[(1, 1)], 3),
        ],
        goal: None,
    };
    match prove_presburger_linear(&gray_sat, def) {
        OmegaVerdict::Counterexample { assignment } => {
            assert!(verify_integer_assignment(&gray_sat, &assignment));
            let lhs = assignment[0]
                .mul(&Int::from(2))
                .add(&assignment[1].mul(&Int::from(3)));
            assert_eq!(lhs, Int::from(5));
        }
        other => return Err(format!("expected gray Counterexample, got {other:?}").into()),
    }

    // 5. Simple satisfiable problem with violated goal & verify_integer_assignment edge cases
    let sat_prob = LinearProblem {
        domains: vec![VarDomain::Int, VarDomain::Int],
        premises: vec![
            LinearIneq::from_pairs(&[(0, -1)], -1),
            LinearIneq::from_pairs(&[(1, 1)], -2),
            LinearIneq::from_pairs(&[], 5),
        ],
        goal: Some(LinearIneq::from_pairs(&[(0, 1)], 0)),
    };
    match prove_presburger_linear(&sat_prob, def) {
        OmegaVerdict::Counterexample { assignment } => {
            assert!(verify_integer_assignment(&sat_prob, &assignment));
        }
        other => return Err(format!("expected Counterexample, got {other:?}").into()),
    }
    assert!(!verify_integer_assignment(&sat_prob, &[Int::one()]));
    assert!(!verify_integer_assignment(
        &sat_prob,
        &[Int::zero(), Int::zero()]
    ));
    assert!(verify_integer_assignment(
        &sat_prob,
        &[Int::from(1), Int::from(-3)]
    ));
    assert!(!verify_integer_assignment(
        &LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![],
            goal: Some(LinearIneq::from_pairs(&[(0, 1)], 5)),
        },
        &[Int::from(3)],
    ));

    // 6. Trivial constant contradiction & trivial constant goal tautology
    let triv_contra = LinearProblem {
        domains: vec![],
        premises: vec![LinearIneq::from_pairs(&[], -1)],
        goal: None,
    };
    assert!(matches!(
        prove_presburger_linear(&triv_contra, def),
        OmegaVerdict::Proved { steps_used: 1, .. }
    ));
    let triv_goal = LinearProblem {
        domains: vec![],
        premises: vec![],
        goal: Some(LinearIneq::from_pairs(&[], 5)),
    };
    assert!(matches!(
        prove_presburger_linear(&triv_goal, def),
        OmegaVerdict::Proved {
            conclusion: FarkasConclusion::EntailsGoal,
            steps_used: 1,
            ..
        }
    ));

    // 7. Mixed Int + Rat contradiction works; Rat goal & 2*rat==1 refuse cleanly!
    let rat_unsat = LinearProblem {
        domains: vec![VarDomain::Rat],
        premises: vec![
            LinearIneq::from_pairs(&[(0, 1)], 2),
            LinearIneq::from_pairs(&[(0, -1)], -3),
        ],
        goal: None,
    };
    assert!(matches!(
        prove_presburger_linear(&rat_unsat, def),
        OmegaVerdict::Proved { .. }
    ));
    let rat_goal = LinearProblem {
        domains: vec![VarDomain::Rat],
        premises: vec![],
        goal: Some(LinearIneq::from_pairs(&[(0, 1)], 2)),
    };
    assert!(matches!(
        prove_presburger_linear(&rat_goal, def),
        OmegaVerdict::Refused(OmegaRefusal::NonIntegerGoal { var: 0 })
    ));
    let rat_half = LinearProblem {
        domains: vec![VarDomain::Rat],
        premises: vec![
            LinearIneq::from_pairs(&[(0, 2)], 1),
            LinearIneq::from_pairs(&[(0, -2)], -1),
        ],
        goal: None,
    };
    assert!(matches!(
        prove_presburger_linear(&rat_half, def),
        OmegaVerdict::Refused(OmegaRefusal::UnresolvedIntegerShadow)
    ));

    // 8. Malformed problem & strict WorkBudget refusals
    let malformed = LinearProblem {
        domains: vec![VarDomain::Int],
        premises: vec![LinearIneq::from_pairs(&[(5, 1)], 0)],
        goal: None,
    };
    assert!(matches!(
        prove_presburger_linear(&malformed, def),
        OmegaVerdict::Refused(OmegaRefusal::MalformedProblem(_))
    ));
    let tight_steps = OmegaWorkBudget::strict(2, 100, 64);
    assert!(matches!(
        prove_presburger_linear(&chain_unsat, tight_steps),
        OmegaVerdict::Refused(OmegaRefusal::BudgetExceeded { kind: "steps" })
    ));
    let tight_rows = OmegaWorkBudget::strict(1000, 2, 64);
    assert!(matches!(
        prove_presburger_linear(&chain_unsat, tight_rows),
        OmegaVerdict::Refused(OmegaRefusal::BudgetExceeded { kind: "rows" })
    ));
    let tight_bits = OmegaWorkBudget::strict(1000, 1000, 2);
    assert!(matches!(
        prove_presburger_linear(&chain_unsat, tight_bits),
        OmegaVerdict::Refused(OmegaRefusal::BudgetExceeded { kind: "coeff_bits" })
    ));

    // 9. ProofKernel bridge: prove_presburger_with_kernel produces sealed Theorem!
    let mut interner = Interner::new();
    let x = interner.intern("x");
    let y = interner.intern("y");
    let z = interner.intern("z");
    let law_ctx = LawContext::new();
    let hyps = vec![
        ProofExpr::binary(
            BinOp::And,
            ProofExpr::binary(BinOp::Le, ProofExpr::var(x), ProofExpr::var(y)),
            ProofExpr::binary(
                BinOp::Lt,
                ProofExpr::var(y),
                ProofExpr::binary(BinOp::Add, ProofExpr::var(z), ProofExpr::int_lit(1)),
            ),
        ),
        ProofExpr::binary(
            BinOp::Ge,
            ProofExpr::binary(BinOp::Mul, ProofExpr::int_lit(2), ProofExpr::var(x)),
            ProofExpr::binary(
                BinOp::Sub,
                ProofExpr::int_lit(10),
                ProofExpr::unary(UnOp::Neg, ProofExpr::int_lit(0)),
            ),
        ),
        ProofExpr::binary(BinOp::Gt, ProofExpr::var(z), ProofExpr::int_lit(-100)),
        ProofExpr::binary(
            BinOp::Eq,
            ProofExpr::binary(BinOp::Mul, ProofExpr::var(x), ProofExpr::int_lit(1)),
            ProofExpr::var(x),
        ),
        ProofExpr::binary(
            BinOp::Eq,
            ProofExpr::binary(BinOp::Mul, ProofExpr::int_lit(0), ProofExpr::var(x)),
            ProofExpr::int_lit(0),
        ),
    ];
    let goal = ProofExpr::binary(BinOp::Ge, ProofExpr::var(z), ProofExpr::int_lit(5));
    match prove_presburger_with_kernel(&law_ctx, &[x, y, z], &hyps, &goal, def)? {
        KernelOmegaOutcome::Proved {
            theorem,
            proof_term,
            cert,
        } => {
            assert_eq!(theorem.grade(), Grade::Proved);
            assert!(!cert.steps.is_empty());
            let _ = encode_proof_term(&proof_term);
        }
        other => return Err(format!("expected kernel Proved, got {other:?}").into()),
    }
    let bad_goal = ProofExpr::binary(BinOp::Ge, ProofExpr::var(z), ProofExpr::int_lit(50));
    assert!(matches!(
        prove_presburger_with_kernel(&law_ctx, &[x, y, z], &hyps, &bad_goal, def)?,
        KernelOmegaOutcome::Counterexample { .. }
    ));
    assert!(matches!(
        prove_presburger_with_kernel(&law_ctx, &[x, y, z], &hyps, &goal, tight_steps)?,
        KernelOmegaOutcome::Refused(OmegaRefusal::BudgetExceeded { .. })
    ));
    assert!(prove_presburger_with_kernel(&law_ctx, &[x, x], &hyps, &goal, def).is_err());
    let nonlin_goal = ProofExpr::binary(
        BinOp::Le,
        ProofExpr::binary(BinOp::Mul, ProofExpr::var(x), ProofExpr::var(y)),
        ProofExpr::int_lit(0),
    );
    assert!(prove_presburger_with_kernel(&law_ctx, &[x, y], &[], &nonlin_goal, def).is_err());
    Ok(())
}

#[test]
fn omega_and_kernel_bridge_edge_cases_and_gray_shadow_box() -> TestRes {
    let def = OmegaWorkBudget::default();

    // Tautological constant goal `0 <= 0` -> immediate contradiction on NegatedGoal.
    let taut = LinearProblem {
        domains: vec![VarDomain::Int],
        premises: vec![LinearIneq::from_pairs(&[(0, 1)], 5)],
        goal: Some(LinearIneq::from_pairs(&[], 0)),
    };
    assert!(matches!(
        prove_presburger_linear(&taut, def),
        OmegaVerdict::Proved { .. }
    ));

    // Malformed goal (variable index out of range).
    let bad_goal = LinearProblem {
        domains: vec![VarDomain::Int],
        premises: vec![],
        goal: Some(LinearIneq::from_pairs(&[(9, 1)], 0)),
    };
    assert!(matches!(
        prove_presburger_linear(&bad_goal, def),
        OmegaVerdict::Refused(OmegaRefusal::MalformedProblem(_))
    ));

    // verify_integer_assignment false branches: wrong len, premise violated, goal satisfied.
    let p = LinearProblem {
        domains: vec![VarDomain::Int],
        premises: vec![LinearIneq::from_pairs(&[(0, 1)], 5)],
        goal: Some(LinearIneq::from_pairs(&[(0, 1)], 3)),
    };
    assert!(!verify_integer_assignment(&p, &[]));
    assert!(!verify_integer_assignment(&p, &[Int::from(6)]));
    assert!(!verify_integer_assignment(&p, &[Int::from(2)]));
    assert!(verify_integer_assignment(&p, &[Int::from(4)]));

    // Gray-shadow box search with bounded slice (hitting `cand < l` / `cand > u` skips)
    // and zero-sample refusal (`UnresolvedIntegerShadow`).
    let dioph = LinearProblem {
        domains: vec![VarDomain::Int, VarDomain::Int],
        premises: vec![
            LinearIneq::from_pairs(&[(0, 2), (1, 3)], 5),
            LinearIneq::from_pairs(&[(0, -2), (1, -3)], -5),
            LinearIneq::from_pairs(&[(1, -1)], 0),
            LinearIneq::from_pairs(&[(1, 1)], 2),
        ],
        goal: None,
    };
    match prove_presburger_linear(&dioph, def) {
        OmegaVerdict::Counterexample { assignment } => {
            assert!(verify_integer_assignment(&dioph, &assignment));
        }
        other => return Err(format!("expected Counterexample for dioph, got {other:?}").into()),
    }
    let zero_box = OmegaWorkBudget {
        max_box_samples: 0,
        ..def
    };
    assert!(matches!(
        prove_presburger_linear(&dioph, zero_box),
        OmegaVerdict::Refused(OmegaRefusal::UnresolvedIntegerShadow)
    ));

    // Gray-shadow retry succeeding directly on back-substitution (`x=1, y=1`)
    // plus one-sided unbounded witnesses (`x >= 5`, `y <= -5`) and mixed Int/Rat shadow.
    let retry_ok = LinearProblem {
        domains: vec![VarDomain::Int, VarDomain::Int],
        premises: vec![
            LinearIneq::from_pairs(&[(0, 2), (1, 1)], 3),
            LinearIneq::from_pairs(&[(0, -2), (1, -1)], -3),
            LinearIneq::from_pairs(&[(0, -1)], -1),
            LinearIneq::from_pairs(&[(0, 1)], 2),
            LinearIneq::from_pairs(&[(1, -1)], 0),
            LinearIneq::from_pairs(&[(1, 1)], 3),
            LinearIneq::from_pairs(&[(1, 1)], 10),
        ],
        goal: None,
    };
    match prove_presburger_linear(&retry_ok, def) {
        OmegaVerdict::Counterexample { assignment } => {
            assert!(verify_integer_assignment(&retry_ok, &assignment));
        }
        other => return Err(format!("expected Counterexample for retry_ok, got {other:?}").into()),
    }
    let one_sided = LinearProblem {
        domains: vec![VarDomain::Int, VarDomain::Int, VarDomain::Int],
        premises: vec![
            LinearIneq::from_pairs(&[(0, -1)], -5),
            LinearIneq::from_pairs(&[(1, 1)], -5),
        ],
        goal: None,
    };
    match prove_presburger_linear(&one_sided, def) {
        OmegaVerdict::Counterexample { assignment } => {
            assert!(verify_integer_assignment(&one_sided, &assignment));
        }
        other => return Err(format!("expected Counterexample, got {other:?}").into()),
    }
    let mixed_gray = LinearProblem {
        domains: vec![VarDomain::Int, VarDomain::Rat],
        premises: vec![
            LinearIneq::from_pairs(&[(0, 2), (1, 3)], 5),
            LinearIneq::from_pairs(&[(0, -2), (1, -3)], -5),
            LinearIneq::from_pairs(&[(1, -1)], 0),
            LinearIneq::from_pairs(&[(1, 1)], 2),
        ],
        goal: None,
    };
    assert!(matches!(
        prove_presburger_linear(&mixed_gray, def),
        OmegaVerdict::Refused(OmegaRefusal::UnresolvedIntegerShadow)
    ));

    // Kernel bridge rejection cases: Eq goal, non-binary goal, unsupported BinOp/Val/relation.
    let mut interner = Interner::new();
    let x = interner.intern("x");
    let law_ctx = LawContext::new();
    let eq_goal = ProofExpr::binary(BinOp::Eq, ProofExpr::var(x), ProofExpr::int_lit(0));
    assert!(prove_presburger_with_kernel(&law_ctx, &[x], &[], &eq_goal, def).is_err());
    assert!(prove_presburger_with_kernel(&law_ctx, &[x], &[], &ProofExpr::var(x), def).is_err());
    let ne_goal = ProofExpr::binary(BinOp::Ne, ProofExpr::var(x), ProofExpr::int_lit(0));
    assert!(prove_presburger_with_kernel(&law_ctx, &[x], &[], &ne_goal, def).is_err());
    let nested_op_goal = ProofExpr::binary(
        BinOp::Le,
        ProofExpr::binary(BinOp::Le, ProofExpr::var(x), ProofExpr::int_lit(2)),
        ProofExpr::int_lit(1),
    );
    assert!(prove_presburger_with_kernel(&law_ctx, &[x], &[], &nested_op_goal, def).is_err());
    let bool_goal = ProofExpr::binary(
        BinOp::Le,
        ProofExpr::Val(ProofVal::Bool(true)),
        ProofExpr::int_lit(1),
    );
    assert!(prove_presburger_with_kernel(&law_ctx, &[x], &[], &bool_goal, def).is_err());

    // P0-1 regression: dropped non-linear / disequality / boolean hypotheses MUST
    // fail closed (`Refused`) instead of returning a spurious `Counterexample`, while
    // still permitting `Proved` when retained linear hypotheses suffice!
    let x_ne_0 = ProofExpr::binary(BinOp::Ne, ProofExpr::var(x), ProofExpr::int_lit(0));
    let x_ge_0 = ProofExpr::binary(BinOp::Ge, ProofExpr::var(x), ProofExpr::int_lit(0));
    let x_ge_1 = ProofExpr::binary(BinOp::Ge, ProofExpr::var(x), ProofExpr::int_lit(1));
    let x_ge_2 = ProofExpr::binary(BinOp::Ge, ProofExpr::var(x), ProofExpr::int_lit(2));
    let x_sq_eq_4 = ProofExpr::binary(
        BinOp::Eq,
        ProofExpr::binary(BinOp::Mul, ProofExpr::var(x), ProofExpr::var(x)),
        ProofExpr::int_lit(4),
    );
    let lit_false = ProofExpr::Val(ProofVal::Bool(false));
    assert!(matches!(
        prove_presburger_with_kernel(
            &law_ctx,
            &[x],
            &[x_ne_0.clone(), x_ge_0.clone()],
            &x_ge_1,
            def
        )?,
        KernelOmegaOutcome::Refused(OmegaRefusal::UnresolvedIntegerShadow)
    ));
    assert!(matches!(
        prove_presburger_with_kernel(&law_ctx, &[x], &[x_sq_eq_4, x_ge_0], &x_ge_2, def)?,
        KernelOmegaOutcome::Refused(OmegaRefusal::UnresolvedIntegerShadow)
    ));
    assert!(matches!(
        prove_presburger_with_kernel(&law_ctx, &[x], &[lit_false], &x_ge_1, def)?,
        KernelOmegaOutcome::Refused(OmegaRefusal::UnresolvedIntegerShadow)
    ));
    assert!(matches!(
        prove_presburger_with_kernel(&law_ctx, &[x], &[x_ne_0, x_ge_2], &x_ge_1, def)?,
        KernelOmegaOutcome::Proved { theorem, .. } if theorem.grade() == Grade::Proved
    ));

    // P0-2 regression: out-of-range variable index in premises or goal MUST return
    // `false` cleanly without panicking in `verify_integer_assignment`.
    let oob_prem = LinearProblem {
        domains: vec![VarDomain::Int],
        premises: vec![LinearIneq::from_pairs(&[(99, 1)], 0)],
        goal: None,
    };
    assert!(!verify_integer_assignment(&oob_prem, &[Int::zero()]));
    let oob_goal = LinearProblem {
        domains: vec![VarDomain::Int],
        premises: vec![LinearIneq::from_pairs(&[(0, 1)], 5)],
        goal: Some(LinearIneq::from_pairs(&[(99, 1)], 0)),
    };
    assert!(!verify_integer_assignment(&oob_goal, &[Int::zero()]));
    Ok(())
}

#[test]
fn bilinear_catalog_all_five_schemes_verify_eval_and_replay_artifact() -> TestRes {
    let reports = verify_bilinear_catalog()?;
    assert_eq!(reports.len(), 5);
    for (kind, rep) in &reports {
        assert_eq!(rep.rank_count, kind.expected_rank());
        assert_eq!(rep.ring_scope, kind.expected_ring_scope());
        assert!(!kind.name().is_empty());
        let cert = bilinear_catalog_cert(*kind);
        assert_eq!(cert.scale, Int::from(kind.expected_scale_denom()));
        let bytes = encode_bilinear_cert(&cert);
        assert_eq!(decode_bilinear_cert(&bytes)?, cert);
    }
    assert_eq!(all_bilinear_catalog_certs().len(), 5);

    let gc = gauss_complex_3mul_cert();
    assert_eq!(
        eval_bilinear_cert_exact(
            &gc,
            &[Int::from(7), Int::from(-5)],
            &[Int::from(3), Int::from(11)],
        )?,
        vec![Int::from(76), Int::from(62)]
    );
    assert!(matches!(
        eval_bilinear_cert_exact(&gc, &[Int::from(1)], &[Int::from(1), Int::from(2)]),
        Err(BilinearCatalogError::EvalDimMismatch { .. })
    ));

    let qc = de_groote_quat_8mul_cert();
    let (a0, a1, a2, a3) = (2i64, -3, 5, -7);
    let (b0, b1, b2, b3) = (11i64, 13, -17, 19);
    assert_eq!(
        eval_bilinear_cert_exact(
            &qc,
            &[Int::from(a0), Int::from(a1), Int::from(a2), Int::from(a3)],
            &[Int::from(b0), Int::from(b1), Int::from(b2), Int::from(b3)],
        )?,
        vec![
            Int::from(a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3),
            Int::from(a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2),
            Int::from(a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1),
            Int::from(a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0),
        ]
    );

    let kc = karatsuba_2limb_cert();
    assert_eq!(
        eval_bilinear_cert_exact(
            &kc,
            &[Int::from(4), Int::from(-9)],
            &[Int::from(6), Int::from(5)],
        )?,
        vec![Int::from(24), Int::from(-34), Int::from(-45)]
    );

    let tc = toom_cook_3way_cert();
    assert_eq!(
        eval_bilinear_cert_exact(
            &tc,
            &[Int::from(2), Int::from(-3), Int::from(5)],
            &[Int::from(7), Int::from(11), Int::from(-13)],
        )?,
        vec![
            Int::from(14),
            Int::from(1),
            Int::from(-24),
            Int::from(94),
            Int::from(-65),
        ]
    );

    let sc = strassen_winograd_2x2_cert();
    assert_eq!(
        eval_bilinear_cert_exact(
            &sc,
            &[Int::from(3), Int::from(-4), Int::from(5), Int::from(6)],
            &[Int::from(-2), Int::from(7), Int::from(8), Int::from(-9)],
        )?,
        vec![Int::from(-38), Int::from(57), Int::from(38), Int::from(-19)]
    );

    let (artifact, pin) = build_bilinear_catalog_proof_artifact()?;
    assert!(pin.contains(BILINEAR_CATALOG_PACKAGE));
    verify_proof_pin(&artifact, &pin)?;
    let bin = encode_proof_artifact(&artifact);
    assert_eq!(decode_proof_artifact(&bin)?, artifact);
    let txt = encode_proof_artifact_text(&artifact);
    let decoded_txt = decode_proof_artifact_text(&txt)?;
    assert_eq!(decoded_txt, artifact);
    let replay_ctx = ReplayContext::new().with_required_pin(&pin);
    let rep = verify_proof_artifact_replay_only(&decoded_txt, &replay_ctx)?;
    assert_eq!(rep.verified_subjects.len(), 5);
    assert_eq!(rep.grade, Grade::Proved);
    Ok(())
}

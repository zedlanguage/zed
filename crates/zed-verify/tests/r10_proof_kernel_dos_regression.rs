//! DoS regression and boundary-coverage tests for `ProofKernel` integer
//! bit-width and evaluation/verification step ceilings.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::{Domain, Hasher};
use zed_intern::SymId;
use zed_num::Int;
use zed_verify::proof_kernel::{MAX_EVAL_STEPS, MAX_PROOF_INT_BITS, MAX_PROOF_STEPS};
use zed_verify::{
    BinOp, ChainKind, EvalBinding, EvalDomain, Grade, LawContext, PROOF_KERNEL_VERSION,
    ProofCacheKey, ProofError, ProofExpr, ProofKernel, ProofKernelReplayInput, ProofTerm, ProofVal,
    ReplayContext, ReplayError, WitnessBlock, WitnessKind, ZedProofArtifact, decode_proof_term,
    encode_proof_term, expr_digest, verify_proof_artifact_replay_only,
};

type TestRes = Result<(), Box<dyn Error>>;

fn build_repeated_squaring_expr(squarings: u32) -> ProofExpr {
    let mut body = ProofExpr::eq(
        ProofExpr::var(SymId(100 + squarings)),
        ProofExpr::var(SymId(100 + squarings)),
    );
    for step in (1..=squarings).rev() {
        let prev = ProofExpr::var(SymId(100 + step - 1));
        body = ProofExpr::Let {
            name: SymId(100 + step),
            value: Box::new(ProofExpr::binary(BinOp::Mul, prev.clone(), prev)),
            body: Box::new(body),
        };
    }
    ProofExpr::Let {
        name: SymId(100),
        value: Box::new(ProofExpr::int_lit(2)),
        body: Box::new(body),
    }
}

#[test]
fn repeated_squaring_chain_and_proof_artifact_fail_closed_fast() -> TestRes {
    let ctx = LawContext::new();
    let eval_unit = ProofTerm::Eval {
        domains: vec![],
        max_points: 1,
    };

    // 15 squarings from 2 produces 2^(2^15) = 2^32768 (32,769 bits <= 65,536): accepted!
    let safe_sq = build_repeated_squaring_expr(15);
    assert_eq!(
        ProofKernel::verify(&ctx, &safe_sq, &eval_unit)?.grade(),
        Grade::Proved
    );

    // 24 squarings inside an untrusted Chain intermediate claim (2^(2^24) bits) fails closed
    // at squaring 16 without allocating multi-megabyte bigints.
    let bomb_claim = build_repeated_squaring_expr(24);
    let goal = ProofExpr::eq(ProofExpr::bool_lit(true), ProofExpr::bool_lit(true));
    let chain_bomb = ProofTerm::Chain {
        kind: ChainKind::Equality,
        claims: vec![
            ProofExpr::bool_lit(true),
            bomb_claim,
            ProofExpr::bool_lit(true),
        ],
        steps: vec![eval_unit.clone(), eval_unit],
    };
    let wire = encode_proof_term(&chain_bomb);
    let decoded = decode_proof_term(&wire)?;
    assert_eq!(
        ProofKernel::verify(&ctx, &goal, &decoded),
        Err(ProofError::EvalFailed {
            reason: "integer bit length exceeds proof kernel ceiling",
        })
    );

    // Full `.zed.proof` replay container rejects the untrusted witness fail-closed.
    let subj = expr_digest(&goal);
    let mut h = Hasher::new(Domain::Cert);
    h.write_str("proof_dos_neg_ctrl");
    let key = ProofCacheKey::new(subj, PROOF_KERNEL_VERSION, Vec::new(), vec![h.finish()]);
    let art = ZedProofArtifact::build(
        PROOF_KERNEL_VERSION,
        vec![(subj, key, WitnessBlock::new(WitnessKind::ProofKernel, wire))],
    )?;
    let rctx = ReplayContext::new().with_proof_kernel_input(
        subj,
        ProofKernelReplayInput {
            ctx: &ctx,
            goal: &goal,
            expected_min_grade: Grade::Proved,
        },
    );
    assert!(matches!(
        verify_proof_artifact_replay_only(&art, &rctx),
        Err(ReplayError::ProofKernelFailed { .. })
    ));
    Ok(())
}

#[test]
fn int_bit_ceiling_boundary_and_eval_and_proof_step_budgets() -> TestRes {
    let ctx = LawContext::new();
    let eval_unit = ProofTerm::Eval {
        domains: vec![],
        max_points: 1,
    };

    // Exact boundary: `2^65536 - 1` has 65,536 bits (accepted); `+ 1` has 65,537 bits (rejected).
    let shift = usize::try_from(MAX_PROOF_INT_BITS)?;
    let two_pow_cap = Int::from_bigint(num_bigint::BigInt::from(1u8) << shift);
    let max_ok = two_pow_cap.sub(&Int::one());
    assert_eq!(max_ok.bit_len(), MAX_PROOF_INT_BITS);
    assert_eq!(two_pow_cap.bit_len(), MAX_PROOF_INT_BITS + 1);

    let ok_goal = ProofExpr::eq(
        ProofExpr::binary(
            BinOp::Add,
            ProofExpr::Val(ProofVal::Int(max_ok.clone())),
            ProofExpr::int_lit(0),
        ),
        ProofExpr::Val(ProofVal::Int(max_ok.clone())),
    );
    assert!(ProofKernel::verify(&ctx, &ok_goal, &eval_unit).is_ok());

    let add_over = ProofExpr::eq(
        ProofExpr::binary(
            BinOp::Add,
            ProofExpr::Val(ProofVal::Int(max_ok)),
            ProofExpr::int_lit(1),
        ),
        ProofExpr::int_lit(0),
    );
    assert_eq!(
        ProofKernel::verify(&ctx, &add_over, &eval_unit),
        Err(ProofError::EvalFailed {
            reason: "integer bit length exceeds proof kernel ceiling",
        })
    );

    // Oversized literal inside Tuple, IntRange, and FiniteVals.
    let tup_over = ProofExpr::eq(
        ProofExpr::Val(ProofVal::Tuple(vec![ProofVal::Int(two_pow_cap.clone())])),
        ProofExpr::bool_lit(false),
    );
    assert!(ProofKernel::verify(&ctx, &tup_over, &eval_unit).is_err());

    let x = SymId(1);
    let range_term = ProofTerm::Eval {
        domains: vec![EvalBinding {
            var: x,
            domain: EvalDomain::IntRange {
                lo: two_pow_cap.clone(),
                hi: two_pow_cap.clone(),
            },
        }],
        max_points: 4,
    };
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &ProofExpr::eq(ProofExpr::var(x), ProofExpr::var(x)),
            &range_term
        ),
        Err(ProofError::EvalFailed {
            reason: "integer bit length exceeds proof kernel ceiling",
        })
    );

    let finite_term = ProofTerm::Eval {
        domains: vec![EvalBinding {
            var: x,
            domain: EvalDomain::FiniteVals(vec![ProofVal::Int(two_pow_cap)]),
        }],
        max_points: 4,
    };
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &ProofExpr::eq(ProofExpr::var(x), ProofExpr::var(x)),
            &finite_term
        ),
        Err(ProofError::EvalFailed {
            reason: "integer bit length exceeds proof kernel ceiling",
        })
    );

    // Evaluation step budget exhaustion across 16,384 Cartesian points * ~80 steps/point > MAX_EVAL_STEPS.
    let mut bool_hyps = Vec::new();
    let mut bool_domains = Vec::new();
    for k in 0..14u32 {
        let s = SymId(10 + k);
        bool_hyps.push(ProofExpr::or(
            ProofExpr::eq(ProofExpr::var(s), ProofExpr::bool_lit(false)),
            ProofExpr::eq(ProofExpr::var(s), ProofExpr::bool_lit(true)),
        ));
        bool_domains.push(EvalBinding {
            var: s,
            domain: EvalDomain::Bool,
        });
    }
    let mut wide_sum = ProofExpr::int_lit(0);
    for _ in 0..32 {
        wide_sum = ProofExpr::binary(BinOp::Add, wide_sum, ProofExpr::int_lit(1));
    }
    let step_goal = ProofExpr::implies(
        bool_hyps
            .into_iter()
            .reduce(ProofExpr::and)
            .unwrap_or_else(|| ProofExpr::bool_lit(true)),
        ProofExpr::eq(wide_sum, ProofExpr::int_lit(32)),
    );
    let step_proof = ProofTerm::Implies {
        assume: Box::new(match &step_goal {
            ProofExpr::Binary { lhs, .. } => lhs.as_ref().clone(),
            _ => ProofExpr::bool_lit(true),
        }),
        then: Box::new(ProofTerm::Eval {
            domains: bool_domains,
            max_points: 65_536,
        }),
    };
    assert!(MAX_EVAL_STEPS < 16_384 * 96);
    assert_eq!(
        ProofKernel::verify(&ctx, &step_goal, &step_proof),
        Err(ProofError::EvalFailed {
            reason: "evaluation step budget exceeded",
        })
    );

    // Proof verification worklist step budget exhaustion: Chain > MAX_PROOF_STEPS and worklist loop.
    let n_over = usize::try_from(MAX_PROOF_STEPS)? + 1;
    let t_true = ProofExpr::bool_lit(true);
    let huge_chain = ProofTerm::Chain {
        kind: ChainKind::Equality,
        claims: vec![t_true.clone(); n_over + 1],
        steps: vec![eval_unit.clone(); n_over],
    };
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &ProofExpr::eq(t_true.clone(), t_true.clone()),
            &huge_chain
        ),
        Err(ProofError::EvalFailed {
            reason: "proof verification step budget exceeded",
        })
    );

    let half = (usize::try_from(MAX_PROOF_STEPS)? / 2) + 2;
    let work_chain = ProofTerm::Chain {
        kind: ChainKind::Equality,
        claims: vec![t_true.clone(); half + 1],
        steps: vec![eval_unit; half],
    };
    assert_eq!(
        ProofKernel::verify(&ctx, &ProofExpr::eq(t_true.clone(), t_true), &work_chain),
        Err(ProofError::EvalFailed {
            reason: "proof verification step budget exceeded",
        })
    );
    Ok(())
}

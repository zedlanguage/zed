//! Adversarial pre-v0.0.1 soundness & certificate-forgery tests for `zed-verify`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_num::Int;
use zed_verify::egraph_verify::{
    CertAcOp, CertJustification, CertLawFlags, CertNode, CertSort, CertStep, CertTermId,
    CertUnaryOp, EGraphCert, EGraphVerifyError, VerifyPolicy, verify_egraph_cert,
};
use zed_verify::{
    Combine, FarkasCert, FarkasStep, LinearIneq, LinearObligationWitness, LinearProblem,
    LinearTerm, NumericEdgeWitness, SlotNumericWitness, TermCallEdge, TermEdgeOrigin, TermSizeEdge,
    TermSizeRel, TerminationCert, TerminationMemberSpec, TerminationProofWitness,
    TerminationSccCert, TerminationVerifyError, VarDomain, verify_termination_cert,
};

type TestRes = Result<(), Box<dyn Error>>;

fn member(name: &str, param_count: u32) -> TerminationMemberSpec {
    TerminationMemberSpec {
        name: name.to_owned(),
        param_count,
        own_frame_bytes: 32,
        has_heap_alloc: false,
        has_combinator_alloc: false,
        has_negative_mu_call: false,
        has_indirect_call: false,
        external_callees: Vec::new(),
    }
}

/// Forgery 1: Bypass `check_non_vacuous_premises` in standalone `verify_termination_cert`
/// by padding `[expected_goal, 0 <= 0]` (or `[expected_goal, expected_goal]`) and citing
/// both via `FarkasStep::Combine` so `premises.len() == 2` and `cited.len() == 2`.
#[test]
fn forged_two_premise_vacuous_floor_and_decrease_witness_is_rejected() {
    let floor_goal = LinearIneq {
        terms: vec![LinearTerm {
            var: 0,
            coeff: Int::from(-1),
        }],
        bound: Int::from(0),
    };
    let tautology = LinearIneq {
        terms: Vec::new(),
        bound: Int::from(0),
    };
    let floor_witness = LinearObligationWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![floor_goal.clone(), tautology],
            goal: Some(floor_goal),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::Premise(1),
                FarkasStep::Combine(Combine {
                    w1: Int::from(1),
                    r1: 0,
                    w2: Int::from(1),
                    r2: 1,
                    divisor: None,
                }),
                FarkasStep::NegatedGoal,
                FarkasStep::Combine(Combine {
                    w1: Int::from(1),
                    r1: 2,
                    w2: Int::from(1),
                    r2: 3,
                    divisor: None,
                }),
            ],
        },
    };
    let dec_goal = LinearIneq {
        terms: vec![
            LinearTerm {
                var: 0,
                coeff: Int::from(-1),
            },
            LinearTerm {
                var: 1,
                coeff: Int::from(1),
            },
        ],
        bound: Int::from(-1),
    };
    let dec_witness = LinearObligationWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int, VarDomain::Int],
            premises: vec![dec_goal.clone(), dec_goal.clone()],
            goal: Some(dec_goal),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::Premise(1),
                FarkasStep::Combine(Combine {
                    w1: Int::from(1),
                    r1: 0,
                    w2: Int::from(1),
                    r2: 1,
                    divisor: None,
                }),
                FarkasStep::NegatedGoal,
                FarkasStep::Combine(Combine {
                    w1: Int::from(1),
                    r1: 2,
                    w2: Int::from(2),
                    r2: 3,
                    divisor: None,
                }),
            ],
        },
    };
    let cert = TerminationCert::new(TerminationSccCert {
        scc_id: 9901,
        members: vec![member("diverge_forever", 1)],
        call_edges: vec![TermCallEdge {
            caller: 0,
            callee: 0,
            edges: vec![TermSizeEdge {
                src_param: 0,
                dst_param: 0,
                rel: TermSizeRel::Strict,
                origin: TermEdgeOrigin::NumericDiff,
            }],
            is_tail_call: true,
            numeric_witnesses: vec![SlotNumericWitness {
                src_param: 0,
                dst_param: 0,
                witness: NumericEdgeWitness::LinearDecrease {
                    lower_bound: Int::from(0),
                    floor: floor_witness,
                    decrease: dec_witness,
                },
            }],
        }],
        proof: TerminationProofWitness::NumericDescent {
            member_param: 0,
            lower_bound: Int::from(0),
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    let err = verify_termination_cert(&cert).expect_err(
        "forged two-premise vacuous linear witness must be rejected by verify_termination_cert",
    );
    assert!(
        matches!(err, TerminationVerifyError::VacuousLinearPremise { .. }),
        "expected VacuousLinearPremise, got {err:?}"
    );
}

/// Forgery 2: `AcCanonicalize` idempotent reduction `AcMulti(BitAnd, [t, t]) -> t`
/// where `t` contains a `Wipe` node silently elides one execution of `Wipe`.
#[test]
fn forged_ac_idempotent_reduction_dropping_duplicate_wipe_is_rejected() -> TestRes {
    let flags = CertLawFlags::EXACT_DEFAULT.with_bits(CertLawFlags::EXACT_BOOLEAN_BITWISE_BIT);
    let policy = VerifyPolicy {
        permitted_flags: flags,
        ..VerifyPolicy::default()
    };
    let mut cert = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::Unary(CertUnaryOp::Wipe, CertTermId(0)),
            CertNode::AcMulti(CertAcOp::BitAnd, vec![CertTermId(1), CertTermId(1)]),
        ],
        CertTermId(2),
        CertTermId(1),
        vec![CertStep {
            lhs: CertTermId(2),
            rhs: CertTermId(1),
            justification: CertJustification::AcCanonicalize { forward: true },
        }],
    )
    .with_var_sorts(vec![(0, CertSort::Int)]);
    cert.active_flags = flags;
    cert.restamp_digest();

    let err = verify_egraph_cert(&cert, &policy)
        .expect_err("AC idempotent reduction must not elide duplicate Wipe subterm");
    assert!(
        matches!(
            err,
            EGraphVerifyError::WipeElisionViolation { .. }
                | EGraphVerifyError::InvalidAcCanonicalize { .. }
        ),
        "expected wipe/AC rejection, got {err:?}"
    );
    Ok(())
}

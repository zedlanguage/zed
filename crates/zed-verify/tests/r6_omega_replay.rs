//! The integer cut is valid over integers even when its rational relaxation is open.
#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_verify::{
    BinOp, BinderDomain, DischargeConfig, DischargeRequest, Grade, LawContext, ObligationBinder,
    OmegaWorkBudget, ProofExpr, ProofKernelReplayInput, ProofTerm, ReplayContext, RungId,
    WitnessBlock, WitnessKind, ZedProofArtifact, discharge_obligation, encode_proof_term,
    expr_digest, verify_proof_artifact_replay_only,
};

#[test]
fn integer_cut_replays_only_for_the_original_proposition_and_valid_certificate()
-> Result<(), Box<dyn std::error::Error>> {
    let mut symbols = Interner::new();
    let x = symbols.intern("x");
    let y = symbols.intern("y");
    let sum = ProofExpr::binary(BinOp::Add, ProofExpr::var(x), ProofExpr::var(y));
    let premise = ProofExpr::le(
        ProofExpr::binary(BinOp::Mul, ProofExpr::int_lit(2), sum.clone()),
        ProofExpr::int_lit(5),
    );
    let goal = ProofExpr::le(sum.clone(), ProofExpr::int_lit(2));
    let mut req = DischargeRequest::soundness(
        "cut",
        vec![
            ObligationBinder::new(x, BinderDomain::Int),
            ObligationBinder::new(y, BinderDomain::Int),
        ],
        goal.clone(),
    );
    req.premises.push(premise.clone());
    let verdict = discharge_obligation(&req, &DischargeConfig::default());
    assert_eq!(verdict.achieved_rung, Some(RungId::Rung2));
    let proof = verdict
        .witness_artifact
        .ok_or("missing automatic artifact")?;
    let prop = ProofExpr::implies(premise, goal);
    let subject = expr_digest(&prop);
    let laws = LawContext::new();
    let replay = ReplayContext::new()
        .with_expected_subject(subject)
        .with_proof_kernel_input(
            subject,
            ProofKernelReplayInput {
                ctx: &laws,
                goal: &prop,
            },
        );
    assert_eq!(
        verify_proof_artifact_replay_only(&proof, &replay)?.grade,
        Grade::Proved
    );
    let mut term = verdict.witness_term.ok_or("missing witness")?;
    let ProofTerm::Implies { then, .. } = &mut term else {
        return Err("missing implication".into());
    };
    let ProofTerm::Domain { cert, .. } = then.as_mut() else {
        return Err("missing integer certificate".into());
    };
    cert.steps.pop();
    let bad = ZedProofArtifact::build(
        proof.kernel_version,
        vec![(
            subject,
            proof.subjects[0].cache_key.clone(),
            WitnessBlock::new(WitnessKind::ProofKernel, encode_proof_term(&term)),
        )],
    )?;
    assert!(verify_proof_artifact_replay_only(&bad, &replay).is_err());
    let exhausted = discharge_obligation(
        &req,
        &DischargeConfig {
            omega_budget: OmegaWorkBudget::strict(1, 1, 1),
            ..Default::default()
        },
    );
    assert!(!exhausted.is_proved());
    assert!(exhausted.witness_artifact.is_none());
    req.goal = ProofExpr::le(sum, ProofExpr::int_lit(1));
    let false_goal = discharge_obligation(&req, &DischargeConfig::default());
    assert_eq!(
        false_goal.refutation.ok_or("missing counterexample")?.rung,
        RungId::Rung2
    );
    assert!(false_goal.witness_artifact.is_none());
    Ok(())
}

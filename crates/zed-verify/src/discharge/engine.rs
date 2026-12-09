//! Top-level spec-fixed nine-rung obligation discharge orchestrator and
//! `ZedProofArtifact` witness hook (`design/04-06 §3 & §4.3`).

#![forbid(unsafe_code)]

use crate::discharge::expr_util::{RungOutcome, combine_premises_goal};
use crate::discharge::lattice::ObligationGrade;
use crate::discharge::rung1::run_rung1;
use crate::discharge::rung2::run_rung2;
use crate::discharge::rung3::run_rung3;
use crate::discharge::rung4_5::run_rung4;
use crate::discharge::rung5::run_rung5;
use crate::discharge::rung6_9::{run_rung6, run_rung7, run_rung8};
use crate::discharge::types::{DischargeConfig, DischargeRequest, RungId};
use crate::discharge::verdict::{DischargeVerdict, compute_obligation_digest};
use crate::proof_kernel::{encode_proof_term, expr_digest};
use crate::proof_replay::{
    PROOF_KERNEL_VERSION, ProofCacheKey, ReplayError, WitnessBlock, WitnessKind, ZedProofArtifact,
};
use crate::{
    BinderDomain, CounterexampleWitness, Grade, KernelOmegaOutcome, LawContext, ProofVal,
    prove_presburger_with_kernel,
};

pub use crate::discharge::rung6_9::{shrink_collection_halving, shrink_int_halving};

/// Runs the spec-fixed, deterministic, zero-wall-clock nine-rung discharge
/// ladder over `req` (`design/04-06 §3`).
///
/// Normative invariants enforced:
/// - Any refutation at rungs 1–7 halts rungs 1–7 immediately with a concrete witness.
/// - Proof grade halts rungs 1–7 immediately.
/// - A written or pinned Rung 8 `ProofTerm` is ALWAYS validated via `ProofKernel::verify`
///   even if an earlier rung already achieved proof grade (preventing stale proofs).
/// - Rung 9 records orthogonal `@assume` waivers beside the highest achieved grade,
///   emitting `unneeded_waiver = true` on already-proved obligations and NEVER excusing
///   any refutation.
#[must_use]
pub fn discharge_obligation(
    req: &DischargeRequest<'_>,
    config: &DischargeConfig,
) -> DischargeVerdict {
    let obligation_digest = compute_obligation_digest(&req.binders, &req.premises, &req.goal);
    let mut verdict = DischargeVerdict {
        obligation_digest,
        grade: ObligationGrade::Unknown,
        achieved_rung: None,
        rungs_attempted: Vec::new(),
        refutation: None,
        refusal: None,
        rung8_verified: None,
        waiver: None,
        unneeded_waiver: false,
        witness_term: None,
        witness_artifact: None,
    };

    run_rungs_1_to_7(req, config, &mut verdict);

    // Rung 8: ALWAYS validate written/pinned `ProofTerm` even if Rung 1-7 succeeded!
    if let Some(proof_term) = &req.rung8_proof {
        verdict.rungs_attempted.push(RungId::Rung8);
        match run_rung8(&req.premises, &req.goal, proof_term, req.law_ctx) {
            Ok((kgrade, thm_digest)) => {
                verdict.rung8_verified = Some(Ok(thm_digest));
                verdict.witness_term = Some(proof_term.clone());
                if kgrade >= Grade::Proved && !verdict.grade.is_proof_grade() {
                    verdict.grade = if kgrade == Grade::Axiom {
                        ObligationGrade::Axiom
                    } else {
                        ObligationGrade::Proved {
                            cert_digest: thm_digest,
                        }
                    };
                    verdict.achieved_rung = Some(RungId::Rung8);
                }
            }
            Err(err) => {
                verdict.rung8_verified = Some(Err(err));
            }
        }
    }

    if let Ok(artifact) = build_witness_artifact(&verdict, req) {
        verdict.witness_artifact = artifact;
    }

    // Rung 9: orthogonal waiver recorded beside achieved grade; never excuses refutation.
    if let Some(waiver) = &req.waiver {
        verdict.rungs_attempted.push(RungId::Rung9);
        verdict.waiver = Some(waiver.clone());
        if verdict.refutation.is_none()
            && !matches!(verdict.rung8_verified, Some(Err(_)))
            && verdict.grade.is_proof_grade()
        {
            verdict.unneeded_waiver = true;
        }
    }

    verdict
}

type RungStepFn = fn(&DischargeRequest<'_>, &DischargeConfig, &DischargeVerdict) -> RungOutcome;

fn rung_steps() -> [(RungId, RungStepFn); 7] {
    [
        (RungId::Rung1, |r, c, _| {
            run_rung1(
                &r.binders,
                &r.premises,
                &r.goal,
                r.parametric_naturality_safe,
                c,
            )
        }),
        (RungId::Rung2, |r, c, _| {
            let outcome = run_rung2(&r.binders, &r.premises, &r.goal, c);
            if matches!(outcome, RungOutcome::Open) {
                run_omega(r, c)
            } else {
                outcome
            }
        }),
        (RungId::Rung3, |r, c, _| {
            run_rung3(&r.binders, &r.premises, &r.goal, &r.rewrite_laws, c)
        }),
        (RungId::Rung4, |r, c, _| {
            run_rung4(
                &r.binders,
                &r.premises,
                &r.goal,
                r.induction_hint.as_ref(),
                &r.rewrite_laws,
                c,
            )
        }),
        (RungId::Rung5, |r, c, _| {
            run_rung5(
                &r.binders,
                &r.premises,
                &r.goal,
                r.decision_list.as_ref(),
                &r.rewrite_laws,
                c,
            )
        }),
        (RungId::Rung6, |r, c, _| {
            run_rung6(
                &r.binders,
                &r.premises,
                &r.goal,
                r.parametric_naturality_safe,
                c,
            )
        }),
        (RungId::Rung7, |r, c, v| {
            run_rung7(
                v.obligation_digest,
                &r.binders,
                &r.premises,
                &r.goal,
                r.parametric_naturality_safe,
                c,
            )
        }),
    ]
}

fn run_omega(req: &DischargeRequest<'_>, config: &DischargeConfig) -> RungOutcome {
    if req.binders.is_empty() || !req.binders.iter().all(|b| b.domain == BinderDomain::Int) {
        return RungOutcome::Open;
    }
    let vars: Vec<_> = req.binders.iter().map(|b| b.var).collect();
    let empty = LawContext::new();
    match prove_presburger_with_kernel(
        req.law_ctx.unwrap_or(&empty),
        &vars,
        &req.premises,
        &req.goal,
        config.omega_budget,
    ) {
        Ok(KernelOmegaOutcome::Proved {
            theorem,
            proof_term,
            ..
        }) => RungOutcome::Proved {
            grade: ObligationGrade::Proved {
                cert_digest: theorem.digest(),
            },
            witness: Some(proof_term),
        },
        Ok(KernelOmegaOutcome::Counterexample { assignment }) => {
            RungOutcome::Refuted(CounterexampleWitness {
                rung: RungId::Rung2,
                bindings: vars
                    .into_iter()
                    .zip(assignment.into_iter().map(ProofVal::Int))
                    .collect(),
                shrink_steps: 0,
                detail: "integer assignment refutes the linear obligation".to_owned(),
            })
        }
        _ => RungOutcome::Open,
    }
}

fn run_rungs_1_to_7(
    req: &DischargeRequest<'_>,
    config: &DischargeConfig,
    verdict: &mut DischargeVerdict,
) {
    for (rung, runner) in rung_steps() {
        verdict.rungs_attempted.push(rung);
        match runner(req, config, verdict) {
            RungOutcome::Proved { grade, witness } => {
                if grade.lattice_rank() > verdict.grade.lattice_rank() {
                    verdict.grade = grade;
                    verdict.achieved_rung = Some(rung);
                }
                if witness.is_some() {
                    verdict.witness_term = witness;
                }
                if verdict.grade.is_proof_grade() {
                    return;
                }
            }
            RungOutcome::Refuted(ce) => {
                verdict.refutation = Some(ce);
                return;
            }
            RungOutcome::Refused(refusal) => {
                verdict.refusal = Some(refusal);
            }
            RungOutcome::Open => {}
        }
    }
}

/// Packages a verified Omega or written kernel witness for replay.
/// # Errors
/// Propagates [`ReplayError`] if artifact construction fails validation.
pub fn build_witness_artifact(
    verdict: &DischargeVerdict,
    req: &DischargeRequest<'_>,
) -> Result<Option<ZedProofArtifact>, ReplayError> {
    if !verdict.is_proved()
        || !(matches!(verdict.rung8_verified, Some(Ok(_)))
            || verdict.achieved_rung == Some(RungId::Rung2))
    {
        return Ok(None);
    }
    let Some(term) = &verdict.witness_term else {
        return Ok(None);
    };
    let full_goal = combine_premises_goal(&req.premises, &req.goal);
    let subject_digest = expr_digest(&full_goal);
    let cache_key =
        ProofCacheKey::new(subject_digest, PROOF_KERNEL_VERSION, Vec::new(), Vec::new());
    let block = WitnessBlock::new(WitnessKind::ProofKernel, encode_proof_term(term));
    let artifact = ZedProofArtifact::build(
        PROOF_KERNEL_VERSION,
        vec![(subject_digest, cache_key, block)],
    )?;
    Ok(Some(artifact))
}

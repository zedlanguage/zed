//! Per-kind independent witness replayer dispatch for `--replay-only`
//! verification across all eight shipped tiny-TCB `zed-verify` certificate kinds.

#![forbid(unsafe_code)]

use zed_hash::Digest;

use crate::Grade;
use crate::bilinear::{bilinear_cert_digest, decode_bilinear_cert, verify_bilinear_cert};
use crate::cert_codec::{
    decode_linear_witness, decode_verify_cert, linear_witness_digest, verify_cert_digest,
};
use crate::cert_replay::verify_combined_cert;
use crate::cert_validate::verify_linear_witness;
use crate::cost_cert::{cost_cert_digest, decode_cost_cert, verify_cost_cert_with_subject};
use crate::fptaylor::{dag_digest, decode_fptaylor_cert, verify_fptaylor_cert};
use crate::proof_kernel::{ProofKernel, decode_proof_term, expr_digest};
use crate::termination::{
    decode_termination_cert, verify_termination_cert, verify_termination_cert_against_zir,
};
use crate::trace_order::{decode_trace_order_cert, verify_trace_order_cert};

use super::types::{ReplayError, WitnessBlock, WitnessKind};
use super::verify::{ReplayContext, TerminationReplayInput};

pub(super) fn replay_single_witness(
    subject: Digest,
    block: &WitnessBlock,
    ctx: &ReplayContext<'_>,
) -> Result<Grade, ReplayError> {
    match block.kind {
        WitnessKind::ProofKernel => replay_proof_kernel(subject, block, ctx),
        WitnessKind::LinearCert => replay_linear_cert(subject, block),
        WitnessKind::BilinearCert => replay_bilinear_cert(subject, block),
        WitnessKind::FpTaylorCert => replay_fptaylor_cert(subject, block, ctx),
        WitnessKind::CostCert => replay_cost_cert(subject, block, ctx),
        WitnessKind::TraceOrderCert => replay_trace_order_cert(subject, block, ctx),
        WitnessKind::TerminationCert => replay_termination_cert(subject, block, ctx),
        WitnessKind::CombinedOptCert => replay_combined_opt_cert(subject, block, ctx),
    }
}

fn replay_proof_kernel(
    subject: Digest,
    block: &WitnessBlock,
    ctx: &ReplayContext<'_>,
) -> Result<Grade, ReplayError> {
    let Some(input) = ctx.proof_kernel_inputs.get(&subject) else {
        return Err(ReplayError::MissingReplayContext {
            subject,
            kind: WitnessKind::ProofKernel,
        });
    };
    if expr_digest(input.goal) != subject {
        return Err(subject_mismatch(
            subject,
            WitnessKind::ProofKernel,
            "goal expression digest disagrees with subject_digest",
        ));
    }
    let term = match decode_proof_term(&block.payload) {
        Ok(t) => t,
        Err(e) => return Err(decode_err(block, e)),
    };
    match ProofKernel::verify(input.ctx, input.goal, &term) {
        Ok(thm) => Ok(thm.grade()),
        Err(e) => Err(verify_err(subject, block.kind, e)),
    }
}

fn replay_linear_cert(subject: Digest, block: &WitnessBlock) -> Result<Grade, ReplayError> {
    let witness = match decode_linear_witness(&block.payload) {
        Ok(w) => w,
        Err(e) => return Err(decode_err(block, e)),
    };
    if linear_witness_digest(&witness) != subject {
        return Err(subject_mismatch(
            subject,
            WitnessKind::LinearCert,
            "linear_witness_digest disagrees with subject_digest",
        ));
    }
    match verify_linear_witness(&witness) {
        Ok(_) => Ok(Grade::Proved),
        Err(e) => Err(verify_err(subject, block.kind, e)),
    }
}

fn replay_bilinear_cert(subject: Digest, block: &WitnessBlock) -> Result<Grade, ReplayError> {
    let cert = match decode_bilinear_cert(&block.payload) {
        Ok(c) => c,
        Err(e) => return Err(decode_err(block, e)),
    };
    if bilinear_cert_digest(&cert) != subject {
        return Err(subject_mismatch(
            subject,
            WitnessKind::BilinearCert,
            "bilinear_cert_digest disagrees with subject_digest",
        ));
    }
    match verify_bilinear_cert(&cert) {
        Ok(rep) => Ok(rep.grade),
        Err(e) => Err(verify_err(subject, block.kind, e)),
    }
}

fn replay_fptaylor_cert(
    subject: Digest,
    block: &WitnessBlock,
    ctx: &ReplayContext<'_>,
) -> Result<Grade, ReplayError> {
    let Some(dag) = ctx.fptaylor_dags.get(&subject) else {
        return Err(ReplayError::MissingReplayContext {
            subject,
            kind: WitnessKind::FpTaylorCert,
        });
    };
    if dag_digest(dag) != subject {
        return Err(subject_mismatch(
            subject,
            WitnessKind::FpTaylorCert,
            "FpTaylorDag digest disagrees with subject_digest",
        ));
    }
    let cert = match decode_fptaylor_cert(&block.payload) {
        Ok(c) => c,
        Err(e) => return Err(decode_err(block, e)),
    };
    match verify_fptaylor_cert(dag, &cert) {
        Ok(g) => Ok(g),
        Err(e) => Err(verify_err(subject, block.kind, e)),
    }
}

fn replay_cost_cert(
    subject: Digest,
    block: &WitnessBlock,
    ctx: &ReplayContext<'_>,
) -> Result<Grade, ReplayError> {
    let Some(&expected_cert_digest) = ctx.cost_cert_inputs.get(&subject) else {
        return Err(ReplayError::MissingReplayContext {
            subject,
            kind: WitnessKind::CostCert,
        });
    };
    let cert = match decode_cost_cert(&block.payload) {
        Ok(c) => c,
        Err(e) => return Err(decode_err(block, e)),
    };
    if cert.subject_digest != subject {
        return Err(subject_mismatch(
            subject,
            WitnessKind::CostCert,
            "CostCert.subject_digest disagrees with subject_digest",
        ));
    }
    if cost_cert_digest(&cert) != expected_cert_digest {
        return Err(subject_mismatch(
            subject,
            WitnessKind::CostCert,
            "cost_cert_digest disagrees with trusted replay context",
        ));
    }
    match verify_cost_cert_with_subject(&cert, subject) {
        Ok(rep) => Ok(rep.grade),
        Err(e) => Err(verify_err(subject, block.kind, e)),
    }
}

fn replay_trace_order_cert(
    subject: Digest,
    block: &WitnessBlock,
    ctx: &ReplayContext<'_>,
) -> Result<Grade, ReplayError> {
    let Some(input) = ctx.trace_order_inputs.get(&subject) else {
        return Err(ReplayError::MissingReplayContext {
            subject,
            kind: WitnessKind::TraceOrderCert,
        });
    };
    let cert = match decode_trace_order_cert(&block.payload) {
        Ok(c) => c,
        Err(e) => return Err(decode_err(block, e)),
    };
    if cert.module_alpha_hash != subject {
        return Err(subject_mismatch(
            subject,
            WitnessKind::TraceOrderCert,
            "TraceOrderCert.module_alpha_hash disagrees with subject_digest",
        ));
    }
    match verify_trace_order_cert(input.module, &cert, input.interner) {
        Ok(rep) => Ok(rep.grade),
        Err(e) => Err(verify_err(subject, block.kind, e)),
    }
}

fn replay_termination_cert(
    subject: Digest,
    block: &WitnessBlock,
    ctx: &ReplayContext<'_>,
) -> Result<Grade, ReplayError> {
    let Some(&input) = ctx.termination_cert_inputs.get(&subject) else {
        return Err(ReplayError::MissingReplayContext {
            subject,
            kind: WitnessKind::TerminationCert,
        });
    };
    let cert = match decode_termination_cert(&block.payload) {
        Ok(c) => c,
        Err(e) => return Err(decode_err(block, e)),
    };
    match input {
        TerminationReplayInput::TrustedDigest(expected_digest) => {
            if cert.digest != expected_digest {
                return Err(subject_mismatch(
                    subject,
                    WitnessKind::TerminationCert,
                    "TerminationCert.digest disagrees with trusted replay context",
                ));
            }
            match verify_termination_cert(&cert) {
                Ok(rep) => Ok(rep.grade),
                Err(e) => Err(verify_err(subject, block.kind, e)),
            }
        }
        TerminationReplayInput::ZirModule { module, interner } => {
            if cert.digest != subject {
                return Err(subject_mismatch(
                    subject,
                    WitnessKind::TerminationCert,
                    "TerminationCert.digest disagrees with subject_digest",
                ));
            }
            match verify_termination_cert_against_zir(&cert, module, interner) {
                Ok(rep) => Ok(rep.grade),
                Err(e) => Err(verify_err(subject, block.kind, e)),
            }
        }
    }
}

fn replay_combined_opt_cert(
    subject: Digest,
    block: &WitnessBlock,
    ctx: &ReplayContext<'_>,
) -> Result<Grade, ReplayError> {
    let Some(input) = ctx.combined_opt_inputs.get(&subject) else {
        return Err(ReplayError::MissingReplayContext {
            subject,
            kind: WitnessKind::CombinedOptCert,
        });
    };
    let cert = match decode_verify_cert(&block.payload) {
        Ok(c) => c,
        Err(e) => return Err(decode_err(block, e)),
    };
    if verify_cert_digest(&cert) != subject {
        return Err(subject_mismatch(
            subject,
            WitnessKind::CombinedOptCert,
            "verify_cert_digest disagrees with subject_digest",
        ));
    }
    match verify_combined_cert(input.before, input.after, &cert, input.interner, input.ctx) {
        Ok(rep) => Ok(rep.grade),
        Err(e) => Err(verify_err(subject, block.kind, e)),
    }
}

fn subject_mismatch(subject: Digest, kind: WitnessKind, detail: &str) -> ReplayError {
    ReplayError::SubjectMismatch {
        subject,
        kind,
        detail: detail.to_owned(),
    }
}

fn decode_err(block: &WitnessBlock, err: impl std::fmt::Display) -> ReplayError {
    ReplayError::WitnessDecode {
        witness: block.witness_digest,
        kind: block.kind,
        detail: err.to_string(),
    }
}

fn verify_err(subject: Digest, kind: WitnessKind, err: impl std::fmt::Display) -> ReplayError {
    ReplayError::WitnessVerifyFailed {
        subject,
        kind,
        detail: err.to_string(),
    }
}

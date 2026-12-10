//! Machine-checked `--replay-only` self-proof bundle builder and auditor
//! (`TraceOrderCert` + `ProofKernel` LCF term + 3-opcode Farkas/Gomory–Chvátal
//! linear witness + `zed.proof` + `zed.pins` proof pin + ZIR α-hash binding).

#![forbid(unsafe_code)]

use zed_hash::Digest;
use zed_num::Int;
use zed_verify::{
    FarkasCert, FarkasConclusion, FarkasStep, Grade, LawContext, LinearIneq, LinearProblem,
    LinearWitness, PROOF_KERNEL_VERSION, ProofCacheKey, ProofExpr, ProofKernelReplayInput,
    ProofTerm, ReplayContext, TraceOrderCert, TraceOrderReplayInput, VarDomain, WitnessBlock,
    WitnessKind, ZedProofArtifact, encode_linear_witness, encode_proof_term,
    encode_trace_order_cert, expr_digest, format_proof_pin, linear_witness_digest,
    proof_artifact_digest, verify_farkas, verify_proof_artifact_replay_only,
    verify_trace_order_cert,
};
use zed_zir::alpha_hash_module;

use crate::llvm_oracle::LlvmOracleError;
use crate::{CompiledUnit, DiagFormat, DriverError};

/// Self-contained machine-checked proof bundle bound to a compiled ZIR module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SelfProofBundle {
    /// Independently computed α-invariant BLAKE3 digest of `ResidualZir`.
    pub module_alpha_hash: Digest,
    /// Independently computed α-invariant BLAKE3 digest of `PreSpecZir`.
    pub pre_spec_alpha_hash: Digest,
    /// Compiler-emitted `TraceOrderCert` bound to `ResidualZir`.
    pub trace_order_cert: TraceOrderCert,
    /// Canonical `zed.proof` artifact bundling `TraceOrderCert`, `ProofKernel`, and `LinearCert`.
    pub proof_artifact: ZedProofArtifact,
    /// Canonical `zed.pins` `proof <blake3> <pkg>` pin line for [`Self::proof_artifact`].
    pub proof_pin: String,
    /// Closed `ProofKernel` proposition verified by the bundled `ProofTerm`.
    pub goal_expr: ProofExpr,
    /// 3-opcode Farkas/Gomory–Chvátal linear witness bundled into [`Self::proof_artifact`].
    pub linear_witness: LinearWitness,
}

/// Builds a canonical 3-opcode Farkas + Gomory–Chvátal linear contradiction witness proving
/// `2 * x <= 2 * bound + 1 => x <= bound` over integer variable `x`.
#[must_use]
pub fn build_module_farkas_witness(bound: i64) -> LinearWitness {
    let problem = LinearProblem {
        domains: vec![VarDomain::Int],
        premises: vec![LinearIneq::from_pairs(&[(0, 2)], 2 * bound + 1)],
        goal: Some(LinearIneq::from_pairs(&[(0, 1)], bound)),
    };
    let cert = FarkasCert {
        steps: vec![
            FarkasStep::Premise(0),
            FarkasStep::gomory_cut(0, Int::from(2)),
            FarkasStep::NegatedGoal,
            FarkasStep::add_scaled(Int::one(), 1, Int::one(), 2),
        ],
    };
    LinearWitness { problem, cert }
}

/// Independently replays a [`LinearWitness`] via [`verify_farkas`].
pub fn verify_farkas_witness(witness: &LinearWitness) -> Result<FarkasConclusion, LlvmOracleError> {
    verify_farkas(&witness.problem, &witness.cert)
        .map_err(|e| LlvmOracleError::FarkasRejected(e.to_string()))
}

pub(super) fn trace_err<E: std::fmt::Display>(err: E) -> LlvmOracleError {
    LlvmOracleError::TraceOrderRejected(err.to_string())
}

pub(super) fn replay_err<E: std::fmt::Display>(err: E) -> LlvmOracleError {
    LlvmOracleError::ProofReplayRejected(err.to_string())
}

/// Builds a self-contained [`SelfProofBundle`] bound to `unit`'s real `ResidualZir` and
/// `TraceOrderCert`, encoding a canonical `zed.proof` artifact + `zed.pins` proof pin.
pub fn build_self_proof_bundle(
    unit: &CompiledUnit,
    package_name: &str,
) -> Result<SelfProofBundle, LlvmOracleError> {
    if unit.has_errors() {
        return Err(DriverError::CompileFailed {
            error_count: unit.diagnostics.error_count(),
            rendered: unit.render_diagnostics(DiagFormat::Plain),
        }
        .into());
    }
    let elab = unit.elaborated().ok_or(DriverError::MissingEntry)?;
    let res = unit.residual().ok_or(DriverError::MissingEntry)?;
    let trace_cert = unit
        .trace_order_cert
        .clone()
        .ok_or(DriverError::MissingEntry)?;
    let pre_spec_alpha = alpha_hash_module(&elab.module, &unit.interner).map_err(trace_err)?;
    let module_alpha =
        alpha_hash_module(&res.residual_module, &unit.interner).map_err(trace_err)?;
    if trace_cert.module_alpha_hash != module_alpha {
        return Err(LlvmOracleError::AlphaHashMismatch {
            expected: trace_cert.module_alpha_hash,
            actual: module_alpha,
        });
    }

    let val_count = res.residual_module.values.len() as i64;
    let goal_expr = ProofExpr::eq(ProofExpr::int_lit(val_count), ProofExpr::int_lit(val_count));
    let proof_term = ProofTerm::Eval {
        domains: Vec::new(),
        max_points: 1,
    };
    let linear_witness = build_module_farkas_witness(val_count);

    let trace_block = WitnessBlock::new(
        WitnessKind::TraceOrderCert,
        encode_trace_order_cert(&trace_cert),
    );
    let trace_key = ProofCacheKey::new(module_alpha, PROOF_KERNEL_VERSION, Vec::new(), Vec::new());

    let goal_subj = expr_digest(&goal_expr);
    let pk_block = WitnessBlock::new(WitnessKind::ProofKernel, encode_proof_term(&proof_term));
    let pk_key = ProofCacheKey::new(goal_subj, PROOF_KERNEL_VERSION, Vec::new(), Vec::new());

    let lin_subj = linear_witness_digest(&linear_witness);
    let lin_block = WitnessBlock::new(
        WitnessKind::LinearCert,
        encode_linear_witness(&linear_witness),
    );
    let lin_key = ProofCacheKey::new(lin_subj, PROOF_KERNEL_VERSION, Vec::new(), Vec::new());

    let proof_artifact = ZedProofArtifact::build(
        PROOF_KERNEL_VERSION,
        vec![
            (module_alpha, trace_key, trace_block),
            (goal_subj, pk_key, pk_block),
            (lin_subj, lin_key, lin_block),
        ],
    )
    .map_err(replay_err)?;

    let safe_pkg = sanitize_pin_pkg(package_name);
    let proof_pin =
        format_proof_pin(proof_artifact_digest(&proof_artifact), &safe_pkg).map_err(replay_err)?;

    Ok(SelfProofBundle {
        module_alpha_hash: module_alpha,
        pre_spec_alpha_hash: pre_spec_alpha,
        trace_order_cert: trace_cert,
        proof_artifact,
        proof_pin,
        goal_expr,
        linear_witness,
    })
}

pub(super) fn sanitize_pin_pkg(raw: &str) -> String {
    let cleaned: String = raw
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || matches!(c, '_' | '-') {
                c
            } else {
                '_'
            }
        })
        .take(64)
        .collect();
    if cleaned.is_empty() {
        "zed_self_proof".to_owned()
    } else {
        cleaned
    }
}

/// Independently audits `bundle` against `unit`'s `ResidualZir` in strict cold-cache
/// `--replay-only` mode: verifies α-hash binding, `TraceOrderCert`, `ProofKernel` LCF term,
/// 3-opcode Farkas linear witness, and `zed.pins` proof pin.
pub fn audit_self_proof_bundle(
    unit: &CompiledUnit,
    bundle: &SelfProofBundle,
    require_proof_grade: bool,
) -> Result<(Grade, Grade, usize), LlvmOracleError> {
    let res = unit.residual().ok_or(DriverError::MissingEntry)?;
    let actual_alpha =
        alpha_hash_module(&res.residual_module, &unit.interner).map_err(trace_err)?;
    if actual_alpha != bundle.module_alpha_hash {
        return Err(LlvmOracleError::AlphaHashMismatch {
            expected: bundle.module_alpha_hash,
            actual: actual_alpha,
        });
    }
    let trace_rep = verify_trace_order_cert(
        &res.residual_module,
        &bundle.trace_order_cert,
        &unit.interner,
    )
    .map_err(trace_err)?;
    let _ = verify_farkas_witness(&bundle.linear_witness)?;

    let law_ctx = LawContext::new();
    let goal_subj = expr_digest(&bundle.goal_expr);
    let lin_subj = linear_witness_digest(&bundle.linear_witness);
    let mut replay_ctx = ReplayContext::new()
        .with_expected_subject(bundle.module_alpha_hash)
        .with_expected_subject(goal_subj)
        .with_expected_subject(lin_subj)
        .with_required_pin(&bundle.proof_pin)
        .with_trace_order_input(
            bundle.module_alpha_hash,
            TraceOrderReplayInput {
                module: &res.residual_module,
                interner: &unit.interner,
            },
        )
        .with_proof_kernel_input(
            goal_subj,
            ProofKernelReplayInput {
                ctx: &law_ctx,
                goal: &bundle.goal_expr,
            },
        );
    replay_ctx.allow_assumed = !require_proof_grade;
    let replay_rep = verify_proof_artifact_replay_only(&bundle.proof_artifact, &replay_ctx)
        .map_err(replay_err)?;
    Ok((
        trace_rep.grade,
        replay_rep.grade,
        replay_rep.verified_subjects.len(),
    ))
}

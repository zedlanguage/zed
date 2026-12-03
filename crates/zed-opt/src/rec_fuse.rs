//! Recursive deforestation, Value-Hole TRMC stage fusion, and recursive container
//! stage fusion pass over RVSDG [`ZirModule`] with independent `zed-verify`
//! [`RecFuseCert`] emission (`R4-02b/rec-fuse`, `design/05-01 §2.4.3`,
//! `design/05-03 §4.3 & §7`).

#[path = "rec_fuse_analyze.rs"]
mod analyze;
#[path = "rec_fuse_analyze_effects.rs"]
mod analyze_effects;
#[path = "rec_fuse_analyze_rec.rs"]
mod analyze_rec;
#[path = "rec_fuse_analyze_reindex.rs"]
mod analyze_reindex;
#[path = "rec_fuse_analyze_stream.rs"]
mod analyze_stream;
#[path = "rec_fuse_builder.rs"]
mod builder;
#[path = "rec_fuse_eval.rs"]
mod eval;
#[path = "rec_fuse_lower.rs"]
mod lower;
#[path = "rec_fuse_lower_dispatch.rs"]
mod lower_dispatch;
#[path = "rec_fuse_lower_emit.rs"]
mod lower_emit;
#[path = "rec_fuse_lower_stream.rs"]
mod lower_stream;
#[path = "rec_fuse_lower_trmc.rs"]
mod lower_trmc;

pub use self::eval::{
    RecFuseChainSpec, RecFuseEvalResult, RecFuseEvalStats, RecFuseFoldOp, RecFuseParityReport,
    RecFuseStageOp, eval_rec_fuse_deforest_in_place, eval_rec_fuse_fused, eval_rec_fuse_reference,
    eval_rec_fuse_trmc_in_place, verify_rec_fuse_chain_parity,
};

use thiserror::Error;
use zed_hash::Digest;
use zed_intern::Interner;
use zed_verify::{
    MAX_REC_FUSE_STEPS, RecFuseCert, RecFuseCheckError, RecFuseKind, RecFuseStep,
    compute_rec_fuse_cert_digest, encode_rec_fuse_cert, verify_rec_fuse_cert,
};
use zed_zir::{ZirError, ZirModule, alpha_hash_module, validate_module};

use crate::laws::OptLevel;

use self::analyze::{FusionCandidate, find_next_candidate};
use self::lower_dispatch::apply_candidate;

/// Configuration for [`optimize_rec_fuse`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RecFuseConfig {
    /// Optimization level (`OptLevel::Debug` disables fusion by default).
    pub opt_level: OptLevel,
    /// Enables [`RecFuseKind::RecDeforest`] (recursive producer -> fold consumer).
    pub enable_deforest: bool,
    /// Enables [`RecFuseKind::TrmcStageFuse`] (chained Value-Hole TRMC stages).
    pub enable_trmc_stage_fuse: bool,
    /// Enables [`RecFuseKind::RecContainerFuse`] (`Theta` stream & bijective `Reindex`).
    pub enable_container_fuse: bool,
    /// Allows linear stride-stepping metadata on affine layout bijections (`is_affine == true`).
    /// Never enables linear stride-stepping on Entry-10 non-affine XOR swizzles.
    pub allow_affine_stride: bool,
    /// Hard cap on fusion steps applied in one invocation.
    pub max_fusions: usize,
    /// Independently runs [`verify_rec_fuse_cert`] before returning.
    pub verify_after: bool,
    /// Embeds canonical binary certificate bytes via [`encode_rec_fuse_cert`].
    pub emit_binary_cert: bool,
}

impl Default for RecFuseConfig {
    fn default() -> Self {
        Self::release()
    }
}

impl RecFuseConfig {
    /// Release configuration: all 3 recursive/container fusion classes + TCB verification enabled.
    #[must_use]
    pub const fn release() -> Self {
        Self {
            opt_level: OptLevel::Release,
            enable_deforest: true,
            enable_trmc_stage_fuse: true,
            enable_container_fuse: true,
            allow_affine_stride: true,
            max_fusions: 256,
            verify_after: true,
            emit_binary_cert: true,
        }
    }

    /// Debug configuration: disables fusion while emitting a verified zero-step certificate.
    #[must_use]
    pub const fn debug() -> Self {
        Self {
            opt_level: OptLevel::Fast,
            enable_deforest: false,
            enable_trmc_stage_fuse: false,
            enable_container_fuse: false,
            allow_affine_stride: false,
            max_fusions: 0,
            verify_after: true,
            emit_binary_cert: false,
        }
    }
}

/// Summary statistics emitted by [`optimize_rec_fuse`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RecFuseStats {
    /// Total certified fusion steps applied.
    pub steps_applied: usize,
    /// Count of [`RecFuseKind::RecDeforest`] steps applied.
    pub deforest_fusions: usize,
    /// Count of [`RecFuseKind::TrmcStageFuse`] steps applied.
    pub trmc_stage_fusions: usize,
    /// Count of [`RecFuseKind::RecContainerFuse`] steps applied.
    pub container_stage_fusions: usize,
    /// Total eliminated intermediate heap allocation sites.
    pub deforested_allocs: u64,
    /// `true` iff `max_fusions` halted further rewriting.
    pub budget_exhausted: bool,
}

/// Complete output of [`optimize_rec_fuse`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecFuseResult {
    /// Fused, validated [`ZirModule`].
    pub module: ZirModule,
    /// Self-contained [`RecFuseCert`] verifiable by `zed-verify`.
    pub cert: RecFuseCert,
    /// Optional canonical binary encoding of `cert`.
    pub cert_bytes: Option<Vec<u8>>,
    /// Summary statistics.
    pub stats: RecFuseStats,
}

/// Typed errors returned by [`optimize_rec_fuse`] and chain parity checks.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum RecFuseError {
    /// Input or rewritten ZIR failed structural validation.
    #[error("invalid ZIR module: {0}")]
    InvalidZir(#[from] ZirError),
    /// Independent `zed-verify` TCB verification rejected the emitted certificate.
    #[error("RecFuseCert verification failed: {0}")]
    VerifyFailed(#[from] RecFuseCheckError),
    /// Value-Hole or deforestation stream execution parity check failed.
    #[error("recursive fusion parity mismatch: {reason}")]
    ParityMismatch {
        /// Static diagnostic reason.
        reason: &'static str,
    },
}

/// Runs the certified recursive deforestation, Value-Hole TRMC stage fusion, and
/// recursive container stage fusion pass over `module`.
///
/// # Errors
/// Returns [`RecFuseError::InvalidZir`] on invalid ZIR, or
/// [`RecFuseError::VerifyFailed`] if `config.verify_after` fails.
pub fn optimize_rec_fuse(
    module: &ZirModule,
    interner: &Interner,
    config: &RecFuseConfig,
) -> Result<RecFuseResult, RecFuseError> {
    validate_module(module)?;
    let before_digest = alpha_hash_module(module, interner)?;
    let mut current = module.clone();
    let mut cursor = before_digest;
    let mut steps: Vec<RecFuseStep> = Vec::new();
    let mut stats = RecFuseStats::default();

    let limit = config.max_fusions.min(MAX_REC_FUSE_STEPS);
    if config.opt_level == OptLevel::Release && limit > 0 {
        while steps.len() < limit {
            let Some(cand) = find_next_candidate(&current, config) else {
                break;
            };
            let kind = cand.kind();
            let (next, witness) = apply_candidate(&current, cand, config.allow_affine_stride)?;
            let next_digest = alpha_hash_module(&next, interner)?;
            stats.steps_applied += 1;
            stats.deforested_allocs += u64::from(witness.deforested_allocs());
            match kind {
                RecFuseKind::RecDeforest => stats.deforest_fusions += 1,
                RecFuseKind::TrmcStageFuse => stats.trmc_stage_fusions += 1,
                RecFuseKind::RecContainerFuse => stats.container_stage_fusions += 1,
            }
            steps.push(RecFuseStep {
                kind,
                witness,
                before_step_digest: cursor,
                after_step_digest: next_digest,
            });
            current = next;
            cursor = next_digest;
        }
        if steps.len() == limit && find_next_candidate(&current, config).is_some() {
            stats.budget_exhausted = true;
        }
    }

    let mut cert = RecFuseCert {
        before_digest,
        after_digest: cursor,
        steps,
        cert_digest: Digest::from_bytes([0u8; 32]),
    };
    cert.cert_digest = compute_rec_fuse_cert_digest(&cert);

    if config.verify_after {
        verify_rec_fuse_cert(module, &current, &cert, interner)?;
    }
    let cert_bytes = config.emit_binary_cert.then(|| encode_rec_fuse_cert(&cert));
    Ok(RecFuseResult {
        module: current,
        cert,
        cert_bytes,
        stats,
    })
}

impl FusionCandidate {
    pub(crate) const fn kind(&self) -> RecFuseKind {
        match self {
            Self::Deforest(_) => RecFuseKind::RecDeforest,
            Self::TrmcStage(_) => RecFuseKind::TrmcStageFuse,
            Self::ThetaStream(_) | Self::ReindexMap(_) => RecFuseKind::RecContainerFuse,
        }
    }
}

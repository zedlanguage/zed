//! Typed rejection reasons for unified mixed-step certificate replay.

use thiserror::Error;
use zed_zir::ZirError;

use crate::cert::DomainFactKind;
use crate::cert_error::CertError;
use crate::farkas::FarkasError;
use crate::fuse_check::FuseCheckError;
use crate::law_replay::LawReplayError;

/// Typed rejection reasons of the unified mixed-step certificate verifier.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum CombinedReplayError {
    /// Input `before` module failed structural ZIR validation.
    #[error("invalid `before` ZIR module: {0}")]
    InvalidBeforeZir(#[source] ZirError),
    /// Output `after` (or trace post-step) module failed structural ZIR validation.
    #[error("invalid `after` ZIR module: {0}")]
    InvalidAfterZir(#[source] ZirError),
    /// Certificate failed structural validation or hash chaining.
    #[error("invalid rewrite certificate: {0}")]
    InvalidCert(#[from] CertError),
    /// `alpha_hash_module(before)` does not match `cert.initial`.
    #[error("initial module BLAKE3 hash does not match cert.initial")]
    InitialHashMismatch,
    /// `alpha_hash_module(after)` does not match `cert.final_addr`.
    #[error("final module BLAKE3 hash does not match cert.final_addr")]
    FinalHashMismatch,
    /// Trace snapshot post-step hash disagrees with `step.after`.
    #[error("step {step} post-step module hash does not match step.after")]
    AfterHashMismatch {
        /// Zero-based step index.
        step: usize,
    },
    /// Supplied trace snapshot count does not match `cert.steps.len()`.
    #[error("trace state count {found} does not match certificate step count {expected}")]
    TraceLengthMismatch {
        /// Expected number of post-step modules.
        expected: usize,
        /// Supplied number of post-step modules.
        found: usize,
    },
    /// Endpoint Perceus RC balance or function-signature/export-binding preservation failed.
    #[error("Perceus RC or signature check failed: {0}")]
    RcOrSignature(#[source] FuseCheckError),
    /// An algebraic law step failed independent replay.
    #[error("law step {step} failed replay: {source}")]
    Law {
        /// Zero-based step index.
        step: usize,
        /// Underlying law replay error.
        #[source]
        source: LawReplayError,
    },
    /// A Weld builder fusion step failed independent replay or RC/alias audit.
    #[error("fusion step {step} failed audit: {source}")]
    Fusion {
        /// Zero-based step index.
        step: usize,
        /// Underlying fusion audit error.
        #[source]
        source: FuseCheckError,
    },
    /// A `DomainFact` step has an empty or out-of-bounds matched node list.
    #[error("domain-fact step {step} invalid matched set: {reason}")]
    InvalidDomainFactMatched {
        /// Zero-based step index.
        step: usize,
        /// Plain-language failure reason.
        reason: &'static str,
    },
    /// A `DomainFact` step's embedded Farkas/Gomory–Chvátal witness failed replay.
    #[error("domain-fact step {step} linear witness failed replay: {source}")]
    InvalidDomainFactWitness {
        /// Zero-based step index.
        step: usize,
        /// Underlying linear witness error.
        #[source]
        source: FarkasError,
    },
    /// A `DomainFact` step claimed an unverified graph hash transition (`step.before != step.after`).
    #[error("domain-fact step {step} altered module hash without a replayed rewrite")]
    DomainFactStateChange {
        /// Zero-based step index.
        step: usize,
    },
    /// A `DomainFact` step's kind, matched node opcode, or linear problem
    /// failed semantic binding against the pre-step ZIR module.
    #[error("domain-fact step {step} ({kind:?}) binding mismatch: {reason}")]
    DomainFactBindingMismatch {
        /// Zero-based step index.
        step: usize,
        /// Declared domain-fact kind.
        kind: DomainFactKind,
        /// Plain-language failure reason.
        reason: &'static str,
    },
}

//! Framed BLAKE3 certificates and independent verifier for UMP-8B multi-stage
//! push-automaton codec fusion (`Law M6`).

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_zir::{FuncId, ZirError, ZirModule, alpha_hash_module, validate_module};

const CODEC_FUSE_CERT_TAG: &[u8] = b"zed/codec_fuse/v1";

/// Semantic role of one recognized stage in a push-automaton codec chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StageRole {
    /// 1-to-N producer stage emitting 0, 1, or `k` elements per input step.
    Producer1ToN,
    /// N-to-1 stateful decoder/parser stage with bounded finite parser state.
    ConsumerNTo1,
    /// 1-to-1 filter (`where`) or map transform stage.
    Transform1To1,
    /// Terminal consumer stage (monoid fold, early-exit sink, or record sink).
    TerminalSink,
}

impl StageRole {
    const fn tag(self) -> u8 {
        match self {
            Self::Producer1ToN => 1,
            Self::ConsumerNTo1 => 2,
            Self::Transform1To1 => 3,
            Self::TerminalSink => 4,
        }
    }
}

/// Intermediate buffer carrier eliminated between adjacent codec stages.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CarrierKind {
    /// `Bytes` intermediate byte buffer.
    Bytes,
    /// `Utf8String` intermediate string buffer.
    Str,
    /// `[T]` persistent array intermediate buffer (including `[Record]`/`[Str]`).
    Array,
}

impl CarrierKind {
    const fn tag(self) -> u8 {
        match self {
            Self::Bytes => 1,
            Self::Str => 2,
            Self::Array => 3,
        }
    }
}

/// Compact metadata record for one fused stage pair in a [`CodecFuseCert`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CodecStageSummary {
    /// Function owning the fused pipeline.
    pub func: FuncId,
    /// Role of the upstream producer stage.
    pub producer_role: StageRole,
    /// Role of the downstream consumer stage.
    pub consumer_role: StageRole,
    /// Eliminated intermediate carrier between producer and consumer.
    pub carrier: CarrierKind,
    /// Number of producer emit sites rewritten into consumer state transitions.
    pub emit_sites_rewritten: u32,
    /// Number of consumer parser/accumulator state slots carried in the product loop.
    pub carried_state_slots: u32,
    /// `true` iff the fused stage carries an `EarlyStop` continuation flag.
    pub has_early_stop: bool,
}

/// Framed `Domain::Zir` rewrite certificate emitted by [`crate::codec_fuse::fuse_codec_pipelines`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CodecFuseCert {
    /// α-invariant BLAKE3 digest of the ZIR module before fusion.
    pub before_digest: Digest,
    /// α-invariant BLAKE3 digest of the ZIR module after fusion (and SROA handoff).
    pub after_digest: Digest,
    /// Ordered list of fused stage-pair summaries across all fixed-point rounds.
    pub stages: Vec<CodecStageSummary>,
    /// Number of `RecordMake` / `RecordGet` projections scalarized by SROA handoff.
    pub sroa_records_eliminated: u32,
    /// Framed BLAKE3 digest binding `before_digest`, `after_digest`, and `stages`.
    pub cert_digest: Digest,
}

/// Errors returned by [`verify_codec_fuse_cert`].
#[derive(Debug, Error)]
pub enum CodecFuseCertError {
    /// Underlying ZIR validation or α-hashing failure.
    #[error("zir error during codec-fuse certificate check: {0}")]
    Zir(#[from] ZirError),
    /// Certificate contains zero fused stages.
    #[error("codec-fuse certificate must record at least one fused stage")]
    EmptyStages,
    /// `before_digest` does not match the α-invariant digest of the pre-fusion module.
    #[error("before_digest mismatch: expected {expected:?}, got {actual:?}")]
    BeforeDigestMismatch {
        /// Digest recorded in the certificate.
        expected: Digest,
        /// Recomputed digest of `before`.
        actual: Digest,
    },
    /// `after_digest` does not match the α-invariant digest of the post-fusion module.
    #[error("after_digest mismatch: expected {expected:?}, got {actual:?}")]
    AfterDigestMismatch {
        /// Digest recorded in the certificate.
        expected: Digest,
        /// Recomputed digest of `after`.
        actual: Digest,
    },
    /// `cert_digest` does not match the recomputed framed BLAKE3 digest.
    #[error("cert_digest mismatch: expected {expected:?}, got {actual:?}")]
    CertDigestMismatch {
        /// Digest recorded in the certificate.
        expected: Digest,
        /// Recomputed framed digest.
        actual: Digest,
    },
}

/// Computes the framed `Domain::Zir` BLAKE3 digest for a [`CodecFuseCert`].
///
/// Runs in `O(|stages|)` with zero heap allocations.
#[must_use]
pub fn compute_codec_fuse_cert_digest(
    before_digest: Digest,
    after_digest: Digest,
    stages: &[CodecStageSummary],
    sroa_records_eliminated: u32,
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_bytes(CODEC_FUSE_CERT_TAG);
    h.write_digest(before_digest);
    h.write_digest(after_digest);
    h.write_u64(stages.len() as u64);
    for s in stages {
        h.write_u32(s.func.0);
        h.write_u8(s.producer_role.tag());
        h.write_u8(s.consumer_role.tag());
        h.write_u8(s.carrier.tag());
        h.write_u32(s.emit_sites_rewritten);
        h.write_u32(s.carried_state_slots);
        h.write_u8(u8::from(s.has_early_stop));
    }
    h.write_u32(sroa_records_eliminated);
    h.finish()
}

/// Builds a signed [`CodecFuseCert`] from pre/post digests and stage summaries.
#[must_use]
pub fn build_codec_fuse_cert(
    before_digest: Digest,
    after_digest: Digest,
    stages: Vec<CodecStageSummary>,
    sroa_records_eliminated: u32,
) -> CodecFuseCert {
    let cert_digest = compute_codec_fuse_cert_digest(
        before_digest,
        after_digest,
        &stages,
        sroa_records_eliminated,
    );
    CodecFuseCert {
        before_digest,
        after_digest,
        stages,
        sroa_records_eliminated,
        cert_digest,
    }
}

/// Independently verifies a [`CodecFuseCert`] against `before` and `after` modules.
///
/// # Errors
/// Returns [`CodecFuseCertError`] if either module fails structural validation,
/// `stages` is empty, or any BLAKE3 digest does not match.
pub fn verify_codec_fuse_cert(
    before: &ZirModule,
    after: &ZirModule,
    interner: &Interner,
    cert: &CodecFuseCert,
) -> Result<(), CodecFuseCertError> {
    if cert.stages.is_empty() {
        return Err(CodecFuseCertError::EmptyStages);
    }
    validate_module(before)?;
    validate_module(after)?;
    let actual_before = alpha_hash_module(before, interner)?;
    if actual_before != cert.before_digest {
        return Err(CodecFuseCertError::BeforeDigestMismatch {
            expected: cert.before_digest,
            actual: actual_before,
        });
    }
    let actual_after = alpha_hash_module(after, interner)?;
    if actual_after != cert.after_digest {
        return Err(CodecFuseCertError::AfterDigestMismatch {
            expected: cert.after_digest,
            actual: actual_after,
        });
    }
    let expected_cert = compute_codec_fuse_cert_digest(
        cert.before_digest,
        cert.after_digest,
        &cert.stages,
        cert.sroa_records_eliminated,
    );
    if expected_cert != cert.cert_digest {
        return Err(CodecFuseCertError::CertDigestMismatch {
            expected: cert.cert_digest,
            actual: expected_cert,
        });
    }
    Ok(())
}

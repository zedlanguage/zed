//! Core data types for canonical `zed.proof` artifacts, interface-pinned
//! [`ProofCacheKey`] lookup, `zed.pins` `proof` pins, and fail-closed
//! `--replay-only` diagnostics.

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_hash::{Digest, Domain, Hasher};

use crate::Grade;
use crate::cert_error::CertError;

use super::codec::witness_block_digest;
use super::{PROOF_CACHE_KEY_HASH_TAG, PROOF_KERNEL_VERSION};

/// Exhaustive set of tiny-TCB witness block kinds carried in `zed.proof`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum WitnessKind {
    /// Sealed LCF `ProofTerm` verified by [`crate::ProofKernel::verify`].
    ProofKernel = 1,
    /// 3-opcode Farkas / Gomory–Chvátal [`crate::LinearWitness`].
    LinearCert = 2,
    /// Exact sparse bilinear tensor contraction [`crate::BilinearCert`].
    BilinearCert = 3,
    /// Symbolic Taylor roundoff / fixed-point [`crate::FpTaylorCert`].
    FpTaylorCert = 4,
    /// Symbolic cost / critical-path depth / memory [`crate::CostCert`].
    CostCert = 5,
    /// DDG Tiers 1–3 [`crate::TraceOrderCert`].
    TraceOrderCert = 6,
    /// BKN07 lexicographic / Farkas / `@preallocated` [`crate::TerminationCert`].
    TerminationCert = 7,
    /// Combined `Law` + `Fusion` + `DomainFact` [`crate::VerifyCert`].
    CombinedOptCert = 8,
}

impl WitnessKind {
    /// Encodes the canonical wire tag (`1..=8`).
    #[must_use]
    pub const fn to_tag(self) -> u8 {
        self as u8
    }

    /// Decodes a canonical wire tag (`1..=8`).
    #[must_use]
    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::ProofKernel),
            2 => Some(Self::LinearCert),
            3 => Some(Self::BilinearCert),
            4 => Some(Self::FpTaylorCert),
            5 => Some(Self::CostCert),
            6 => Some(Self::TraceOrderCert),
            7 => Some(Self::TerminationCert),
            8 => Some(Self::CombinedOptCert),
            _ => None,
        }
    }

    /// Returns the canonical ASCII keyword used in text `zed.proof` artifacts.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ProofKernel => "proof_kernel",
            Self::LinearCert => "linear_cert",
            Self::BilinearCert => "bilinear_cert",
            Self::FpTaylorCert => "fptaylor_cert",
            Self::CostCert => "cost_cert",
            Self::TraceOrderCert => "trace_order_cert",
            Self::TerminationCert => "termination_cert",
            Self::CombinedOptCert => "combined_opt_cert",
        }
    }

    /// Parses a canonical ASCII keyword from a text `zed.proof` artifact.
    #[must_use]
    pub fn parse_str(s: &str) -> Option<Self> {
        match s {
            "proof_kernel" => Some(Self::ProofKernel),
            "linear_cert" => Some(Self::LinearCert),
            "bilinear_cert" => Some(Self::BilinearCert),
            "fptaylor_cert" => Some(Self::FpTaylorCert),
            "cost_cert" => Some(Self::CostCert),
            "trace_order_cert" => Some(Self::TraceOrderCert),
            "termination_cert" => Some(Self::TerminationCert),
            "combined_opt_cert" => Some(Self::CombinedOptCert),
            _ => None,
        }
    }
}

/// Interface-pinned cache key for caller proof reuse (`design/04-06 §4.3(3)`).
///
/// Keyed strictly by `(obligation_hash, proof_kernel_version, decides_digests,
/// interface_digests)`. By construction it NEVER records the private
/// implementation digest of a verified provider, so swapping two verified
/// implementations of the same `interface` (e.g., `LinearMap` vs `PamMap`)
/// yields an identical [`ProofCacheKey`] and reuses caller proofs with zero
/// re-checking.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ProofCacheKey {
    /// Canonical BLAKE3 digest of the checked obligation or goal expression.
    pub obligation_hash: Digest,
    /// Proof kernel version that checked this obligation.
    pub proof_kernel_version: u32,
    /// Strictly ascending, deduplicated `@decides` helper signature digests.
    pub decides_digests: Vec<Digest>,
    /// Strictly ascending, deduplicated referenced `interface` / theory signature digests.
    pub interface_digests: Vec<Digest>,
}

impl ProofCacheKey {
    /// Constructs a canonical [`ProofCacheKey`], sorting and deduplicating both
    /// `@decides` and `interface` signature digest lists.
    #[must_use]
    pub fn new(
        obligation_hash: Digest,
        proof_kernel_version: u32,
        mut decides_digests: Vec<Digest>,
        mut interface_digests: Vec<Digest>,
    ) -> Self {
        decides_digests.sort_unstable();
        decides_digests.dedup();
        interface_digests.sort_unstable();
        interface_digests.dedup();
        Self {
            obligation_hash,
            proof_kernel_version,
            decides_digests,
            interface_digests,
        }
    }

    /// Constructs a canonical interface-pinned [`ProofCacheKey`] from a caller
    /// obligation and verified provider boundary.
    ///
    /// `_provider_impl_digest` is deliberately ignored so swapping verified
    /// provider implementations of the same `interface` preserves the exact
    /// cache key (`design/04-06 §4.3(3)`).
    #[must_use]
    pub fn from_interface_provider(
        obligation_hash: Digest,
        decides_digests: Vec<Digest>,
        interface_signature_digests: Vec<Digest>,
        _provider_impl_digest: Digest,
    ) -> Self {
        Self::new(
            obligation_hash,
            PROOF_KERNEL_VERSION,
            decides_digests,
            interface_signature_digests,
        )
    }

    /// Returns `true` iff both digest lists are strictly ascending (no duplicates).
    #[must_use]
    pub fn is_canonical(&self) -> bool {
        strictly_ascending_digests(&self.decides_digests)
            && strictly_ascending_digests(&self.interface_digests)
    }

    /// Computes the canonical framed `Domain::Cert` BLAKE3-256 digest of this key
    /// with zero heap allocation.
    #[must_use]
    pub fn key_digest(&self) -> Digest {
        let mut h = Hasher::new(Domain::Cert);
        h.write_str(PROOF_CACHE_KEY_HASH_TAG);
        h.write_digest(self.obligation_hash);
        h.write_u64(u64::from(self.proof_kernel_version));
        h.write_u64(self.decides_digests.len() as u64);
        for &d in &self.decides_digests {
            h.write_digest(d);
        }
        h.write_u64(self.interface_digests.len() as u64);
        for &d in &self.interface_digests {
            h.write_digest(d);
        }
        h.finish()
    }
}

/// Content-addressed witness block stored inside [`ZedProofArtifact`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct WitnessBlock {
    /// Canonical BLAKE3 digest `witness_block_digest(kind, &payload)`.
    pub witness_digest: Digest,
    /// Kind of tiny-TCB certificate carried in `payload`.
    pub kind: WitnessKind,
    /// Canonical binary encoding of the underlying `zed-verify` certificate.
    pub payload: Vec<u8>,
}

impl WitnessBlock {
    /// Constructs a content-addressed [`WitnessBlock`] with its canonical digest.
    #[must_use]
    pub fn new(kind: WitnessKind, payload: Vec<u8>) -> Self {
        let witness_digest = witness_block_digest(kind, &payload);
        Self {
            witness_digest,
            kind,
            payload,
        }
    }

    /// Returns `true` iff [`Self::witness_digest`] matches the recomputed BLAKE3 digest.
    #[must_use]
    pub fn verify_digest(&self) -> bool {
        self.witness_digest == witness_block_digest(self.kind, &self.payload)
    }
}

/// Decoupled binding mapping a checked subject digest and interface-pinned
/// [`ProofCacheKey`] to a content-addressed [`WitnessBlock`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ProofSubjectBinding {
    /// Canonical digest of the verified subject (obligation, module, DAG, etc.).
    pub subject_digest: Digest,
    /// Interface-pinned cache key enabling zero-recheck provider-swap reuse.
    pub cache_key: ProofCacheKey,
    /// Digest referencing a [`WitnessBlock`] in [`ZedProofArtifact::witnesses`].
    pub witness_digest: Digest,
}

/// Canonically sorted, BLAKE3-addressed `zed.proof` artifact decoupling subject
/// digests from content-addressed witness blocks (`design/04-06 §4.3`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZedProofArtifact {
    /// Proof kernel version that emitted this artifact.
    pub kernel_version: u32,
    /// Strictly ascending by `subject_digest` (no duplicate subjects).
    pub subjects: Vec<ProofSubjectBinding>,
    /// Strictly ascending by `witness_digest` (deduplicated content-addressed pool).
    pub witnesses: Vec<WitnessBlock>,
}

impl ZedProofArtifact {
    /// Builds a canonically sorted and witness-deduplicated [`ZedProofArtifact`].
    ///
    /// # Errors
    /// Returns [`ReplayError::DuplicateSubject`] if two entries share the same
    /// `subject_digest`, or [`ReplayError::NonCanonicalCacheKey`] if any entry
    /// carries unsorted digests.
    pub fn build(
        kernel_version: u32,
        entries: Vec<(Digest, ProofCacheKey, WitnessBlock)>,
    ) -> Result<Self, ReplayError> {
        let mut subjects = Vec::with_capacity(entries.len());
        let mut witnesses = Vec::with_capacity(entries.len());
        for (subject_digest, cache_key, block) in entries {
            if !cache_key.is_canonical() || cache_key.obligation_hash != subject_digest {
                return Err(ReplayError::NonCanonicalCacheKey {
                    subject: subject_digest,
                });
            }
            let witness_digest = block.witness_digest;
            subjects.push(ProofSubjectBinding {
                subject_digest,
                cache_key,
                witness_digest,
            });
            witnesses.push(block);
        }
        subjects.sort_unstable_by_key(|s| s.subject_digest);
        for pair in subjects.windows(2) {
            if pair[0].subject_digest == pair[1].subject_digest {
                return Err(ReplayError::DuplicateSubject {
                    subject: pair[0].subject_digest,
                });
            }
        }
        witnesses.sort_unstable_by_key(|w| w.witness_digest);
        witnesses.dedup_by_key(|w| w.witness_digest);
        Ok(Self {
            kernel_version,
            subjects,
            witnesses,
        })
    }
}

/// Parsed `proof <64-lowercase-hex> <pkg>` pin entry from `zed.pins`
/// (`design/04-06 §4.3(4)`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ProofPinLine {
    /// Expected BLAKE3 digest of the pinned `zed.proof` artifact.
    pub digest: Digest,
    /// Pinned package identifier.
    pub package: String,
}

/// Verified audit entry for one subject inside a [`ReplayReport`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedSubjectSummary {
    /// Verified subject digest.
    pub subject_digest: Digest,
    /// Canonical digest of the subject's interface-pinned [`ProofCacheKey`].
    pub cache_key_digest: Digest,
    /// Content-addressed digest of the replayed [`WitnessBlock`].
    pub witness_digest: Digest,
    /// Witness kind dispatched to its independent `zed-verify` replayer.
    pub kind: WitnessKind,
    /// Independent evidence grade achieved by replay.
    pub grade: Grade,
}

/// Audit summary returned by [`super::verify_proof_artifact_replay_only`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReplayReport {
    /// Minimum achieved [`Grade`] across all replayed subjects (`Grade::Proved` when empty or all proved).
    pub grade: Grade,
    /// Canonical BLAKE3 digest of the verified [`ZedProofArtifact`].
    pub artifact_digest: Digest,
    /// Ordered per-subject verification summaries matching `artifact.subjects`.
    pub verified_subjects: Vec<VerifiedSubjectSummary>,
    /// Number of distinct verified witness blocks.
    pub verified_witnesses: usize,
    /// Number of subject bindings that shared a deduplicated witness block.
    pub reused_witness_blocks: usize,
}

/// Fail-closed rejection reasons for `zed.proof` decoding, pin checking, and
/// `--replay-only` verification.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ReplayError {
    /// Artifact kernel version does not match the running verifier kernel version.
    #[error("unsupported proof kernel version: expected {expected}, found {found}")]
    UnsupportedKernelVersion {
        /// Expected kernel version.
        expected: u32,
        /// Version stored in the artifact or cache key.
        found: u32,
    },
    /// Subject bindings are not in strictly ascending order by `subject_digest`.
    #[error("subjects not strictly ascending at index {index}")]
    UnsortedSubjects {
        /// First out-of-order subject index.
        index: usize,
    },
    /// Two bindings declare the same `subject_digest`.
    #[error("duplicate subject digest {subject}")]
    DuplicateSubject {
        /// Repeated subject digest.
        subject: Digest,
    },
    /// Witness blocks are not in strictly ascending order by `witness_digest`.
    #[error("witness blocks not strictly ascending at index {index}")]
    UnsortedWitnesses {
        /// First out-of-order witness index.
        index: usize,
    },
    /// Two witness blocks declare the same `witness_digest`.
    #[error("duplicate witness digest {witness}")]
    DuplicateWitness {
        /// Repeated witness digest.
        witness: Digest,
    },
    /// A subject's [`ProofCacheKey`] has unsorted or duplicate digest lists.
    #[error("non-canonical cache key for subject {subject}")]
    NonCanonicalCacheKey {
        /// Subject digest owning the non-canonical cache key.
        subject: Digest,
    },
    /// A [`WitnessBlock`]'s stored `witness_digest` disagrees with its payload hash.
    #[error("witness block digest mismatch: expected {expected}, found {found}")]
    WitnessDigestMismatch {
        /// Stored digest header.
        expected: Digest,
        /// Recomputed BLAKE3 digest.
        found: Digest,
    },
    /// A subject binding references a witness digest absent from `artifact.witnesses`.
    #[error("subject {subject} references missing witness {witness}")]
    MissingWitness {
        /// Subject digest with the dangling reference.
        subject: Digest,
        /// Missing witness digest.
        witness: Digest,
    },
    /// A witness block is not referenced by any subject (unverified payload smuggling).
    #[error("unreferenced witness block {witness}")]
    UnreferencedWitness {
        /// Digest of the unreferenced witness block.
        witness: Digest,
    },
    /// A required subject expected by the caller is missing from the artifact.
    #[error("missing expected subject {subject} in --replay-only artifact")]
    MissingExpectedSubject {
        /// Required subject digest absent from `artifact.subjects`.
        subject: Digest,
    },
    /// The `zed.pins` `proof` digest disagrees with `proof_artifact_digest(artifact)`.
    #[error("zed.pins proof digest mismatch for `{package}`: expected {expected}, found {found}")]
    PinMismatch {
        /// Package identifier from `zed.pins`.
        package: String,
        /// Pinned digest in `zed.pins`.
        expected: Digest,
        /// Actual digest of the artifact.
        found: Digest,
    },
    /// Malformed `zed.pins` `proof` line or invalid package identifier.
    #[error("invalid proof pin: {detail}")]
    InvalidPinFormat {
        /// Plain-English explanation.
        detail: String,
    },
    /// `--replay-only` lacks required external subject data (DAG, LawContext, or ZIR module).
    #[error("missing external replay context for {kind:?} subject {subject}")]
    MissingReplayContext {
        /// Subject missing its replay input.
        subject: Digest,
        /// Witness kind requiring external context.
        kind: WitnessKind,
    },
    /// Decoded certificate does not cryptographically bind to `subject_digest`.
    #[error("subject binding mismatch for {kind:?} subject {subject}: {detail}")]
    SubjectMismatch {
        /// Subject digest claimed by the artifact.
        subject: Digest,
        /// Witness kind checked.
        kind: WitnessKind,
        /// Plain-English mismatch detail.
        detail: String,
    },
    /// Underlying certificate bytes failed canonical decoding.
    #[error("failed to decode {kind:?} witness {witness}: {detail}")]
    WitnessDecode {
        /// Witness block digest.
        witness: Digest,
        /// Declared witness kind.
        kind: WitnessKind,
        /// Decoder error message.
        detail: String,
    },
    /// Independent `zed-verify` replayer rejected the witness or disallowed grade.
    #[error("independent replay rejected {kind:?} for subject {subject}: {detail}")]
    WitnessVerifyFailed {
        /// Subject digest whose replay failed.
        subject: Digest,
        /// Witness kind rejected.
        kind: WitnessKind,
        /// Verifier error message.
        detail: String,
    },
    /// Canonical binary codec error.
    #[error("proof artifact binary codec error: {0}")]
    Codec(#[from] CertError),
    /// Canonical text `zed.proof` parser error.
    #[error("zed.proof text parse error on line {line}: {detail}")]
    TextParse {
        /// One-based line number.
        line: usize,
        /// Plain-English error detail.
        detail: String,
    },
}

/// Returns `true` iff `digests` is strictly ascending (sorted and duplicate-free).
#[must_use]
pub(crate) fn strictly_ascending_digests(digests: &[Digest]) -> bool {
    digests.windows(2).all(|w| w[0] < w[1])
}

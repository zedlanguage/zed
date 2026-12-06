//! Canonical `zed.proof` artifact, mandatory `--replay-only` cold-cache
//! verifier, `zed.pins` `proof` pin checker, and interface-pinned provider
//! proof reuse (`R6-03/proof-replay`, `design/04-06 §4.3`).
//!
//! Depends only on `zed-ds`, `zed-hash`, `zed-intern`, `zed-num`, `zed-span`,
//! and `zed-zir`; never on `zed-opt`, `zed-domains`, `zed-check`, `zed-stage`,
//! `zed-resolve`, `zed-codegen`, or `zed-driver`.

#![forbid(unsafe_code)]

pub mod codec;
mod dispatch;
pub mod text_codec;
pub mod types;
pub mod verify;

pub use codec::{
    decode_proof_artifact, encode_proof_artifact, proof_artifact_digest, witness_block_digest,
};
pub use text_codec::{
    decode_proof_artifact_text, encode_proof_artifact_text, format_proof_pin, parse_proof_pin,
    verify_proof_pin,
};
pub use types::{
    ProofCacheKey, ProofPinLine, ProofSubjectBinding, ReplayError, ReplayReport,
    VerifiedSubjectSummary, WitnessBlock, WitnessKind, ZedProofArtifact,
};
pub use verify::{
    CombinedOptReplayInput, ProofArtifactCache, ProofKernelReplayInput, ReplayContext,
    TerminationReplayInput, TraceOrderReplayInput, verify_proof_artifact_replay_only,
};

/// Kind tag of a canonical [`ZedProofArtifact`] inside `b"ZEDVCERT"`.
pub const KIND_PROOF_ARTIFACT: u8 = 11;
/// Framed `Domain::Cert` BLAKE3 tag for [`ZedProofArtifact`].
pub const PROOF_ARTIFACT_HASH_TAG: &str = "zed.verify.proof_replay.artifact.v1";
/// Framed `Domain::Cert` BLAKE3 tag for [`ProofCacheKey`].
pub const PROOF_CACHE_KEY_HASH_TAG: &str = "zed.verify.proof_replay.cache_key.v1";
/// Framed `Domain::Cert` BLAKE3 tag for content-addressed [`WitnessBlock`] entries.
pub const WITNESS_BLOCK_HASH_TAG: &str = "zed.verify.proof_replay.witness.v1";
/// Canonical text format header for serialized `zed.proof` artifacts.
pub const PROOF_ARTIFACT_TEXT_HEADER: &str = "zed.proof v1";
/// Current tiny-TCB proof kernel version encoded into every [`ProofCacheKey`].
pub const PROOF_KERNEL_VERSION: u32 = 1;

/// Hard ceiling on subject bindings in one [`ZedProofArtifact`].
pub const MAX_PROOF_SUBJECTS: usize = 65_536;
/// Hard ceiling on witness blocks in one [`ZedProofArtifact`].
pub const MAX_PROOF_WITNESSES: usize = 65_536;
/// Hard ceiling on `@decides` or `interface` signature digests in one [`ProofCacheKey`].
pub const MAX_KEY_DIGESTS: usize = 4_096;
/// Hard ceiling on one encoded witness payload in bytes (16 MiB).
pub const MAX_WITNESS_PAYLOAD_BYTES: usize = 16 * 1024 * 1024;
/// Hard ceiling on package identifier byte length in a `zed.pins` `proof` line.
pub const MAX_PIN_PACKAGE_BYTES: usize = 256;

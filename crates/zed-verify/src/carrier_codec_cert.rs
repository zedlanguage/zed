//! Independent Layer-1 tiny-TCB certificate verifier for Universal Multi-Carrier
//! Fusion (Law M5: Arrays, Seqs, Bytes, UTF-8 Strings, Streams, Maps, Sets) and
//! Multi-Stage Push-Automaton Codec Composition (Law M6: `Stage_1 ▷ ... ▷ Stage_k ▷ Sink`).
//!
//! Strictly TCB-isolated: depends ONLY on Layer 0/1 primitives (`zed-ds`,
//! `zed-hash`, `zed-intern`, `zed-zir`) and NEVER on `zed-opt`, `zed-stage`,
//! or `zed-codegen`. Independently validates every fusion claim directly
//! against `(pre_zir, post_zir)` in `O(V + E)` linear time and fails closed on
//! any structural, escape, `@cryptosafe`, purity, error-order, `@fuel`,
//! acyclicity, or post-ZIR witness violation.

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_zir::{FuncId, NodeId, ValueId, ZirError, ZirModule, alpha_hash_module, validate_module};

use crate::Grade;
use crate::carrier_codec_cert_check::{
    check_elided_intermediates, check_error_order_and_fuel, check_post_witnesses,
};
use crate::carrier_codec_cert_index::{build_module_index, check_stages_and_acyclic};

/// Domain-separation version tag for [`CarrierCodecFuseCert`] BLAKE3 commitments.
pub const CARRIER_CODEC_CERT_TAG: &str = "zed.verify.carrier_codec_fuse.v1";

/// Carrier family participating in a Law M5 multi-carrier fusion chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CarrierKind {
    /// Indexed contiguous array (`[T]`).
    Array,
    /// Ordered finger-tree sequence (`Seq(T)`).
    Seq,
    /// Immutable byte buffer (`Bytes`).
    Bytes,
    /// Validated UTF-8 string / rope (`Utf8String`).
    Utf8Str,
    /// Incremental pull/push stream or DBSP dataflow stream.
    Stream,
    /// Persistent key-value map (`Map(K, V)`).
    Map,
    /// Persistent deduplicated set (`Set(T)`).
    Set,
}

impl CarrierKind {
    /// Canonical single-byte discriminant for framed BLAKE3 hashing.
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Array => 1,
            Self::Seq => 2,
            Self::Bytes => 3,
            Self::Utf8Str => 4,
            Self::Stream => 5,
            Self::Map => 6,
            Self::Set => 7,
        }
    }
}

/// Push-automaton element-rate classification for a Law M6 codec stage.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StageRateKind {
    /// One output element per input element (e.g. `map`, byte transform).
    OneToOne,
    /// Expanding stage emitting zero or more outputs per input (e.g. UTF-8 encode, Base64).
    OneToMany,
    /// Contracting stage consuming multiple inputs per output (e.g. UTF-8 decode, framing).
    ManyToOne,
    /// Selective transform emitting zero or one output per input (`where` + `map`).
    FilterMap,
    /// Terminal consumer folding or finalizing the fused pipeline with no intermediate output.
    TerminalSink,
}

impl StageRateKind {
    /// Canonical single-byte discriminant for framed BLAKE3 hashing.
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::OneToOne => 1,
            Self::OneToMany => 2,
            Self::ManyToOne => 3,
            Self::FilterMap => 4,
            Self::TerminalSink => 5,
        }
    }
}

/// Single stage claim inside a multi-carrier / multi-stage codec fusion chain.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CarrierCodecStageClaim {
    /// Unique stage identifier within the pipeline (`0..k`).
    pub stage_id: u32,
    /// Enclosing function in `pre_zir` and `post_zir`.
    pub func: FuncId,
    /// Carrier family handled by this stage.
    pub carrier: CarrierKind,
    /// Automaton input/output element rate of this stage.
    pub rate: StageRateKind,
    /// `pre_zir` nodes owned by this stage.
    pub stage_nodes: Vec<NodeId>,
    /// Upstream elided intermediate value consumed by this stage, if any.
    pub input_carrier: Option<ValueId>,
    /// Elided intermediate carrier value produced by this stage, if any.
    pub output_carrier: Option<ValueId>,
    /// Downstream stage identifier (`Stage_i ▷ Stage_{i+1}`), or `None` for terminal sinks.
    pub downstream_stage: Option<u32>,
    /// Ordered failure-atom tags (e.g. `#badEncoding`, `#truncated`, `#outOfBounds`) guarded here.
    pub error_order_tags: Vec<String>,
    /// `post_zir` fused `Theta` or scalarized register witness nodes replacing this stage.
    pub post_witness_nodes: Vec<NodeId>,
}

/// Unhashed claim bundle passed to [`build_carrier_codec_cert`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CarrierCodecFuseClaims {
    /// Ordered stage claims forming `Stage_1 ▷ ... ▷ Stage_k ▷ Sink`.
    pub stages: Vec<CarrierCodecStageClaim>,
    /// All intermediate carrier `ValueId`s in `pre_zir` claimed to be elided.
    pub elided_intermediates: Vec<ValueId>,
    /// Ordered end-to-end error-order proof tags preserved across all fused stages.
    pub error_order_proof_tags: Vec<String>,
    /// Explicit claim that zero `@cryptosafe` functions or regions were fused or elided.
    pub cryptosafe_excluded: bool,
    /// Explicit claim that `@fuel` step accounting and `#fuelExhausted` handlers are invariant.
    pub fuel_invariant: bool,
}

/// Framed, canonical BLAKE3-256 certificate for Law M5/M6 multi-carrier & codec fusion.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CarrierCodecFuseCert {
    /// α-invariant BLAKE3 digest of `pre_zir`.
    pub pre_zir_hash: Digest,
    /// α-invariant BLAKE3 digest of `post_zir`.
    pub post_zir_hash: Digest,
    /// Stage chain claims (`Stage_1 ▷ ... ▷ Stage_k ▷ Sink`).
    pub stages: Vec<CarrierCodecStageClaim>,
    /// Intermediate carrier `ValueId`s in `pre_zir` claimed to be elided.
    pub elided_intermediates: Vec<ValueId>,
    /// Ordered end-to-end error-order proof tags preserved across stages.
    pub error_order_proof_tags: Vec<String>,
    /// Claimed `@cryptosafe` exclusion bit (independently re-verified).
    pub cryptosafe_excluded: bool,
    /// Claimed `@fuel` invariance bit (independently re-verified).
    pub fuel_invariant: bool,
    /// Canonical framed BLAKE3 commitment over all certificate fields.
    pub cert_digest: Digest,
}

/// Verified proof artifact returned by [`verify_carrier_codec_cert`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ProofArtifact {
    /// Proof grade (`Grade::Proved` iff every soundness invariant passed).
    pub grade: Grade,
    /// Verified canonical BLAKE3 digest of the certificate.
    pub cert_digest: Digest,
    /// Verified α-invariant BLAKE3 digest of `pre_zir`.
    pub pre_zir_hash: Digest,
    /// Verified α-invariant BLAKE3 digest of `post_zir`.
    pub post_zir_hash: Digest,
    /// Number of verified stages in the fused chain.
    pub verified_stages: usize,
    /// Number of verified elided intermediate carrier values.
    pub elided_intermediates_verified: usize,
    /// Number of verified `post_zir` witness nodes (`Theta` / scalarized registers).
    pub fused_witness_nodes_verified: usize,
}

/// Fail-closed error taxonomy for independent [`CarrierCodecFuseCert`] verification.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum CarrierCodecCertError {
    /// Either `pre_zir` or `post_zir` failed structural ZIR validation.
    #[error("invalid ZIR module during carrier/codec certification: {0}")]
    InvalidZir(#[from] ZirError),
    /// Certificate declared an empty stage chain.
    #[error("carrier/codec fusion certificate must declare at least one stage")]
    EmptyStageChain,
    /// `pre_zir_hash` did not match `alpha_hash_module(pre_zir)`.
    #[error("pre-ZIR canonical BLAKE3 hash mismatch")]
    PreZirHashMismatch,
    /// `post_zir_hash` did not match `alpha_hash_module(post_zir)`.
    #[error("post-ZIR canonical BLAKE3 hash mismatch")]
    PostZirHashMismatch,
    /// Framed certificate `cert_digest` did not match canonical recomputation.
    #[error("carrier/codec certificate digest mismatch")]
    DigestMismatch,
    /// A stage referenced an out-of-bounds `FuncId`.
    #[error("stage {stage_id} references invalid function {func}")]
    InvalidFunc {
        /// Offending stage identifier.
        stage_id: u32,
        /// Invalid function identifier.
        func: FuncId,
    },
    /// A stage referenced an invalid or mis-scoped `pre_zir` node.
    #[error("stage {stage_id} invalid pre-ZIR node {node}: {reason}")]
    InvalidNode {
        /// Offending stage identifier.
        stage_id: u32,
        /// Offending node identifier.
        node: NodeId,
        /// Specific failure reason.
        reason: &'static str,
    },
    /// An elided intermediate `ValueId` was malformed, duplicated, or incompatible.
    #[error("invalid elided intermediate value {value}: {reason}")]
    InvalidIntermediate {
        /// Offending value identifier.
        value: ValueId,
        /// Specific failure reason.
        reason: &'static str,
    },
    /// An elided intermediate carrier value escaped into a result, container, or unknown call.
    #[error("elided intermediate value {value} escapes: {reason}")]
    EscapingIntermediate {
        /// Escaping value identifier.
        value: ValueId,
        /// Escape vector detected.
        reason: &'static str,
    },
    /// Fusion attempted to cross a `@cryptosafe` function or constant-time region boundary.
    #[error("@cryptosafe boundary violation at stage {stage_id}: {reason}")]
    CryptosafeViolation {
        /// Offending stage identifier.
        stage_id: u32,
        /// Specific `@cryptosafe` violation.
        reason: &'static str,
    },
    /// A stage contained an impure port call, state token, or opaque/foreign call.
    #[error("impure node {node} in stage {stage_id}: {reason}")]
    ImpureStageNode {
        /// Offending stage identifier.
        stage_id: u32,
        /// Offending node identifier.
        node: NodeId,
        /// Specific purity violation.
        reason: &'static str,
    },
    /// Fallible `ElseHandle` error handlers were dropped, reordered, or mismatched.
    #[error("fallible error-order or UTF-8 soundness violation: {reason}")]
    ErrorOrderViolation {
        /// Specific error-order violation.
        reason: &'static str,
    },
    /// `@fuel` invariance or `#fuelExhausted` accounting was violated.
    #[error("@fuel invariance violation: {reason}")]
    FuelInvarianceViolation {
        /// Specific `@fuel` violation.
        reason: &'static str,
    },
    /// Stage dependency graph contained a cycle, duplicate stage ID, or broken link.
    #[error("stage dependency violation at stage {stage_id}: {reason}")]
    CyclicStageDependency {
        /// Offending stage identifier.
        stage_id: u32,
        /// Specific DAG violation.
        reason: &'static str,
    },
    /// Claimed elided intermediate allocation still exists in `post_zir`.
    #[error(
        "elided allocation still present in {func}: pre={pre_count}, post={post_count}, elided={elided_count}"
    )]
    ElidedAllocationStillPresent {
        /// Enclosing function identifier.
        func: FuncId,
        /// Count of producer allocations in `pre_zir`.
        pre_count: usize,
        /// Count of producer allocations in `post_zir`.
        post_count: usize,
        /// Number claimed elided.
        elided_count: usize,
    },
    /// A `post_zir` fused witness node was missing, invalid, or mis-scoped.
    #[error("invalid post-ZIR witness node {node} at stage {stage_id}: {reason}")]
    InvalidPostWitness {
        /// Offending stage identifier.
        stage_id: u32,
        /// Offending witness node identifier.
        node: NodeId,
        /// Specific witness failure.
        reason: &'static str,
    },
}

fn hash_opt_u32(h: &mut Hasher, v: Option<u32>) {
    match v {
        Some(x) => {
            h.write_u8(1);
            h.write_u32(x);
        }
        None => h.write_u8(0),
    }
}

fn hash_stage_claim(h: &mut Hasher, st: &CarrierCodecStageClaim) {
    h.write_u32(st.stage_id);
    h.write_u32(st.func.0);
    h.write_u8(st.carrier.tag());
    h.write_u8(st.rate.tag());
    h.write_u64(st.stage_nodes.len() as u64);
    for &nid in &st.stage_nodes {
        h.write_u32(nid.0);
    }
    hash_opt_u32(h, st.input_carrier.map(|v| v.0));
    hash_opt_u32(h, st.output_carrier.map(|v| v.0));
    hash_opt_u32(h, st.downstream_stage);
    h.write_u64(st.error_order_tags.len() as u64);
    for tag in &st.error_order_tags {
        h.write_str(tag);
    }
    h.write_u64(st.post_witness_nodes.len() as u64);
    for &wn in &st.post_witness_nodes {
        h.write_u32(wn.0);
    }
}

/// Computes the canonical framed `Domain::Zir` BLAKE3-256 commitment over all fields of a
/// [`CarrierCodecFuseCert`]. Performs zero heap allocations.
#[must_use]
pub fn compute_carrier_codec_cert_digest(
    pre_zir_hash: Digest,
    post_zir_hash: Digest,
    stages: &[CarrierCodecStageClaim],
    elided_intermediates: &[ValueId],
    error_order_proof_tags: &[String],
    cryptosafe_excluded: bool,
    fuel_invariant: bool,
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(CARRIER_CODEC_CERT_TAG);
    h.write_bytes(pre_zir_hash.as_bytes());
    h.write_bytes(post_zir_hash.as_bytes());
    h.write_u8(u8::from(cryptosafe_excluded));
    h.write_u8(u8::from(fuel_invariant));
    h.write_u64(elided_intermediates.len() as u64);
    for &vid in elided_intermediates {
        h.write_u32(vid.0);
    }
    h.write_u64(error_order_proof_tags.len() as u64);
    for tag in error_order_proof_tags {
        h.write_str(tag);
    }
    h.write_u64(stages.len() as u64);
    for st in stages {
        hash_stage_claim(&mut h, st);
    }
    h.finish()
}

/// Builds a canonically framed [`CarrierCodecFuseCert`] committing to `(pre_zir, post_zir, claims)`.
///
/// # Errors
/// Returns [`CarrierCodecCertError::InvalidZir`] if either module fails α-invariant hashing.
pub fn build_carrier_codec_cert(
    pre_zir: &ZirModule,
    post_zir: &ZirModule,
    interner: &Interner,
    claims: CarrierCodecFuseClaims,
) -> Result<CarrierCodecFuseCert, CarrierCodecCertError> {
    let pre_zir_hash = alpha_hash_module(pre_zir, interner)?;
    let post_zir_hash = alpha_hash_module(post_zir, interner)?;
    let cert_digest = compute_carrier_codec_cert_digest(
        pre_zir_hash,
        post_zir_hash,
        &claims.stages,
        &claims.elided_intermediates,
        &claims.error_order_proof_tags,
        claims.cryptosafe_excluded,
        claims.fuel_invariant,
    );
    Ok(CarrierCodecFuseCert {
        pre_zir_hash,
        post_zir_hash,
        stages: claims.stages,
        elided_intermediates: claims.elided_intermediates,
        error_order_proof_tags: claims.error_order_proof_tags,
        cryptosafe_excluded: claims.cryptosafe_excluded,
        fuel_invariant: claims.fuel_invariant,
        cert_digest,
    })
}

/// Independently verifies `cert` directly against `(pre_zir, post_zir)` in `O(V + E)` linear time.
///
/// Returns `Ok(ProofArtifact { grade: Grade::Proved, .. })` if and only if all six independent
/// soundness checks pass without exception:
/// 1. Structural ZIR validity and exact canonical BLAKE3 digest match on `pre_zir`, `post_zir`,
///    and `cert.cert_digest`.
/// 2. Non-escape proof for every elided intermediate carrier `ValueId`.
/// 3. Pure-carrier and `@cryptosafe` isolation across all stages and witnesses.
/// 4. Fallible `ElseHandle` error-order and UTF-8 soundness preservation.
/// 5. `@fuel` invariance and strict acyclicity of stage dependencies.
/// 6. Post-ZIR witness verification confirming elided allocations vanished or were replaced.
///
/// # Errors
/// Fails closed with [`CarrierCodecCertError`] on any forgery, tamper, or invariant violation.
pub fn verify_carrier_codec_cert(
    pre_zir: &ZirModule,
    post_zir: &ZirModule,
    interner: &Interner,
    cert: &CarrierCodecFuseCert,
) -> Result<ProofArtifact, CarrierCodecCertError> {
    validate_module(pre_zir)?;
    validate_module(post_zir)?;

    let expected_pre = alpha_hash_module(pre_zir, interner)?;
    if cert.pre_zir_hash != expected_pre {
        return Err(CarrierCodecCertError::PreZirHashMismatch);
    }
    let expected_post = alpha_hash_module(post_zir, interner)?;
    if cert.post_zir_hash != expected_post {
        return Err(CarrierCodecCertError::PostZirHashMismatch);
    }
    let expected_digest = compute_carrier_codec_cert_digest(
        expected_pre,
        expected_post,
        &cert.stages,
        &cert.elided_intermediates,
        &cert.error_order_proof_tags,
        cert.cryptosafe_excluded,
        cert.fuel_invariant,
    );
    if cert.cert_digest != expected_digest {
        return Err(CarrierCodecCertError::DigestMismatch);
    }
    if cert.stages.is_empty() {
        return Err(CarrierCodecCertError::EmptyStageChain);
    }

    let pre_idx = build_module_index(pre_zir, interner);
    let post_idx = build_module_index(post_zir, interner);

    let stage_idx = check_stages_and_acyclic(pre_zir, &pre_idx, post_zir, &post_idx, cert)?;
    let elided_prim_counts = check_elided_intermediates(pre_zir, &pre_idx, cert, &stage_idx)?;
    check_error_order_and_fuel(&pre_idx, &post_idx, cert, &stage_idx)?;
    let witnesses = check_post_witnesses(post_zir, &post_idx, &pre_idx, cert, &elided_prim_counts)?;

    Ok(ProofArtifact {
        grade: Grade::Proved,
        cert_digest: expected_digest,
        pre_zir_hash: expected_pre,
        post_zir_hash: expected_post,
        verified_stages: cert.stages.len(),
        elided_intermediates_verified: cert.elided_intermediates.len(),
        fused_witness_nodes_verified: witnesses,
    })
}

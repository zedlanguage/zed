//! Typed errors for certificate decoding and structural validation.

use thiserror::Error;

use crate::farkas::FarkasError;

/// Rejection reasons of the certificate codec and structural validator.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum CertError {
    /// Input does not start with the certificate magic bytes.
    #[error("bad certificate magic")]
    BadMagic,
    /// Input declares an unsupported format version.
    #[error("unsupported certificate format version {found}")]
    UnsupportedVersion {
        /// Declared version.
        found: u16,
    },
    /// Input encodes a different top-level certificate kind.
    #[error("certificate kind {found} does not match expected kind {expected}")]
    WrongKind {
        /// Expected kind tag.
        expected: u8,
        /// Declared kind tag.
        found: u8,
    },
    /// Input ends before a complete value was decoded.
    #[error("truncated certificate at byte {offset}")]
    Truncated {
        /// Byte offset where more input was required.
        offset: usize,
    },
    /// Input continues after the complete certificate.
    #[error("trailing bytes after certificate at byte {offset}")]
    TrailingBytes {
        /// Byte offset of the first trailing byte.
        offset: usize,
    },
    /// A LEB128 integer uses a non-minimal (overlong) encoding.
    #[error("non-canonical varint at byte {offset}")]
    NonCanonicalVarint {
        /// Byte offset of the varint.
        offset: usize,
    },
    /// A LEB128 integer exceeds 64 bits or its target field width.
    #[error("varint out of range at byte {offset}")]
    VarintOutOfRange {
        /// Byte offset of the varint.
        offset: usize,
    },
    /// An exact integer uses a non-minimal two's-complement encoding.
    #[error("non-canonical integer at byte {offset}")]
    NonCanonicalInt {
        /// Byte offset of the integer payload.
        offset: usize,
    },
    /// An enum or option tag is not defined by the format.
    #[error("invalid tag {tag} at byte {offset}")]
    InvalidTag {
        /// Byte offset of the tag.
        offset: usize,
        /// Offending tag value.
        tag: u8,
    },
    /// A declared element count or byte length exceeds the remaining input.
    #[error("declared length {declared} exceeds remaining input at byte {offset}")]
    LengthExceedsInput {
        /// Byte offset of the length prefix.
        offset: usize,
        /// Declared length.
        declared: u64,
    },
    /// `steps[0].before` does not match `initial`.
    #[error("certificate initial hash mismatch")]
    InitialHashMismatch,
    /// `steps[index].before` does not match `steps[index - 1].after`.
    #[error("broken certificate hash chain at step {index}")]
    BrokenChain {
        /// Zero-based index of the disconnected step.
        index: usize,
    },
    /// The last `after` (or `initial` when empty) does not match `final_addr`.
    #[error("certificate final hash mismatch")]
    FinalHashMismatch,
    /// Step `step` lists matched node ids out of strictly ascending order.
    #[error("step {step} matched node ids are not strictly ascending")]
    UnsortedMatchedNodes {
        /// Step index.
        step: usize,
    },
    /// Step `step` fusion witness has an empty producer or consumer set.
    #[error("step {step} fusion witness has an empty node set")]
    EmptyFusionSet {
        /// Step index.
        step: usize,
    },
    /// Step `step` fusion witness node set is not strictly ascending.
    #[error("step {step} fusion node set is not strictly ascending")]
    UnsortedFusionSet {
        /// Step index.
        step: usize,
    },
    /// Step `step` fusion witness lists `node` as both producer and consumer.
    #[error("step {step} fusion node {node} is both producer and consumer")]
    OverlappingFusionSets {
        /// Step index.
        step: usize,
        /// Shared node id.
        node: u32,
    },
    /// Step `step` carries a structurally invalid linear witness.
    #[error("step {step} linear witness: {source}")]
    Linear {
        /// Step index.
        step: usize,
        /// Underlying linear certificate defect.
        #[source]
        source: FarkasError,
    },
    /// Step `step` carries non-canonical multi-side linear witnesses (fewer than
    /// 2 entries or not strictly ascending by witness digest).
    #[error("step {step} multi-side law witnesses are not canonical")]
    NonCanonicalLawSides {
        /// Step index.
        step: usize,
    },
}

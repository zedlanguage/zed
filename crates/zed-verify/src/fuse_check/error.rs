//! Typed rejection errors of the independent Weld fusion and Perceus
//! memory-plan verifier (`R3-03b2/fuse-check`).

use thiserror::Error;
use zed_zir::{FuncId, NodeId, RcPlanError, ValueId, ZirError};

use crate::cert::{BuilderKind, RewriteRule};
use crate::cert_error::CertError;

/// Typed rejection reasons of the independent Weld fusion and memory-plan verifier.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum FuseCheckError {
    /// Either the input or output ZIR module failed structural validation.
    #[error("invalid ZIR module: {0}")]
    InvalidZir(#[from] ZirError),
    /// The top-level certificate failed structural validation.
    #[error("invalid verify certificate: {0}")]
    InvalidCert(#[from] CertError),
    /// Perceus RC planning or static ownership conservation failed.
    #[error("Perceus RC imbalance in {} module: {source}", if *.after { "after" } else { "before" })]
    RcImbalance {
        /// `false` for `before`, `true` for `after`.
        after: bool,
        /// Underlying Perceus RC verification error.
        #[source]
        source: RcPlanError,
    },
    /// `after` stamped `AliasClass::Unique` on an edge without exclusive unique provenance in `before`.
    #[error("forged AliasClass::Unique on value {value:?} without exclusive unique ownership")]
    ForgedUniqueAlias {
        /// Offending value in `after`.
        value: ValueId,
    },
    /// `alpha_hash_module(before)` does not match `step.before`.
    #[error("before-module BLAKE3 hash does not match step.before")]
    BeforeHashMismatch,
    /// `alpha_hash_module(after)` does not match `step.after`.
    #[error("after-module BLAKE3 hash does not match step.after")]
    AfterHashMismatch,
    /// `alpha_hash_module(initial)` does not match `cert.initial`.
    #[error("initial module BLAKE3 hash does not match cert.initial")]
    InitialHashMismatch,
    /// `alpha_hash_module(final)` does not match `cert.final_addr`.
    #[error("final module BLAKE3 hash does not match cert.final_addr")]
    FinalHashMismatch,
    /// Trace snapshot slice length does not match `cert.steps.len()`.
    #[error("fusion trace has {found} post-step modules for {expected} certificate steps")]
    TraceLengthMismatch {
        /// Number of steps in the certificate.
        expected: usize,
        /// Number of post-step module snapshots supplied.
        found: usize,
    },
    /// Fusion witness has an empty producer or consumer node set.
    #[error("fusion certificate has an empty producer or consumer set")]
    EmptyFusionSet,
    /// Fusion witness or `step.matched` node list is not strictly ascending.
    #[error("fusion certificate node set is not strictly ascending")]
    UnsortedNodeSet,
    /// A node ID appears in both `producers` and `consumers`.
    #[error("fusion node {node} appears in both producers and consumers")]
    OverlappingFusionSets {
        /// Overlapping node ID.
        node: u32,
    },
    /// A node ID in `producers` or `consumers` exceeds `before.nodes.len()`.
    #[error("fusion node {node} is out of bounds (node count {count})")]
    NodeOutOfBounds {
        /// Out-of-bounds node ID.
        node: u32,
        /// Node count of `before`.
        count: usize,
    },
    /// `step.matched` does not equal `sorted_union(producers, consumers)`.
    #[error("step.matched does not equal sorted_union(producers, consumers)")]
    MatchedSetMismatch,
    /// `after.nodes[fused]` is missing, not a `Theta`, or does not match the replayed fused loop.
    #[error("invalid fused Theta node {node}: {reason}")]
    InvalidFusedNode {
        /// Declared fused node ID.
        node: u32,
        /// Plain-language failure reason.
        reason: &'static str,
    },
    /// Declared `FusionCert.builder` disagrees with the independently inferred Weld builder kind.
    #[error("builder mismatch: certificate declares {declared:?} but graph lowers as {inferred:?}")]
    BuilderMismatch {
        /// Declared builder in the certificate.
        declared: BuilderKind,
        /// Independently inferred builder.
        inferred: BuilderKind,
    },
    /// An impure `PortCall` or non-`Pure` effect barrier forbids fusion.
    #[error("impure PortCall or effect barrier at node {node:?} blocks fusion")]
    ImpureBarrier {
        /// Offending barrier node.
        node: NodeId,
    },
    /// Strict IEEE-754 determinism forbids float reassociation or `#canonicalTree` sequentialization.
    #[error("strict IEEE float determinism violation at node {node:?}: {reason}")]
    StrictFloatDeterminism {
        /// Offending node.
        node: NodeId,
        /// Plain-language failure reason.
        reason: &'static str,
    },
    /// Entry-10 non-affine GF(2) XOR bit-swizzle layout guard was violated.
    #[error("non-affine Entry-10 XOR layout violation at node {node:?}: {reason}")]
    NonAffineLayoutViolation {
        /// Offending node.
        node: NodeId,
        /// Plain-language failure reason.
        reason: &'static str,
    },
    /// Key-reordering producer cannot fuse into an order-sensitive consumer.
    #[error(
        "reordering producer {producer:?} cannot fuse into order-sensitive consumer {consumer:?}"
    )]
    OrderViolation {
        /// Reordering producer node.
        producer: NodeId,
        /// Order-sensitive consumer node.
        consumer: NodeId,
    },
    /// Recursive `Discard { top_down: true }` cannot lower to a flat loop filter.
    #[error("recursive top_down Discard at node {node:?} cannot fuse into a flat loop")]
    TopDownDiscardUnsupported {
        /// Offending `Discard` node.
        node: NodeId,
    },
    /// `PrimOp::PrefixScan` fails flags, `Array` output, or associative monoid guards.
    #[error("unsound PrefixScan lowering at node {node:?}: {reason}")]
    UnsoundPrefixScan {
        /// Offending `PrefixScan` node.
        node: NodeId,
        /// Plain-language failure reason.
        reason: &'static str,
    },
    /// `MapGet` inside a fused loop lacks a `#notFound` (or default) `ElseHandle` catch.
    #[error("MapGet inside fused loop at node {node:?} lacks a #notFound ElseHandle catch")]
    MissingNotFoundHandler {
        /// Offending loop or `ElseHandle` node.
        node: NodeId,
    },
    /// Logical collection key validity was violated across stages.
    #[error("logical key validity violation at node {node:?}: {reason}")]
    KeyValidityViolation {
        /// Offending stage or consumer node.
        node: NodeId,
        /// Plain-language failure reason.
        reason: &'static str,
    },
    /// A loop accumulator parameter escaped outside its structural update site.
    #[error("loop accumulator escapes structurally at node {node:?}")]
    NonStructuralAccEscape {
        /// Offending loop node.
        node: NodeId,
    },
    /// An intermediate producer output, length, or guard value escapes outside the fused pipeline.
    #[error("intermediate value {value:?} escapes outside fused pipeline")]
    EscapingIntermediate {
        /// Escaping value ID.
        value: ValueId,
    },
    /// Outer function signature (params, results, entry, or exported flag) changed across fusion.
    #[error("outer function signature mismatch on {func:?}: {reason}")]
    SignatureMismatch {
        /// Offending function ID.
        func: FuncId,
        /// Plain-language failure reason.
        reason: &'static str,
    },
    /// An unrelated function not touched by the fusion step was modified in `after`.
    #[error("uninvolved function {func:?} was tampered with between before and after")]
    UninvolvedTampering {
        /// Tampered function ID.
        func: FuncId,
    },
    /// Fusion unexpectedly inflated container allocation sites.
    #[error("fusion inflated container allocations ({before_allocs} -> {after_allocs})")]
    AllocationInflation {
        /// Allocation count in `before`.
        before_allocs: usize,
        /// Allocation count in `after`.
        after_allocs: usize,
    },
    /// Step carries a non-fusion justification (`Law` or `DomainFact`).
    #[error("step {step} carries non-fusion justification {rule:?}")]
    UnsupportedJustification {
        /// Zero-based step index.
        step: usize,
        /// Found rewrite rule.
        rule: RewriteRule,
    },
    /// Independent replay diverged from `after` or failed structural equivalence.
    #[error("independent fusion replay mismatch at step {step}: {reason}")]
    ReplayMismatch {
        /// Zero-based step index.
        step: usize,
        /// Plain-language failure reason.
        reason: &'static str,
    },
}

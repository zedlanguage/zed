//! Flat-arena e-graph congruence closure core with canonical sorted AC
//! multisets, framed BLAKE3 content addressing, proof-forest edge recording,
//! and normative `@cryptosafe` secret-bit preservation (`R7-02a/egraph-core`).
//!
//! Modules:
//! - [`node`]: compact [`EClassId`]/[`ENodeId`] handles, [`ENode`] variants
//!   (including canonical sorted [`ENode::AcMulti`] multisets), resource limits,
//!   and structured [`EGraphError`] refusals.
//! - [`analysis`]: monotone constant-folding lattice and `@cryptosafe`
//!   secret-bit / `Wipe`-barrier merge guards.
//! - [`proof`]: `O(1)`-per-merge intrusive spanning-forest proof log and
//!   strictly iterative BFS path extraction ready for `R7-02a/egraph-cert`.
//! - [`core`]: flat-arena [`EGraph`] reusing [`zed_ds::UnionFind`] with
//!   hashconsing, AC flattening, queries, and proof-path explanation.
//! - [`rebuild`]: strictly iterative `O(n log n)` deferred congruence closure
//!   and atomic `@cryptosafe`-guarded e-class merging.
//! - [`hash`]: insertion-order-invariant, alpha-invariant framed BLAKE3 digests
//!   under domain tag `"zed.opt.egraph.v1"`.

#![forbid(unsafe_code)]

/// Monotone e-class analysis lattice and `@cryptosafe` secret-bit guards.
pub mod analysis;
/// Flat-arena [`EGraph`] arena, hashconsing, queries, and AC flattening.
pub mod core;
/// Framed BLAKE3 content-addressed canonical class and graph digests.
pub mod hash;
/// E-graph arena identifiers, canonical e-nodes, limits, and errors.
pub mod node;
/// Flat spanning-forest proof edge log and iterative equivalence explanation.
pub mod proof;
/// Strictly iterative `O(n log n)` union and deferred congruence closure.
pub mod rebuild;

pub use analysis::{ConstLattice, MergeReason, RewriteSafety};
pub use core::EGraph;
pub use hash::{CanonicalDigests, EGRAPH_HASH_DOMAIN, compute_canonical_digests};
pub use node::{
    EAcOp, EBinOp, EClassId, EGraphError, EGraphLimits, ENode, ENodeId, EUnaryOp,
    SecretViolationKind,
};
pub use proof::{ProofEdge, ProofEdgeId, ProofStep};
pub use rebuild::RebuildStats;

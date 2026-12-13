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

/// Static weak term-acyclicity and non-growing rule-set admission check.
pub mod acyclicity;
/// Monotone e-class analysis lattice and `@cryptosafe` secret-bit guards.
pub mod analysis;
/// Compact union-explanation proof certificate emitter (`R7-02a/egraph-cert`).
pub mod cert;
/// Flat-arena [`EGraph`] arena, hashconsing, queries, and AC flattening.
pub mod core;
/// Compiled bytecode pattern e-matcher with iterative explicit-stack VM.
pub mod ematch;
mod ematch_vm;
/// Cost-guided acyclic and DAG-sharing e-graph extraction (`R7-02a/cost-extract`).
pub mod extract;
mod fold;
/// Framed BLAKE3 content-addressed canonical class and graph digests.
pub mod hash;
/// E-graph arena identifiers, canonical e-nodes, limits, and errors.
pub mod node;
/// Validated flat-arena pattern AST (`EPat`) and iterative RHS instantiation.
pub mod pat;
/// Flat spanning-forest proof edge log and iterative equivalence explanation.
pub mod proof;
/// Strictly iterative `O(n log n)` union and deferred congruence closure.
pub mod rebuild;
/// Algebraic and proof-enabled rewrite rules with `@cryptosafe` / IEEE guards.
pub mod rules;
mod rules_catalog;
mod rules_catalog_pass4;
/// Deterministic backoff equality-saturation scheduler.
pub mod scheduler;
/// Strictly iterative ZIR <-> E-Graph <-> canonical ZIR convergence bridge (`R7-02a/egraph-scale`).
pub mod zir_bridge;

pub use acyclicity::{
    AcyclicityReport, OpSym, PositionKey, RuleAdmissionError, check_weak_term_acyclicity,
};
pub use analysis::{ConstLattice, MergeReason, RewriteSafety};
pub use core::EGraph;
pub use ematch::{
    ConstPat, EGraphIndex, EmatchConfig, EmatchHit, EmatchInst, EmatchProgram, run_ematch,
    run_ematch_indexed,
};
pub use extract::{
    CostModel, DefaultCostModel, ExtractConfig, ExtractError, ExtractedDag, ExtractedId,
    ExtractedNode, extract_acyclic, extract_dag_aware, verify_extracted_dag_acyclic,
};
pub use hash::{CanonicalDigests, EGRAPH_HASH_DOMAIN, compute_canonical_digests};
pub use node::{
    EAcOp, EBinOp, EClassId, EGraphError, EGraphLimits, ENode, ENodeId, EUnaryOp,
    SecretViolationKind,
};
pub use pat::{DEFAULT_MAX_PAT_NODES, EPat, EPatBuilder, EPatNode, EmatchError, PatId, PatVar};
pub use proof::{ProofEdge, ProofEdgeId, ProofStep};
pub use rebuild::RebuildStats;
pub use rules::{
    EGraphRewriteRule, ProofLawFlag, ProofLawSet, RuleGuard, distributive_rule,
    standard_algebraic_rules,
};
pub use scheduler::{
    BackoffScheduler, SaturationError, SaturationReport, SaturationStopReason, SchedulerConfig,
};

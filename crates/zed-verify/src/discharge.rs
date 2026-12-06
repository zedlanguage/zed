//! Spec-fixed nine-rung obligation discharge engine, obligation grade lattice,
//! and monotonic three-tier build policy (`design/04-06 §2–§3`).
//!
//! Strictly isolated inside Layer-3 `zed-verify` using only Layer 0/1 crates
//! (`zed-hash`, `zed-intern`, `zed-num`, `zed-span`, `zed-zir`, `proof_kernel`,
//! `proof_replay`, and `linear`). All algorithms are deterministic, zero-wall-clock,
//! and strictly iterative.

#![forbid(unsafe_code)]

mod engine;
mod eval;
mod expr_util;
mod lattice;
mod rung1;
mod rung2;
mod rung2_norm;
mod rung2_poly;
mod rung3;
mod rung4_5;
mod rung5;
mod rung6_9;
mod rung7_shrink;
mod stirling;
mod types;
mod verdict;

pub use engine::{
    build_witness_artifact, discharge_obligation, shrink_collection_halving, shrink_int_halving,
};
pub use lattice::{
    BuildPolicy, BuildTier, ObligationCategory, ObligationGrade, TierAction, WaiverKind,
    WaiverRecord, evaluate_tier_policy,
};
pub use stirling::{StirlingCongruenceResult, decide_stirling_congruence, stirling_second_kind};
pub use types::{
    BinderDomain, CounterexampleWitness, DecisionClause, DecisionListClaim, DecisionListSpec,
    DischargeConfig, DischargeRequest, InductionHint, OBLIGATION_HASH_TAG, ObligationBinder,
    OperatorSyms, RefusalClass, RewriteLawSpec, RungId, StructuralRefusal,
};
pub use verdict::{DischargeVerdict, compute_obligation_digest};

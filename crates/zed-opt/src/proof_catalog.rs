//! Executable proof-trivialized optimization catalog, safe domain & pointer
//! niche unboxing classifier, and `O(V + E)` `DdgEdgeRank` / `TraceOrderCert`
//! unlock analyzer (`R7-00/zed-trivial-proofs`, `design/05-01 §3.1`,
//! `design/05-03 §6.4, §9.1`).

#![forbid(unsafe_code)]

pub mod catalog;
pub mod ddg_unlock;
mod ddg_unlock_types;
pub mod niche;
pub mod types;

pub use catalog::{
    PROOF_CATALOG_DIGEST_DOMAIN, all_passes_backed_by_proofs,
    all_strategy_eliminated_and_simplified_covered, has_proof_unlock_for_pass,
    proof_catalog_digest, unlock_entry, unlocks_for_classical_pass,
};
pub use ddg_unlock::{
    BoundedLookbackUnlock, DDG_UNLOCK_DIGEST_DOMAIN, DdgUnlockError, DdgUnlockReport,
    HyperplaneWavefrontUnlock, analyze_ddg_proof_unlocks, analyze_ddg_proof_unlocks_bound,
};
pub use niche::{
    CANON_F64_NAN_BITS, MAX_NICHED_PTR_ATOMS, NicheContext, NicheKind, NichePlan,
    classify_niche_unboxing,
};
pub use types::{
    ALL_OPTIMIZATION_UNLOCKS, OPTIMIZATION_UNLOCK_COUNT, OptimizationUnlockId, ProofUnlockEntry,
    StaticProofSource,
};

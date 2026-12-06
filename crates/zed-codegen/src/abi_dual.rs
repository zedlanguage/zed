//! Dual-Strategy Lowering planner, compiler-derived safe niche unboxing codecs,
//! and verified Cranelift CLIF SSA emitters (`R7-02b/place-solver`,
//! `design/05-01 §3.1`, `design/05-04 §1.5`).
//!
//! Strictly `#![forbid(unsafe_code)]`: plans layout-polymorphic witness tables vs.
//! monomorphized speed paths with identical per-type representations, seals
//! positive-position failure-atom return rows, unboxes `NichedI64` / `NichedPtr` /
//! `NichedF64` / `UnboxedSingleton` internally while guaranteeing
//! `abi_boundary_materializes_word == true` at external ABI boundaries, and
//! emits Cranelift-verified CLIF SSA functions for both strategies.

#![forbid(unsafe_code)]

mod clif;
mod codec;
mod model;
mod niche;
mod plan;

pub use clif::{ClifDualArtifact, emit_dual_strategy_stub_clif, emit_niche_boundary_clif};
pub use codec::{TaggedWord, decode_niche_word, encode_niche_word, niche_raw_skips_rc};
pub use model::{
    ABI_DUAL_PLAN_DOMAIN, AbiBoundaryKind, AbiDualError, BuildProfile, DualFuncPlan,
    DualLoweringConfig, DualLoweringPlan, DualNicheContext, DualNicheKind, DualNichePlan,
    LAYOUT_WITNESS_DOMAIN, LayoutWitnessTable, LoweringStrategy, MAX_INLINE_NICHE_ATOMS,
    MAX_NICHED_PTR_ATOMS, SealedResultRow, ValueLoweringEntry, hash_dual_plan, hash_layout_witness,
};
pub use niche::{classify_dual_niche, compute_layout_witness, seal_result_row};
pub use plan::{plan_module_dual_lowering, verify_dual_lowering_plan, verify_one_repr_per_type};

//! Loop & SLP auto-vectorization, EVL predicated tails, 3-region
//! boundary-unswitched tiling, loop-invariant positive `FastDiv`, single-branch
//! unsigned bounds classification, and affine `ZirLayout` register tiling
//! (`R7-02b/simd-vec`, `design/05-03 §6.4`).

#![forbid(unsafe_code)]

/// Strictly iterative `O(V + E)` RVSDG loop auto-vectorization planner.
pub mod loop_plan;
/// Strictly iterative `O(V + E)` bottom-up SLP isomorphic op pack planner.
pub mod slp_plan;
/// Boundary-unswitched 3-region tiling, `FastDiv`, unsigned bounds, and register tiling planners.
pub mod transforms;
/// Target SIMD specifications, element carriers, tail modes, and error types.
pub mod types;

pub use loop_plan::{
    LoopVecPlan, LoopVecRejectReason, RejectedLoopEntry, VecProofBasis, VectorizedLoopEntry,
    plan_module_loop_vectorization,
};
pub use slp_plan::{SlpPack, SlpPackOp, SlpPackPlan, plan_module_slp_packs};
pub use transforms::{
    BoundsCheckPlan, FastDivPlan, RegisterTilePlan, UnswitchedLoopRegions, classify_bounds_check,
    classify_bounds_check_dynamic, plan_register_tile, tile_middle_unswitch_boundaries,
};
pub use types::{
    REGISTER_TILE_DOMAIN, SLP_PLAN_DOMAIN, SimdElemKind, SimdIsaKind, SimdTargetSpec, TailMode,
    VECTORIZE_PLAN_DOMAIN, VecError,
};

//! Executable LLVM & GCC middle-end/codegen optimization pass and
//! phase-ordering survey catalog, canonical reference pipelines, and
//! fail-closed `O(V + E)` pipeline validator (`R7-00/survey-llvm-gcc`,
//! `design/05-compilation-and-runtime/03-optimization-and-certs.md §9`).

#![forbid(unsafe_code)]

pub mod catalog;
mod catalog_core;
mod catalog_loop;
pub mod complexity_floor;
pub mod opt_plan;
mod opt_plan_data;
pub mod policy;
pub mod types;
pub mod validate;

pub use catalog::{
    SURVEY_DIGEST_DOMAIN, gcc_o3_reference_pipeline, is_eliminated_by_zed,
    llvm_o3_reference_pipeline, pass_entry, passes_eliminated_by_zed,
    passes_rejected_for_soundness, passes_simplified_by_zed, phase_order_ok, survey_digest,
    zed_debug_pipeline, zed_reduced_pipeline,
};
pub use complexity_floor::{
    AlgebraicRewriteKind, CANONICAL_OPT_COMPLEXITY_FLOOR, ComplexityFloorError,
    ComplexityFloorSpec, MAX_COLLECTION_LOG2, validate_complexity_floor,
    validate_complexity_floor_canonical,
};
pub use opt_plan::{
    ALL_OPT_STAGES, OPT_STAGE_COUNT, OPT_STRATEGY_CATALOG_DOMAIN, OPT_STRATEGY_PLAN_DOMAIN,
    OptPhase, OptStageDescriptor, OptStageId, OptStrategyError, OptStrategyMode,
    ValidatedOptStrategyPlan, opt_pipeline_for_mode, opt_stage_descriptor, opt_strategy_digest,
    r7_egraph_speed_pipeline, r9_pure_zed_pipeline, validate_opt_strategy_plan,
    zed_cryptosafe_opt_pipeline, zed_debug_opt_pipeline,
};
pub use types::{
    ALL_CLASSICAL_PASSES, CLASSICAL_PASS_COUNT, ClassicalPassEntry, ClassicalPassId,
    CompilerOrigin, MiddleEndPhase, PassComplexity, ZedDisposition,
};
pub use validate::{
    PIPELINE_DIGEST_DOMAIN, PhaseValidationError, PipelineComparison, PipelinePolicy,
    ValidatedPhasePipeline, compare_pipelines, validate_catalog_acyclic, validate_dependency_graph,
    validate_phase_pipeline, validate_phase_pipeline_with_deps,
};

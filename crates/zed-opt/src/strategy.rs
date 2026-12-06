//! Executable LLVM & GCC middle-end/codegen optimization pass and
//! phase-ordering survey catalog, canonical reference pipelines, and
//! fail-closed `O(V + E)` pipeline validator (`R7-00/survey-llvm-gcc`,
//! `design/05-compilation-and-runtime/03-optimization-and-certs.md §9`).

#![forbid(unsafe_code)]

pub mod catalog;
mod catalog_core;
mod catalog_loop;
pub mod policy;
pub mod types;
pub mod validate;

pub use catalog::{
    SURVEY_DIGEST_DOMAIN, gcc_o3_reference_pipeline, is_eliminated_by_zed,
    llvm_o3_reference_pipeline, pass_entry, passes_eliminated_by_zed,
    passes_rejected_for_soundness, passes_simplified_by_zed, phase_order_ok, survey_digest,
    zed_debug_pipeline, zed_reduced_pipeline,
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

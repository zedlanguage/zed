//! Executable MLIR dialect lowering & Cranelift ISLE/e-graph/regalloc survey
//! catalog, exhaustive wildcard-free [`TargetProfile`] / [`TargetHooks`]
//! capability manifest, and fail-closed lowering-plan validator
//! (`R7-00/survey-mlir-clif`).

#![forbid(unsafe_code)]

pub mod catalog;
mod catalog_data;
mod profiles;
pub mod pure_zed;
pub mod spec_policy;
pub mod target_spec;
pub mod targets;
pub mod validate;

pub use catalog::{
    ALL_ZIR_CONSTRUCTS, ComplexityClass, ConstructLoweringEntry, LoweringPassId, LoweringPhase,
    PassDescriptor, ProofImpact, ZirConstruct, catalog_digest, cranelift_default_pipeline,
    mlir_default_pipeline,
};
pub use catalog_data::{construct_lowering, pass_descriptor};
pub use profiles::target_profile;
pub use pure_zed::{
    ALL_PURE_ZED_PASSES, PURE_ZED_PLAN_DOMAIN, PureZedPassDescriptor, PureZedPassId,
    ValidatedPureZedPlan, pure_zed_cryptosafe_pipeline, pure_zed_default_pipeline,
    pure_zed_pass_descriptor, validate_pure_zed_custom_plan, validate_pure_zed_plan,
};
pub use spec_policy::{
    DEFAULT_MAX_SPEC_ARMS, DEFAULT_SPEC_MEM_HEADROOM_PCT, MAX_SPEC_MEM_HEADROOM_PCT, SPEC_DISABLED,
    SPEC_MULTICORE_CPU, SpeculationPolicy, SpeculativeRejectReason, SpeculativeSelectCandidate,
    evaluate_speculative_select, supports_speculative_select, validate_speculation_policy,
};
pub use target_spec::{CoreBudget, HostEnv, ParLowering, TargetSpec, ThreadSupport};
pub use targets::{
    ALL_TARGETS, BackendKind, CANONICAL_COMPLEXITY_FLOOR, CoarsenPolicy, ComplexityFloorPolicy,
    DitSupport, Fp8Support, LowerSupport, MAX_COLLECTION_LOG2, MIN_TAU_FORK_US, NumericCarrier,
    SchedulerModel, TargetHooks, TargetKind, TargetProfile, manifest_digest, supports_fpu,
    supports_par_fork,
};
pub use validate::{
    StrategyValidationError, ValidatedLoweringPlan, analyze_host_strategy_and_niches,
    validate_carrier_on_target, validate_host_lowering_plan_zero_alloc, validate_lowering_plan,
    validate_pass_on_target,
};

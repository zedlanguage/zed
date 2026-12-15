//! Runtime `compile` Futamura projection keyed by static-input content address
//! with fail-closed capability & taint admission, deterministic bounded caching,
//! and graceful budget fallback (`R7-01/rt-compile`, `design/05-02 §3.2, §3.3, §3.6, §3.7`).
//!
//! Strictly Layer-3 (`#![forbid(unsafe_code)]`, zero `Arc`/`Mutex`, zero
//! `zed-rt`/`zed-codegen` dependencies). Layer-4 `zed-driver::rt_compile_jit`
//! connects these verified residuals to live Cranelift JIT code handles.

#![forbid(unsafe_code)]

pub mod admit;
mod admit_facts;
#[cfg(test)]
mod admit_facts_tests;
pub mod cache;
pub mod futamura;
pub mod policy;
pub mod project;

pub use self::admit::{
    DOM_RT_COMPILE_SEEDS, RtCompileError, RtCompileRefusal, hash_bta_seeds, validate_admission,
};
pub use self::cache::{
    CachedProjection, DOM_RT_COMPILE_CACHE_STATE, DOM_RT_COMPILE_KEY, EvictionPolicy,
    RtCompileCache, RtCompileCacheStats, RtCompileKey, compute_rt_compile_key,
    estimate_residual_bytes,
};
pub use self::futamura::{
    CompilerGeneratorHandle, DOM_FUTAMURA_2, DOM_FUTAMURA_3, SecondProjectionRequest,
    StagedCompilerHandle, rt_compile_second_projection, rt_compile_third_projection,
};
pub use self::policy::{
    CompileCapabilityGrant, CompileTargetSpec, DOM_RT_COMPILE_OPT_POLICY, DOM_RT_COMPILE_TARGET,
    FallbackPolicy, FallbackReason, InputTaint, RtCompileConfig, RtOptLevel, SanitizedInput,
    StaticInput, TargetArch, TargetOs,
};
pub use self::project::{RtCompileOutcome, RtCompileRequest, project_rt_compile};

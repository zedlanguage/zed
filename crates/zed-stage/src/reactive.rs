//! Unified Reactivity, Soft-Reactive Hoisting, and Multi-Axis Cost Planner
//! (`design/05-compilation-and-runtime/07-reactivity-and-staging-theory.md`).
//!
//! Strictly iterative `O(V + E + |M| log |M|)` analysis and placement over
//! canonical RVSDG [`zed_zir::ZirModule`]:
//! - Five-tier variability stratum lattice:
//!   `Static < InitOnce < LoopInvariant(d) < WaveReactive(D) < HotTransient`.
//! - Four-axis explicit resource tradeoff profiles (`#tiny`, `#balanced`,
//!   `#throughput`, `#playground`, or custom budgets).
//! - Five closed-form admission rules (`FoldStatic`, `EmitStaticLut`,
//!   `HoistInitOnce`, `HoistLoopInvariant`, `MemoCheckpoint`, `InlineRecompute`).
//! - Hard non-overridable Axis-4 ceilings for `@cryptosafe`/`#secret`,
//!   impure effects, trap-safe zero-trip hoisting, and `#untrusted` memo caps.

#![forbid(unsafe_code)]

mod cost;
mod effects;
mod hash;
mod lattice;
mod memo_plan;
mod model;
mod planner;
mod seed;
#[cfg(test)]
mod tests_effects;

pub use hash::{DOM_REACTIVE_PLAN_V1, compute_plan_digest, format_remarks_table};
pub use model::{
    ChangeStratum, ReactiveAction, ReactivePlanError, ReactiveReason, ReactiveRemark,
    ReactivityPlan, ReactivityProfile, ReactivityProfileKind, WaveRootSpec,
};
pub use planner::plan_reactivity;

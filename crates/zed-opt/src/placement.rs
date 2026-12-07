//! Strictly iterative `O(V + E)` `DdgEdgeRank` / `TraceOrderCert` antichain-guided
//! multicore CPU and GPU placement solver (`R7-02b/place-solver`, `design/05-05 §2, §3.1, §3.5`).
//!
//! Decomposes the verified DDG rank partial order into exact antichain levels via
//! Kahn longest-path leveling, computes deterministic HEFT upward priority ranks,
//! enforces `@cryptosafe` / `#secret` and impure-port CPU pinning fail-closed,
//! evaluates GPU launch + PCIe transfer cost crossings (including verified Tier-3
//! `d`-D hyperplane wavefront schedules), and verifies all invariants independently.

#![forbid(unsafe_code)]

mod metrics;
mod model;
mod solver;
mod taint;
mod verify;

pub use model::{
    AntichainLevel, DeviceAssignment, ExecStrategy, MIN_TAU_FORK_US, NodePlacement,
    PLACEMENT_PLAN_DOMAIN, PlacementConfig, PlacementError, PlacementPlan, PlacementProfile,
    PlacementReason, PlacementTargetKind, hash_placement_plan,
};
pub use solver::{plan_placement, plan_placement_bound};
pub use verify::verify_placement_plan;

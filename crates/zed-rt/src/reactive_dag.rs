//! Wave-Reactive Runtime DAG Engine (`design/05-07 §§2–5`).
//!
//! Pure Layer-1 (`zed-rt`) `#![forbid(unsafe_code)]` incremental executor with
//! zero compiler dependencies:
//! - Pre-evaluated `Static` constant and finite-domain LUT slots (`0` per-wave recompute).
//! - Direct indexed `InitOnce` slots (`0` hash overhead, `O(1)` zero-allocation reads).
//! - Epoch-stamped topological dirty-cone propagation (glitch-free single evaluation per wave).
//! - Bounded BLAKE3 `MemoCheckpoint` tables enforcing hard `memo_budget_bytes` and
//!   `max_untrusted_entries` limits, plus Adapton early cutoff via structural equality.
//! - Hard fail-closed Axis-4 `@cryptosafe`/`#secret` checks (forbidding LUT/memo) and
//!   deterministic `release_all` leaving `heap.live_objects() == 0`.

#![forbid(unsafe_code)]

mod engine;
mod memo;
mod model;
mod ops;
#[cfg(test)]
mod tests_slots;
mod validate;

pub use engine::ReactiveDag;
pub use model::{
    MemoQueueStats, ReactiveDagConfig, ReactiveDagError, RtAction, RtNodeId, RtNodeSpec, RtOp,
    RtStratum, WaveTelemetry,
};

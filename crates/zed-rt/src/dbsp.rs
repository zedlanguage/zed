//! Bounded DBSP `Z^-1` delay state, hierarchical [`WaveStamp`] frontier
//! scheduling, event-time tumbling windows, and nested-stream incremental `fix`
//! (`design/03-05 §§5.1–5.5`).
//!
//! All modules in the `dbsp` subsystem are `#![forbid(unsafe_code)]`, compose
//! directly atop [`crate::zset`] and [`crate::pam`], enforce strong exception
//! safety on every fallible error path, and avoid unbounded history retention.

#![forbid(unsafe_code)]

#[path = "dbsp_quant.rs"]
pub mod quant;

use thiserror::Error;

use crate::zset::ZSetError;

pub use crate::dbsp_delay::{
    DbspDistinctPipeline, DbspKWayJoinCircuit, MAX_DELAY_DEPTH, ZDelay, ZDifferentiator,
    ZIntegrator,
};
pub use crate::dbsp_fix::{FixConfig, FixOutcome, FixRelation, FixTerminationWitness};
pub use crate::dbsp_fix_reach::{
    EdgeDeltaRelation, MutableReach, ReachPrepared, cross_edge_delta, fact_map_change_delta,
    propagate_payloads,
};
pub use crate::dbsp_fix_runner::{FixPrepared, NestedFixRunner};
pub use crate::dbsp_plan::{
    CompiledDbspPlan, DbspPlanBuilder, InputPort, JoinColumn, JoinProjection, OutputPort, PlanNode,
    PlanOp,
};
pub use crate::dbsp_plan_exec::{DbspPlanHandle, PlanStateSnapshot, StepControl, StepOutputs};
pub use crate::dbsp_plan_spec::{PLAN_SPEC_RECORD_WIDTH, decode_plan_spec, plan_spec_op};
pub use crate::dbsp_sched::{
    LatestSignal, MergeStream, MergeTag, OrderMode, TaggedEvent, WaveScheduler,
};
pub use crate::dbsp_wave::{
    FrontierAntichain, PathGraph, PathSummary, ScopedEdgeSummary, ScopedPathGraph,
    ScopedPathSummary, WaveStamp,
};
pub use crate::dbsp_window::{
    ClosedWindow, FirstArrivalDedupWindow, KeyedCoalescer, LatePolicy, TumblingWindow,
    WindowEventOutcome,
};

/// Error returned by bounded DBSP delay, frontier, window, and incremental `fix` operators.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum DbspError {
    /// Underlying checked Z-set or persistent PAM tree operation failed.
    #[error("DBSP Z-set error: {0}")]
    ZSet(#[from] ZSetError),
    /// Delay depth was outside `1..=MAX_DELAY_DEPTH`.
    #[error("DBSP delay depth must be in 1..={MAX_DELAY_DEPTH}, got {depth}")]
    InvalidDelayDepth {
        /// Rejected delay depth.
        depth: usize,
    },
    /// Tumbling window configuration had non-positive width or negative allowed lateness.
    #[error("invalid DBSP tumbling window config: {reason}")]
    InvalidWindowConfig {
        /// Human-readable reason for rejection.
        reason: &'static str,
    },
    /// Checked event-time window bucket arithmetic overflowed `i64`.
    #[error("DBSP window event-time arithmetic overflowed i64")]
    WindowTimeOverflow,
    /// Wave stamp ordering, arity, graph edge, or step contract was violated.
    #[error("invalid DBSP wave order or graph operation: {reason}")]
    InvalidWaveOrder {
        /// Human-readable reason for rejection.
        reason: &'static str,
    },
    /// Late event arrived after window closure under [`LatePolicy::Reject`].
    #[error(
        "late event at time {event_time} rejected for closed window {window_start} (watermark {watermark})"
    )]
    LateRejected {
        /// Event timestamp of the rejected late arrival.
        event_time: i64,
        /// Start boundary of the already-closed window.
        window_start: i64,
        /// Active watermark at the time of rejection.
        watermark: i64,
    },
    /// Nested incremental `fix` exceeded its configured iteration step limit.
    #[error("DBSP incremental fix exhausted fuel limit of {max_steps} iterations")]
    FixFuelExhausted {
        /// Configured maximum number of inner fixpoint iterations.
        max_steps: usize,
    },
    /// Multi-output DBSP plan construction or port wiring was rejected.
    #[error("invalid DBSP plan: {reason}")]
    InvalidPlan {
        /// Human-readable reason for rejection.
        reason: &'static str,
    },
    /// DBSP plan handle transaction phase was misused (for example commit without prepare).
    #[error("DBSP plan transaction phase violation: {reason}")]
    PlanPhase {
        /// Human-readable reason for rejection.
        reason: &'static str,
    },
    /// Caller's cooperative abort hook cancelled the step after `node` was staged.
    #[error("DBSP plan step aborted after staging node {node}")]
    StepAborted {
        /// Index of the last staged plan node.
        node: usize,
    },
}

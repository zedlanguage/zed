//! Bounded DBSP `Z^-1` delay state, hierarchical [`WaveStamp`] frontier
//! scheduling, event-time tumbling windows, and nested-stream incremental `fix`
//! (`design/03-05 §§5.1–5.5`).
//!
//! All modules in the `dbsp` subsystem are `#![forbid(unsafe_code)]`, compose
//! directly atop [`crate::zset`] and [`crate::pam`], enforce strong exception
//! safety on every fallible error path, and avoid unbounded history retention.

#![forbid(unsafe_code)]

use thiserror::Error;

use crate::zset::ZSetError;

pub use crate::dbsp_delay::{
    DbspDistinctPipeline, DbspKWayJoinCircuit, ZDelay, ZDifferentiator, ZIntegrator,
};
pub use crate::dbsp_fix::{FixConfig, FixOutcome, FixTerminationWitness, NestedFixRunner};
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
    /// Delay depth was zero (`z^{-k}` requires `k >= 1`).
    #[error("DBSP delay depth must be >= 1, got {depth}")]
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
}

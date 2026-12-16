//! Runtime execution for `NodeKind::ParFork` and `NodeKind::DagSchedule`
//! over [`crate::HeartbeatScheduler`] and [`crate::CancelGroup`]
//! (`R7-02b/par-fork-plan`, `design/05-05 §3.4–§3.5`).

#![forbid(unsafe_code)]

pub mod par_fork;
pub mod schedule;
mod schedule_par;

use std::fmt;

pub use par_fork::{
    eval_par_fork_all, eval_par_fork_all_serial, eval_par_fork_cancel, eval_speculative_select,
    eval_speculative_select_serial,
};
pub use schedule::{
    DagChunkOutcome, DagExecFailure, DagExecPlan, DagExecScratch, execute_dag_parallel,
    execute_dag_serial, execute_dag_serial_with_scratch,
};

/// Runtime policy controlling `JoinMode::SpeculativeSelect` execution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpecPolicyRuntime {
    /// Runtime `--no-speculate` switch; forces strictly non-speculative condition-first execution.
    pub no_speculate: bool,
    /// Maximum speculative heap headroom percentage (`1..=50`, default `25`).
    pub spec_mem_headroom_pct: u8,
    /// Per-arm bitmask indicating which arms (`bit i` = arm `i`) are eligible for speculation.
    pub spec_arm_mask: u32,
    /// Optional remaining heap budget in bytes (`None` = unbounded).
    pub remaining_mem_bytes: Option<u64>,
    /// Estimated speculative heap allocation footprint in bytes across masked arms.
    pub spec_alloc_estimate_bytes: u64,
}

impl Default for SpecPolicyRuntime {
    fn default() -> Self {
        Self {
            no_speculate: false,
            spec_mem_headroom_pct: 25,
            spec_arm_mask: 0b11,
            remaining_mem_bytes: None,
            spec_alloc_estimate_bytes: 0,
        }
    }
}

impl SpecPolicyRuntime {
    /// Returns `true` iff runtime conditions permit launching speculative arms:
    /// `!no_speculate`, `spec_arm_mask != 0`, `spec_mem_headroom_pct in 1..=50`,
    /// `idle_workers >= 1`, and estimated allocation within headroom percentage.
    #[must_use]
    pub const fn allows_speculation(&self, idle_workers: usize) -> bool {
        if self.no_speculate
            || self.spec_arm_mask == 0
            || self.spec_mem_headroom_pct == 0
            || self.spec_mem_headroom_pct > 50
            || idle_workers == 0
        {
            return false;
        }
        if let Some(rem) = self.remaining_mem_bytes {
            let lhs = self.spec_alloc_estimate_bytes.saturating_mul(100);
            let rhs = rem.saturating_mul(self.spec_mem_headroom_pct as u64);
            if lhs > rhs {
                return false;
            }
        }
        true
    }
}

/// Buffered speculative port-write log (`PortTxMark` semantics).
///
/// Speculative arms append writes into their private `SpecPortTx`; ONLY the
/// selected winning arm's buffer is committed to the external sink, while all
/// non-taken / cancelled arms are rolled back (discarded).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SpecPortTx<W> {
    entries: Vec<W>,
}

impl<W> SpecPortTx<W> {
    /// Creates an empty transaction log.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    /// Records a buffered write entry.
    pub fn record(&mut self, entry: W) {
        self.entries.push(entry);
    }

    /// Returns the number of buffered entries.
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` iff no writes have been buffered.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Commits all buffered entries into `sink` in deterministic order.
    pub fn commit(self, sink: &mut Vec<W>) {
        sink.extend(self.entries);
    }

    /// Discards all buffered writes (rollback for non-taken/cancelled arms).
    pub fn rollback(&mut self) {
        self.entries.clear();
    }
}

/// Result produced by a single branch or speculative arm closure.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SpecBranchResult<T, E> {
    /// Branch completed normally with value `T`.
    Ok(T),
    /// Branch failed with value/atom `E` (buffered and discarded if non-taken).
    Err(E),
    /// Branch observed cooperative cancellation before finishing.
    Cancelled,
}

/// Telemetry returned alongside `eval_speculative_select` for white-box testing.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SpecExecStats {
    /// `true` iff at least one speculative arm lane was dispatched concurrently.
    pub speculated: bool,
    /// `true` iff the winning arm was promoted in-place from `Speculative -> Mandatory`.
    pub promoted_winner: bool,
    /// Number of non-taken speculative arm failures suppressed (discarded).
    pub suppressed_failures: usize,
    /// Number of non-taken buffered port transactions rolled back.
    pub rolled_back_txs: usize,
}

/// Structured outcome of executing a `ParFork` node.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ParForkOutcome<T, E> {
    /// `JoinMode::All`: all branches succeeded in deterministic index order `0..n`.
    Values(Vec<T>),
    /// `JoinMode::SpeculativeSelect`: selected `arm_idx` produced `value`.
    Selected {
        /// Selected arm index (`0`-indexed).
        arm_idx: usize,
        /// Value produced by the selected arm.
        value: T,
    },
    /// Deterministic failure (`lowest-index` failing branch or condition/chosen arm).
    Failure(E),
    /// Enclosing cancellation token cancelled the entire fork.
    Cancelled,
}

/// Typed structural error returned when constructing or validating a [`DagExecPlan`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DagExecError {
    /// Plan has zero chunks.
    EmptySchedule,
    /// Edge endpoint is out of bounds or forms a self-loop.
    InvalidEdge,
    /// Edge graph contains a cycle.
    CyclicSchedule,
    /// Metadata slice length disagrees with `chunk_count`.
    LengthMismatch,
    /// Output chunk index is out of bounds.
    InvalidOutput,
    /// Runtime failed to initialize a temporary worker scheduler.
    SchedulerInitFailed,
}

impl fmt::Display for DagExecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptySchedule => f.write_str("DAG schedule contains zero chunks"),
            Self::InvalidEdge => f.write_str("DAG schedule edge out of bounds or self-loop"),
            Self::CyclicSchedule => f.write_str("DAG schedule contains a cycle"),
            Self::LengthMismatch => f.write_str("DAG schedule metadata length mismatch"),
            Self::InvalidOutput => f.write_str("DAG schedule output chunk out of bounds"),
            Self::SchedulerInitFailed => f.write_str("failed to initialize heartbeat scheduler"),
        }
    }
}

impl std::error::Error for DagExecError {}

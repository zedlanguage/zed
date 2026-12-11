//! Multi-layer `Check <-> mix <-> Spec <-> FactWave` interleaved orchestration,
//! disjoint ready `Once`-cone batching, deterministic `DynamicDemand` waiters
//! with deadlock-free Wait-SCC cycle refusal, and `f::residual` compile-time
//! introspection (`R7-01/interleave-sched`, `design/05-02 §2.1–§2.10, §3.7, §4.5`).
//!
//! Strictly Layer-3 (`#![forbid(unsafe_code)]`, zero `Arc`/`Mutex`, zero
//! runtime thread-pool dependency): Layer-4 `zed-driver::interleave_rt` plugs
//! in `HeartbeatConeRunner` over `R3-04` `zed-rt` heartbeat workers and
//! connects `FactWaveCache` early cutoff into `DirtyConeEngine`.

#![forbid(unsafe_code)]

mod cone_batch;
mod driver;
mod residual_query;
mod waiter;
mod waiter_ops;

use zed_ds::WtoElem;
use zed_hash::Digest;
use zed_zir::ConstVal;

use crate::dag::{CompileDag, CompileNodeId, EdgeKind, NodeStatus};
use crate::pe_barrier::ScheduleMetrics;

pub use self::cone_batch::{
    CanonicalNodeKey, DisjointOnceBatch, ParallelConeRunner, ReadyConeItem, SerialConeRunner,
    build_canonical_keys, canonical_kind_def_key,
};
pub use self::driver::{
    DEFAULT_MAX_INTERLEAVE_WAVES, DOM_INTERLEAVE_UNIT_V1, DOM_INTERLEAVE_WS_V1, InterleaveConfig,
    InterleaveError, InterleavedUnitOutput, InterleavedWorkspaceOutput, UnitSource,
    build_workspace_unit_dag, compute_unit_canonical_digest, interleave_unit_source,
    interleave_workspace_units,
};
pub use self::residual_query::{
    CallableResidualView, ResidualQueryContext, ResidualQueryError, build_residual_zir_view,
    inspect_ast_residual_reads, inspect_unit_residual_reads, query_callable_residual,
    query_staged_callable_residual,
};
pub use self::waiter::{DOM_INTERLEAVE_DAG_V1, InterleaveDagScheduler};

/// Dynamic dependency request emitted when a `Once` node discovers a previously
/// unscheduled upstream dependency (`design/05-02 §2.4, §2.9(1)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DynamicDemandReq {
    /// Upstream fact node whose settlement is required before resuming.
    pub target: CompileNodeId,
    /// When `true`, promotes `target` and its unsettled pure reverse cone to PE.
    pub promote_target_to_pe: bool,
    /// Directed edge classification added from `target -> requester`.
    pub edge_kind: EdgeKind,
}

impl DynamicDemandReq {
    /// Creates a standard `EdgeKind::DynamicDemand` request without PE promotion.
    #[must_use]
    pub const fn demand(target: CompileNodeId) -> Self {
        Self {
            target,
            promote_target_to_pe: false,
            edge_kind: EdgeKind::DynamicDemand,
        }
    }

    /// Creates a PE-promoting demand request (`EdgeKind::PeOutcome`) promoting
    /// `target`'s reverse cone into `ready_pe_q`.
    #[must_use]
    pub const fn demand_pe(target: CompileNodeId) -> Self {
        Self {
            target,
            promote_target_to_pe: true,
            edge_kind: EdgeKind::PeOutcome,
        }
    }
}

/// Pure outcome produced by [`ParallelDagExecutor::eval_once`] for one ready node.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InterleaveOutcome {
    /// Node settled with static types/domains only (no compile-time constant).
    SettledDynamic,
    /// Node settled with a concrete compile-time constant value.
    SettledStatic(ConstVal),
    /// PE declined (budget, impurity, or dynamic input); types remain valid.
    Residualized,
    /// Checking discovered a PE redex; promote this node into `ready_pe_q`.
    PromoteToPe,
    /// Guard decision pruned dead branch root(s) before checking.
    PruneArms {
        /// Settled guard constant, if statically evaluated.
        guard_const: Option<ConstVal>,
        /// Dead branch root node IDs to mark [`NodeStatus::Pruned`].
        pruned: Vec<CompileNodeId>,
    },
    /// Worker discovered unsettled `DynamicDemand` targets and yields cleanly
    /// onto their deterministic waiter lists without blocking any OS thread.
    YieldDynamicDemand {
        /// Unsettled targets whose settlement wakes this node.
        demands: Vec<DynamicDemandReq>,
    },
    /// Fatal check or evaluation failure poisoning the forward cone.
    Poisoned,
}

/// Sequential canonical merge & Bourdoncle WTO hooks invoked by
/// [`InterleaveDagScheduler`] outside parallel worker batches.
pub trait DagSettleHooks {
    /// Sequential merge hook called in strict ascending [`CanonicalNodeKey`]
    /// order after each node reaches a terminal settled [`NodeStatus`].
    fn on_node_settled(&mut self, _dag: &CompileDag, _item: ReadyConeItem, _status: &NodeStatus) {}

    /// Solves a purely `Iterable` `HardDep` SCC via Bourdoncle WTO; returns
    /// `true` on convergence or `false` to poison the SCC.
    fn solve_iterable_scc(
        &mut self,
        dag: &CompileDag,
        members: &[CompileNodeId],
        wto: &[WtoElem],
    ) -> bool {
        let Some(ordered) = crate::pe_barrier::walk_wto_scc_members(members, wto) else {
            return false;
        };
        ordered.iter().all(|&(node, _)| dag.node(node).is_some())
    }
}

/// Zero-overhead default [`DagSettleHooks`] implementation for callers driving
/// [`InterleaveDagScheduler::next_once_batch`] + [`InterleaveDagScheduler::commit_once_batch`]
/// directly.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct NoopSettleHooks;

impl DagSettleHooks for NoopSettleHooks {}

/// Thread-safe `Once`-cone executor with canonical sequential merge hooks and
/// Bourdoncle WTO solving for purely `Iterable` SCCs (`design/05-02 §2.6, §2.9`).
pub trait ParallelDagExecutor: DagSettleHooks + Sync {
    /// Evaluates one disjoint ready `Once` node without mutating shared state.
    fn eval_once(&self, dag: &CompileDag, item: ReadyConeItem) -> InterleaveOutcome;
}

/// Telemetry and canonical commitment produced by [`InterleaveDagScheduler::run`].
#[derive(Clone, Debug)]
pub struct InterleaveScheduleMetrics {
    /// Core zero-duplication scheduler metrics (`max_check_executions <= 1`).
    pub base: ScheduleMetrics,
    /// Total disjoint `Once` batches executed.
    pub batches_run: usize,
    /// Number of `ready_pe_q` batches executed.
    pub pe_batches_run: usize,
    /// Number of PE-quiescent `ready_check_q` batches executed.
    pub check_batches_run: usize,
    /// Maximum number of disjoint ready `Once` nodes executed in one batch.
    pub max_parallel_batch_width: usize,
    /// Number of purely `Iterable` SCCs solved via Bourdoncle WTO.
    pub iterable_sccs_solved: usize,
    /// Number of `DynamicDemand` edges added monotonically during execution.
    pub dynamic_demands_added: usize,
    /// Number of deterministic waiter registrations recorded.
    pub waiter_registrations: usize,
    /// Number of waiter wakeups delivered when demanded targets settled.
    pub waiter_wakeups: usize,
    /// Number of unsettled nodes promoted to PE via `Check -> PE` cones.
    pub promotions_to_pe: usize,
    /// Explicit work units consumed against [`crate::StageLimits::work_limit`].
    pub work_steps: u64,
    /// Canonical BLAKE3 digest over `(CanonicalNodeKey, NodeStatus)` and `CycleWitness`es.
    pub canonical_digest: Digest,
}

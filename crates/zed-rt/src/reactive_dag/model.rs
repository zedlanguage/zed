//! Data structures, opcodes, configuration profiles, and telemetry for [`crate::reactive_dag::ReactiveDag`].

#![forbid(unsafe_code)]

use thiserror::Error;

use crate::heap::RtError;
use crate::memo::MemoError;

/// Compact `Copy` identifier for one node in a [`crate::reactive_dag::ReactiveDag`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RtNodeId(pub u32);

impl RtNodeId {
    /// Returns the zero-based array index of this node.
    #[inline]
    #[must_use]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Runtime variability stratum mirrored from `design/05-07 §2` without compiler dependencies.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RtStratum {
    /// Pre-evaluated once at DAG compilation (`0` per-wave recomputation).
    Static,
    /// Computed once on first dynamic input arrival into a direct indexed slot (`0` hash overhead).
    InitOnce,
    /// Lies in the hot-path transitive closure of wave-varying inputs.
    WaveReactive,
    /// Uncacheable ceiling (`@cryptosafe`/`#secret` or single-use transient).
    HotTransient,
}

/// Runtime execution strategy selected by the reactivity planner (`design/05-07 §4`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RtAction {
    /// Pre-baked static constant value (`0` runtime evaluation).
    FoldStatic,
    /// Pre-baked static finite-domain lookup table (`0` recompute, `O(1)` table index).
    StaticLut,
    /// One-shot `InitOnce` slot evaluated once and reused directly across all waves.
    HoistInitOnce,
    /// Bounded BLAKE3 memo checkpoint with Adapton early cutoff on value equality.
    MemoCheckpoint {
        /// Deterministic per-node entry cap (honoring `max_untrusted_entries`).
        max_entries: usize,
    },
    /// Straight-line inline recomputation when upstream inputs change (`0` memo allocation).
    InlineRecompute,
}

/// Pure executable node operations over [`crate::OwnedWord`] and [`crate::RtHeap`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RtOp {
    /// Compile-time 64-bit signed integer literal.
    ConstInt(i64),
    /// Compile-time boolean literal.
    ConstBool(bool),
    /// Compile-time bare failure/tag atom literal.
    ConstAtom(u32),
    /// External input slot `slot` supplied before or during wave evaluation.
    InputSlot(u32),
    /// Pre-baked static lookup table indexed by `in[0]` (returns `#outOfBounds` if OOB).
    StaticLutLookup {
        /// Contiguous integer table entries.
        table: Vec<i64>,
    },
    /// Checked wrapping/exact signed integer addition `in[0] + in[1]`.
    Add,
    /// Signed integer subtraction `in[0] - in[1]`.
    Sub,
    /// Signed integer multiplication `in[0] * in[1]`.
    Mul,
    /// Euclidean integer division `in[0] div in[1]` (returns `#divByZero` on `0`).
    Div,
    /// Positive-modulus Euclidean remainder `in[0] mod in[1]` (returns `#divByZero` on `<= 0`).
    Mod,
    /// Unary integer negation `-in[0]`.
    Neg,
    /// Unary integer absolute value `|in[0]|`.
    Abs,
    /// Structural value equality `in[0] == in[1]`.
    Eq,
    /// Structural value inequality `in[0] != in[1]`.
    Ne,
    /// Signed integer less-than `in[0] < in[1]`.
    Lt,
    /// Signed integer less-or-equal `in[0] <= in[1]`.
    Le,
    /// Signed integer greater-than `in[0] > in[1]`.
    Gt,
    /// Signed integer greater-or-equal `in[0] >= in[1]`.
    Ge,
    /// Boolean conjunction `in[0] && in[1]`.
    And,
    /// Boolean disjunction `in[0] || in[1]`.
    Or,
    /// Boolean negation `!in[0]`.
    Not,
    /// Pure conditional select `if in[0] { in[1] } else { in[2] }`.
    Select,
    /// Narrow-waist coarsening predicate `in[0] > threshold`.
    ThresholdGt(i64),
    /// Narrow-waist coarsening bucket `in[0].rem_euclid(modulus)`.
    BucketMod(i64),
    /// Pure deterministic iterative mixing loop (`rounds` iterations) modeling non-trivial compute.
    ExpensiveHashMix {
        /// Deterministic mixing rounds (`>= 1`).
        rounds: u32,
    },
    /// Allocates an RC-managed immutable tuple on [`crate::RtHeap`] from all input operands.
    HeapTupleMake,
    /// Extracts scalar item at `index` from a heap tuple (`#outOfBounds` if OOB).
    HeapTupleGetScalar(u32),
    /// Allocates an RC-managed flat array on [`crate::RtHeap`] from all input operands.
    HeapArrayMake,
    /// Sums all inline integer items of a heap array (narrow-waist summary!).
    HeapArraySum,
}

/// Complete specification of one node in a [`crate::reactive_dag::ReactiveDag`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RtNodeSpec {
    /// Unique dense node ID (`0..specs.len()`).
    pub id: RtNodeId,
    /// Variability stratum assigned by the reactivity planner.
    pub stratum: RtStratum,
    /// Placement action assigned by the reactivity planner.
    pub action: RtAction,
    /// Pure executable operation.
    pub op: RtOp,
    /// Ordered input dependency nodes.
    pub inputs: Vec<RtNodeId>,
    /// `true` when this node consumes `#untrusted` inputs (enforces `max_untrusted_entries`).
    pub is_untrusted: bool,
    /// `true` when this node is `@cryptosafe`/`#secret`-tainted (forbids LUT & memo fail-closed!).
    pub is_secret: bool,
}

/// Runtime memory and untrusted-entry caps mirroring `ReactivityProfile` Axis 3 (`design/05-07 §3`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ReactiveDagConfig {
    /// Hard byte budget across all `MemoCheckpoint` tables (`M_memo`).
    pub memo_budget_bytes: u64,
    /// Hard global entry cap across all `#untrusted` memoized entries.
    pub max_untrusted_entries: usize,
    /// Accounted bytes per cached checkpoint entry.
    pub entry_overhead_bytes: u64,
}

impl Default for ReactiveDagConfig {
    fn default() -> Self {
        Self::balanced()
    }
}

impl ReactiveDagConfig {
    /// Runtime config for `#tiny` (`0 B` memo, zero untrusted entries).
    #[must_use]
    pub const fn tiny() -> Self {
        Self {
            memo_budget_bytes: 0,
            max_untrusted_entries: 0,
            entry_overhead_bytes: 80,
        }
    }

    /// Runtime config for `#balanced` (`4 MiB` memo, `1,024` untrusted entries).
    #[must_use]
    pub const fn balanced() -> Self {
        Self {
            memo_budget_bytes: 4_194_304,
            max_untrusted_entries: 1_024,
            entry_overhead_bytes: 80,
        }
    }

    /// Runtime config for `#throughput` (`64 MiB` memo, `16,384` untrusted entries).
    #[must_use]
    pub const fn throughput() -> Self {
        Self {
            memo_budget_bytes: 67_108_864,
            max_untrusted_entries: 16_384,
            entry_overhead_bytes: 80,
        }
    }

    /// Runtime config for `#playground` (`16 MiB` memo, `4,096` untrusted entries).
    #[must_use]
    pub const fn playground() -> Self {
        Self {
            memo_budget_bytes: 16_777_216,
            max_untrusted_entries: 4_096,
            entry_overhead_bytes: 80,
        }
    }
}

/// Diagnostic snapshot of live memo entries vs FIFO eviction queue lengths.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MemoQueueStats {
    /// Maximum length across all per-node FIFO eviction queues.
    pub node_max: usize,
    /// Current length of the global trusted FIFO eviction queue.
    pub trusted: usize,
    /// Current length of the global `#untrusted` FIFO eviction queue.
    pub untrusted: usize,
    /// Current count of live cached entries across all checkpoint tables.
    pub live: usize,
}

/// Deterministic per-wave execution telemetry emitted by [`crate::reactive_dag::ReactiveDag::eval_wave`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct WaveTelemetry {
    /// Monotonically increasing wave sequence number (`0` = initial evaluation).
    pub wave_id: u64,
    /// Total nodes in the compiled DAG.
    pub nodes_total: usize,
    /// Nodes satisfied from pre-baked `Static` slots (`0` runtime recompute).
    pub static_folded: usize,
    /// `InitOnce` nodes computed for the first time during this wave.
    pub init_once_computed: usize,
    /// `InitOnce` slots reused directly with `0` recomputation during this wave.
    pub init_once_reused: usize,
    /// Hot-path nodes visited by dirty-cone propagation during this wave.
    pub hot_path_visited: usize,
    /// `MemoCheckpoint` lookups served directly from cache.
    pub memo_hits: usize,
    /// `MemoCheckpoint` evaluations whose output equaled the prior wave's value, halting downstream propagation.
    pub early_cutoffs: usize,
    /// Nodes actually re-evaluated by `eval_op` during this wave.
    pub recomputed: usize,
    /// Current runtime memo bytes occupied at the end of this wave (`<= memo_budget_bytes`).
    pub memo_bytes_used: u64,
    /// Number of memo entries evicted to uphold `memo_budget_bytes` / `max_untrusted_entries`.
    pub memo_evictions: u64,
}

/// Fail-closed errors returned by [`crate::reactive_dag::ReactiveDag`].
#[derive(Clone, Debug, Error, PartialEq, Eq)]
pub enum ReactiveDagError {
    /// DAG specification contained zero nodes.
    #[error("reactive DAG must contain at least one node")]
    EmptyDag,
    /// Node IDs must form a dense `0..N` sequence matching slice positions.
    #[error("reactive DAG node ID mismatch at index {index}: found n{found}")]
    NonDenseNodeId {
        /// Expected dense index.
        index: usize,
        /// Actual `RtNodeId.0`.
        found: u32,
    },
    /// Input edge or output node ID is out of bounds.
    #[error("reactive DAG node reference n{node} out of bounds (count {count})")]
    NodeOutOfBounds {
        /// Out-of-bounds node ID.
        node: u32,
        /// Total node count.
        count: usize,
    },
    /// Graph contains a dependency cycle.
    #[error("reactive DAG contains a dependency cycle")]
    CycleDetected,
    /// Axis-4 security violation (`@cryptosafe`/`#secret` node assigned LUT or memoization).
    #[error("security ceiling violation on n{node}: {detail}")]
    SecurityViolation {
        /// Offending node ID.
        node: u32,
        /// Explanation.
        detail: &'static str,
    },
    /// Invalid stratum dependency (`Static` referencing non-`Static`/`InputSlot`, or `InitOnce` referencing hot nodes).
    #[error("stratum dependency violation on n{node}: {detail}")]
    StratumViolation {
        /// Offending node ID.
        node: u32,
        /// Explanation.
        detail: &'static str,
    },
    /// Attempted to mutate an `InitOnce` input slot after wave 0 has bound it.
    #[error("InitOnce input slot {slot} is already bound after initial wave")]
    InitOnceAlreadyBound {
        /// Bound `InitOnce` slot index.
        slot: u32,
    },
    /// Attempted to mutate an input slot via `set_input` after initial wave evaluation.
    #[error("input slot {slot} cannot be mutated via set_input after wave 0; pass via eval_wave")]
    InputMutationAfterInit {
        /// Mutated input slot index.
        slot: u32,
    },
    /// Attempted to use a [`crate::reactive_dag::ReactiveDag`] after `release_all`.
    #[error("reactive DAG has already been released")]
    DagReleased,
    /// Attempted to use a [`crate::reactive_dag::ReactiveDag`] poisoned by a prior mid-wave error.
    #[error("reactive DAG was poisoned by a prior evaluation error")]
    DagPoisoned,
    /// Required node input or output value was missing at evaluation time.
    #[error("missing value for dependency n{input} while evaluating n{node}")]
    MissingNodeValue {
        /// Consumer or output node ID.
        node: u32,
        /// Missing dependency node ID.
        input: u32,
    },
    /// Operation received the wrong number of input operands.
    #[error("arity mismatch on n{node}: expected {expected}, got {got}")]
    ArityMismatch {
        /// Offending node ID.
        node: u32,
        /// Expected operand count.
        expected: usize,
        /// Actual operand count.
        got: usize,
    },
    /// Required external input slot was not provided before wave evaluation.
    #[error("missing input value for slot {slot}")]
    MissingInputSlot {
        /// Unset external slot index.
        slot: u32,
    },
    /// Underlying [`crate::RtHeap`] error.
    #[error("runtime heap error: {0}")]
    HeapError(#[from] RtError),
    /// Underlying [`crate::memo::MemoError`] while hashing memo keys.
    #[error("memo hashing error: {0}")]
    MemoHashError(#[from] MemoError),
}

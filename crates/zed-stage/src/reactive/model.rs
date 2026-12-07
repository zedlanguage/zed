//! Data types for the five-tier variability stratum lattice, four-axis
//! [`ReactivityProfile`], wave root specifications, and explainable [`ReactivityPlan`].

#![forbid(unsafe_code)]

use std::cmp::Ordering;

use thiserror::Error;
use zed_hash::{Digest, FastHashMap, FastHashSet};
use zed_zir::{NodeId, ValueId, ZirError};

/// Five-tier totally ordered variability stratum lattice (`design/05-07 §2`):
/// `Static < InitOnce < LoopInvariant(1) < ... < WaveReactive(0) < ... < HotTransient`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ChangeStratum {
    /// Known completely at compile time ($\mathbf{S}_0$).
    Static,
    /// Established once at runtime before waves or loops begin ($\mathbf{I}_1$).
    InitOnce,
    /// Varies at enclosing loop depth `d` (`>= 1`), invariant inside deeper loops ($\mathbf{L}_d$).
    LoopInvariant(u16),
    /// Inside the forward hot-path transitive closure of wave-varying inputs at depth `D` ($\mathbf{W}_D$).
    WaveReactive(u16),
    /// Uncacheable ceiling: impure effects, `@cryptosafe`/`#secret`, or uncached transients ($\mathbf{H}_\infty$).
    HotTransient,
}

impl ChangeStratum {
    /// Returns the total-order rank pair `(tier, depth)` for exact lattice ordering.
    #[inline]
    #[must_use]
    pub const fn order_key(self) -> (u8, u16) {
        match self {
            Self::Static => (0, 0),
            Self::InitOnce => (1, 0),
            Self::LoopInvariant(d) => (2, d),
            Self::WaveReactive(d) => (3, d),
            Self::HotTransient => (4, u16::MAX),
        }
    }

    /// Lattice supremum (`join`) over two variability strata.
    #[inline]
    #[must_use]
    pub fn join(self, other: Self) -> Self {
        if self.order_key() >= other.order_key() {
            self
        } else {
            other
        }
    }

    /// Returns `true` iff this stratum lies inside the hot-path closure `>= WaveReactive(wave_depth)`.
    #[inline]
    #[must_use]
    pub fn is_hot_path(self, wave_depth: u16) -> bool {
        self.order_key() >= Self::WaveReactive(wave_depth).order_key()
    }

    /// Short canonical label for `--remarks=reactive` diagnostics and hashing.
    #[must_use]
    pub const fn label(self) -> &'static str {
        match self {
            Self::Static => "Static",
            Self::InitOnce => "InitOnce",
            Self::LoopInvariant(_) => "LoopInvariant",
            Self::WaveReactive(_) => "WaveReactive",
            Self::HotTransient => "HotTransient",
        }
    }
}

impl Ord for ChangeStratum {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.order_key().cmp(&other.order_key())
    }
}

impl PartialOrd for ChangeStratum {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Named preset category for [`ReactivityProfile`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReactivityProfileKind {
    /// Strict size-constrained microcontrollers / minimal ELFs (`#tiny`).
    Tiny,
    /// General `< 1 MB` native binaries (`#balanced`, default).
    Balanced,
    /// Long-running servers and numerical pipelines (`#throughput`).
    Throughput,
    /// Interactive documentation playground, IDE/LSP, and REPL (`#playground`).
    Playground,
    /// Explicit user-customized profile.
    Custom,
}

impl ReactivityProfileKind {
    /// Canonical lowercase profile tag matching `#tiny` / `#balanced` / `#throughput` / `#playground`.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Tiny => "tiny",
            Self::Balanced => "balanced",
            Self::Throughput => "throughput",
            Self::Playground => "playground",
            Self::Custom => "custom",
        }
    }
}

/// Four-axis explicit resource tradeoff profile (`design/05-07 §3`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ReactivityProfile {
    /// Named profile category.
    pub kind: ReactivityProfileKind,
    /// Axis 1: maximum compile-time PE / LUT synthesis steps ($W_{\text{compile}}$).
    pub compile_work_budget: u64,
    /// Axis 1: compile-time weight per saved runtime cycle ($\lambda_c$).
    pub compile_weight: u64,
    /// Axis 2: hard byte cap on static LUTs and specialized `.rodata` ($M_{\text{lut}}$).
    pub lut_code_budget_bytes: u64,
    /// Axis 2: cycles saved required per byte of `.rodata`/code ($\lambda_{\text{code}}$).
    pub code_size_weight: u64,
    /// Axis 3: hard byte cap on runtime `@reactive` / `@memoized` state ($M_{\text{memo}}$).
    pub memo_budget_bytes: u64,
    /// Axis 3: cycles saved required per byte of runtime memo state ($\lambda_{\text{mem}}$; `u64::MAX` = $\infty$).
    pub mem_weight: u64,
    /// Axis 3: deterministic entry cap for `#untrusted`-tainted memo tables.
    pub max_untrusted_entries: usize,
    /// Whether opt-in `@reactive` Rule-4 memoization is active for this scope.
    pub reactive_enabled: bool,
    /// Expected dynamic executions ($E_{\text{runs}}$) for static LUT amortization.
    pub expected_runs: u64,
    /// Expected reactive waves ($E_{\text{waves}}$) for checkpoint amortization.
    pub expected_waves: u64,
}

impl Default for ReactivityProfile {
    fn default() -> Self {
        Self::balanced()
    }
}

impl ReactivityProfile {
    /// Built-in `#tiny` profile (`design/05-07 §3.1`): folding + scalar hoisting only, `0 B` memo.
    #[must_use]
    pub const fn tiny() -> Self {
        Self {
            kind: ReactivityProfileKind::Tiny,
            compile_work_budget: 100_000,
            compile_weight: 4,
            lut_code_budget_bytes: 4_096,
            code_size_weight: 16,
            memo_budget_bytes: 0,
            mem_weight: u64::MAX,
            max_untrusted_entries: 0,
            reactive_enabled: false,
            expected_runs: 64,
            expected_waves: 0,
        }
    }

    /// Built-in `#balanced` profile (`design/05-07 §3.1`, default).
    #[must_use]
    pub const fn balanced() -> Self {
        Self {
            kind: ReactivityProfileKind::Balanced,
            compile_work_budget: 10_000_000,
            compile_weight: 2,
            lut_code_budget_bytes: 65_536,
            code_size_weight: 4,
            memo_budget_bytes: 4_194_304,
            mem_weight: 2,
            max_untrusted_entries: 1_024,
            reactive_enabled: true,
            expected_runs: 256,
            expected_waves: 64,
        }
    }

    /// Built-in `#throughput` profile (`design/05-07 §3.1`).
    #[must_use]
    pub const fn throughput() -> Self {
        Self {
            kind: ReactivityProfileKind::Throughput,
            compile_work_budget: 100_000_000,
            compile_weight: 1,
            lut_code_budget_bytes: 1_048_576,
            code_size_weight: 1,
            memo_budget_bytes: 67_108_864,
            mem_weight: 1,
            max_untrusted_entries: 16_384,
            reactive_enabled: true,
            expected_runs: 1_024,
            expected_waves: 256,
        }
    }

    /// Built-in `#playground` profile (`design/05-07 §3.1`): fast compile + responsive waves.
    #[must_use]
    pub const fn playground() -> Self {
        Self {
            kind: ReactivityProfileKind::Playground,
            compile_work_budget: 500_000,
            compile_weight: 4,
            lut_code_budget_bytes: 32_768,
            code_size_weight: 8,
            memo_budget_bytes: 16_777_216,
            mem_weight: 1,
            max_untrusted_entries: 4_096,
            reactive_enabled: true,
            expected_runs: 128,
            expected_waves: 128,
        }
    }

    /// Enables or disables opt-in `@reactive` Rule-4 memoization for this scope.
    #[must_use]
    pub const fn with_reactive_enabled(mut self, enabled: bool) -> Self {
        self.reactive_enabled = enabled;
        self
    }

    /// Applies explicit per-axis overrides, setting `kind` to [`ReactivityProfileKind::Custom`].
    #[must_use]
    pub const fn with_budgets(
        mut self,
        compile_work_budget: u64,
        lut_code_budget_bytes: u64,
        memo_budget_bytes: u64,
        mem_weight: u64,
    ) -> Self {
        self.kind = ReactivityProfileKind::Custom;
        self.compile_work_budget = compile_work_budget;
        self.lut_code_budget_bytes = lut_code_budget_bytes;
        self.memo_budget_bytes = memo_budget_bytes;
        self.mem_weight = mem_weight;
        self
    }
}

/// Explicit root classification and domain/security seeds for [`crate::reactive::plan_reactivity`].
#[derive(Clone, Debug, Default)]
pub struct WaveRootSpec {
    /// Active reactive wave nesting depth $D$ (`0` for top-level reactive wave).
    pub wave_depth: u16,
    /// Runtime values established once before waves/loops begin ($\mathbf{I}_1$).
    pub init_once_values: FastHashSet<ValueId>,
    /// Dynamic values varying on every reactive wave ($\mathcal{R}_{\text{wave}} \mapsto \mathbf{W}_D$).
    pub wave_values: FastHashSet<ValueId>,
    /// Explicit loop-induction value bindings mapped to their loop depth `d >= 1`.
    pub loop_induction_values: FastHashMap<ValueId, u16>,
    /// Values carrying `#secret` taint (clamped to `HotTransient`, never LUT/memo).
    pub secret_values: FastHashSet<ValueId>,
    /// Nodes inside `@cryptosafe` or explicitly secret-tainted.
    pub secret_nodes: FastHashSet<NodeId>,
    /// When `true`, the entire analyzed unit executes inside `@cryptosafe`.
    pub in_cryptosafe: bool,
    /// Values carrying `#untrusted` taint (bounded by `max_untrusted_entries`).
    pub untrusted_values: FastHashSet<ValueId>,
    /// Nodes explicitly tagged `#untrusted`.
    pub untrusted_nodes: FastHashSet<NodeId>,
    /// Nodes explicitly known to perform impure effects.
    pub impure_nodes: FastHashSet<NodeId>,
    /// Fallible nodes whose failure atoms (`#divByZero`/`#outOfBounds`) are statically discharged.
    pub discharged_fallible_nodes: FastHashSet<NodeId>,
    /// Statically proved minimum trip count $T_{\min}$ per `Theta` loop node (absent defaults to `0`).
    pub loop_min_trips: FastHashMap<NodeId, u64>,
    /// Optional explicit finite input-domain cardinality $K(G)$ override per node.
    pub finite_domain_cards: FastHashMap<NodeId, u64>,
    /// Nodes explicitly marked as narrow-waist early-cutoff boundaries.
    pub narrow_waist_nodes: FastHashSet<NodeId>,
    /// Optional per-node override for static evaluation cost $C_{\text{eval}}(G)$ when not in `EdgeFact`.
    pub explicit_node_costs: FastHashMap<NodeId, u64>,
}

/// Deterministic placement action chosen by the five closed-form rules (`design/05-07 §4`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReactiveAction {
    /// Rule 1: unconditional compile-time constant folding.
    FoldStatic,
    /// Rule 2: compile-time partial evaluation / finite-domain static LUT in `.rodata`.
    EmitStaticLut {
        /// Number of table entries (`1` for static precomputation, `K(G)` for Jones's trick LUT).
        entries: u64,
        /// Exact `.rodata` footprint in bytes.
        table_bytes: u64,
    },
    /// Rule 3a: one-shot hoisting into a session-lifetime direct slot (`0` hash overhead).
    HoistInitOnce,
    /// Rule 3b: loop-invariant hoisting above `target_depth + 1`.
    HoistLoopInvariant {
        /// Target invariant nesting depth (`0` = function body, `d` = after enclosing loop `d`).
        target_depth: u16,
        /// `true` when fallible inside a possibly 0-trip loop so execution stays lazy-guarded.
        lazy_guarded: bool,
    },
    /// Rule 4: opt-in `@reactive` memo checkpoint with Adapton early cutoff.
    MemoCheckpoint {
        /// Accounted memory footprint per cached entry in bytes.
        entry_bytes: u64,
        /// Deterministic net-benefit-per-byte priority score (scaled by `1_000`).
        density_score: u64,
        /// Maximum entries permitted (`max_untrusted_entries` if untrusted, else budget-bounded).
        max_entries: usize,
    },
    /// Rule 5: ordinary straight-line/loop inline recomputation (`0` memo/LUT overhead).
    InlineRecompute,
}

impl ReactiveAction {
    /// Canonical action label for `--remarks=reactive` reporting and hashing.
    #[must_use]
    pub const fn label(self) -> &'static str {
        match self {
            Self::FoldStatic => "FoldStatic",
            Self::EmitStaticLut { .. } => "EmitStaticLut",
            Self::HoistInitOnce => "HoistInitOnce",
            Self::HoistLoopInvariant { .. } => "HoistLoopInvariant",
            Self::MemoCheckpoint { .. } => "MemoCheckpoint",
            Self::InlineRecompute => "InlineRecompute",
        }
    }
}

/// Structured explanation code emitted in [`ReactiveRemark`] for `--remarks=reactive`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReactiveReason {
    /// Rule 1: `S_0` node is cheaper and no larger than unspecialized code.
    StaticFoldProfitable,
    /// Rule 2: `S_0` or finite-domain LUT passes work, `.rodata`, and cost-benefit bounds.
    StaticLutProfitable,
    /// Rule 2 failed compile work or `.rodata` code-size budget.
    CompileOrLutBudgetExhausted,
    /// Rule 3: `I_1` pure node hoisted to one-shot session slot.
    InitOnceHoisted,
    /// Rule 3: `L_d` pure trap-safe node hoisted above inner loop.
    LoopInvariantHoisted,
    /// Rule 3: fallible invariant node in 0-trip loop kept behind lazy-init guard.
    LoopInvariantLazyGuarded,
    /// Rule 3: fallible node in conditional/0-trip region refused unguarded hoisting.
    FallibleZeroTripRefused,
    /// Rule 3: large heap intermediate exceeded `mem_weight * S_val` hoisting threshold.
    HoistMemoryCostTooHigh,
    /// Rule 4: admitted by density knapsack within `M_memo`.
    MemoCheckpointAdmitted,
    /// Rule 4: opt-in `@reactive` disabled (ordinary batch function).
    ReactiveDisabled,
    /// Rule 4: `C_eval < tau_memo` compute floor; cheaper to recompute inline.
    BelowMemoComputeFloor,
    /// Rule 4: amortized savings did not exceed `C_insert + mem_weight * S_entry`.
    InsufficientMemoBenefit,
    /// Rule 4: passed profitability but evicted by hard `M_memo` or untrusted cap.
    MemoBudgetExhausted,
    /// Axis 4: `@cryptosafe` / `#secret` hard security ceiling (no LUT, no memo).
    SecretOrCryptosafeCeiling,
    /// Axis 4: impure port/effectful node hard ceiling (never cached/hoisted).
    ImpureEffectCeiling,
    /// Structural control/meta node (`Theta`, `Gamma`, `Return`, `LoadParam`, `Lambda`).
    StructuralControlNode,
}

/// Explainable per-node decision record for `--remarks=reactive` and live visualizers.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ReactiveRemark {
    /// Target ZIR node identifier.
    pub node: NodeId,
    /// Computed variability stratum.
    pub stratum: ChangeStratum,
    /// Chosen placement action.
    pub action: ReactiveAction,
    /// Estimated runtime abstract cycles saved across the modeled runs/waves.
    pub est_cycles_saved: u64,
    /// Accounted bytes spent (`.rodata` LUT bytes, hoisted slot bytes, or memo bytes).
    pub bytes_spent: u64,
    /// Structured reason code explaining this decision.
    pub reason: ReactiveReason,
}

/// Complete deterministic reactivity, hoisting, and partial-evaluation plan for a [`zed_zir::ZirModule`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReactivityPlan {
    /// Explicit four-axis tradeoff profile used to produce this plan.
    pub profile: ReactivityProfile,
    /// Computed variability stratum per node, indexed by `NodeId.index()`.
    pub node_strata: Vec<ChangeStratum>,
    /// Computed variability stratum per SSA value, indexed by `ValueId.index()`.
    pub value_strata: Vec<ChangeStratum>,
    /// Assigned [`ReactiveAction`] per node, indexed by `NodeId.index()`.
    pub node_actions: Vec<ReactiveAction>,
    /// Sorted forward hot-path transitive closure `Reach+(R_wave)` (`stratum >= WaveReactive(D)`).
    pub hot_path_nodes: Vec<NodeId>,
    /// Sorted explainability remarks (`remarks.len() == node_actions.len()`).
    pub remarks: Vec<ReactiveRemark>,
    /// Total compile work units consumed by admitted Rule-1/2 decisions.
    pub compile_work_used: u64,
    /// Total `.rodata` bytes consumed by admitted Rule-2 static LUTs.
    pub lut_bytes_used: u64,
    /// Total runtime memo bytes budgeted to admitted Rule-4 checkpoints.
    pub memo_bytes_used: u64,
    /// Canonical domain-separated BLAKE3 digest over profile, strata, actions, and remarks.
    pub plan_digest: Digest,
}

impl ReactivityPlan {
    /// Looks up the variability stratum of `node`, or `None` if out of bounds.
    #[inline]
    #[must_use]
    pub fn stratum_of(&self, node: NodeId) -> Option<ChangeStratum> {
        self.node_strata.get(node.0 as usize).copied()
    }

    /// Looks up the assigned [`ReactiveAction`] of `node`, or `None` if out of bounds.
    #[inline]
    #[must_use]
    pub fn action_of(&self, node: NodeId) -> Option<ReactiveAction> {
        self.node_actions.get(node.0 as usize).copied()
    }

    /// Looks up the [`ReactiveRemark`] of `node`, or `None` if out of bounds.
    #[inline]
    #[must_use]
    pub fn remark_of(&self, node: NodeId) -> Option<ReactiveRemark> {
        self.remarks.get(node.0 as usize).copied()
    }
}

/// Fail-closed error returned by [`crate::reactive::plan_reactivity`].
#[derive(Clone, Debug, Error, PartialEq, Eq)]
pub enum ReactivePlanError {
    /// Input ZIR module failed structural validation.
    #[error("invalid ZIR module for reactivity planning: {0}")]
    InvalidModule(#[from] ZirError),
    /// A `ValueId` or `NodeId` specified in [`WaveRootSpec`] is out of bounds.
    #[error("out-of-bounds {kind} id {id} (module count {count})")]
    InvalidRootId {
        /// `"value"` or `"node"`.
        kind: &'static str,
        /// Raw numeric ID.
        id: u32,
        /// Actual arena length in the module.
        count: usize,
    },
    /// Invalid loop induction depth (`0` is reserved for top-level non-loop values).
    #[error("invalid loop induction depth 0 on value v{value}")]
    InvalidLoopDepth {
        /// Raw value ID.
        value: u32,
    },
}

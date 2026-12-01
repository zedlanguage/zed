//! Data model and error definitions for Perceus RC and in-place reuse plans.

use std::collections::BTreeMap;

use thiserror::Error;
use zed_ds::DenseMap;
use zed_intern::SymId;

use crate::error::ZirError;
use crate::facts::AliasClass;
use crate::ir::{FuncId, NodeId, RegionId, ValueId};
use crate::rc_outcomes::{CalleeRestituteMap, ModuleOutcomes, RestitutedCallSite, ShellRefill};
use crate::rc_plan::OwnershipMode;

/// Explicit reference-count, Perceus reuse, restitution (§2.4.1), or residual-shell
/// dismantle (§2.4.2) operation emitted by the planner.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RcOp {
    /// Increments the reference count of a live heap or mixed value.
    Dup(ValueId),
    /// Decrements the reference count of an owned heap or mixed value.
    Drop(ValueId),
    /// Offers the dying allocation of `from` for in-place reuse by `target_node`
    /// (`zed-rt::try_reuse_or_alloc` when `refcount == 1`, else drop + fresh alloc).
    TryReuse {
        /// Dying owned value whose heap block is offered for reuse.
        from: ValueId,
        /// Subsequent layout-compatible allocation node in the same region.
        target_node: NodeId,
    },
    /// Transfers ownership of `value` back to the caller along untouched failure arm
    /// `tag` after `source_node` left `value` untouched (§2.4.1, zero runtime RC ops).
    Restitute {
        /// Value whose ownership is restored on the untouched failure arm.
        value: ValueId,
        /// Fallible call or primitive node that left `value` untouched on `tag`.
        source_node: NodeId,
        /// Failure atom discriminant proving `value` remained untouched.
        tag: SymId,
    },
    /// Moves a projected refcounted field out of dying aggregate `agg` at `rc == 1`
    /// (falling back to `Dup` if dynamically shared), transferring `slot_mask` out
    /// of `agg`'s residual shell (§2.4.2).
    DismantleTake {
        /// Dying owned aggregate (`Record` or `Tuple`) being dismantled.
        agg: ValueId,
        /// Canonical field index (`Tuple` position or sorted `Record` field slot).
        field_index: u32,
        /// Flattened ownership-slot bitmask taken from `agg`.
        slot_mask: u64,
        /// Projected output value receiving ownership of the taken field.
        dst: ValueId,
    },
    /// Drops strictly the remaining un-taken ownership slots `remaining_mask` of
    /// dismantled aggregate `agg` and frees its shell when `rc == 1` (or decrements
    /// `agg`'s refcount normally when dynamically shared) (§2.4.2).
    DropResidual {
        /// Dismantled aggregate shell being released.
        agg: ValueId,
        /// Bitmask of un-taken ownership slots still held by `agg`.
        remaining_mask: u64,
    },
}

/// Summary breakdown of every [`RcOp`] variant emitted across a [`ModuleRcPlan`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RcOpStats {
    /// Total `RcOp::Dup` operations.
    pub dups: usize,
    /// Total `RcOp::Drop` operations.
    pub drops: usize,
    /// Total `RcOp::TryReuse` operations.
    pub reuses: usize,
    /// Total `RcOp::Restitute` ownership-restitution edges (§2.4.1).
    pub restitutes: usize,
    /// Total `RcOp::DismantleTake` dying-aggregate field takes (§2.4.2).
    pub dismantle_takes: usize,
    /// Total `RcOp::DropResidual` residual-shell drops (§2.4.2).
    pub drop_residuals: usize,
}

/// Typed error returned by Perceus RC planning and static balance verification.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum RcPlanError {
    /// Underlying [`crate::ZirModule`] failed structural validation.
    #[error("ZIR module failed structural validation: {0}")]
    InvalidZir(#[from] ZirError),
    /// A region in the module has no entry in [`ModuleRcPlan::regions`].
    #[error("missing RC plan for region {region}")]
    MissingRegionPlan {
        /// Region missing from the plan.
        region: RegionId,
    },
    /// A node in the module has no entry in [`ModuleRcPlan::node_ops`].
    #[error("missing RC plan for node {node}")]
    MissingNodePlan {
        /// Node missing from the plan.
        node: NodeId,
    },
    /// Region plan `node_order` does not cover the exact node set of `region`.
    #[error("region {region} plan node_order mismatch at node {node}")]
    NodeOrderMismatch {
        /// Region with inconsistent schedule.
        region: RegionId,
        /// Missing or unexpected node.
        node: NodeId,
    },
    /// An RC operation targeted an unboxed scalar value.
    #[error("RC op {op:?} targets unboxed scalar {value} in region {region}")]
    RcOpOnScalar {
        /// Enclosing region.
        region: RegionId,
        /// Scalar value illegally referenced by an RC op.
        value: ValueId,
        /// Offending RC op.
        op: RcOp,
    },
    /// A drop or reuse targeted a value with zero owned references (double-free or borrowed drop).
    #[error("drop of unowned or already-dropped value {value} in region {region} (node {node:?})")]
    DoubleFreeOrDropUnowned {
        /// Enclosing region.
        region: RegionId,
        /// Value illegally dropped.
        value: ValueId,
        /// Node where the invalid drop occurred (`None` at region entry/exit).
        node: Option<NodeId>,
    },
    /// A value was read or duplicated after its ownership was already dropped or consumed.
    #[error("use-after-drop of value {value} in region {region} (node {node:?})")]
    UseAfterDrop {
        /// Enclosing region.
        region: RegionId,
        /// Dead value illegally referenced.
        value: ValueId,
        /// Node where the use-after-drop occurred (`None` at region entry/exit).
        node: Option<NodeId>,
    },
    /// An owned operand slot received a value without available ownership credit.
    #[error(
        "owned operand slot {slot} of node {node} in region {region} lacks ownership of {value}"
    )]
    OwnedUseWithoutOwnership {
        /// Enclosing region.
        region: RegionId,
        /// Consuming node.
        node: NodeId,
        /// Zero-based input slot.
        slot: usize,
        /// Value lacking ownership credit.
        value: ValueId,
    },
    /// A region result yielded a value without available ownership credit.
    #[error("region {region} result slot {result_slot} returns unowned value {value}")]
    ReturnUnownedValue {
        /// Enclosing region.
        region: RegionId,
        /// Zero-based result slot.
        result_slot: usize,
        /// Value lacking ownership credit.
        value: ValueId,
    },
    /// An owned heap value was still live at region exit (memory leak).
    #[error(
        "memory leak in region {region}: value {value} retains {remaining_copies} owned copies at exit"
    )]
    LeakedValue {
        /// Enclosing region.
        region: RegionId,
        /// Leaked heap/mixed value.
        value: ValueId,
        /// Unconsumed owned reference count at exit.
        remaining_copies: u32,
    },
    /// Caller operand mode disagrees with callee or child-region parameter mode.
    #[error(
        "ownership mode mismatch on node {node} slot {slot} in region {region}: expected {expected:?}, got {got:?}"
    )]
    ModeMismatch {
        /// Enclosing region.
        region: RegionId,
        /// Call or structural node.
        node: NodeId,
        /// Zero-based input slot.
        slot: usize,
        /// Expected ownership mode.
        expected: OwnershipMode,
        /// Actual ownership mode recorded in the plan.
        got: OwnershipMode,
    },
    /// A [`RcOp::TryReuse`] violated target, non-aliasing, or layout compatibility invariants.
    #[error("invalid TryReuse of {from} for node {node} in region {region}: {reason}")]
    InvalidReuse {
        /// Enclosing region.
        region: RegionId,
        /// Allocation node targeted by reuse.
        node: NodeId,
        /// Source value offered for reuse.
        from: ValueId,
        /// Violated invariant description.
        reason: &'static str,
    },
    /// A `Lambda` body directly referenced an outer value instead of capturing it in `Lambda.inputs`.
    #[error("lambda body {region} (node {node}) references uncaptured outer value {value}")]
    UncapturedLambdaOuterRef {
        /// Lambda body region containing the uncaptured outer reference.
        region: RegionId,
        /// Enclosing `NodeKind::Lambda` node.
        node: NodeId,
        /// Outer value missing from `Lambda.inputs`.
        value: ValueId,
    },
    /// Top-level `func_param_modes` entry is missing or disagrees with `regions[func.body].param_modes`.
    #[error("function {func} parameter modes disagree with body region {region}")]
    FuncParamModesMismatch {
        /// Offending top-level function.
        func: FuncId,
        /// Body region of `func`.
        region: RegionId,
    },
    /// An [`RcOp::Restitute`] or restituted-transfer edge violated §2.4.1 soundness invariants.
    #[error("invalid Restitute of {value} in region {region} (node {node:?}): {reason}")]
    InvalidRestitution {
        /// Region containing the invalid restitution op.
        region: RegionId,
        /// Optional enclosing or offending node.
        node: Option<NodeId>,
        /// Target value of the invalid restitution.
        value: ValueId,
        /// Violated invariant description.
        reason: &'static str,
    },
    /// A [`RcOp::DismantleTake`], [`RcOp::DropResidual`], or shell use violated §2.4.2 slot invariants.
    #[error(
        "invalid residual-shell dismantle of {agg} in region {region} (node {node:?}): {reason}"
    )]
    InvalidDismantle {
        /// Region containing the invalid dismantle operation or shell use.
        region: RegionId,
        /// Optional offending node.
        node: Option<NodeId>,
        /// Aggregate value whose residual-shell invariants were violated.
        agg: ValueId,
        /// Violated invariant description.
        reason: &'static str,
    },
}

/// Planned RC operations and operand ownership modes for a single RVSDG [`NodeId`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct NodeRcOps {
    /// RC operations executed immediately before the node (`Dup`, `TryReuse`, `Drop`).
    pub pre: Vec<RcOp>,
    /// RC operations executed immediately after the node (`Drop` of last-borrow or unused output).
    pub post: Vec<RcOp>,
    /// Ownership mode for each input operand slot of this node.
    pub input_modes: Vec<OwnershipMode>,
}

/// Planned RC schedule and entry/exit operations for a single RVSDG [`RegionId`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegionRcPlan {
    /// Planned region identifier.
    pub region: RegionId,
    /// Deterministic topological execution order of nodes in this region.
    pub node_order: Vec<NodeId>,
    /// Ownership modes of `region.params`.
    pub param_modes: Vec<OwnershipMode>,
    /// RC operations executed on region entry (drops of unused owned parameters).
    pub entry_ops: Vec<RcOp>,
    /// RC operations executed right before yielding `region.results` (`Dup` for shared/borrowed returns).
    pub exit_ops: Vec<RcOp>,
}

/// Complete module-wide Perceus RC and reuse plan produced by [`crate::plan_module_rc`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ModuleRcPlan {
    /// Per-region RC schedules and entry/exit ops.
    pub regions: DenseMap<RegionId, RegionRcPlan>,
    /// Per-node pre/post RC ops and input ownership modes.
    pub node_ops: DenseMap<NodeId, NodeRcOps>,
    /// Inferred parameter ownership modes per top-level function.
    pub func_param_modes: DenseMap<FuncId, Vec<OwnershipMode>>,
    /// Refined static [`AliasClass`] inferred for each [`ValueId`].
    pub inferred_alias: DenseMap<ValueId, AliasClass>,
    /// Published per-function outcome-conditioned untouched-parameter summaries (§2.4.1).
    pub outcomes: ModuleOutcomes,
    /// Outer-captured values moved `Owned` into a `Gamma` or `ElseHandle` node.
    pub moved_outer: BTreeMap<NodeId, Vec<ValueId>>,
    /// Active restituting call/primitive sites (`source_node -> RestitutedCallSite`).
    pub restituted_calls: BTreeMap<NodeId, RestitutedCallSite>,
    /// Residual-shell refills executed on `ElseHandler` entry (§2.4.2 + §2.4.1).
    pub refill_sites: BTreeMap<RegionId, Vec<ShellRefill>>,
    /// Callee restitutable parameter-drop and transitive call propagation metadata.
    pub callee_restitute: CalleeRestituteMap,
}

impl ModuleRcPlan {
    /// Returns the [`RegionRcPlan`] for `region`, if present.
    #[must_use]
    pub fn region(&self, region: RegionId) -> Option<&RegionRcPlan> {
        self.regions.get(region)
    }

    /// Returns the [`NodeRcOps`] for `node`, if present.
    #[must_use]
    pub fn node(&self, node: NodeId) -> Option<&NodeRcOps> {
        self.node_ops.get(node)
    }

    /// Returns inferred parameter modes for top-level function `func`.
    #[must_use]
    pub fn func_params(&self, func: FuncId) -> &[OwnershipMode] {
        self.func_param_modes.get(func).map_or(&[], Vec::as_slice)
    }

    /// Returns the inferred [`AliasClass`] for `value`.
    #[must_use]
    pub fn alias(&self, value: ValueId) -> AliasClass {
        self.inferred_alias
            .get(value)
            .copied()
            .unwrap_or(AliasClass::Unknown)
    }

    /// Returns the published module-wide §2.4.1 outcome summaries.
    #[must_use]
    pub const fn outcomes(&self) -> &ModuleOutcomes {
        &self.outcomes
    }

    /// Returns outer-captured values moved `Owned` into `node` (`Gamma` or `ElseHandle`).
    #[must_use]
    pub fn moved_outer_values(&self, node: NodeId) -> &[ValueId] {
        self.moved_outer.get(&node).map_or(&[], Vec::as_slice)
    }

    /// Returns active restitution call metadata for call/primitive node `node`, if any.
    #[must_use]
    pub fn restituted_call(&self, node: NodeId) -> Option<&RestitutedCallSite> {
        self.restituted_calls.get(&node)
    }

    /// Returns residual-shell refills executed at entry of handler `region`.
    #[must_use]
    pub fn region_refills(&self, region: RegionId) -> &[ShellRefill] {
        self.refill_sites.get(&region).map_or(&[], Vec::as_slice)
    }

    /// Returns callee guarded-drop and transitive call propagation metadata.
    #[must_use]
    pub const fn callee_restitute(&self) -> &CalleeRestituteMap {
        &self.callee_restitute
    }

    /// Counts `(dups, drops, reuses)` emitted across the entire module plan.
    #[must_use]
    pub fn op_counts(&self) -> (usize, usize, usize) {
        let s = self.rc_stats();
        (s.dups, s.drops, s.reuses)
    }

    /// Returns full telemetry counters for all six [`RcOp`] variants across the module.
    #[must_use]
    pub fn rc_stats(&self) -> RcOpStats {
        let mut stats = RcOpStats::default();
        for (_, reg) in self.regions.iter() {
            tally_ops(&reg.entry_ops, &mut stats);
            tally_ops(&reg.exit_ops, &mut stats);
        }
        for (_, nops) in self.node_ops.iter() {
            tally_ops(&nops.pre, &mut stats);
            tally_ops(&nops.post, &mut stats);
        }
        stats
    }

    /// Returns the total count of §2.4.1 [`RcOp::Restitute`] edges emitted.
    #[must_use]
    pub fn restitute_count(&self) -> usize {
        self.rc_stats().restitutes
    }

    /// Returns the total count of §2.4.2 [`RcOp::DismantleTake`] ops emitted.
    #[must_use]
    pub fn dismantle_take_count(&self) -> usize {
        self.rc_stats().dismantle_takes
    }

    /// Returns the total count of §2.4.2 [`RcOp::DropResidual`] ops emitted.
    #[must_use]
    pub fn drop_residual_count(&self) -> usize {
        self.rc_stats().drop_residuals
    }
}

fn tally_ops(ops: &[RcOp], stats: &mut RcOpStats) {
    for op in ops {
        match op {
            RcOp::Dup(_) => stats.dups += 1,
            RcOp::Drop(_) => stats.drops += 1,
            RcOp::TryReuse { .. } => stats.reuses += 1,
            RcOp::Restitute { .. } => stats.restitutes += 1,
            RcOp::DismantleTake { .. } => stats.dismantle_takes += 1,
            RcOp::DropResidual { .. } => stats.drop_residuals += 1,
        }
    }
}

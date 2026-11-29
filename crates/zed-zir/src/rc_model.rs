//! Data model and error definitions for Perceus RC and in-place reuse plans.

use thiserror::Error;
use zed_ds::DenseMap;

use crate::error::ZirError;
use crate::facts::AliasClass;
use crate::ir::{FuncId, NodeId, RegionId, ValueId};
use crate::rc_plan::OwnershipMode;
use crate::rc_reuse::RcOp;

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
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModuleRcPlan {
    /// Per-region RC schedules and entry/exit ops.
    pub regions: DenseMap<RegionId, RegionRcPlan>,
    /// Per-node pre/post RC ops and input ownership modes.
    pub node_ops: DenseMap<NodeId, NodeRcOps>,
    /// Inferred parameter ownership modes per top-level function.
    pub func_param_modes: DenseMap<FuncId, Vec<OwnershipMode>>,
    /// Refined static [`AliasClass`] inferred for each [`ValueId`].
    pub inferred_alias: DenseMap<ValueId, AliasClass>,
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

    /// Counts `(dups, drops, reuses)` emitted across the entire module plan.
    #[must_use]
    pub fn op_counts(&self) -> (usize, usize, usize) {
        let mut counts = (0usize, 0usize, 0usize);
        for (_, reg) in self.regions.iter() {
            tally_ops(&reg.entry_ops, &mut counts);
            tally_ops(&reg.exit_ops, &mut counts);
        }
        for (_, nops) in self.node_ops.iter() {
            tally_ops(&nops.pre, &mut counts);
            tally_ops(&nops.post, &mut counts);
        }
        counts
    }
}

fn tally_ops(ops: &[RcOp], counts: &mut (usize, usize, usize)) {
    for op in ops {
        match op {
            RcOp::Dup(_) => counts.0 += 1,
            RcOp::Drop(_) => counts.1 += 1,
            RcOp::TryReuse { .. } => counts.2 += 1,
        }
    }
}

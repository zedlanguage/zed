//! Internal plan and provenance data types for [`crate::closure_defunc`].

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::SymId;
use zed_zir::{FuncId, NodeId, RegionId, ValueId};

/// Reference to a scalar capture value in the current region's scope.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum CapRef {
    /// Value already defined in the current region.
    Local(ValueId),
    /// Index into the current region's forwarded scalar-capture parameter list.
    Forwarded(RegionId, usize),
    /// Extra output slot added to a `Gamma` node in the current region.
    GammaExtra {
        /// Producing `Gamma` node in the current region.
        gamma_nid: NodeId,
        /// Zero-based index into `gamma_extras[gamma_nid]`.
        extra_idx: usize,
    },
    /// Appended scalar capture parameter on a monomorphic higher-order helper.
    HelperParam(FuncId, usize),
}

/// Pure closure-returning factory summary (`f(args...) -> Lambda(L, captures)`).
#[derive(Clone, Debug)]
pub(crate) struct FactoryInfo {
    /// Owner function name (used for specialized `FuncDef` naming).
    pub(crate) owner_name: SymId,
    /// `NodeKind::Lambda` inside the factory body.
    pub(crate) lambda_nid: NodeId,
    /// Formal call parameter count of the lambda.
    pub(crate) param_count: u32,
    /// Return result count of the lambda.
    pub(crate) result_count: u32,
    /// Mapping from each lambda capture slot to the factory's parameter index.
    pub(crate) capture_param_indices: Vec<usize>,
}

/// Concrete known single-lambda closure provenance.
#[derive(Clone, Debug)]
pub(crate) struct ClosureTarget {
    /// Source `NodeKind::Lambda` node.
    pub(crate) lambda_nid: NodeId,
    /// Owner function name for specialization.
    pub(crate) owner_name: SymId,
    /// Formal call parameter count.
    pub(crate) param_count: u32,
    /// Return result count.
    pub(crate) result_count: u32,
    /// Scalar capture values in the current region's scope.
    pub(crate) captures: Vec<CapRef>,
}

/// Single variant in a small closed-set tagged `Gamma` closure join.
#[derive(Clone, Debug)]
pub(crate) struct SwitchVariant {
    /// Source `NodeKind::Lambda` node.
    pub(crate) lambda_nid: NodeId,
    /// Owner function name for specialization.
    pub(crate) owner_name: SymId,
    /// Capture values in the current region's scope for this variant.
    pub(crate) captures: Vec<CapRef>,
}

/// Extra outputs to append to a `Gamma` node for unboxed closure joins.
#[derive(Clone, Debug)]
pub(crate) struct GammaExtraPlan {
    /// Per-branch values to append to each branch's `results`.
    /// Outer index = branch index; inner index = extra output index.
    pub(crate) branch_values: Vec<Vec<Option<CapRef>>>,
    /// Mapping from extra output index to per-branch integer tag `0..K-1`.
    pub(crate) tag_slots: BTreeMap<usize, Vec<i64>>,
    /// Edge facts for every appended extra output slot.
    pub(crate) extra_facts: Vec<zed_zir::EdgeFact>,
}

/// Abstract closure provenance for a `ValueId` in its defining region.
#[derive(Clone, Debug)]
pub(crate) enum ClosureVal {
    Single(ClosureTarget),
    Switch {
        tag: CapRef,
        param_count: u32,
        result_count: u32,
        variants: Vec<SwitchVariant>,
    },
}

/// Planned devirtualization rewrite for one `ApplyTarget::Indirect` node.
#[derive(Clone, Debug)]
pub(crate) enum DevirtKind {
    /// Direct call to a single specialized unboxed lambda function.
    Direct {
        lambda_nid: NodeId,
        owner_name: SymId,
        captures: Vec<CapRef>,
    },
    /// Tagged switch `Gamma` dispatching across `2..=max_switch_tags` specialized functions.
    Switch {
        tag: CapRef,
        variants: Vec<SwitchVariant>,
    },
}

/// One planned `ApplyTarget::Indirect` site to devirtualize.
#[derive(Clone, Debug)]
pub(crate) struct DevirtSite {
    pub(crate) apply_nid: NodeId,
    pub(crate) kind: DevirtKind,
}

/// Planned scalar capture forwarding for a region-entering node.
#[derive(Clone, Debug)]
pub(crate) struct ForwardPlan {
    /// Enclosing region containing `node`.
    pub(crate) parent_region: RegionId,
    /// Region-entering node (`Lambda`, `Theta`, `Gamma`, `ElseHandle`).
    pub(crate) node: NodeId,
    /// Capture values in `parent_region` to append to `node`'s inputs.
    pub(crate) caps: Vec<CapRef>,
    /// Child regions receiving the appended `RegionParam`s.
    pub(crate) child_regions: Vec<RegionId>,
    /// True iff `node` is `NodeKind::Theta` (new params are loop-invariant results).
    pub(crate) is_theta: bool,
}

/// One direct call site to a monomorphic higher-order helper.
#[derive(Clone, Debug)]
pub(crate) struct HelperCallSite {
    /// `ApplyTarget::Direct(helper_fid)` node ID.
    pub(crate) apply_nid: NodeId,
    /// Scalar capture refs to append to this call site's argument list.
    pub(crate) caps: Vec<CapRef>,
}

/// Planned capture-parameter specialization for a private higher-order helper.
#[derive(Clone, Debug)]
pub(crate) struct HelperSpecPlan {
    /// Body region of `helper_fid`.
    pub(crate) body_rid: RegionId,
    /// Edge facts for appended scalar capture parameters.
    pub(crate) cap_facts: Vec<zed_zir::EdgeFact>,
    /// Every direct call site to `helper_fid` with its appended capture refs.
    pub(crate) call_sites: Vec<HelperCallSite>,
}

/// Complete deterministic devirtualization plan for a [`ZirModule`].
#[derive(Clone, Debug, Default)]
pub(crate) struct DefuncPlan {
    /// Pure closure-returning factories discovered in the module.
    pub(crate) factories: BTreeMap<FuncId, FactoryInfo>,
    /// Private higher-order helpers specialized with unboxed scalar captures.
    pub(crate) helper_specs: BTreeMap<FuncId, HelperSpecPlan>,
    /// Regions visited in strict outer-to-inner preorder.
    pub(crate) region_preorder: Vec<RegionId>,
    /// Region-entering nodes that forward scalar captures into child regions.
    pub(crate) forwards: BTreeMap<NodeId, ForwardPlan>,
    /// Extra outputs added to `Gamma` nodes for unboxed closure joins.
    pub(crate) gamma_extras: BTreeMap<NodeId, GammaExtraPlan>,
    /// All `ApplyTarget::Indirect` sites scheduled for devirtualization.
    pub(crate) sites: Vec<DevirtSite>,
}

impl DefuncPlan {
    /// Returns `true` iff no `ApplyTarget::Indirect` site can be devirtualized.
    #[must_use]
    pub(crate) fn is_empty(&self) -> bool {
        self.sites.is_empty()
    }
}

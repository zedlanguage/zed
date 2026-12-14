//! Canonical flat-arena RVSDG ZIR representation.
//!
//! All handles ([`RegionId`], [`NodeId`], [`ValueId`], [`FuncId`], [`ConstId`])
//! are compact 4-byte `Copy` indices implementing [`zed_ds::Id`]. Variable-length
//! node operand/output/branch/arm lists live in flat pools indexed by [`IdSpan`],
//! keeping [`Node`] a small `Copy` value (`<= 48` bytes) with spans stored in a
//! parallel `Vec<Span>` and explicit [`EdgeFact`]s in a parallel `Vec<EdgeFact>`.

use std::fmt;
use std::ops::Range;

use zed_ds::{Arena, DenseMap, Id};
use zed_intern::SymId;
use zed_span::Span;

use crate::ddg_rank::{ValueDdgRank, VersionRank};
use crate::error::ZirError;
use crate::facts::EdgeFact;
use crate::frames::FrameWindowPlan;
use crate::intrinsics::IntrinsicId;
use crate::intrinsics_tiers::{CpuTierSpec, IntrinsicTag, TierVariantEntry};
use crate::keypath::ValueKeyPath;
use crate::par_fork::{DagSchedulePlan, ParForkPlan};
use crate::patch::{PatchPlan, SplicePlan};
use crate::remap::NodeRemapInfo;
use crate::stream_ir::StreamPlan;
use crate::theta::ThetaLoopPlan;

pub use crate::ir_ops::{
    ApplyTarget, ConstVal, ElseArm, ForkMode, JoinMode, NodeKind, ParBoolOp, PortOp, PrimArity,
    PrimOp,
};

/// Converts a `usize` arena or pool index/length to `u32`, returning [`ZirError::CapacityOverflow`] on overflow.
pub(crate) fn checked_u32(value: usize, what: &'static str) -> Result<u32, ZirError> {
    match u32::try_from(value) {
        Ok(raw) => Ok(raw),
        Err(_) => Err(ZirError::CapacityOverflow { what }),
    }
}

/// Pushes `item` into `arena`, mapping `DsError::CapacityOverflow` to [`ZirError::CapacityOverflow`].
pub(crate) fn arena_push<I: Id, T>(
    arena: &mut Arena<I, T>,
    item: T,
    what: &'static str,
) -> Result<I, ZirError> {
    match arena.try_push(item) {
        Ok(id) => Ok(id),
        Err(_) => Err(ZirError::CapacityOverflow { what }),
    }
}

/// Compact `Copy` handle for a [`Region`] in a [`ZirModule`] or [`crate::ZirGraph`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RegionId(pub u32);

/// Compact `Copy` handle for a [`Node`] in a [`ZirModule`] or [`crate::ZirGraph`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NodeId(pub u32);

/// Compact `Copy` handle for a [`ValueDef`] and its parallel [`EdgeFact`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ValueId(pub u32);

/// Compact `Copy` handle for a top-level [`FuncDef`] in a [`ZirModule`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FuncId(pub u32);

/// Compact `Copy` handle for a [`ConstVal`] stored in a [`ZirModule`]'s constant pool.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ConstId(pub u32);

macro_rules! impl_zir_id {
    ($ty:ty, $prefix:literal) => {
        impl Id for $ty {
            #[inline]
            fn from_u32(raw: u32) -> Self {
                Self(raw)
            }

            #[inline]
            fn to_u32(self) -> u32 {
                self.0
            }
        }

        impl fmt::Display for $ty {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, "{}{}", $prefix, self.0)
            }
        }
    };
}

impl_zir_id!(RegionId, "r");
impl_zir_id!(NodeId, "n");
impl_zir_id!(ValueId, "v");
impl_zir_id!(FuncId, "f");
impl_zir_id!(ConstId, "c");

/// Half-open contiguous range `[start .. start + len)` inside a flat module pool.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct IdSpan {
    /// Zero-based start offset into the backing pool.
    pub start: u32,
    /// Number of elements in the slice.
    pub len: u32,
}

impl IdSpan {
    /// Empty range `[0..0)`.
    pub const EMPTY: Self = Self { start: 0, len: 0 };

    /// Creates a span from `(start, len)`.
    #[must_use]
    pub const fn new(start: u32, len: u32) -> Self {
        Self { start, len }
    }

    /// Returns the number of elements as `usize`.
    #[must_use]
    pub const fn len(self) -> usize {
        self.len as usize
    }

    /// Returns `true` when the span contains zero elements.
    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.len == 0
    }

    /// Converts to a bounds-checked `Range<usize>` against `pool_len`.
    #[must_use]
    pub fn checked_range(self, pool_len: usize) -> Option<Range<usize>> {
        let start = self.start as usize;
        let end = start.checked_add(self.len as usize)?;
        if end <= pool_len {
            Some(start..end)
        } else {
            None
        }
    }
}

/// Compact `Copy` RVSDG node stored in [`ZirModule::nodes`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Node {
    /// Enclosing region that owns this node.
    pub region: RegionId,
    /// Operation and structural child references.
    pub kind: NodeKind,
    /// Input value edges in [`ZirModule::value_pool`].
    pub inputs: IdSpan,
    /// Output value edges in [`ZirModule::value_pool`].
    pub outputs: IdSpan,
}

/// Producer of a [`ValueId`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ValueOrigin {
    /// Parameter `index` entering `region`.
    RegionParam {
        /// Region declaring this parameter.
        region: RegionId,
        /// Zero-based parameter slot.
        index: u32,
    },
    /// Output `index` produced by `node`.
    NodeOutput {
        /// Producing node.
        node: NodeId,
        /// Zero-based output slot on `node`.
        index: u32,
    },
}

/// Metadata for one SSA value edge in [`ZirModule::values`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ValueDef {
    /// Enclosing region where this value is defined.
    pub region: RegionId,
    /// Producer (region parameter or node output).
    pub origin: ValueOrigin,
    /// Optional debug/source binder name (ignored by α-invariant hashing).
    pub name: Option<SymId>,
}

/// Semantic role of a [`Region`] in the RVSDG hierarchy.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RegionKind {
    /// Top-level module function body.
    Function,
    /// Nested [`NodeKind::Lambda`] body.
    Lambda,
    /// Branch arm of a [`NodeKind::Gamma`] node.
    GammaBranch,
    /// Operand branch of a [`NodeKind::ParBool`] node.
    ParBoolBranch,
    /// Independent branch or speculative arm of a [`NodeKind::ParFork`] node.
    ParForkBranch,
    /// Coarsened sub-DAG chunk of a [`NodeKind::DagSchedule`] node.
    DagChunk,
    /// Loop body of a [`NodeKind::Theta`] node.
    ThetaBody,
    /// Guarded body of an [`NodeKind::ElseHandle`] node.
    ElseBody,
    /// Failure handler arm of an [`NodeKind::ElseHandle`] node.
    ElseHandler,
}

/// Acyclic RVSDG region owning parameters, ordered nodes, and output results.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Region {
    /// Structural kind of this region.
    pub kind: RegionKind,
    /// Values bound on entry to this region.
    pub params: Vec<ValueId>,
    /// Nodes owned by this region.
    pub nodes: Vec<NodeId>,
    /// Values yielded on exit from this region.
    pub results: Vec<ValueId>,
}

/// Top-level function definition inside a [`ZirModule`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FuncDef {
    /// Interned function name (ignored by α-invariant hashing).
    pub name: SymId,
    /// Body region (`RegionKind::Function`).
    pub body: RegionId,
    /// Whether this function is exported by the module.
    pub exported: bool,
    /// Source span of the function definition.
    pub span: Span,
}

/// Complete flat-arena RVSDG ZIR module.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ZirModule {
    /// Optional designated entry function.
    pub entry: Option<FuncId>,
    /// Flat arena of RVSDG regions.
    pub regions: Arena<RegionId, Region>,
    /// Flat arena of compact `Copy` RVSDG nodes.
    pub nodes: Arena<NodeId, Node>,
    /// Parallel source spans indexed by [`NodeId`] (`node_spans.len() == nodes.len()`).
    pub node_spans: Vec<Span>,
    /// Flat arena of SSA value definitions.
    pub values: Arena<ValueId, ValueDef>,
    /// Parallel explicit edge facts indexed by [`ValueId`] (`edge_facts.len() == values.len()`).
    pub edge_facts: Vec<EdgeFact>,
    /// Flat arena of top-level functions.
    pub funcs: Arena<FuncId, FuncDef>,
    /// Flat arena of pooled constant literals.
    pub consts: Arena<ConstId, ConstVal>,
    /// Flat backing pool for [`Node::inputs`] and [`Node::outputs`].
    pub value_pool: Vec<ValueId>,
    /// Flat backing pool for [`NodeKind::Gamma`] branch region lists.
    pub region_pool: Vec<RegionId>,
    /// Flat backing pool for [`NodeKind::ElseHandle`] handler arm lists.
    pub else_arm_pool: Vec<ElseArm>,
    /// Optional provenance keypath attachments (empty when provenance is unrequested).
    pub keypaths: Vec<ValueKeyPath>,
    /// Optional remap conservation & injectivity certificate attachments (`R3-02a`).
    pub remaps: Vec<NodeRemapInfo>,
    /// Optional three-tier DDG stratification and version-rank annotations (`R5-03/ddg-zir-ir`).
    pub ddg_ranks: Vec<ValueDdgRank>,
    /// Optional attached `Theta` loop plans validated by [`crate::validate_module`].
    pub theta_plans: Vec<ThetaLoopPlan>,
    /// Optional attached frame-window plans validated by [`crate::validate_module`].
    pub frame_plans: Vec<FrameWindowPlan>,
    /// Optional attached `patch` plans validated by [`crate::validate_module`].
    pub patch_plans: Vec<PatchPlan>,
    /// Optional attached `splice` plans validated by [`crate::validate_module`].
    pub splice_plans: Vec<SplicePlan>,
    /// Optional attached DBSP streaming dataflow plans validated by [`crate::validate_module`].
    pub stream_plans: Vec<StreamPlan>,
    /// Optional attached `ParFork` work-quantum & policy plans (`R7-02b/par-fork-plan`).
    pub par_fork_plans: Vec<ParForkPlan>,
    /// Optional attached transitive-reduced `DagSchedule` chunk schedules (`R7-02b/par-fork-plan`).
    pub dag_schedules: Vec<DagSchedulePlan>,
    /// Optional `@intrinsic("<id>")` function tags (`R9-04b/target-intrinsics-rust`).
    pub intrinsics: Vec<IntrinsicTag>,
    /// Optional `@cryptosafe` function tags enforced during intrinsic lowering (`R9-04b`).
    pub cryptosafe_funcs: Vec<FuncId>,
    /// Optional `@memoized` pure function tags lowered via `MemoArena` (`R5-02b`).
    pub memoized_funcs: Vec<FuncId>,
    /// Optional requested `--cpu-tiers` specifications for multi-target builds (`R9-04b`).
    pub cpu_tiers: Vec<CpuTierSpec>,
    /// Optional multi-target per-tier specialized variant dispatch entries (`R9-04b`).
    pub tier_variants: Vec<TierVariantEntry>,
    /// Optional `@foreign` native/isolated FFI import descriptors (`R7-03a`).
    pub foreign_imports: Vec<crate::ffi_meta::ZirForeignImport>,
    /// Optional `@export("c")` C-ABI export descriptors (`R7-03a`).
    pub c_exports: Vec<crate::ffi_meta::ZirCExport>,
    /// Optional function-level linear-algebra kernel tags (`R6-02a/linalg-lower`).
    pub linalg_tags: Vec<crate::ZirLinalgTag>,
    /// Optional function-level automatic and symbolic differentiation sites (`R6-02b`).
    pub ad_sites: Vec<crate::ZirAdSite>,
}

impl ZirModule {
    /// Creates an empty [`ZirModule`].
    #[must_use]
    pub const fn new() -> Self {
        Self {
            entry: None,
            regions: Arena::new(),
            nodes: Arena::new(),
            node_spans: Vec::new(),
            values: Arena::new(),
            edge_facts: Vec::new(),
            funcs: Arena::new(),
            consts: Arena::new(),
            value_pool: Vec::new(),
            region_pool: Vec::new(),
            else_arm_pool: Vec::new(),
            keypaths: Vec::new(),
            remaps: Vec::new(),
            ddg_ranks: Vec::new(),
            theta_plans: Vec::new(),
            frame_plans: Vec::new(),
            patch_plans: Vec::new(),
            splice_plans: Vec::new(),
            stream_plans: Vec::new(),
            par_fork_plans: Vec::new(),
            dag_schedules: Vec::new(),
            intrinsics: Vec::new(),
            cryptosafe_funcs: Vec::new(),
            memoized_funcs: Vec::new(),
            cpu_tiers: Vec::new(),
            tier_variants: Vec::new(),
            foreign_imports: Vec::new(),
            c_exports: Vec::new(),
            linalg_tags: Vec::new(),
            ad_sites: Vec::new(),
        }
    }

    /// Returns the bounds-checked slice of input [`ValueId`]s for `node`.
    #[must_use]
    pub fn node_inputs(&self, node: NodeId) -> Option<&[ValueId]> {
        let n = self.nodes.get(node)?;
        let range = n.inputs.checked_range(self.value_pool.len())?;
        self.value_pool.get(range)
    }

    /// Returns the bounds-checked slice of output [`ValueId`]s for `node`.
    #[must_use]
    pub fn node_outputs(&self, node: NodeId) -> Option<&[ValueId]> {
        let n = self.nodes.get(node)?;
        let range = n.outputs.checked_range(self.value_pool.len())?;
        self.value_pool.get(range)
    }

    /// Returns the bounds-checked slice of branch [`RegionId`]s for a `Gamma` span.
    #[must_use]
    pub fn gamma_branches(&self, branches: IdSpan) -> Option<&[RegionId]> {
        let range = branches.checked_range(self.region_pool.len())?;
        self.region_pool.get(range)
    }

    /// Returns the bounds-checked slice of [`ElseArm`]s for an `ElseHandle` span.
    #[must_use]
    pub fn else_arms(&self, arms: IdSpan) -> Option<&[ElseArm]> {
        let range = arms.checked_range(self.else_arm_pool.len())?;
        self.else_arm_pool.get(range)
    }

    /// Returns the [`EdgeFact`] attached to `value`, or `None` if out of bounds.
    #[must_use]
    pub fn edge_fact(&self, value: ValueId) -> Option<&EdgeFact> {
        self.edge_facts.get(value.index())
    }

    /// Returns a mutable reference to the [`EdgeFact`] attached to `value`.
    #[must_use]
    pub fn edge_fact_mut(&mut self, value: ValueId) -> Option<&mut EdgeFact> {
        self.edge_facts.get_mut(value.index())
    }

    /// Returns the source [`Span`] recorded for `node`, or `None` if out of bounds.
    #[must_use]
    pub fn node_span(&self, node: NodeId) -> Option<Span> {
        self.node_spans.get(node.index()).copied()
    }

    /// Returns the [`ConstVal`] for `id`, or `None` if out of bounds.
    #[must_use]
    pub fn const_val(&self, id: ConstId) -> Option<&ConstVal> {
        self.consts.get(id)
    }

    /// Returns the optional [`ValueKeyPath`] attached to `value`, if present.
    #[must_use]
    pub fn keypath_of(&self, value: ValueId) -> Option<&ValueKeyPath> {
        self.keypaths.iter().find(|kp| kp.value == value)
    }

    /// Returns the optional [`NodeRemapInfo`] attached to `node`, if present.
    #[must_use]
    pub fn remap_of(&self, node: NodeId) -> Option<&NodeRemapInfo> {
        self.remaps.iter().find(|r| r.node == node)
    }

    /// Returns the optional [`ValueDdgRank`] attached to `value`, if present.
    ///
    /// Performs an `O(|ddg_ranks|)` linear scan per call. Callers performing
    /// repeated or bulk rank lookups should build a single `O(|ddg_ranks|)`
    /// [`DenseMap`] index via [`Self::index_ddg_ranks`] instead.
    #[must_use]
    pub fn ddg_rank_of(&self, value: ValueId) -> Option<&ValueDdgRank> {
        self.ddg_ranks.iter().find(|r| r.value == value)
    }

    /// Indexes all [`Self::ddg_ranks`] entries into a dense `ValueId -> VersionRank`
    /// table in `O(|ddg_ranks|)` for `O(1)` repeated queries on hot paths.
    #[must_use]
    pub fn index_ddg_ranks(&self) -> DenseMap<ValueId, VersionRank> {
        let mut map = DenseMap::with_capacity(self.ddg_ranks.len());
        for entry in &self.ddg_ranks {
            map.insert(entry.value, entry.version_rank);
        }
        map
    }

    /// Returns `true` iff any specialized ZIR plan table attached to this module is non-empty.
    #[must_use]
    pub const fn has_attached_plans(&self) -> bool {
        !self.theta_plans.is_empty()
            || !self.frame_plans.is_empty()
            || !self.patch_plans.is_empty()
            || !self.splice_plans.is_empty()
            || !self.stream_plans.is_empty()
    }

    /// Returns `true` iff any `ParForkPlan` or `DagSchedulePlan` is attached to this module.
    #[must_use]
    pub const fn has_par_fork_plans(&self) -> bool {
        !self.par_fork_plans.is_empty() || !self.dag_schedules.is_empty()
    }

    /// Returns the canonical [`IntrinsicId`] attached to `func`, if any.
    #[must_use]
    pub fn intrinsic_of(&self, func: FuncId) -> Option<IntrinsicId> {
        self.intrinsics
            .iter()
            .find(|t| t.func == func)
            .map(|t| t.id)
    }

    /// Returns `true` iff `func` is tagged `@cryptosafe`.
    #[must_use]
    pub fn is_cryptosafe_func(&self, func: FuncId) -> bool {
        self.cryptosafe_funcs.contains(&func)
    }
    /// Returns `true` iff `func` is tagged `@memoized`.
    #[must_use]
    pub fn is_memoized_func(&self, func: FuncId) -> bool {
        self.memoized_funcs.contains(&func)
    }

    /// Returns the attached [`crate::ZirLinalgTag`] for `func`, if any.
    #[must_use]
    pub fn linalg_tag_of(&self, func: FuncId) -> Option<&crate::ZirLinalgTag> {
        self.linalg_tags.iter().find(|t| t.func == func)
    }

    /// Returns `true` iff any attached AD / symbolic site is still pending Layer-4 lowering.
    #[must_use]
    pub fn has_pending_ad_sites(&self) -> bool {
        self.ad_sites.iter().any(|s| !s.lowered)
    }
}

impl crate::builder::ModuleBuilder {
    /// Resumes appending regions, nodes, and values onto an existing `module`
    /// (duplicate tracking for newly attached keypaths/remaps starts empty).
    #[must_use]
    pub fn from_existing(module: ZirModule) -> Self {
        let mut b = Self::new();
        *b.module_mut() = module;
        b
    }

    /// Marks top-level function `func` as `@memoized` for content-addressed `MemoArena` lowering.
    pub fn record_memoized(&mut self, func: FuncId) {
        let funcs = &mut self.module_mut().memoized_funcs;
        if !funcs.contains(&func) {
            funcs.push(func);
        }
    }
}

pub(crate) use crate::ir_const::remap_func_id_list;

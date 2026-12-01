//! Static thread-escape and share-point analysis for RC specialization
//! (`design/05-compilation-and-runtime/01-zir-and-memory.md` §2.5).
//!
//! Classifies every [`ValueId`] in a [`ZirModule`] onto the two-point monotone
//! lattice `ShareMode::{Local, MaybeShared}`, specializing Perceus reference
//! counting into [`RcKind::None`] (unboxed scalars), [`RcKind::NonAtomic`]
//! (thread-local heap objects), or [`RcKind::Atomic`] (objects escaping across
//! parallel tasks, shared closures, shared containers, or inter-thread ports).
//!
//! Analysis runs in `O(V + E)` time using bottom-up call-graph SCCs
//! (`zed_ds::tarjan_scc`) and a monotone CSR worklist with zero arbitrary
//! iteration caps. [`verify_share_plan`] independently checks every soundness
//! invariant, promotion boundary, function summary, and BLAKE3 digest.

use std::collections::BTreeSet;

use zed_ds::DenseMap;
use zed_hash::{Digest, Domain, Hasher};

use crate::facts::ValueRepr;
use crate::ir::{FuncId, NodeId, RegionId, ValueId, ZirModule};

pub use crate::share_analyze::analyze_share;
pub use crate::share_error::ShareError;
pub use crate::share_verify::verify_share_plan;

/// Two-point monotone share-mode lattice (`Local < MaybeShared`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ShareMode {
    /// Proven strictly thread-local: never observed concurrently across threads.
    #[default]
    Local,
    /// May cross a parallel task, shared closure, shared container, or channel boundary.
    MaybeShared,
}

impl ShareMode {
    /// Monotone least upper bound (`Local < MaybeShared`).
    #[inline]
    #[must_use]
    pub const fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Local, Self::Local) => Self::Local,
            _ => Self::MaybeShared,
        }
    }

    /// Returns `true` when this mode is [`ShareMode::Local`].
    #[inline]
    #[must_use]
    pub const fn is_local(self) -> bool {
        matches!(self, Self::Local)
    }

    /// Returns `true` when this mode is [`ShareMode::MaybeShared`].
    #[inline]
    #[must_use]
    pub const fn is_shared(self) -> bool {
        matches!(self, Self::MaybeShared)
    }

    #[inline]
    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::Local => 0,
            Self::MaybeShared => 1,
        }
    }
}

/// Concrete reference-count instruction specialization derived from `(ValueRepr, ShareMode)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RcKind {
    /// Unboxed scalar (`ValueRepr::UnboxedScalar`): zero RC traffic.
    None,
    /// Thread-local heap/mixed object: plain non-atomic `rc += 1` / `rc -= 1`.
    NonAtomic,
    /// Shared heap/mixed object: atomic `Relaxed` inc / `AcqRel` dec (`fetch_sub(1, AcqRel) == 1`).
    Atomic,
}

impl RcKind {
    /// Derives the concrete [`RcKind`] from static value representation and share mode.
    #[inline]
    #[must_use]
    pub const fn from_repr_and_mode(repr: ValueRepr, mode: ShareMode) -> Self {
        match (repr, mode) {
            (ValueRepr::UnboxedScalar, _) => Self::None,
            (ValueRepr::HeapRc | ValueRepr::Mixed, ShareMode::Local) => Self::NonAtomic,
            (ValueRepr::HeapRc | ValueRepr::Mixed, ShareMode::MaybeShared) => Self::Atomic,
        }
    }
}

/// Explicit parallel task, fork, and channel boundaries seeding share analysis.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShareRoots {
    /// Regions executing as parallel tasks or heartbeat-stealable continuations.
    pub parallel_regions: BTreeSet<RegionId>,
    /// Nodes representing parallel fork/spawn/parallel-operator boundaries.
    pub parallel_nodes: BTreeSet<NodeId>,
    /// Top-level functions invoked as parallel worker entrypoints.
    pub parallel_funcs: BTreeSet<FuncId>,
    /// Explicitly shared seed values (e.g., broadcast read-only tables).
    pub shared_values: BTreeSet<ValueId>,
    /// When `true`, exported functions may be invoked concurrently by external threads.
    pub exported_may_run_parallel: bool,
    /// When `true`, `PortCall` Push/Sync/Read values cross inter-thread channel boundaries.
    pub ports_share_values: bool,
}

impl Default for ShareRoots {
    fn default() -> Self {
        Self {
            parallel_regions: BTreeSet::new(),
            parallel_nodes: BTreeSet::new(),
            parallel_funcs: BTreeSet::new(),
            shared_values: BTreeSet::new(),
            exported_may_run_parallel: false,
            ports_share_values: true,
        }
    }
}

impl ShareRoots {
    /// Creates default share roots (`ports_share_values = true`, no parallel regions/nodes/funcs).
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Marks `region` as a parallel task / heartbeat-stealable scope.
    #[must_use]
    pub fn with_parallel_region(mut self, region: RegionId) -> Self {
        self.parallel_regions.insert(region);
        self
    }

    /// Marks `node` as a parallel fork/spawn boundary.
    #[must_use]
    pub fn with_parallel_node(mut self, node: NodeId) -> Self {
        self.parallel_nodes.insert(node);
        self
    }

    /// Marks `func` as a parallel worker entrypoint.
    #[must_use]
    pub fn with_parallel_func(mut self, func: FuncId) -> Self {
        self.parallel_funcs.insert(func);
        self
    }

    /// Seeds `value` as externally `MaybeShared`.
    #[must_use]
    pub fn with_shared_value(mut self, value: ValueId) -> Self {
        self.shared_values.insert(value);
        self
    }

    /// Configures whether exported functions may be entered concurrently.
    #[must_use]
    pub const fn with_exported_parallel(mut self, enabled: bool) -> Self {
        self.exported_may_run_parallel = enabled;
        self
    }

    /// Configures whether `PortCall` values cross inter-thread channel boundaries.
    #[must_use]
    pub const fn with_ports_share(mut self, enabled: bool) -> Self {
        self.ports_share_values = enabled;
        self
    }

    /// Validates that every handle referenced in `self` is in bounds for `module`.
    pub fn validate(&self, module: &ZirModule) -> Result<(), ShareError> {
        for &r in &self.parallel_regions {
            if module.regions.get(r).is_none() {
                return Err(ShareError::InvalidRoot {
                    kind: "parallel_region",
                    index: r.0,
                    bound: module.regions.len(),
                });
            }
        }
        for &n in &self.parallel_nodes {
            if module.nodes.get(n).is_none() {
                return Err(ShareError::InvalidRoot {
                    kind: "parallel_node",
                    index: n.0,
                    bound: module.nodes.len(),
                });
            }
        }
        for &f in &self.parallel_funcs {
            if module.funcs.get(f).is_none() {
                return Err(ShareError::InvalidRoot {
                    kind: "parallel_func",
                    index: f.0,
                    bound: module.funcs.len(),
                });
            }
        }
        for &v in &self.shared_values {
            if module.values.get(v).is_none() {
                return Err(ShareError::InvalidRoot {
                    kind: "shared_value",
                    index: v.0,
                    bound: module.values.len(),
                });
            }
        }
        Ok(())
    }
}

/// Classification of a boundary site where a heap/mixed value crosses into a shared scope.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PromoteKind {
    /// Value enters a `parallel_regions` scope via region parameter or outer capture.
    ParallelRegionEntry,
    /// Value enters a `parallel_nodes` fork/spawn boundary as an input operand.
    ParallelNodeInput,
    /// Value is passed as an argument to a parallel entrypoint function call.
    ParallelFuncArg,
    /// Value is captured by a `MaybeShared` closure (`Lambda.inputs` or outer ref).
    SharedLambdaCapture,
    /// Value is pushed or synced across an inter-thread `PortCall` channel boundary.
    PortChannelEscape,
}

impl PromoteKind {
    #[inline]
    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::ParallelRegionEntry => 1,
            Self::ParallelNodeInput => 2,
            Self::ParallelFuncArg => 3,
            Self::SharedLambdaCapture => 4,
            Self::PortChannelEscape => 5,
        }
    }
}

/// Canonical boundary site requiring atomic RC promotion or deferred fork transfer (§2.5).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PromoteSite {
    /// Region where the boundary transfer occurs.
    pub region: RegionId,
    /// Node performing the boundary transfer (`None` for region-result outer capture).
    pub node: Option<NodeId>,
    /// Operand/capture/result slot index (`u32::MAX` for uncaptured outer reference).
    pub slot: u32,
    /// Heap/mixed value crossing into the shared boundary.
    pub value: ValueId,
    /// Boundary category requiring promotion.
    pub kind: PromoteKind,
}

/// Per-function share summary computed in bottom-up call-graph SCC order.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FuncShareSummary {
    /// Share mode of each formal parameter of `func.body`.
    pub param_modes: Vec<ShareMode>,
    /// Share mode of each return result of `func.body`.
    pub result_modes: Vec<ShareMode>,
    /// `true` when this function is a parallel root or reachable from a parallel scope.
    pub may_run_in_parallel: bool,
    /// Bottom-up Tarjan SCC index in the module call graph.
    pub call_scc: u32,
}

/// Summary counters for a [`SharePlan`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ShareStats {
    /// Number of heap/mixed values proven thread-local (`RcKind::NonAtomic`).
    pub local_heap_values: usize,
    /// Number of heap/mixed values requiring atomic RC (`RcKind::Atomic`).
    pub shared_heap_values: usize,
    /// Number of unboxed scalar values (`RcKind::None`).
    pub scalar_values: usize,
    /// Number of boundary promotion sites recorded in `promote_to_atomic`.
    pub promote_sites: usize,
    /// Number of regions executing inside a parallel scope.
    pub parallel_regions: usize,
    /// Number of functions that may execute in parallel.
    pub parallel_funcs: usize,
}

/// Complete static share-analysis plan for a [`ZirModule`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SharePlan {
    /// Dense per-value share classification indexed by [`ValueId`].
    pub value_modes: DenseMap<ValueId, ShareMode>,
    /// Per-function share summaries indexed by [`FuncId`].
    pub func_summaries: DenseMap<FuncId, FuncShareSummary>,
    /// Dense per-region flag (`true` iff the region lies inside a parallel scope).
    pub region_parallel: DenseMap<RegionId, bool>,
    /// Canonical sorted, deduplicated list of boundary sites requiring atomic promotion.
    pub promote_to_atomic: Vec<PromoteSite>,
    /// Deterministic BLAKE3 digest (`Domain::Zir`) committing to the entire plan.
    pub digest: Digest,
}

impl SharePlan {
    /// Returns the inferred [`ShareMode`] of `value` (`ShareMode::Local` if out of bounds).
    #[inline]
    #[must_use]
    pub fn value_mode(&self, value: ValueId) -> ShareMode {
        self.value_modes
            .get(value)
            .copied()
            .unwrap_or(ShareMode::Local)
    }

    /// Returns the concrete [`RcKind`] specialization for `value` in `module`.
    #[inline]
    #[must_use]
    pub fn rc_kind(&self, module: &ZirModule, value: ValueId) -> RcKind {
        let repr = module
            .edge_fact(value)
            .map_or(ValueRepr::Mixed, |f| f.value_repr());
        RcKind::from_repr_and_mode(repr, self.value_mode(value))
    }

    /// Returns the published [`FuncShareSummary`] for `func`.
    #[inline]
    #[must_use]
    pub fn func_summary(&self, func: FuncId) -> Option<&FuncShareSummary> {
        self.func_summaries.get(func)
    }

    /// Returns `true` when `region` executes inside a parallel scope.
    #[inline]
    #[must_use]
    pub fn is_region_parallel(&self, region: RegionId) -> bool {
        self.region_parallel.get(region).copied().unwrap_or(false)
    }

    /// Returns all [`PromoteSite`] records attached to `node`.
    #[must_use]
    pub fn promote_sites_for_node(&self, node: NodeId) -> Vec<PromoteSite> {
        self.promote_to_atomic
            .iter()
            .copied()
            .filter(|s| s.node == Some(node))
            .collect()
    }

    /// Computes summary statistics across `module` under this plan.
    #[must_use]
    pub fn stats(&self, module: &ZirModule) -> ShareStats {
        let mut st = ShareStats {
            promote_sites: self.promote_to_atomic.len(),
            parallel_regions: self.region_parallel.iter().filter(|&(_, &p)| p).count(),
            parallel_funcs: self
                .func_summaries
                .iter()
                .filter(|(_, s)| s.may_run_in_parallel)
                .count(),
            ..ShareStats::default()
        };
        for (vid, _) in module.values.iter_enumerated() {
            match self.rc_kind(module, vid) {
                RcKind::None => st.scalar_values += 1,
                RcKind::NonAtomic => st.local_heap_values += 1,
                RcKind::Atomic => st.shared_heap_values += 1,
            }
        }
        st
    }

    /// Computes the deterministic framed BLAKE3 digest over all plan tables.
    #[must_use]
    pub fn compute_digest(&self) -> Digest {
        let mut h = Hasher::new(Domain::Zir);
        h.write_tag(0x5A);
        h.write_u64(u64::try_from(self.value_modes.len()).unwrap_or(u64::MAX));
        for (vid, &mode) in self.value_modes.iter() {
            h.write_u32(vid.0);
            h.write_tag(mode.tag());
        }
        h.write_u64(u64::try_from(self.func_summaries.len()).unwrap_or(u64::MAX));
        for (fid, sum) in self.func_summaries.iter() {
            h.write_u32(fid.0);
            h.write_u32(sum.call_scc);
            h.write_tag(u8::from(sum.may_run_in_parallel));
            h.write_u64(u64::try_from(sum.param_modes.len()).unwrap_or(u64::MAX));
            for &m in &sum.param_modes {
                h.write_tag(m.tag());
            }
            h.write_u64(u64::try_from(sum.result_modes.len()).unwrap_or(u64::MAX));
            for &m in &sum.result_modes {
                h.write_tag(m.tag());
            }
        }
        h.write_u64(u64::try_from(self.region_parallel.len()).unwrap_or(u64::MAX));
        for (rid, &par) in self.region_parallel.iter() {
            h.write_u32(rid.0);
            h.write_tag(u8::from(par));
        }
        h.write_u64(u64::try_from(self.promote_to_atomic.len()).unwrap_or(u64::MAX));
        for site in &self.promote_to_atomic {
            h.write_u32(site.region.0);
            match site.node {
                Some(n) => {
                    h.write_tag(1);
                    h.write_u32(n.0);
                }
                None => h.write_tag(0),
            }
            h.write_u32(site.slot);
            h.write_u32(site.value.0);
            h.write_tag(site.kind.tag());
        }
        h.finish()
    }
}

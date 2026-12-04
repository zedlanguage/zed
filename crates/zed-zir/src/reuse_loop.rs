//! Whole-loop and recursive Perceus reuse planning, Value-Hole Tail Recursion
//! Modulo Constructor (TRMC), and Frame Callables (`REFCOUNT_FRAME`) escape
//! specialization (`design/05-compilation-and-runtime/01-zir-and-memory.md`
//! §2.4, §2.4.1–§2.4.3).
//!
//! All analyses run iteratively in `O(V + E)` time over flat-arena RVSDG
//! [`ZirModule`] graphs with zero recursion on untrusted inputs and zero
//! arbitrary fixpoint iteration caps. [`verify_reuse_loop_plan`] independently
//! re-derives every safety invariant (exact RC balance, non-forged
//! `AliasClass::Unique`, non-escaping `FrameCallable` closures, TRMC hole
//! linearity/drop-safety, and α-invariant BLAKE3 digest).

use std::fmt;

use zed_hash::Digest;
use zed_intern::Interner;

use crate::ir::{FuncId, NodeId, RegionId, ValueId, ZirModule};
use crate::rc_insert::{ModuleRcPlan, plan_module_rc};
use crate::rc_liveness::analyze_liveness;
use crate::rc_reuse::{ReuseLayout, ReuseSizeClass, infer_value_layouts};
use crate::rc_verify::verify_rc_balance;
use crate::validate::validate_module;

#[path = "reuse_loop_clone.rs"]
mod clone;
#[path = "reuse_loop_codec.rs"]
mod codec;
#[path = "reuse_loop_emit.rs"]
mod emit;
#[path = "reuse_loop_error.rs"]
mod error;
#[path = "reuse_loop_escape.rs"]
mod escape;
#[path = "reuse_loop_eval.rs"]
mod eval;
#[path = "reuse_loop_pair.rs"]
mod pair;
#[path = "reuse_loop_pair_wire.rs"]
mod pair_wire;
#[path = "reuse_loop_trmc.rs"]
mod trmc;
#[path = "reuse_loop_trmc_emit.rs"]
mod trmc_emit;
#[path = "reuse_loop_trmc_purity.rs"]
mod trmc_purity;
#[path = "reuse_loop_verify.rs"]
mod verify;

pub use crate::prim_meta::prim_is_non_retaining_read;
pub use codec::{
    REUSE_LOOP_CODEC_MAGIC, REUSE_LOOP_CODEC_VERSION, REUSE_LOOP_HASH_TAG,
    compute_reuse_loop_digest, decode_reuse_loop_plan, encode_reuse_loop_plan,
};
pub use error::ReuseLoopError;
pub use escape::{FrameCallableAnalysis, analyze_frame_callables};
pub use eval::{
    ValueHoleEvalResult, ValueHoleEvalStats, ValueHoleNode, ValueHoleOp, ValueHoleProgram,
    eval_trmc_reference, eval_trmc_value_hole, eval_trmc_value_hole_in_place,
};
pub use trmc::{detect_trmc_candidates, lower_trmc_module};
pub use verify::verify_reuse_loop_plan;

/// Sentinel reference-count header value for stack-allocated non-escaping
/// closures (`design/05-01 §2.4.3(2)`).
///
/// Uses `-1` (`u64::MAX` in unsigned header representation) so the low 63 count
/// bits are all ones (never aliasing `RC_ATOMIC_BIT | 0` double-free state).
/// Runtime `Dup` and `Drop` treat `REFCOUNT_FRAME` as no-ops, and `TryReuse`
/// evaluates `rc == 1` as `false` without altering the closure ABI.
pub const REFCOUNT_FRAME: isize = -1;

/// Maximum number of function parameters tracked in the 64-bit
/// `nonescaping_fn_params` interface bitmask (`0..64`; indices `>= 64` are
/// conservatively treated as escaping).
pub const MAX_NONESCAPING_PARAM_BITS: usize = 64;

/// Structural scope in which a Perceus reuse pair fires.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ReuseScope {
    /// Reuse inside an acyclic function or branch region.
    AcyclicRegion,
    /// Whole-loop reuse inside a `ThetaBody` region (carried across iterations).
    ThetaLoop,
    /// Reuse inside a self- or mutually-recursive function SCC.
    RecursiveFunc,
}

impl ReuseScope {
    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::AcyclicRegion => 1,
            Self::ThetaLoop => 2,
            Self::RecursiveFunc => 3,
        }
    }

    pub(crate) const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::AcyclicRegion),
            2 => Some(Self::ThetaLoop),
            3 => Some(Self::RecursiveFunc),
            _ => None,
        }
    }
}

/// Dispatch specialization for a paired Perceus reuse site.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ReuseDispatchKind {
    /// Runtime `if rc == 1 { overwrite } else { drop + alloc }` check.
    DynamicCheckRcOne,
    /// Runtime `rc == 1` branch elided: statically proved `AliasClass::Unique`
    /// across all callers and loop iterations (unconditional in-place write).
    StaticUnconditionalInPlace,
}

impl ReuseDispatchKind {
    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::DynamicCheckRcOne => 1,
            Self::StaticUnconditionalInPlace => 2,
        }
    }

    pub(crate) const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::DynamicCheckRcOne),
            2 => Some(Self::StaticUnconditionalInPlace),
            _ => None,
        }
    }
}

/// Planned Perceus reuse specialization for one `(from -> target_node)` pair.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ReuseSitePlan {
    /// Owning region where the reuse executes.
    pub region: RegionId,
    /// Dying owned value whose backing slot is reused.
    pub from: ValueId,
    /// Layout-compatible allocation node reusing `from`.
    pub target_node: NodeId,
    /// Static heap layout of `from`.
    pub from_layout: ReuseLayout,
    /// Static heap layout of `target_node`.
    pub target_layout: ReuseLayout,
    /// Shared runtime allocation size class (`from_layout.size_class()`).
    pub size_class: ReuseSizeClass,
    /// Enclosing structural scope (`AcyclicRegion`, `ThetaLoop`, `RecursiveFunc`).
    pub scope: ReuseScope,
    /// Dynamic `rc == 1` check vs static unconditional in-place overwrite.
    pub dispatch: ReuseDispatchKind,
    /// `true` when paired with a §2.4.2 `DismantleTake` / `DropResidual` shell.
    pub composes_with_dismantle: bool,
    /// `true` when `region` contains §2.4.1 outcome-restituted calls guarded from reuse.
    pub respects_restitution: bool,
}

/// Low-level TRMC cell initialization / linking operations (`design/05-01 §2.4.3(1)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TrmcHoleOp {
    /// Native codegen: allocates a zero-initialized constructor cell (`null` hole slot is RC-drop no-op).
    BoxAllocZeroed,
    /// Native codegen: writes the next constructor cell or terminal base value into the threaded hole slot.
    WriteHoleSlot,
    /// Pure-SSA ZIR lowering: captures sibling constructor fields into a Phase-1 `ArrayPush` frame stack.
    FrameStackCapture,
    /// Pure-SSA ZIR lowering: reconstructs constructor cells bottom-up in a drop-safe Phase-2 `Theta`.
    ReverseReconstruct,
}

impl TrmcHoleOp {
    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::BoxAllocZeroed => 1,
            Self::WriteHoleSlot => 2,
            Self::FrameStackCapture => 3,
            Self::ReverseReconstruct => 4,
        }
    }

    pub(crate) const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::BoxAllocZeroed),
            2 => Some(Self::WriteHoleSlot),
            3 => Some(Self::FrameStackCapture),
            4 => Some(Self::ReverseReconstruct),
            _ => None,
        }
    }
}

/// Detected self-recursive constructor-tail candidate eligible for Value-Hole TRMC.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TrmcCandidate {
    /// Self-recursive top-level function eligible for Value-Hole TRMC.
    pub func: FuncId,
    /// Dispatch `Gamma` node separating base and recursive arms.
    pub gamma_node: NodeId,
    /// Branch index inside `gamma_node` holding the constructor-tail recursion.
    pub recursive_branch_index: u32,
    /// Self-call `Apply { target: Direct(func) }` inside the recursive branch.
    pub recursive_call_node: NodeId,
    /// Enclosing constructor node (`TupleMake` / `ArrayMake` / `AtomWrap`).
    pub constructor_node: NodeId,
    /// Allocation layout of the constructor cell.
    pub constructor_layout: ReuseLayout,
    /// Zero-based operand slot receiving the recursive call result (the value hole).
    pub hole_field_index: u32,
}

/// Verified metadata for a function lowered via Value-Hole TRMC into an
/// `O(1)`-stack RVSDG `Theta` loop.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TrmcLoweredFunc {
    /// Function rewritten from self-recursion into a `Theta` value-hole loop.
    pub func: FuncId,
    /// Synthesized `Theta` loop node in `func.body`.
    pub theta_node: NodeId,
    /// Constructor cell layout allocated per iteration.
    pub constructor_layout: ReuseLayout,
    /// Zero-based hole field index filled linearly along the loop.
    pub hole_field_index: u32,
    /// Zero-initialization op for partially populated constructor cells.
    pub zero_init_op: TrmcHoleOp,
    /// Hole-linking op writing each successor or base value into the hole.
    pub write_hole_op: TrmcHoleOp,
    /// Proved `true` iff early abort / failure drops partial cells with zero leaks.
    pub abort_drop_safe: bool,
}

/// Allocation strategy for one `NodeKind::Lambda` closure site (§2.4.3(2)).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ClosureAllocMode {
    /// Heap-allocated closure with standard reference-counted header.
    HeapRc,
    /// Stack-allocated frame callable with `REFCOUNT_FRAME = -1` (`u64::MAX`) header.
    FrameCallable,
}

impl ClosureAllocMode {
    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::HeapRc => 1,
            Self::FrameCallable => 2,
        }
    }

    pub(crate) const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::HeapRc),
            2 => Some(Self::FrameCallable),
            _ => None,
        }
    }
}

/// Closure allocation classification for one `NodeKind::Lambda` node.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FrameCallableSite {
    /// Owning region of the `Lambda` node.
    pub region: RegionId,
    /// The `NodeKind::Lambda` node being classified.
    pub lambda_node: NodeId,
    /// Output [`ValueId`] produced by `lambda_node`.
    pub lambda_value: ValueId,
    /// Selected allocation mode (`FrameCallable` vs `HeapRc`).
    pub alloc_mode: ClosureAllocMode,
    /// `Some(REFCOUNT_FRAME)` for `FrameCallable`, `None` for `HeapRc`.
    pub refcount_sentinel: Option<isize>,
}

/// Published 64-bit non-escaping parameter summary for one top-level function.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FuncEscapeSummary {
    /// Top-level function identifier.
    pub func: FuncId,
    /// Total formal parameters of `func`.
    pub param_count: u32,
    /// Bit `i` (`0 <= i < 64`) is `1` iff parameter `i` never escapes `func`.
    /// Parameter indices `>= 64` are conservatively treated as escaping.
    pub nonescaping_fn_params: u64,
}

impl FuncEscapeSummary {
    /// Returns `true` iff parameter `index` is statically proved non-escaping.
    #[inline]
    #[must_use]
    pub const fn param_is_nonescaping(self, index: usize) -> bool {
        index < MAX_NONESCAPING_PARAM_BITS
            && index < (self.param_count as usize)
            && ((self.nonescaping_fn_params >> index) & 1) != 0
    }
}

/// Deterministic summary counts for a [`ReuseLoopPlan`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct ReuseLoopStats {
    /// Total paired reuse sites across the module.
    pub total_reuse_sites: usize,
    /// Reuse sites inside `Theta` loop bodies.
    pub theta_loop_reuses: usize,
    /// Reuse sites inside self- or mutually-recursive functions.
    pub recursive_func_reuses: usize,
    /// Reuse sites with elided `rc == 1` branch (`StaticUnconditionalInPlace`).
    pub static_unique_reuses: usize,
    /// Reuse sites retaining dynamic `rc == 1` check (`DynamicCheckRcOne`).
    pub dynamic_rc_reuses: usize,
    /// Reuse sites composing with §2.4.2 residual-shell dismantling.
    pub dismantle_composed_reuses: usize,
    /// Functions lowered via Value-Hole TRMC into `O(1)`-stack `Theta` loops.
    pub trmc_lowered_funcs: usize,
    /// Closures specialized to stack-allocated `FrameCallable` (`REFCOUNT_FRAME`).
    pub frame_callable_closures: usize,
    /// Closures retained as heap-allocated `HeapRc`.
    pub heap_rc_closures: usize,
}

/// Complete whole-loop reuse, TRMC, and Frame Callables plan for a [`ZirModule`].
///
/// Compact and 100% losslessly serializable via [`encode_reuse_loop_plan`] /
/// [`decode_reuse_loop_plan`], paired with a scrubbed [`ModuleRcPlan`] verified
/// by [`verify_reuse_loop_plan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReuseLoopPlan {
    /// Ordered Perceus reuse specialization sites across all regions.
    pub reuse_sites: Vec<ReuseSitePlan>,
    /// Verified Value-Hole TRMC functions present in the module.
    pub trmc_funcs: Vec<TrmcLoweredFunc>,
    /// Per-function 64-bit `nonescaping_fn_params` interface bitmasks.
    pub func_escapes: Vec<FuncEscapeSummary>,
    /// Per-`Lambda` closure allocation classifications (`FrameCallable` vs `HeapRc`).
    pub closure_sites: Vec<FrameCallableSite>,
    /// Aggregate summary counts matching the vectors above.
    pub stats: ReuseLoopStats,
    /// Framed `Domain::Zir` α-invariant BLAKE3-256 digest of this plan.
    pub digest: Digest,
}

impl ReuseLoopPlan {
    /// Looks up the published 64-bit `nonescaping_fn_params` bitmask for `func`.
    #[must_use]
    pub fn nonescaping_mask(&self, func: FuncId) -> u64 {
        self.func_escapes
            .iter()
            .find(|s| s.func == func)
            .map_or(0, |s| s.nonescaping_fn_params)
    }

    /// Looks up the [`ClosureAllocMode`] selected for `lambda_node`.
    #[must_use]
    pub fn closure_mode(&self, lambda_node: NodeId) -> Option<ClosureAllocMode> {
        self.closure_sites
            .iter()
            .find(|s| s.lambda_node == lambda_node)
            .map(|s| s.alloc_mode)
    }
}

/// Computes a verified whole-loop reuse, TRMC-metadata, and Frame Callables plan
/// alongside its scrubbed [`ModuleRcPlan`] for `module` in `O(V + E)` iterative time.
pub fn plan_reuse_loop(
    module: &ZirModule,
    interner: &Interner,
) -> Result<(ReuseLoopPlan, ModuleRcPlan), ReuseLoopError> {
    plan_reuse_loop_with_trmc(module, Vec::new(), interner)
}

/// Computes a verified [`ReuseLoopPlan`] and scrubbed [`ModuleRcPlan`] for `module`,
/// attaching pre-lowered [`TrmcLoweredFunc`] witnesses produced by [`lower_trmc_module`].
pub fn plan_reuse_loop_with_trmc(
    module: &ZirModule,
    trmc_funcs: Vec<TrmcLoweredFunc>,
    interner: &Interner,
) -> Result<(ReuseLoopPlan, ModuleRcPlan), ReuseLoopError> {
    validate_module(module)?;
    let liveness = analyze_liveness(module)?;
    let layouts = infer_value_layouts(module, &liveness);
    let mut rc_plan = plan_module_rc(module)?;
    let (func_escapes, closure_sites) =
        escape::analyze_frame_callables_with_liveness(module, &liveness)?;
    pair::scrub_frame_callable_reuses(&mut rc_plan, &closure_sites);
    verify_rc_balance(module, &rc_plan)?;

    let reuse_sites = pair::classify_reuse_sites(module, &rc_plan, &layouts, &closure_sites);
    let stats = compute_stats(&reuse_sites, &trmc_funcs, &closure_sites);
    let mut plan = ReuseLoopPlan {
        reuse_sites,
        trmc_funcs,
        func_escapes,
        closure_sites,
        stats,
        digest: Digest::ZERO,
    };
    plan.digest = compute_reuse_loop_digest(&plan, module, interner)?;
    verify_reuse_loop_plan(module, &rc_plan, &plan, interner)?;
    Ok((plan, rc_plan))
}

pub(crate) fn compute_stats(
    reuse_sites: &[ReuseSitePlan],
    trmc_funcs: &[TrmcLoweredFunc],
    closure_sites: &[FrameCallableSite],
) -> ReuseLoopStats {
    let mut stats = ReuseLoopStats {
        total_reuse_sites: reuse_sites.len(),
        trmc_lowered_funcs: trmc_funcs.len(),
        ..ReuseLoopStats::default()
    };
    for site in reuse_sites {
        match site.scope {
            ReuseScope::ThetaLoop => stats.theta_loop_reuses += 1,
            ReuseScope::RecursiveFunc => stats.recursive_func_reuses += 1,
            ReuseScope::AcyclicRegion => {}
        }
        match site.dispatch {
            ReuseDispatchKind::StaticUnconditionalInPlace => stats.static_unique_reuses += 1,
            ReuseDispatchKind::DynamicCheckRcOne => stats.dynamic_rc_reuses += 1,
        }
        if site.composes_with_dismantle {
            stats.dismantle_composed_reuses += 1;
        }
    }
    for cs in closure_sites {
        match cs.alloc_mode {
            ClosureAllocMode::FrameCallable => stats.frame_callable_closures += 1,
            ClosureAllocMode::HeapRc => stats.heap_rc_closures += 1,
        }
    }
    stats
}

pub(crate) const fn layout_arity(layout: ReuseLayout) -> u32 {
    match layout {
        ReuseLayout::Tuple(n) | ReuseLayout::Array(n) | ReuseLayout::Closure(n) => n,
        ReuseLayout::AtomPayload => 1,
        ReuseLayout::Range => 2,
    }
}

/// Formats a compact human-readable summary of [`ReuseLoopStats`].
impl fmt::Display for ReuseLoopStats {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "reuses={} (theta={}, rec={}, static_unique={}, dynamic={}, dismantle={}), trmc={}, frame_callables={}, heap_closures={}",
            self.total_reuse_sites,
            self.theta_loop_reuses,
            self.recursive_func_reuses,
            self.static_unique_reuses,
            self.dynamic_rc_reuses,
            self.dismantle_composed_reuses,
            self.trmc_lowered_funcs,
            self.frame_callable_closures,
            self.heap_rc_closures,
        )
    }
}

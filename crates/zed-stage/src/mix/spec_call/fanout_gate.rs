//! Per-callee specialization fan-out budget and post-fold profitability gate
//! for direct memoized partial evaluation (`mix`).
//!
//! Prevents code-size bloat and I-cache thrashing when a large callee is called
//! across many distinct constant arguments that fold few IR nodes, while always
//! preserving high-value specializations (small callees, explicit `S0` static
//! seeds, closure/refined/const-map arguments, constant-folded bodies, `>= 25%`
//! IR shrinkage, or eliminated branches/loops/calls/allocations).

#![forbid(unsafe_code)]

use crate::memo::MixL1Key;
use zed_ds::Id;
use zed_hash::FastHashSet;
use zed_span::Span;
use zed_zir::{EdgeFact, FuncId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};

use crate::bta::BtaSeeds;
use crate::spec::SpecArg;

/// Active recursive specialization frame on [`MixEngine::active_specs`].
#[derive(Clone, Debug)]
pub(crate) struct ActiveSpecFrame {
    pub(crate) callee: FuncId,
    pub(crate) l1_key: MixL1Key,
    pub(crate) args: Vec<SpecArg>,
    pub(crate) surviving_params: Vec<usize>,
    pub(crate) emitted_fid: FuncId,
}

/// Deferred completion frame popped after a specialized callee body finishes.
pub(crate) struct SpecFuncFinish {
    pub(crate) caller_region: RegionId,
    pub(crate) callee_old_fid: FuncId,
    pub(crate) emitted_fid: FuncId,
    pub(crate) emitted_body: RegionId,
    pub(crate) l1_key: MixL1Key,
    pub(crate) surviving_params: Vec<usize>,
    pub(crate) old_ins: Vec<ValueId>,
    pub(crate) old_outs: Vec<ValueId>,
    pub(crate) out_facts: Vec<EdgeFact>,
    pub(crate) span: Span,
    pub(crate) scope_mark: usize,
    pub(crate) static_mask: u64,
    pub(crate) always_allowed: bool,
}

/// Minimum total IR nodes (when a callee has no `Theta` loop) required before
/// the low-yield specialization fan-out cap applies.
pub(crate) const LARGE_CALLEE_MIN_NODES: usize = 12;

/// Maximum number of low-yield specialized clones permitted per large callee
/// before falling back to the unspecialized base function.
pub(crate) const MAX_LOW_YIELD_CLONES: usize = 2;

/// Structural size and control/allocation counts of a function body region tree.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct BodyMetrics {
    pub(crate) nodes: usize,
    pub(crate) gammas: usize,
    pub(crate) thetas: usize,
    pub(crate) else_handles: usize,
    pub(crate) applies: usize,
    pub(crate) allocs: usize,
}

impl BodyMetrics {
    /// Returns `true` when this callee is large enough (or contains a `Theta`
    /// loop) that duplicate low-yield clones risk `.text` bloat.
    #[must_use]
    pub(crate) const fn is_large_callee(self) -> bool {
        self.nodes >= LARGE_CALLEE_MIN_NODES || self.thetas > 0
    }
}

/// Returns `true` when `op` allocates a heap collection, string, or slice.
#[must_use]
const fn is_alloc_prim(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::TupleMake
            | PrimOp::ArrayMake
            | PrimOp::ArraySlice
            | PrimOp::ArrayPush
            | PrimOp::ArraySet
            | PrimOp::ArrayConcat
            | PrimOp::RecordMake
            | PrimOp::MapMake
            | PrimOp::MapSet
            | PrimOp::SetMake
            | PrimOp::SetInsert
            | PrimOp::BytesMake
            | PrimOp::BytesSlice
            | PrimOp::BytesConcat
            | PrimOp::RangeMake { .. }
            | PrimOp::RangeMakeOpen
            | PrimOp::RangeSlice
            | PrimOp::StrFromCodepoint
            | PrimOp::StrSlice
            | PrimOp::StrFromBytes
    )
}

/// Iteratively measures total IR nodes, control-flow constructs, calls, and
/// heap allocations reachable from `root` in `O(V + E)` time.
#[must_use]
pub(crate) fn measure_body(module: &ZirModule, root: RegionId) -> BodyMetrics {
    let mut m = BodyMetrics::default();
    let mut work = vec![root];
    while let Some(rid) = work.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            m.nodes += 1;
            match node.kind {
                NodeKind::Gamma { branches } => {
                    m.gammas += 1;
                    work.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                }
                NodeKind::ParBool { branches, .. } | NodeKind::ParFork { branches, .. } => {
                    m.gammas += 1;
                    work.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                }
                NodeKind::DagSchedule { .. } => m.applies += 1,
                NodeKind::Theta { body } => {
                    m.thetas += 1;
                    work.push(body);
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    m.else_handles += 1;
                    work.push(body);
                    for arm in module.else_arms(arms).unwrap_or(&[]) {
                        work.push(arm.handler);
                    }
                    if let Some(def) = default_arm {
                        work.push(def);
                    }
                }
                NodeKind::Lambda { body, .. } => work.push(body),
                NodeKind::Apply { .. } => m.applies += 1,
                NodeKind::Prim(op) if is_alloc_prim(op) => m.allocs += 1,
                _ => {}
            }
        }
    }
    m
}

/// Computes a compact deterministic fingerprint of which parameter positions
/// carry non-dynamic specialization arguments.
#[must_use]
pub(crate) fn static_param_mask(args: &[SpecArg]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for (idx, arg) in args.iter().enumerate() {
        let bit = u64::from(!arg.is_dynamic());
        h ^= (idx as u64).wrapping_mul(2).wrapping_add(bit);
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    h
}

/// Returns `true` when a specialized body achieved a genuine simplification:
/// folded to a compile-time constant, shrank total IR nodes by `>= 25%`, or
/// eliminated at least one branch, loop, handler, call, or heap allocation.
#[must_use]
pub(crate) const fn is_profitable_spec(
    src: BodyMetrics,
    emitted: BodyMetrics,
    folded_const: bool,
) -> bool {
    if folded_const {
        return true;
    }
    let shrunk_25pct = emitted.nodes.saturating_mul(4) <= src.nodes.saturating_mul(3);
    let eliminated_gamma = emitted.gammas < src.gammas && emitted.thetas == 0;
    let eliminated_ctrl_or_alloc = emitted.nodes <= src.nodes
        && (eliminated_gamma
            || emitted.thetas < src.thetas
            || emitted.else_handles < src.else_handles
            || emitted.applies < src.applies
            || emitted.allocs < src.allocs);
    shrunk_25pct || eliminated_ctrl_or_alloc
}

/// Returns `true` when a specialization call site is unconditionally exempt
/// from the low-yield fan-out cap (small callee, explicit `S0` static param
/// seed, closure/refined static arg, or compile-time constant map arg).
#[must_use]
pub(crate) fn is_always_allowed_spec(
    callee: FuncId,
    src_metrics: BodyMetrics,
    args: &[SpecArg],
    seeds: &BtaSeeds,
    has_const_map_arg: bool,
) -> bool {
    if !src_metrics.is_large_callee() || has_const_map_arg {
        return true;
    }
    for (idx, arg) in args.iter().enumerate() {
        if matches!(arg, SpecArg::Closure(_) | SpecArg::Refined(_)) {
            return true;
        }
        if !arg.is_dynamic()
            && let Ok(slot) = u32::try_from(idx)
            && seeds.static_params.contains_key(&(callee, slot))
        {
            return true;
        }
    }
    false
}

/// Per-module specialization fan-out tracker owned by [`super::MixEngine`].
pub(crate) struct SpecFanoutGate {
    src_metrics: Vec<Option<BodyMetrics>>,
    low_yield_clones: Vec<usize>,
    low_yield_masks: FastHashSet<(FuncId, u64)>,
}

impl SpecFanoutGate {
    /// Creates an empty fan-out tracker sized for `func_count` source functions.
    #[must_use]
    pub(crate) fn new(func_count: usize) -> Self {
        Self {
            src_metrics: vec![None; func_count],
            low_yield_clones: vec![0; func_count],
            low_yield_masks: FastHashSet::default(),
        }
    }

    /// Lazily measures and caches [`BodyMetrics`] for source function `callee`.
    pub(crate) fn source_metrics(&mut self, src: &ZirModule, callee: FuncId) -> BodyMetrics {
        let idx = callee.index();
        if let Some(Some(cached)) = self.src_metrics.get(idx) {
            return *cached;
        }
        let metrics = src
            .funcs
            .get(callee)
            .map_or_else(BodyMetrics::default, |f| measure_body(src, f.body));
        if let Some(slot) = self.src_metrics.get_mut(idx) {
            *slot = Some(metrics);
        }
        metrics
    }

    /// Returns `true` when `callee` has already exhausted its low-yield clone
    /// budget for this static-parameter mask and should fall back in `O(1)`.
    #[must_use]
    pub(crate) fn should_skip_prespawn(
        &self,
        callee: FuncId,
        static_mask: u64,
        always_allowed: bool,
    ) -> bool {
        if always_allowed {
            return false;
        }
        let low = self
            .low_yield_clones
            .get(callee.index())
            .copied()
            .unwrap_or(0);
        low >= MAX_LOW_YIELD_CLONES && self.low_yield_masks.contains(&(callee, static_mask))
    }

    /// Evaluates a finished specialized body against its source metrics.
    /// Returns `true` to keep the specialized clone, or `false` to reject it
    /// and fall back to the unspecialized base callee.
    pub(crate) fn decide_post_fold(
        &mut self,
        src: &ZirModule,
        dst: &ZirModule,
        callee: FuncId,
        emitted_body: RegionId,
        gate_info: (u64, bool),
        folded_const: bool,
    ) -> bool {
        let (static_mask, always_allowed) = gate_info;
        if always_allowed || folded_const {
            return true;
        }
        let src_m = self.source_metrics(src, callee);
        let dst_m = measure_body(dst, emitted_body);
        if is_profitable_spec(src_m, dst_m, false) {
            return true;
        }
        self.low_yield_masks.insert((callee, static_mask));
        let idx = callee.index();
        if dst_m.nodes > src_m.nodes.saturating_mul(4) {
            if let Some(slot) = self.low_yield_clones.get_mut(idx) {
                *slot = MAX_LOW_YIELD_CLONES;
            }
            return false;
        }
        let low = self.low_yield_clones.get(idx).copied().unwrap_or(0);
        if low >= MAX_LOW_YIELD_CLONES {
            return false;
        }
        if let Some(slot) = self.low_yield_clones.get_mut(idx) {
            *slot = low + 1;
        }
        true
    }
}

#[cfg(test)]
#[path = "fanout_gate_tests.rs"]
mod tests;

//! Pass 3 — automatic batch lifting (`fam`/`reindex` ≈ `vmap`) and Revolve
//! activation checkpointing for reverse-mode AD over `scan` loops
//! (`vmap_batch_lift`, `docs/TODO.md` §6.1 / §11.5–§11.6).
//!
//! **Batch lifting.** For every 2D or 3D loop nest whose enclosing batch loop
//! carries no cross-iteration reduction, the pass derives the affine element
//! strides of the batch index `b` and inner index `j` across all hot-path array
//! reads (including bounds-checked `ElseHandle` bodies). When the inner stride
//! is not unit but the batch stride is (batch-minor layout, the shape produced
//! by `vmap` over a per-example function), the nest is interchanged so the
//! batch dimension drives contiguous SIMD lanes ([`LiftDecision::LiftInward`]);
//! unit-stride inner loops vectorize in place. Each lane keeps its exact
//! per-example operation order (bit-identical).
//!
//! **Scan checkpointing.** Every `vjp`/`grad` site whose primal function
//! contains a `scan` (`Theta`) loop receives a [`ScanCheckpointPlan`] with the
//! optimal Griewank–Walther Revolve schedule (`ceil(log2 T)` slots by
//! default, `O(log T)` memory) and a physical-unit check: the carried state
//! dimension is invariant across steps and the gradient dimension is
//! `objective / parameter`.

#![forbid(unsafe_code)]

mod kernel;

pub use self::kernel::{
    BATCH_TILE_LANES, batched_contract_lifted, batched_contract_reference,
    batched_matmul_tiled_into, scan_vjp_checkpointed, scan_vjp_full_tape,
};

use zed_hash::{Digest, FxHashMap};
use zed_zir::ml_kernel::{
    BATCH_PLAN_TAG, BatchLiftPlan, LiftDecision, PhysDim, SCAN_PLAN_TAG, ScanCheckpointPlan,
    plans_digest,
};
use zed_zir::{
    FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirAdKind, ZirModule,
    validate_module,
};

use crate::OptError;
use crate::ad_opt::revolve_num_forward_steps;
use crate::ml_view::MlView;

/// Maximum enclosing `Theta` depth searched for a batch dimension (`2` supports 2D and 3D nests).
const MAX_ENCLOSING_BATCH_DEPTH: usize = 2;

/// Configuration for [`plan_batch_lifts`] and [`plan_scan_checkpoints`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BatchLiftConfig {
    /// SIMD lanes of lifted loops.
    pub lanes: u32,
    /// Scan length assumed when neither the AD site nor the loop bound is static.
    pub default_steps: u64,
}

impl Default for BatchLiftConfig {
    fn default() -> Self {
        Self {
            lanes: 8,
            default_steps: 1024,
        }
    }
}

/// Physical dimensions of one differentiated scan function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScanUnits {
    /// Primal function.
    pub func: FuncId,
    /// Dimension of the carried state entering a step.
    pub state_in: PhysDim,
    /// Dimension of the carried state leaving a step.
    pub state_out: PhysDim,
    /// Dimension of the differentiated objective.
    pub objective: PhysDim,
    /// Dimension of the differentiated parameter.
    pub param: PhysDim,
}

/// Output of [`plan_batch_lifts`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchLiftReport {
    /// Lift plans in ascending `(outer, inner)` order.
    pub plans: Vec<BatchLiftPlan>,
    /// Combined digest.
    pub digest: Digest,
}

/// Output of [`plan_scan_checkpoints`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScanCheckpointReport {
    /// Checkpoint plans in ascending AD-site order.
    pub plans: Vec<ScanCheckpointPlan>,
    /// Combined digest.
    pub digest: Digest,
}

/// Plans batch lifting for every independent 2D or 3D loop nest in `module`.
///
/// # Errors
/// Returns [`OptError::InvalidZir`] when `module` fails validation.
pub fn plan_batch_lifts(
    module: &ZirModule,
    config: &BatchLiftConfig,
) -> Result<BatchLiftReport, OptError> {
    validate_module(module)?;
    let view = MlView::new(module);
    let thetas = view.thetas();
    let mut plans = Vec::new();
    for &(inner, ibody) in &thetas {
        if view.in_cryptosafe(ibody) {
            continue;
        }
        let ancestors = enclosing_batch_thetas(&view, inner, MAX_ENCLOSING_BATCH_DEPTH);
        for (outer, obody) in ancestors {
            if !view
                .accumulators(obody)
                .into_iter()
                .all(|a| view.is_push_builder(a))
            {
                continue;
            }
            if let Some(plan) = lift_nest(&view, outer, obody, inner, ibody, config) {
                plans.push(plan);
                break;
            }
        }
    }
    let digests: Vec<Digest> = plans.iter().map(BatchLiftPlan::digest).collect();
    Ok(BatchLiftReport {
        digest: plans_digest(BATCH_PLAN_TAG, &digests),
        plans,
    })
}

/// Nearest enclosing `(theta, body)` of `node`.
fn enclosing_theta(view: &MlView<'_>, node: NodeId) -> Option<(NodeId, RegionId)> {
    let mut region = view.m.nodes.get(node)?.region;
    let limit = view.m.regions.len();
    for _ in 0..limit {
        let own = view.owner(region)?;
        let n = view.m.nodes.get(own)?;
        if let NodeKind::Theta { body } = n.kind {
            return Some((own, body));
        }
        region = n.region;
    }
    None
}

/// Up to `max_depth` enclosing `(theta, body)` ancestors of `node`, nearest first.
fn enclosing_batch_thetas(
    view: &MlView<'_>,
    node: NodeId,
    max_depth: usize,
) -> Vec<(NodeId, RegionId)> {
    let mut out = Vec::with_capacity(max_depth);
    let mut cur = node;
    for _ in 0..max_depth {
        let Some((th, body)) = enclosing_theta(view, cur) else {
            break;
        };
        if out.iter().any(|&(seen, _)| seen == th) {
            break;
        }
        out.push((th, body));
        cur = th;
    }
    out
}

/// Peels a single `LoadParam` alias to its underlying region parameter.
fn peel_load_param(view: &MlView<'_>, v: ValueId) -> ValueId {
    if let Some(ValueOrigin::NodeOutput { node, .. }) = view.m.values.get(v).map(|d| d.origin)
        && let Some(nd) = view.m.nodes.get(node)
        && let NodeKind::LoadParam { index } = nd.kind
        && let Some(&p) = view
            .m
            .regions
            .get(nd.region)
            .and_then(|r| r.params.get(index as usize))
    {
        return p;
    }
    v
}

/// Affine strides `(batch, inner)` of index `v`; `0` encodes a loop-invariant
/// runtime stride (never unit).
fn strides(
    view: &MlView<'_>,
    v: ValueId,
    obody: RegionId,
    ibody: RegionId,
    depth: u32,
) -> Option<(i64, i64)> {
    if depth > 8 {
        return None;
    }
    let v = peel_load_param(view, v);
    if view.is_index(v, ibody) {
        return Some((0, 1));
    }
    if view.is_index(v, obody) {
        return Some((1, 0));
    }
    if view.invariant(v, obody) {
        return Some((0, 0));
    }
    let rec = |x| strides(view, x, obody, ibody, depth + 1);
    if let Some((a, b)) = view.binary(v, PrimOp::Add) {
        let ((ab, aj), (bb, bj)) = (rec(a)?, rec(b)?);
        return Some((ab.saturating_add(bb), aj.saturating_add(bj)));
    }
    if let Some((a, b)) = view.binary(v, PrimOp::Sub) {
        let ((ab, aj), (bb, bj)) = (rec(a)?, rec(b)?);
        return Some((ab.saturating_sub(bb), aj.saturating_sub(bj)));
    }
    if let Some((a, s)) = view.binary(v, PrimOp::Shl) {
        let sh = u32::try_from(view.const_int(s)?)
            .ok()
            .filter(|&sh| sh < 63)?;
        let k = 1i64.checked_shl(sh)?;
        let (sb, sj) = rec(a)?;
        return Some((sb.saturating_mul(k), sj.saturating_mul(k)));
    }
    let (a, c) = view.binary(v, PrimOp::Mul)?;
    let (var, k) = match (view.const_int(a), view.const_int(c)) {
        (_, Some(k)) => (a, Some(k)),
        (Some(k), None) => (c, Some(k)),
        (None, None) if view.invariant(c, obody) => (a, None),
        (None, None) if view.invariant(a, obody) => (c, None),
        (None, None) => return None,
    };
    let (sb, sj) = rec(var)?;
    // A loop-invariant runtime multiplier is encoded as stride `0` (never unit).
    let scale = |s: i64| k.map_or(0, |k| s.saturating_mul(k));
    Some((scale(sb), scale(sj)))
}

/// Collects hot-path nodes inside `ibody`, descending into `ElseHandle.body`
/// and `Gamma` branches while skipping nested `Theta`/`Lambda` and error handlers.
fn peel_fwd(view: &MlView<'_>, fwd: &FxHashMap<ValueId, ValueId>, mut v: ValueId) -> ValueId {
    for _ in 0..8 {
        let p = peel_load_param(view, v);
        if let Some(&next) = fwd.get(&p) {
            v = next;
        } else {
            return p;
        }
    }
    peel_load_param(view, v)
}

fn collect_hot_body_nodes(
    view: &MlView<'_>,
    ibody: RegionId,
) -> (Vec<NodeId>, FxHashMap<ValueId, ValueId>) {
    let mut out = Vec::new();
    let mut fwd = FxHashMap::default();
    let mut stack = vec![ibody];
    let limit = view.m.regions.len().max(1);
    let mut visited = 0usize;
    while let Some(rid) = stack.pop() {
        visited += 1;
        if visited > limit {
            break;
        }
        let Some(reg) = view.m.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            out.push(nid);
            let Some(kind) = view.m.nodes.get(nid).map(|n| n.kind) else {
                continue;
            };
            let ins = view.m.node_inputs(nid).unwrap_or(&[]);
            match kind {
                NodeKind::ElseHandle { body, .. } => {
                    if let Some(breg) = view.m.regions.get(body) {
                        for (&bp, &iv) in breg.params.iter().zip(ins.iter()) {
                            fwd.insert(bp, iv);
                        }
                    }
                    stack.push(body);
                }
                NodeKind::Gamma { branches } => {
                    let g_ins = ins.get(1..).unwrap_or(&[]);
                    for &br in view.m.gamma_branches(branches).unwrap_or(&[]) {
                        if let Some(breg) = view.m.regions.get(br) {
                            for (&bp, &iv) in breg.params.iter().zip(g_ins.iter()) {
                                fwd.insert(bp, iv);
                            }
                        }
                        stack.push(br);
                    }
                }
                _ => {}
            }
        }
    }
    (out, fwd)
}

fn lift_nest(
    view: &MlView<'_>,
    outer: NodeId,
    obody: RegionId,
    inner: NodeId,
    ibody: RegionId,
    config: &BatchLiftConfig,
) -> Option<BatchLiftPlan> {
    let (nodes, fwd) = collect_hot_body_nodes(view, ibody);
    let mut keep_votes = (0usize, None::<(i64, i64)>);
    let mut lift_votes = (0usize, None::<(i64, i64)>);
    for n in nodes {
        let Some(&v) = view.m.node_outputs(n).and_then(|o| o.first()) else {
            continue;
        };
        let Some((arr, idx)) = view.read(v) else {
            continue;
        };
        let arr = peel_fwd(view, &fwd, arr);
        let idx = peel_fwd(view, &fwd, idx);
        if !view.invariant(arr, obody) || !uses_both(view, idx, obody, ibody) {
            continue;
        }
        let Some((sb, sj)) = strides(view, idx, obody, ibody, 0) else {
            continue;
        };
        if sj == 1 {
            keep_votes.0 += 1;
            keep_votes.1.get_or_insert((sb, sj));
        } else if sb == 1 {
            lift_votes.0 += 1;
            lift_votes.1.get_or_insert((sb, sj));
        }
    }
    let (decision, (batch_stride, inner_stride)) = if lift_votes.0 > keep_votes.0
        && let Some(st) = lift_votes.1
    {
        (LiftDecision::LiftInward, st)
    } else if let Some(st) = keep_votes.1 {
        (LiftDecision::KeepContiguous, st)
    } else {
        let st = lift_votes.1?;
        (LiftDecision::LiftInward, st)
    };
    Some(BatchLiftPlan {
        outer,
        inner,
        batch_stride,
        inner_stride,
        decision,
        lanes: config.lanes.max(1),
    })
}

/// `true` when `idx` depends on both the batch and the inner loop index.
fn uses_both(view: &MlView<'_>, idx: ValueId, obody: RegionId, ibody: RegionId) -> bool {
    let mut seen = (false, false);
    let mut work = vec![idx];
    let mut steps = 0;
    while let Some(v) = work.pop() {
        steps += 1;
        if steps > 32 {
            break;
        }
        let v = peel_load_param(view, v);
        seen.0 |= view.is_index(v, obody);
        seen.1 |= view.is_index(v, ibody);
        if let Some((_, ins)) = view.prim(v) {
            work.extend(ins.iter().copied().filter(|&x| !view.invariant(x, obody)));
        }
    }
    seen.0 && seen.1
}

/// Plans Revolve checkpointing for every reverse-mode AD site over a `scan`.
///
/// # Errors
/// Returns [`OptError::InvalidZir`] when `module` fails validation, or
/// [`OptError::MlKernel`] when a supplied [`ScanUnits`] entry changes the
/// carried state dimension across a step.
pub fn plan_scan_checkpoints(
    module: &ZirModule,
    config: &BatchLiftConfig,
    units: &[ScanUnits],
) -> Result<ScanCheckpointReport, OptError> {
    validate_module(module)?;
    let view = MlView::new(module);
    let mut plans = Vec::new();
    for site in &module.ad_sites {
        if !matches!(site.kind, ZirAdKind::Vjp | ZirAdKind::Grad)
            || module.is_cryptosafe_func(site.func)
            || module.is_cryptosafe_func(site.primal_func)
        {
            continue;
        }
        let Some(body) = module.funcs.get(site.primal_func).map(|f| f.body) else {
            continue;
        };
        let Some(theta) = first_theta(&view, body) else {
            continue;
        };
        let steps = site
            .steps
            .map(|s| u64::try_from(s).unwrap_or(u64::MAX))
            .or_else(|| static_trip_count(&view, theta))
            .unwrap_or(config.default_steps)
            .max(1);
        let slots = site
            .checkpoints
            .map_or_else(
                || ceil_log2(steps),
                |c| u32::try_from(c).unwrap_or(u32::MAX),
            )
            .max(1);
        let dims = units.iter().find(|u| u.func == site.primal_func);
        let (state_dim, grad_dim) = match dims {
            Some(u) => (
                u.state_out.expect(u.state_in).map_err(OptError::from)?,
                u.objective.per(u.param),
            ),
            None => (PhysDim::ONE, PhysDim::ONE),
        };
        let forward = revolve_num_forward_steps(
            usize::try_from(steps).unwrap_or(usize::MAX),
            usize::try_from(slots).unwrap_or(usize::MAX),
        );
        plans.push(ScanCheckpointPlan {
            theta,
            primal: site.primal_func,
            steps,
            slots,
            forward_steps: u64::try_from(forward).unwrap_or(u64::MAX),
            state_dim,
            grad_dim,
        });
    }
    let digests: Vec<Digest> = plans.iter().map(ScanCheckpointPlan::digest).collect();
    Ok(ScanCheckpointReport {
        digest: plans_digest(SCAN_PLAN_TAG, &digests),
        plans,
    })
}

/// `ceil(log2(steps))`, at least `1`.
#[must_use]
pub const fn ceil_log2(steps: u64) -> u32 {
    if steps <= 2 {
        1
    } else {
        64 - (steps - 1).leading_zeros()
    }
}

fn first_theta(view: &MlView<'_>, body: RegionId) -> Option<NodeId> {
    view.subtree_nodes(body)
        .into_iter()
        .filter(|&n| {
            matches!(
                view.m.nodes.get(n).map(|x| x.kind),
                Some(NodeKind::Theta { .. })
            )
        })
        .min()
}

/// Static trip count when the continue predicate is `next_i < CONST`.
fn static_trip_count(view: &MlView<'_>, theta: NodeId) -> Option<u64> {
    let NodeKind::Theta { body } = view.m.nodes.get(theta)?.kind else {
        return None;
    };
    let cond = *view.m.regions.get(body)?.results.first()?;
    let (_, bound) = view.binary(cond, PrimOp::Lt)?;
    u64::try_from(view.const_int(bound)?).ok()
}

#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_3d;

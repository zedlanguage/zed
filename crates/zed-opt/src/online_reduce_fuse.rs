//! Pass 2 — general producer-consumer and multi-pass reduction epilogue
//! fusion (`online_reduce_fuse`, `docs/TODO.md` §6.1 / §11.4–§11.5).
//!
//! Generalizes Weld horizontal/vertical fusion from single-consumer pipelines
//! to *leveled* multi-pass reductions: every `Theta` reduction that reads one
//! shared buffer `s[i]` at its loop index is a consumer; consumers form a
//! dependency DAG (a consumer depends on another when it reads that loop's
//! result, e.g. `exp(s[j] - m)` after `m = max(s)`). Consumers at the same
//! dependency level are fused into one traversal (each accumulator keeps its
//! exact left-to-right order, so results stay bit-identical), and when the
//! buffer is produced element-wise by a `fam` builder it is rematerialized in
//! every fused pass instead of being stored — eliminating the per-row score
//! vector (the `O(N^2)` score matrix of attention) entirely. Under an explicit
//! `@approx` opt-in, softmax chains collapse to a single online-rescaled pass.
//!
//! The sweep is `O(V + E)` plus `O(C log C)` grouping over `C` consumers.

#![forbid(unsafe_code)]

mod kernel;

pub use self::kernel::{
    AttnOperands, EpilogueOperands, StreamingStats, WelfordStats, attention_fused,
    attention_reference, epilogue_norm_fused, epilogue_norm_reference, streaming_stats_fused,
    streaming_stats_reference, welford_stats_fused,
};

use zed_hash::Digest;
use zed_intern::Interner;
use zed_zir::ml_kernel::{
    REDUCE_PLAN_TAG, ReduceChainKind, ReduceFusionPlan, ReduceSchedule, plans_digest,
};
use zed_zir::{
    ApplyTarget, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule, validate_module,
};

use crate::OptError;
use crate::ml_view::MlView;
use crate::quant_gemm_fuse::strip_offset;

/// Configuration for [`plan_reduce_fusion`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReduceFuseConfig {
    /// Cache/SRAM tile length of fused loops.
    pub tile: u32,
    /// Permits the single-pass online-rescaled softmax (`@approx` opt-in).
    pub allow_online_rescale: bool,
}

impl Default for ReduceFuseConfig {
    fn default() -> Self {
        Self {
            tile: 64,
            allow_online_rescale: false,
        }
    }
}

/// Output of [`plan_reduce_fusion`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReduceFuseReport {
    /// Fusion plans in ascending buffer order.
    pub plans: Vec<ReduceFusionPlan>,
    /// Combined digest over every plan digest.
    pub digest: Digest,
}

/// Plans leveled multi-pass reduction fusion for every shared buffer read by
/// two or more `Theta` loops in `module`. `interner` (when supplied) enables
/// recognizing the `exp` transform required by [`ReduceSchedule::OnlineRescale`].
///
/// # Errors
/// Returns [`OptError::InvalidZir`] when `module` fails validation.
pub fn plan_reduce_fusion(
    module: &ZirModule,
    interner: Option<&Interner>,
    config: &ReduceFuseConfig,
) -> Result<ReduceFuseReport, OptError> {
    validate_module(module)?;
    let view = MlView::new(module);
    let mut groups: Vec<(ValueId, NodeId)> = Vec::new();
    for (theta, body) in view.thetas() {
        if view.in_cryptosafe(body) {
            continue;
        }
        for buf in indexed_buffers(&view, body) {
            groups.push((buf, theta));
        }
    }
    groups.sort_unstable();
    groups.dedup();
    let mut plans = Vec::new();
    let mut start = 0;
    while start < groups.len() {
        let buf = groups.get(start).map_or(ValueId(0), |g| g.0);
        let end = groups
            .iter()
            .skip(start)
            .position(|g| g.0 != buf)
            .map_or(groups.len(), |p| start + p);
        let consumers: Vec<NodeId> = groups
            .get(start..end)
            .unwrap_or(&[])
            .iter()
            .map(|g| g.1)
            .collect();
        if consumers.len() >= 2 {
            plans.extend(plan_group(&view, interner, config, buf, &consumers));
        }
        start = end;
    }
    let digests: Vec<Digest> = plans.iter().map(ReduceFusionPlan::digest).collect();
    Ok(ReduceFuseReport {
        digest: plans_digest(REDUCE_PLAN_TAG, &digests),
        plans,
    })
}

/// Loop-invariant arrays read at the loop index anywhere in `body` (including nested `Gamma` arms).
fn indexed_buffers(view: &MlView<'_>, body: RegionId) -> Vec<ValueId> {
    let nodes = view.subtree_nodes(body);
    let mut out: Vec<ValueId> = nodes
        .iter()
        .filter_map(|&n| view.m.node_outputs(n)?.first().copied())
        .filter_map(|v| view.read(v))
        .filter(|&(arr, idx)| {
            view.invariant(arr, body) && view.is_index(strip_offset(view, idx, body), body)
        })
        .map(|(arr, _)| arr)
        .collect();
    out.sort_unstable();
    out.dedup();
    out
}

fn body_of(view: &MlView<'_>, theta: NodeId) -> Option<RegionId> {
    match view.m.nodes.get(theta)?.kind {
        NodeKind::Theta { body } => Some(body),
        _ => None,
    }
}

/// Longest-path dependency level of each consumer (ascending node order).
fn levels(view: &MlView<'_>, consumers: &[NodeId]) -> Vec<u32> {
    let mut lv: Vec<u32> = vec![0; consumers.len()];
    for (i, &c) in consumers.iter().enumerate() {
        let Some(body) = body_of(view, c) else {
            continue;
        };
        let mut level = 0u32;
        for v in view.free_uses(body) {
            for src in view.loops_feeding(v, 16) {
                if let Some(j) = consumers.iter().position(|&d| d == src)
                    && j < i
                {
                    level = level.max(lv.get(j).copied().unwrap_or(0).saturating_add(1));
                }
            }
        }
        if let Some(slot) = lv.get_mut(i) {
            *slot = level;
        }
    }
    lv
}

/// `true` when `v = if a > acc then a else acc` (or the `<` / swapped forms).
fn is_max_select(view: &MlView<'_>, acc: ValueId, next: ValueId) -> bool {
    let Some(nid) = view.producer(next) else {
        return false;
    };
    let Some(node) = view.m.nodes.get(nid) else {
        return false;
    };
    let NodeKind::Gamma { .. } = node.kind else {
        return false;
    };
    let Some(&pred) = view.m.node_inputs(nid).and_then(<[ValueId]>::first) else {
        return false;
    };
    [PrimOp::Gt, PrimOp::Lt, PrimOp::Ge, PrimOp::Le]
        .iter()
        .any(|&op| {
            view.binary(pred, op)
                .is_some_and(|(a, b)| a == acc || b == acc)
        })
}

/// Classifies the chain from the level-0 consumers' accumulators.
fn classify(view: &MlView<'_>, consumers: &[NodeId], lv: &[u32]) -> ReduceChainKind {
    if lv.iter().all(|&l| l == 0) {
        return ReduceChainKind::Independent;
    }
    let level0 = consumers
        .iter()
        .zip(lv)
        .filter(|&(_, &l)| l == 0)
        .map(|(&c, _)| c);
    let mut saw_max = false;
    for c in level0 {
        let Some(body) = body_of(view, c) else {
            continue;
        };
        for acc in view.accumulators(body) {
            saw_max |= is_max_select(view, acc.acc, acc.next);
        }
    }
    if saw_max {
        ReduceChainKind::SoftmaxWeighted
    } else {
        ReduceChainKind::EpilogueNorm
    }
}

/// Element-wise `fam` builder loop producing `buf` (locally or via a direct call).
fn builder_of(view: &MlView<'_>, buf: ValueId) -> Option<NodeId> {
    let theta = view.loop_of(buf).or_else(|| {
        let nid = view.producer(buf)?;
        let NodeKind::Apply {
            target: ApplyTarget::Direct(f),
        } = view.m.nodes.get(nid)?.kind
        else {
            return None;
        };
        let body = view.m.funcs.get(f)?.body;
        view.loop_of(*view.m.regions.get(body)?.results.first()?)
    })?;
    let body = body_of(view, theta)?;
    let region = view.m.regions.get(body)?;
    let nexts = region.results.get(1..).unwrap_or(&[]);
    let pushes = region.params.iter().zip(nexts).any(|(&p, &next)| {
        view.binary(next, PrimOp::ArrayPush)
            .is_some_and(|(arr, _)| arr == p)
    }) || view
        .accumulators(body)
        .into_iter()
        .any(|a| view.is_push_builder(a));
    pushes.then_some(theta)
}

/// `true` when a dependent consumer applies a function named `exp`.
fn uses_exp(
    view: &MlView<'_>,
    interner: Option<&Interner>,
    consumers: &[NodeId],
    lv: &[u32],
) -> bool {
    let Some(interner) = interner else {
        return false;
    };
    consumers.iter().zip(lv).filter(|&(_, &l)| l > 0).any(|(&c, _)| {
        body_of(view, c).is_some_and(|body| {
            view.subtree_nodes(body).iter().any(|&n| {
                matches!(
                    view.m.nodes.get(n).map(|x| x.kind),
                    Some(NodeKind::Apply { target: ApplyTarget::Direct(f) })
                        if view.m.funcs.get(f).is_some_and(|fd| interner.resolve_or_empty(fd.name) == "exp")
                )
            })
        })
    })
}

fn plan_group(
    view: &MlView<'_>,
    interner: Option<&Interner>,
    config: &ReduceFuseConfig,
    buf: ValueId,
    consumers: &[NodeId],
) -> Option<ReduceFusionPlan> {
    let lv = levels(view, consumers);
    let kind = classify(view, consumers, &lv);
    let producer = builder_of(view, buf);
    let distinct = lv.iter().copied().max().unwrap_or(0).saturating_add(1);
    let online = config.allow_online_rescale
        && kind == ReduceChainKind::SoftmaxWeighted
        && uses_exp(view, interner, consumers, &lv);
    let schedule = if online {
        ReduceSchedule::OnlineRescale
    } else if producer.is_some() && kind != ReduceChainKind::EpilogueNorm {
        ReduceSchedule::LeveledRemat
    } else {
        ReduceSchedule::LeveledBuffered
    };
    let passes_after = if online { 1 } else { distinct };
    let consumer_passes = u32::try_from(consumers.len()).unwrap_or(u32::MAX);
    let plan = ReduceFusionPlan {
        buffer: buf,
        producer,
        consumers: consumers.to_vec(),
        levels: lv,
        kind,
        schedule,
        passes_before: consumer_passes.saturating_add(u32::from(producer.is_some())),
        passes_after,
        buffer_eliminated: schedule != ReduceSchedule::LeveledBuffered,
        tile: config.tile.max(1),
        nest_depth: consumers.first().map_or(0, |&c| view.theta_depth(c)),
    };
    plan.validate().ok().map(|()| plan)
}

#[cfg(test)]
mod tests;

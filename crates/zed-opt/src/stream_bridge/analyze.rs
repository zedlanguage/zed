//! `O(V + E)` structural recognizer for `UMP-8D` stream/range/faceted-generator pipelines.

#![forbid(unsafe_code)]

use zed_hash::FxHashSet;
use zed_zir::{ConstVal, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};

use crate::laws::index::ModuleIndex;

use super::analyze_stage::{recognize_consumer, recognize_stage};
use super::guards::{check_guards, classify_root_source, value_exclusively_used_by};
use super::types::{
    SkipReason, StreamBridgeConfig, StreamBridgeSkip, StreamSourceKind, StreamStageOp,
    StreamTerminalKind,
};

/// Describes how a recognized loop reads elements from its input source.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct SourceAccess {
    /// Source collection/range value in the outer region.
    pub(crate) src_val: ValueId,
    /// Optional length node (`ArrayLen`/`BytesLen`/`RangeLen`) in the outer region.
    pub(crate) len_node: Option<NodeId>,
    /// Element extraction node inside the `ThetaBody` (`ArrayGet`/`BytesGet`/`RangeGet`).
    pub(crate) elem_node: NodeId,
    /// Element value produced inside the `ThetaBody`.
    pub(crate) elem_val: ValueId,
    /// Index parameter inside `ThetaBody` (`params[0]`).
    pub(crate) idx_param: ValueId,
    /// `next_idx = Add(idx_param, 1)` node inside `ThetaBody`.
    pub(crate) step_node: NodeId,
}

/// Recognized intermediate producer stage (`Theta` building an `[T]` via `ArrayPush`).
#[derive(Clone, Debug)]
pub(crate) struct AnalyzedStage {
    /// Outer node representing this stage (either guarding `Gamma` or bare `Theta`).
    pub(crate) outer_node: NodeId,
    /// Inner `Theta` node.
    pub(crate) theta_node: NodeId,
    /// `ThetaBody` region ID.
    pub(crate) body_region: RegionId,
    /// Output SSA value produced by `outer_node` (the intermediate `[T]`).
    pub(crate) output_val: ValueId,
    /// Stage kind (`.where`, `.whereMap`, or `.map`).
    pub(crate) op: StreamStageOp,
    /// Source element extraction inside `body_region`.
    pub(crate) access: SourceAccess,
    /// Predicate value inside `body_region` (for `Where` and `WhereMap`).
    pub(crate) pred_val: Option<ValueId>,
    /// True-branch region of the filter `Gamma` (for `WhereMap` body inlining).
    pub(crate) true_branch: Option<RegionId>,
    /// Mapped element value (inside `body_region` for `Map`, or inside `true_branch` for `WhereMap`).
    pub(crate) mapped_val: ValueId,
    /// Nodes inside `body_region` that belong solely to loop scaffolding.
    pub(crate) scaffold_nodes: FxHashSet<NodeId>,
    /// Accumulator parameter inside `body_region` (`params[1]`).
    /// Empty `ArrayMake` node feeding `init_acc`, if dead after elision.
    pub(crate) init_array_node: Option<NodeId>,
}

/// Recognized terminal consumer (`Theta` computing `.fold`/`.any`/`.all`/`.none`/`.find`).
#[derive(Clone, Debug)]
pub(crate) struct AnalyzedConsumer {
    /// Enclosing region owning `outer_node`.
    pub(crate) parent_region: RegionId,
    /// Outer node representing this consumer (guarding `Gamma` or bare `Theta`).
    pub(crate) outer_node: NodeId,
    /// Inner `Theta` node.
    pub(crate) theta_node: NodeId,
    /// `ThetaBody` region ID.
    pub(crate) body_region: RegionId,
    /// Terminal consumer classification.
    pub(crate) terminal: StreamTerminalKind,
    /// Source element extraction inside `body_region`.
    pub(crate) access: SourceAccess,
    /// Initial accumulator value(s) in `parent_region`.
    pub(crate) init_accs: Vec<ValueId>,
    /// Accumulator parameter(s) inside `body_region`.
    pub(crate) acc_params: Vec<ValueId>,
    /// Updated accumulator value(s) yielded by `body_region`.
    pub(crate) next_accs: Vec<ValueId>,
    /// Short-circuit predicate value inside `body_region`.
    pub(crate) sc_pred: Option<ValueId>,
    /// Loop-scaffolding nodes skipped when inlining the consumer body.
    pub(crate) scaffold_nodes: FxHashSet<NodeId>,
    /// Output SSA values of `outer_node` to be replaced with fused outputs.
    pub(crate) outer_outputs: Vec<ValueId>,
}

/// Complete validated multi-stage stream pipeline ready for Tier-0 fusion lowering.
#[derive(Clone, Debug)]
pub(crate) struct StreamPipeline {
    /// Root source classification.
    pub(crate) source_kind: StreamSourceKind,
    /// Underlying root value (e.g., `Utf8String` for `StrBytes`, or `Array`/`Bytes`/`RangeMake`).
    pub(crate) root_val: ValueId,
    /// Optional elided root producer node (`StrBytes` or `RangeMake`).
    pub(crate) elided_root_node: Option<(NodeId, ValueId)>,
    /// Ordered stages from upstream (index 0) to downstream (last).
    pub(crate) stages: Vec<AnalyzedStage>,
    /// Terminal consumer loop.
    pub(crate) consumer: AnalyzedConsumer,
}

/// Analysis output containing validated fusible pipelines and fail-closed skips.
pub(crate) struct AnalysisOutput {
    pub(crate) pipelines: Vec<StreamPipeline>,
    pub(crate) skips: Vec<StreamBridgeSkip>,
}

/// Discovers all fusible stream pipelines and fail-closed skips in `O(V + E)` time.
pub(crate) fn analyze_stream_pipelines(
    module: &ZirModule,
    idx: &ModuleIndex,
    config: &StreamBridgeConfig,
) -> AnalysisOutput {
    let mut pipelines = Vec::new();
    let mut skips = Vec::new();
    let mut claimed = FxHashSet::default();

    for (rid, reg) in module.regions.iter_enumerated() {
        for &nid in &reg.nodes {
            if claimed.contains(&nid) {
                continue;
            }
            let Some(consumer) = recognize_consumer(module, idx, rid, nid) else {
                continue;
            };
            match build_pipeline(module, idx, consumer, config, &claimed, pipelines.len()) {
                Ok(Some(pipe)) => {
                    mark_pipeline_claimed(&pipe, &mut claimed);
                    pipelines.push(pipe);
                }
                Ok(None) => {}
                Err(skip) => skips.push(skip),
            }
        }
    }
    AnalysisOutput { pipelines, skips }
}

fn mark_pipeline_claimed(pipe: &StreamPipeline, claimed: &mut FxHashSet<NodeId>) {
    claimed.insert(pipe.consumer.outer_node);
    claimed.insert(pipe.consumer.theta_node);
    for st in &pipe.stages {
        claimed.insert(st.outer_node);
        claimed.insert(st.theta_node);
    }
}

fn build_pipeline(
    module: &ZirModule,
    idx: &ModuleIndex,
    consumer: AnalyzedConsumer,
    config: &StreamBridgeConfig,
    claimed: &FxHashSet<NodeId>,
    already_fused: usize,
) -> Result<Option<StreamPipeline>, StreamBridgeSkip> {
    let outer = consumer.outer_node;
    let mut stages = Vec::new();
    let mut cur_src = consumer.access.src_val;
    let mut cur_len_node = consumer.access.len_node;
    let mut cur_consumer_node = consumer.outer_node;

    while let Some(prod_nid) = idx.producer(cur_src) {
        if claimed.contains(&prod_nid) {
            break;
        }
        let Some(stage) = recognize_stage(module, idx, prod_nid, cur_src) else {
            break;
        };
        if !value_exclusively_used_by(module, idx, cur_src, cur_consumer_node, cur_len_node) {
            return Err(StreamBridgeSkip {
                node: outer,
                reason: SkipReason::EscapingIntermediate,
            });
        }
        cur_src = stage.access.src_val;
        cur_len_node = stage.access.len_node;
        cur_consumer_node = stage.outer_node;
        stages.push(stage);
        if stages.len() > config.max_stages {
            return Err(StreamBridgeSkip {
                node: outer,
                reason: SkipReason::BudgetExhausted,
            });
        }
    }
    stages.reverse();

    let (source_kind, root_val, elided_root_node) =
        classify_root_source(module, idx, cur_src, cur_consumer_node, cur_len_node)?;

    if stages.is_empty() && elided_root_node.is_none() {
        return Ok(None);
    }

    check_guards(module, idx, &consumer, &stages, config, already_fused)?;

    Ok(Some(StreamPipeline {
        source_kind,
        root_val,
        elided_root_node,
        stages,
        consumer,
    }))
}

pub(super) fn unwrap_guarded_theta(module: &ZirModule, nid: NodeId) -> Option<(NodeId, RegionId)> {
    match node_kind(module, nid) {
        NodeKind::Theta { body } => Some((nid, body)),
        NodeKind::Gamma { branches } => {
            let non_empty_rid = *gamma_brs(module, branches).get(1)?;
            region_nodes(module, non_empty_rid)
                .iter()
                .copied()
                .find_map(|inner| match node_kind(module, inner) {
                    NodeKind::Theta { body } => Some((inner, body)),
                    _ => None,
                })
        }
        _ => None,
    }
}

pub(super) fn extract_source_access(
    module: &ZirModule,
    idx: &ModuleIndex,
    theta_nid: NodeId,
    body_rid: RegionId,
) -> Option<SourceAccess> {
    let body = module.regions.get(body_rid)?;
    let idx_param = *body.params.first()?;
    let theta_inputs = node_ins(module, theta_nid);
    let init_idx = *theta_inputs.first()?;
    if !matches!(idx.const_of(module, init_idx), Some(ConstVal::Int(n)) if *n == 0_i64.into()) {
        return None;
    }

    let mut elem_hit: Option<(NodeId, ValueId, ValueId)> = None;
    let mut step_node: Option<NodeId> = None;
    for &nid in &body.nodes {
        let ins = node_ins(module, nid);
        let outs = node_outs(module, nid);
        match node_kind(module, nid) {
            NodeKind::Prim(PrimOp::ArrayGet | PrimOp::BytesGet | PrimOp::RangeGet)
                if ins.len() == 2
                    && ins[1] == idx_param
                    && outs.len() == 1
                    && elem_hit.is_none() =>
            {
                elem_hit = Some((nid, ins[0], outs[0]));
            }
            NodeKind::ElseHandle { body: eb, .. } if outs.len() == 1 && elem_hit.is_none() => {
                if let Some(raw_src) = unwrap_else_elem_get(module, idx, eb, idx_param) {
                    elem_hit = Some((nid, raw_src, outs[0]));
                }
            }
            NodeKind::Prim(PrimOp::Add)
                if ins.len() == 2
                    && ins[0] == idx_param
                    && matches!(
                        idx.const_of(module, ins[1]),
                        Some(ConstVal::Int(n)) if *n == 1_i64.into()
                    )
                    && step_node.is_none() =>
            {
                step_node = Some(nid);
            }
            _ => {}
        }
    }

    let (elem_node, raw_src, elem_val) = elem_hit?;
    let step_nid = step_node?;
    let src_val = resolve_theta_param(body, theta_inputs, raw_src);
    let len_node = find_len_node_for_src(module, idx, body, theta_inputs, src_val);
    Some(SourceAccess {
        src_val,
        len_node,
        elem_node,
        elem_val,
        idx_param,
        step_node: step_nid,
    })
}

fn unwrap_else_elem_get(
    module: &ZirModule,
    idx: &ModuleIndex,
    eb: RegionId,
    idx_param: ValueId,
) -> Option<ValueId> {
    let eb_res = region_results(module, eb);
    if eb_res.len() != 1 || region_nodes(module, eb).len() != 1 {
        return None;
    }
    let get_nid = idx.producer(eb_res[0])?;
    let gins = node_ins(module, get_nid);
    (matches!(
        node_kind(module, get_nid),
        NodeKind::Prim(PrimOp::ArrayGet | PrimOp::BytesGet | PrimOp::RangeGet)
    ) && gins.len() == 2
        && gins[1] == idx_param)
        .then_some(gins[0])
}

pub(super) fn resolve_theta_param(
    body: &zed_zir::Region,
    theta_inputs: &[ValueId],
    val: ValueId,
) -> ValueId {
    if let Some(pos) = body.params.iter().position(|&p| p == val)
        && let Some(&outer) = theta_inputs.get(pos)
    {
        return outer;
    }
    val
}

fn find_len_node_for_src(
    module: &ZirModule,
    idx: &ModuleIndex,
    body: &zed_zir::Region,
    theta_inputs: &[ValueId],
    src_val: ValueId,
) -> Option<NodeId> {
    body.nodes.iter().copied().find_map(|nid| {
        if node_kind(module, nid) != NodeKind::Prim(PrimOp::Lt) {
            return None;
        }
        let ins = node_ins(module, nid);
        let lim_val = resolve_theta_param(body, theta_inputs, *ins.get(1)?);
        let lim_nid = idx.producer(lim_val)?;
        let is_len = matches!(
            module.nodes.get(lim_nid).map(|n| n.kind),
            Some(NodeKind::Prim(
                PrimOp::ArrayLen | PrimOp::BytesLen | PrimOp::RangeLen | PrimOp::StrByteLen
            ))
        );
        (is_len && module.node_inputs(lim_nid).and_then(|x| x.first()).copied() == Some(src_val))
            .then_some(lim_nid)
    })
}

#[inline]
pub(super) fn node_kind(module: &ZirModule, nid: NodeId) -> NodeKind {
    module.nodes.get(nid).map_or(NodeKind::Return, |n| n.kind)
}

#[inline]
pub(super) fn node_ins(module: &ZirModule, nid: NodeId) -> &[ValueId] {
    module.node_inputs(nid).unwrap_or(&[])
}

#[inline]
pub(super) fn node_outs(module: &ZirModule, nid: NodeId) -> &[ValueId] {
    module.node_outputs(nid).unwrap_or(&[])
}

#[inline]
pub(super) fn region_params(module: &ZirModule, rid: RegionId) -> &[ValueId] {
    module.regions.get(rid).map_or(&[], |r| &r.params)
}

#[inline]
pub(super) fn region_results(module: &ZirModule, rid: RegionId) -> &[ValueId] {
    module.regions.get(rid).map_or(&[], |r| &r.results)
}

#[inline]
pub(super) fn region_nodes(module: &ZirModule, rid: RegionId) -> &[NodeId] {
    module.regions.get(rid).map_or(&[], |r| &r.nodes)
}

#[inline]
pub(super) fn gamma_brs(module: &ZirModule, span: zed_zir::IdSpan) -> &[RegionId] {
    module.gamma_branches(span).unwrap_or(&[])
}

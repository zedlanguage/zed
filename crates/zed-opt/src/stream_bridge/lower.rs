//! Single-loop `Theta` lowering for `UMP-8D` stream pipelines (`Elided::FusedStream`).

use zed_ds::Id;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueId, ZirModule, ZirType,
};

use crate::laws::clone::node_span;
use crate::laws::index::{ModuleIndex, RewriteBatch};

use super::analyze::StreamPipeline;
use super::lower_emit::{emit_stage_chain, emit_two_branch_gamma, set_region_results};
use super::types::{ElidedStreamMeta, StreamBridgeSite, StreamSourceKind};

struct LowerSource {
    init_idx: ValueId,
    limit: ValueId,
    non_empty: ValueId,
    elem_fact: EdgeFact,
}

/// Lowers every analyzed `StreamPipeline` in `pipelines` into ONE flat allocation-less
/// `Theta` loop inside a non-empty guard `Gamma`, returning `(site, new_gamma_node_id)` pairs.
pub(crate) fn lower_stream_pipelines(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    pipelines: &[StreamPipeline],
    batch: &mut RewriteBatch,
) -> Vec<(StreamBridgeSite, NodeId)> {
    let mut out = Vec::with_capacity(pipelines.len());
    for pipe in pipelines {
        if let Some(pair) = lower_one_pipeline(module, idx, pipe, batch) {
            out.push(pair);
        }
    }
    out
}

fn lower_one_pipeline(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    pipe: &StreamPipeline,
    batch: &mut RewriteBatch,
) -> Option<(StreamBridgeSite, NodeId)> {
    let consumer = &pipe.consumer;
    let parent_rid = consumer.parent_region;
    let anchor = Some(consumer.outer_node);
    let span = node_span(module, consumer.outer_node);
    let src = emit_root_setup(module, batch, pipe, parent_rid, anchor, span)?;

    let init_accs: Vec<ValueId> = consumer
        .init_accs
        .iter()
        .map(|&v| batch.resolve(v))
        .collect();
    let acc_facts: Vec<EdgeFact> = init_accs
        .iter()
        .map(|&v| module.edge_fact(v).cloned().unwrap_or_default())
        .collect();

    let (empty_rid, _) = batch.create_region(module, RegionKind::GammaBranch, &[]);
    set_region_results(module, empty_rid, init_accs.clone());

    let (nonempty_rid, _) = batch.create_region(module, RegionKind::GammaBranch, &[]);
    emit_fused_theta(
        module,
        idx,
        batch,
        pipe,
        &src,
        &init_accs,
        &acc_facts,
        nonempty_rid,
        span,
    );

    let (gamma_nid, gamma_outs) = emit_two_branch_gamma(
        module,
        batch,
        parent_rid,
        anchor,
        src.non_empty,
        empty_rid,
        nonempty_rid,
        &acc_facts,
        span,
    );
    wire_outputs_and_mark_dead(module, idx, batch, pipe, &gamma_outs);
    Some((build_site_meta(pipe, gamma_nid), gamma_nid))
}

#[expect(clippy::too_many_arguments, reason = "internal ZIR pipeline helper")]
fn emit_fused_theta(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    pipe: &StreamPipeline,
    src: &LowerSource,
    init_accs: &[ValueId],
    acc_facts: &[EdgeFact],
    nonempty_rid: RegionId,
    span: Span,
) {
    let mut theta_param_facts = Vec::with_capacity(1 + acc_facts.len());
    theta_param_facts.push(EdgeFact::typed(ZirType::Int));
    theta_param_facts.extend(acc_facts.iter().cloned());

    let (body_rid, body_params) =
        batch.create_region(module, RegionKind::ThetaBody, &theta_param_facts);
    let idx_p = body_params[0];
    let acc_ps: Vec<ValueId> = body_params[1..].to_vec();

    let elem_v = emit_root_elem(module, batch, pipe, body_rid, idx_p, &src.elem_fact, span);
    let int_f = EdgeFact::typed(ZirType::Int);
    let (_, one_v) = batch.emit_const(
        module,
        body_rid,
        None,
        ConstVal::Int(Int::from(1_i64)),
        int_f.clone(),
        span,
    );
    let (_, next_idx) = batch.emit_prim(
        module,
        body_rid,
        None,
        PrimOp::Add,
        &[idx_p, one_v],
        int_f,
        span,
    );
    let (_, in_bounds) = batch.emit_prim(
        module,
        body_rid,
        None,
        PrimOp::Lt,
        &[next_idx, src.limit],
        EdgeFact::typed(ZirType::Bool),
        span,
    );

    let (cont_v, next_accs) = emit_stage_chain(
        module, idx, batch, pipe, 0, body_rid, elem_v, &acc_ps, in_bounds, span,
    );

    let mut body_results = Vec::with_capacity(2 + next_accs.len());
    body_results.push(cont_v);
    body_results.push(next_idx);
    body_results.extend_from_slice(&next_accs);
    set_region_results(module, body_rid, body_results);

    let mut theta_inputs = Vec::with_capacity(1 + init_accs.len());
    theta_inputs.push(src.init_idx);
    theta_inputs.extend_from_slice(init_accs);
    let (_, theta_outs) = batch.emit_node(
        module,
        nonempty_rid,
        None,
        NodeKind::Theta { body: body_rid },
        &theta_inputs,
        &theta_param_facts,
        span,
    );
    set_region_results(module, nonempty_rid, theta_outs[1..].to_vec());
}

fn emit_root_setup(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    pipe: &StreamPipeline,
    parent_rid: RegionId,
    anchor: Option<NodeId>,
    span: Span,
) -> Option<LowerSource> {
    let int_f = EdgeFact::typed(ZirType::Int);
    let root_v = batch.resolve(pipe.root_val);
    let first_elem_v = pipe
        .stages
        .first()
        .map_or(pipe.consumer.access.elem_val, |s| s.access.elem_val);
    let elem_fact = module.edge_fact(first_elem_v).cloned().unwrap_or(int_f);

    match pipe.source_kind {
        StreamSourceKind::Range { inclusive } => emit_range_source(
            module, batch, pipe, parent_rid, anchor, inclusive, elem_fact, span,
        ),
        StreamSourceKind::StrBytes => Some(emit_indexed_source(
            module,
            batch,
            parent_rid,
            anchor,
            root_v,
            PrimOp::StrByteLen,
            elem_fact,
            span,
        )),
        StreamSourceKind::Bytes => Some(emit_indexed_source(
            module,
            batch,
            parent_rid,
            anchor,
            root_v,
            PrimOp::BytesLen,
            elem_fact,
            span,
        )),
        StreamSourceKind::Array
        | StreamSourceKind::StrCodepoints
        | StreamSourceKind::StrSplit
        | StreamSourceKind::StreamPlanSource { .. } => Some(emit_indexed_source(
            module,
            batch,
            parent_rid,
            anchor,
            root_v,
            PrimOp::ArrayLen,
            elem_fact,
            span,
        )),
    }
}

#[expect(clippy::too_many_arguments, reason = "internal ZIR pipeline helper")]
fn emit_range_source(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    pipe: &StreamPipeline,
    parent_rid: RegionId,
    anchor: Option<NodeId>,
    inclusive: bool,
    elem_fact: EdgeFact,
    span: Span,
) -> Option<LowerSource> {
    let (range_nid, _) = pipe.elided_root_node?;
    let ins = module.node_inputs(range_nid)?.to_vec();
    if ins.len() != 2 {
        return None;
    }
    let int_f = EdgeFact::typed(ZirType::Int);
    let start = batch.resolve(ins[0]);
    let raw_end = batch.resolve(ins[1]);
    let limit = if inclusive {
        let (_, one) = batch.emit_const(
            module,
            parent_rid,
            anchor,
            ConstVal::Int(Int::from(1_i64)),
            int_f.clone(),
            span,
        );
        let (_, end_plus) = batch.emit_prim(
            module,
            parent_rid,
            anchor,
            PrimOp::Add,
            &[raw_end, one],
            int_f,
            span,
        );
        end_plus
    } else {
        raw_end
    };
    let (_, non_empty) = batch.emit_prim(
        module,
        parent_rid,
        anchor,
        PrimOp::Lt,
        &[start, limit],
        EdgeFact::typed(ZirType::Bool),
        span,
    );
    Some(LowerSource {
        init_idx: start,
        limit,
        non_empty,
        elem_fact,
    })
}

#[expect(clippy::too_many_arguments, reason = "internal ZIR pipeline helper")]
fn emit_indexed_source(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    parent_rid: RegionId,
    anchor: Option<NodeId>,
    root_v: ValueId,
    len_op: PrimOp,
    elem_fact: EdgeFact,
    span: Span,
) -> LowerSource {
    let int_f = EdgeFact::typed(ZirType::Int);
    let (_, zero) = batch.emit_const(
        module,
        parent_rid,
        anchor,
        ConstVal::Int(Int::from(0_i64)),
        int_f.clone(),
        span,
    );
    let (_, limit) = batch.emit_prim(module, parent_rid, anchor, len_op, &[root_v], int_f, span);
    let (_, non_empty) = batch.emit_prim(
        module,
        parent_rid,
        anchor,
        PrimOp::Lt,
        &[zero, limit],
        EdgeFact::typed(ZirType::Bool),
        span,
    );
    LowerSource {
        init_idx: zero,
        limit,
        non_empty,
        elem_fact,
    }
}

fn emit_root_elem(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    pipe: &StreamPipeline,
    body_rid: RegionId,
    idx_p: ValueId,
    elem_fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let root_v = batch.resolve(pipe.root_val);
    let get_op = match pipe.source_kind {
        StreamSourceKind::Range { .. } => return idx_p,
        StreamSourceKind::StrBytes => PrimOp::StrByteAt,
        StreamSourceKind::Bytes => PrimOp::BytesGet,
        StreamSourceKind::Array
        | StreamSourceKind::StrCodepoints
        | StreamSourceKind::StrSplit
        | StreamSourceKind::StreamPlanSource { .. } => PrimOp::ArrayGet,
    };
    let (_, elem) = batch.emit_prim(
        module,
        body_rid,
        None,
        get_op,
        &[root_v, idx_p],
        elem_fact.clone(),
        span,
    );
    elem
}

fn wire_outputs_and_mark_dead(
    module: &ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    pipe: &StreamPipeline,
    gamma_outs: &[ValueId],
) {
    for (&old_v, &new_v) in pipe.consumer.outer_outputs.iter().zip(gamma_outs.iter()) {
        batch.substitute(old_v, new_v);
    }
    mark_outer_and_guard_dead(
        module,
        idx,
        batch,
        pipe.consumer.outer_node,
        pipe.consumer.access.len_node,
    );
    for st in &pipe.stages {
        mark_outer_and_guard_dead(module, idx, batch, st.outer_node, st.access.len_node);
        if let Some(init_arr) = st.init_array_node {
            batch.mark_dead(init_arr);
        }
    }
    if let Some((root_nid, _)) = pipe.elided_root_node {
        batch.mark_dead(root_nid);
    }
}

fn mark_outer_and_guard_dead(
    module: &ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    outer_nid: NodeId,
    len_node: Option<NodeId>,
) {
    batch.mark_dead(outer_nid);
    if matches!(
        module.nodes.get(outer_nid).map(|n| n.kind),
        Some(NodeKind::Gamma { .. })
    ) && let Some(&pred_v) = module.node_inputs(outer_nid).and_then(|ins| ins.first())
        && idx.is_single_use(pred_v)
        && let Some(pred_nid) = idx.producer(pred_v)
    {
        batch.mark_dead(pred_nid);
    }
    if let Some(ln) = len_node
        && let Some(&len_v) = module.node_outputs(ln).and_then(|outs| outs.first())
    {
        let uses = idx.use_counts.get(len_v.index()).copied().unwrap_or(0);
        if uses <= 2 {
            batch.mark_dead(ln);
        }
    }
}

fn build_site_meta(pipe: &StreamPipeline, fused_nid: NodeId) -> StreamBridgeSite {
    let stage_ops: Vec<_> = pipe.stages.iter().map(|s| s.op).collect();
    let mut elided_meta = Vec::new();
    if let Some((root_nid, root_v)) = pipe.elided_root_node {
        elided_meta.push(ElidedStreamMeta {
            intermediate_value: root_v,
            producer_node: root_nid,
            source_kind: pipe.source_kind,
            stages: stage_ops.clone(),
            terminal: pipe.consumer.terminal,
            non_escape_verified: true,
            short_circuit_preserved: pipe.consumer.terminal.is_short_circuit(),
        });
    }
    for st in &pipe.stages {
        elided_meta.push(ElidedStreamMeta {
            intermediate_value: st.output_val,
            producer_node: st.outer_node,
            source_kind: StreamSourceKind::Array,
            stages: stage_ops.clone(),
            terminal: pipe.consumer.terminal,
            non_escape_verified: true,
            short_circuit_preserved: pipe.consumer.terminal.is_short_circuit(),
        });
    }
    StreamBridgeSite {
        original_consumer: pipe.consumer.outer_node,
        fused_node: Some(fused_nid),
        source_kind: pipe.source_kind,
        stages: stage_ops,
        terminal: pipe.consumer.terminal,
        elided_intermediates: elided_meta.len(),
        elided_meta,
    }
}

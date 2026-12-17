//! Stage-chain and short-circuit terminal body emission for `UMP-8D` stream lowering.

use zed_hash::FxHashMap;
use zed_span::Span;
use zed_zir::{
    EdgeFact, IdSpan, NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueId, ZirModule, ZirType,
};

use crate::laws::clone::inline_region_filtered_with_map;
use crate::laws::index::{ModuleIndex, RewriteBatch};

use super::analyze::{AnalyzedStage, StreamPipeline};
use super::types::{StreamStageOp, StreamTerminalKind};

/// Recursively inlines `pipe.stages[stage_idx..]` and then the terminal consumer body
/// into `cur_rid`, returning `(continue_flag, next_accumulators)`.
#[expect(clippy::too_many_arguments, reason = "internal ZIR pipeline helper")]
pub(super) fn emit_stage_chain(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    pipe: &StreamPipeline,
    stage_idx: usize,
    cur_rid: RegionId,
    cur_elem: ValueId,
    cur_accs: &[ValueId],
    in_bounds: ValueId,
    span: Span,
) -> (ValueId, Vec<ValueId>) {
    let Some(stage) = pipe.stages.get(stage_idx) else {
        return emit_terminal_body(
            module, idx, batch, pipe, cur_rid, cur_elem, cur_accs, in_bounds, span,
        );
    };

    let skip: Vec<NodeId> = stage.scaffold_nodes.iter().copied().collect();
    let mut vmap = FxHashMap::default();
    let stage_args = build_stage_args(module, batch, stage);
    inline_region_filtered_with_map(
        batch,
        module,
        idx,
        stage.body_region,
        cur_rid,
        None,
        &stage_args,
        &[(stage.access.elem_val, cur_elem)],
        &skip,
        &mut vmap,
    );

    match stage.op {
        StreamStageOp::Map => {
            let next_elem = vmap.get(&stage.mapped_val).copied().unwrap_or(cur_elem);
            emit_stage_chain(
                module,
                idx,
                batch,
                pipe,
                stage_idx + 1,
                cur_rid,
                next_elem,
                cur_accs,
                in_bounds,
                span,
            )
        }
        StreamStageOp::Where | StreamStageOp::WhereMap => emit_filter_stage_gamma(
            module, idx, batch, pipe, stage, stage_idx, cur_rid, cur_elem, cur_accs, in_bounds,
            &skip, &mut vmap, span,
        ),
    }
}

#[expect(clippy::too_many_arguments, reason = "internal ZIR pipeline helper")]
fn emit_filter_stage_gamma(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    pipe: &StreamPipeline,
    stage: &AnalyzedStage,
    stage_idx: usize,
    cur_rid: RegionId,
    cur_elem: ValueId,
    cur_accs: &[ValueId],
    in_bounds: ValueId,
    skip: &[NodeId],
    vmap: &mut FxHashMap<ValueId, ValueId>,
    span: Span,
) -> (ValueId, Vec<ValueId>) {
    let pred_v = stage
        .pred_val
        .and_then(|pv| vmap.get(&pv).copied())
        .unwrap_or(in_bounds);

    let (false_rid, _) = batch.create_region(module, RegionKind::GammaBranch, &[]);
    let mut false_res = Vec::with_capacity(1 + cur_accs.len());
    false_res.push(in_bounds);
    false_res.extend_from_slice(cur_accs);
    set_region_results(module, false_rid, false_res);

    let (true_rid, _) = batch.create_region(module, RegionKind::GammaBranch, &[]);
    let next_elem = if stage.op == StreamStageOp::WhereMap {
        if let Some(tb_rid) = stage.true_branch {
            inline_region_filtered_with_map(
                batch,
                module,
                idx,
                tb_rid,
                true_rid,
                None,
                &[],
                &[(stage.access.elem_val, cur_elem)],
                skip,
                vmap,
            );
        }
        vmap.get(&stage.mapped_val).copied().unwrap_or(cur_elem)
    } else {
        cur_elem
    };

    let (sub_cont, sub_accs) = emit_stage_chain(
        module,
        idx,
        batch,
        pipe,
        stage_idx + 1,
        true_rid,
        next_elem,
        cur_accs,
        in_bounds,
        span,
    );
    let mut true_res = Vec::with_capacity(1 + sub_accs.len());
    true_res.push(sub_cont);
    true_res.extend_from_slice(&sub_accs);
    set_region_results(module, true_rid, true_res);

    let mut out_facts = Vec::with_capacity(1 + cur_accs.len());
    out_facts.push(EdgeFact::typed(ZirType::Bool));
    for &a in cur_accs {
        out_facts.push(module.edge_fact(a).cloned().unwrap_or_default());
    }
    let (_, gamma_outs) = emit_two_branch_gamma(
        module, batch, cur_rid, None, pred_v, false_rid, true_rid, &out_facts, span,
    );
    (gamma_outs[0], gamma_outs[1..].to_vec())
}

fn build_stage_args(
    module: &ZirModule,
    batch: &RewriteBatch,
    stage: &AnalyzedStage,
) -> Vec<ValueId> {
    module
        .node_inputs(stage.theta_node)
        .unwrap_or(&[])
        .iter()
        .map(|&v| batch.resolve(v))
        .collect()
}

#[expect(clippy::too_many_arguments, reason = "internal ZIR pipeline helper")]
fn emit_terminal_body(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    pipe: &StreamPipeline,
    cur_rid: RegionId,
    cur_elem: ValueId,
    cur_accs: &[ValueId],
    in_bounds: ValueId,
    span: Span,
) -> (ValueId, Vec<ValueId>) {
    let consumer = &pipe.consumer;
    let skip: Vec<NodeId> = consumer.scaffold_nodes.iter().copied().collect();
    let mut vmap = FxHashMap::default();
    let mut cons_args: Vec<ValueId> = module
        .node_inputs(consumer.theta_node)
        .unwrap_or(&[])
        .iter()
        .map(|&v| batch.resolve(v))
        .collect();
    for (k, &acc_v) in cur_accs.iter().enumerate() {
        if let Some(slot) = cons_args.get_mut(1 + k) {
            *slot = acc_v;
        }
    }
    let mut extra = vec![(consumer.access.elem_val, cur_elem)];
    for (&ap, &av) in consumer.acc_params.iter().zip(cur_accs.iter()) {
        extra.push((ap, av));
    }
    inline_region_filtered_with_map(
        batch,
        module,
        idx,
        consumer.body_region,
        cur_rid,
        None,
        &cons_args,
        &extra,
        &skip,
        &mut vmap,
    );

    match consumer.terminal {
        StreamTerminalKind::Fold | StreamTerminalKind::StreamPlanFused => {
            let next_a = consumer
                .next_accs
                .first()
                .and_then(|v| vmap.get(v).copied())
                .unwrap_or(cur_accs[0]);
            (in_bounds, vec![next_a])
        }
        _ => emit_sc_terminal(
            module,
            batch,
            consumer.terminal,
            consumer
                .sc_pred
                .and_then(|v| vmap.get(&v).copied())
                .unwrap_or(in_bounds),
            cur_rid,
            cur_elem,
            cur_accs,
            in_bounds,
            span,
        ),
    }
}

#[expect(clippy::too_many_arguments, reason = "internal ZIR pipeline helper")]
fn emit_sc_terminal(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    terminal: StreamTerminalKind,
    pred_v: ValueId,
    cur_rid: RegionId,
    cur_elem: ValueId,
    cur_accs: &[ValueId],
    in_bounds: ValueId,
    span: Span,
) -> (ValueId, Vec<ValueId>) {
    let bool_f = EdgeFact::typed(ZirType::Bool);
    match terminal {
        StreamTerminalKind::All => {
            let (_, cont) = batch.emit_prim(
                module,
                cur_rid,
                None,
                PrimOp::And,
                &[pred_v, in_bounds],
                bool_f,
                span,
            );
            (cont, vec![pred_v])
        }
        StreamTerminalKind::Any | StreamTerminalKind::None => {
            let (_, not_hit) = batch.emit_prim(
                module,
                cur_rid,
                None,
                PrimOp::Not,
                &[pred_v],
                bool_f.clone(),
                span,
            );
            let (_, cont) = batch.emit_prim(
                module,
                cur_rid,
                None,
                PrimOp::And,
                &[not_hit, in_bounds],
                bool_f,
                span,
            );
            let out_flag = if terminal == StreamTerminalKind::Any {
                pred_v
            } else {
                not_hit
            };
            (cont, vec![out_flag])
        }
        StreamTerminalKind::Find => {
            let (_, not_hit) = batch.emit_prim(
                module,
                cur_rid,
                None,
                PrimOp::Not,
                &[pred_v],
                bool_f.clone(),
                span,
            );
            let (_, cont) = batch.emit_prim(
                module,
                cur_rid,
                None,
                PrimOp::And,
                &[not_hit, in_bounds],
                bool_f,
                span,
            );
            let found_v =
                emit_find_select(module, batch, cur_rid, pred_v, cur_accs[1], cur_elem, span);
            (cont, vec![pred_v, found_v])
        }
        StreamTerminalKind::Fold | StreamTerminalKind::StreamPlanFused => {
            (in_bounds, cur_accs.to_vec())
        }
    }
}

fn emit_find_select(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    cur_rid: RegionId,
    hit: ValueId,
    prev_val: ValueId,
    cur_elem: ValueId,
    span: Span,
) -> ValueId {
    let val_fact = module.edge_fact(prev_val).cloned().unwrap_or_default();
    let (f_rid, _) = batch.create_region(module, RegionKind::GammaBranch, &[]);
    set_region_results(module, f_rid, vec![prev_val]);
    let (t_rid, _) = batch.create_region(module, RegionKind::GammaBranch, &[]);
    set_region_results(module, t_rid, vec![cur_elem]);
    let (_, sel_outs) = emit_two_branch_gamma(
        module,
        batch,
        cur_rid,
        None,
        hit,
        f_rid,
        t_rid,
        &[val_fact],
        span,
    );
    sel_outs[0]
}

/// Emits a 2-branch `Gamma` (`[false_rid, true_rid]`) into `parent_rid`.
#[expect(clippy::too_many_arguments, reason = "internal ZIR pipeline helper")]
pub(super) fn emit_two_branch_gamma(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    parent_rid: RegionId,
    anchor: Option<NodeId>,
    pred: ValueId,
    false_rid: RegionId,
    true_rid: RegionId,
    out_facts: &[EdgeFact],
    span: Span,
) -> (NodeId, Vec<ValueId>) {
    let br_start = u32::try_from(module.region_pool.len()).unwrap_or(u32::MAX);
    module.region_pool.push(false_rid);
    module.region_pool.push(true_rid);
    let branches = IdSpan {
        start: br_start,
        len: 2,
    };
    batch.emit_node(
        module,
        parent_rid,
        anchor,
        NodeKind::Gamma { branches },
        &[pred],
        out_facts,
        span,
    )
}

pub(super) fn set_region_results(module: &mut ZirModule, rid: RegionId, results: Vec<ValueId>) {
    if let Some(reg) = module.regions.get_mut(rid) {
        reg.results = results;
    }
}

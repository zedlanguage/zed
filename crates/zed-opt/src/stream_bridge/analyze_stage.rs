//! Stage (`.map` / `.where` / `.whereMap`) and consumer (`.fold` / `.any` / `.all` / `.none` / `.find`)
//! structural recognizers for `UMP-8D` stream pipelines.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FxHashSet;
use zed_zir::{ConstVal, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};

use crate::laws::index::ModuleIndex;

use super::analyze::{
    AnalyzedConsumer, AnalyzedStage, SourceAccess, extract_source_access, gamma_brs, node_ins,
    node_kind, node_outs, region_nodes, region_params, region_results, unwrap_guarded_theta,
};
use super::types::{StreamStageOp, StreamTerminalKind};

/// Recognizes an intermediate `.map`, `.where`, or `.whereMap` stream stage loop.
pub(super) fn recognize_stage(
    module: &ZirModule,
    idx: &ModuleIndex,
    outer_nid: NodeId,
    output_val: ValueId,
) -> Option<AnalyzedStage> {
    let (theta_nid, body_rid) = unwrap_guarded_theta(module, outer_nid)?;
    let access = extract_source_access(module, idx, theta_nid, body_rid)?;
    let theta_inputs = node_ins(module, theta_nid);
    let params = region_params(module, body_rid);
    let results = region_results(module, body_rid);
    if params.len() != 2 || results.len() != 3 || theta_inputs.len() < 2 {
        return None;
    }
    let init_arr_nid = idx.producer(theta_inputs[1])?;
    let cont_nid = idx.producer(results[0])?;
    if node_kind(module, init_arr_nid) != NodeKind::Prim(PrimOp::ArrayMake)
        || node_kind(module, cont_nid) != NodeKind::Prim(PrimOp::Lt)
    {
        return None;
    }

    let acc_param = params[1];
    let next_acc_nid = idx.producer(results[2])?;
    let mut scaffold = FxHashSet::default();
    scaffold.insert(access.elem_node);
    scaffold.insert(access.step_node);
    scaffold.insert(cont_nid);

    match node_kind(module, next_acc_nid) {
        NodeKind::Prim(PrimOp::ArrayPush) => {
            let ins = node_ins(module, next_acc_nid);
            (ins.first().copied() == Some(acc_param) && ins.len() == 2).then(|| {
                let elem_in = ins[1];
                scaffold.insert(next_acc_nid);
                AnalyzedStage {
                    outer_node: outer_nid,
                    theta_node: theta_nid,
                    body_region: body_rid,
                    output_val,
                    op: StreamStageOp::Map,
                    access,
                    pred_val: None,
                    true_branch: None,
                    mapped_val: elem_in,
                    scaffold_nodes: scaffold,
                    init_array_node: Some(init_arr_nid),
                }
            })
        }
        NodeKind::Gamma { branches } => recognize_filter_stage(
            module,
            idx,
            outer_nid,
            theta_nid,
            body_rid,
            output_val,
            access,
            acc_param,
            init_arr_nid,
            next_acc_nid,
            branches,
            scaffold,
        ),
        _ => None,
    }
}

#[expect(clippy::too_many_arguments, reason = "internal ZIR pipeline helper")]
fn recognize_filter_stage(
    module: &ZirModule,
    idx: &ModuleIndex,
    outer_nid: NodeId,
    theta_nid: NodeId,
    body_rid: RegionId,
    output_val: ValueId,
    access: SourceAccess,
    acc_param: ValueId,
    init_arr_nid: NodeId,
    gamma_nid: NodeId,
    branches: zed_zir::IdSpan,
    mut scaffold: FxHashSet<NodeId>,
) -> Option<AnalyzedStage> {
    let brs = gamma_brs(module, branches);
    let g_ins = node_ins(module, gamma_nid);
    if brs.len() != 2 || g_ins.is_empty() {
        return None;
    }
    let (false_rid, true_rid, pred_val) = (brs[0], brs[1], g_ins[0]);
    let true_res = region_results(module, true_rid);
    let push_nid = idx.producer(*true_res.first()?)?;
    let pins = node_ins(module, push_nid);
    let valid_push = region_results(module, false_rid).first().copied() == Some(acc_param)
        && node_kind(module, push_nid) == NodeKind::Prim(PrimOp::ArrayPush)
        && pins.len() == 2
        && pins[0] == acc_param;
    if !valid_push {
        return None;
    }
    let pushed_val = pins[1];
    scaffold.insert(gamma_nid);
    scaffold.insert(push_nid);
    let op = if pushed_val == access.elem_val && region_nodes(module, true_rid).len() == 1 {
        StreamStageOp::Where
    } else {
        StreamStageOp::WhereMap
    };
    Some(AnalyzedStage {
        outer_node: outer_nid,
        theta_node: theta_nid,
        body_region: body_rid,
        output_val,
        op,
        access,
        pred_val: Some(pred_val),
        true_branch: Some(true_rid),
        mapped_val: pushed_val,
        scaffold_nodes: scaffold,
        init_array_node: Some(init_arr_nid),
    })
}

/// Recognizes a terminal `.fold`, `.any`, `.all`, `.none`, or `.find` consumer loop.
pub(super) fn recognize_consumer(
    module: &ZirModule,
    idx: &ModuleIndex,
    parent_region: RegionId,
    outer_nid: NodeId,
) -> Option<AnalyzedConsumer> {
    let (theta_nid, body_rid) = unwrap_guarded_theta(module, outer_nid)?;
    let access = extract_source_access(module, idx, theta_nid, body_rid)?;
    let theta_inputs = node_ins(module, theta_nid);
    let params = region_params(module, body_rid);
    let results = region_results(module, body_rid);
    if theta_inputs.len() != params.len() || results.len() != params.len() + 1 {
        return None;
    }
    let is_stage_builder = theta_inputs[1..].iter().any(|&v| {
        idx.producer(v)
            .is_some_and(|p| node_kind(module, p) == NodeKind::Prim(PrimOp::ArrayMake))
    });
    if params.len() < 2 || params.len() > 3 || is_stage_builder {
        return None;
    }

    let cont_nid = idx.producer(results[0])?;
    let mut scaffold = FxHashSet::default();
    scaffold.insert(access.elem_node);
    scaffold.insert(access.step_node);
    scaffold.insert(cont_nid);

    if let Some((terminal, sc_pred, init_accs, acc_params, next_accs, extra_scaf)) =
        classify_short_circuit(module, idx, theta_inputs, params, results, cont_nid)
    {
        let outer_outputs =
            resolve_consumer_outer_outputs(module, idx, outer_nid, theta_nid, acc_params.len())?;
        scaffold.extend(extra_scaf);
        return Some(AnalyzedConsumer {
            parent_region,
            outer_node: outer_nid,
            theta_node: theta_nid,
            body_region: body_rid,
            terminal,
            access,
            init_accs,
            acc_params,
            next_accs,
            sc_pred: Some(sc_pred),
            scaffold_nodes: scaffold,
            outer_outputs,
        });
    }

    if node_kind(module, cont_nid) != NodeKind::Prim(PrimOp::Lt) {
        return None;
    }
    let has_trailing_state = params.len() == 3
        && matches!(
            module.edge_fact(params[2]).map(|f| &f.ty),
            Some(zed_zir::ZirType::State(_))
        );
    if params.len() != 2 && !has_trailing_state {
        return None;
    }
    let outer_outputs = if has_trailing_state {
        node_outs(module, outer_nid).to_vec()
    } else {
        resolve_consumer_outer_outputs(module, idx, outer_nid, theta_nid, 1)?
    };
    Some(AnalyzedConsumer {
        parent_region,
        outer_node: outer_nid,
        theta_node: theta_nid,
        body_region: body_rid,
        terminal: StreamTerminalKind::Fold,
        access,
        init_accs: vec![theta_inputs[1]],
        acc_params: vec![params[1]],
        next_accs: vec![results[2]],
        sc_pred: None,
        scaffold_nodes: scaffold,
        outer_outputs,
    })
}

fn resolve_consumer_outer_outputs(
    module: &ZirModule,
    idx: &ModuleIndex,
    outer_nid: NodeId,
    theta_nid: NodeId,
    acc_arity: usize,
) -> Option<Vec<ValueId>> {
    let theta_outs = node_outs(module, theta_nid);
    if theta_outs.len() != 1 + acc_arity {
        return None;
    }
    if outer_nid == theta_nid {
        let idx_uses = idx
            .use_counts
            .get(theta_outs[0].index())
            .copied()
            .unwrap_or(0);
        return (idx_uses == 0).then(|| theta_outs[1..].to_vec());
    }
    let outer_outputs = node_outs(module, outer_nid);
    if outer_outputs.len() != acc_arity {
        return None;
    }
    let NodeKind::Gamma { branches } = node_kind(module, outer_nid) else {
        return None;
    };
    let brs = gamma_brs(module, branches);
    if brs.len() != 2 || region_results(module, brs[1]) != &theta_outs[1..] {
        return None;
    }
    Some(outer_outputs.to_vec())
}

type ShortCircuitInfo = (
    StreamTerminalKind,
    ValueId,
    Vec<ValueId>,
    Vec<ValueId>,
    Vec<ValueId>,
    Vec<NodeId>,
);

fn extract_sc_pair(
    module: &ZirModule,
    idx: &ModuleIndex,
    cont_nid: NodeId,
) -> Option<(ValueId, NodeId)> {
    let ins = node_ins(module, cont_nid);
    match node_kind(module, cont_nid) {
        NodeKind::Prim(PrimOp::And) if ins.len() == 2 => {
            for (k, b) in [(ins[0], ins[1]), (ins[1], ins[0])] {
                if let Some(bn) = idx.producer(b)
                    && node_kind(module, bn) == NodeKind::Prim(PrimOp::Lt)
                {
                    return Some((k, bn));
                }
            }
            None
        }
        NodeKind::Gamma { branches } if !ins.is_empty() => {
            let brs = gamma_brs(module, branches);
            if brs.len() != 2 {
                return None;
            }
            let (r0, r1) = (
                region_results(module, brs[0]),
                region_results(module, brs[1]),
            );
            if r0.len() != 1
                || r1.len() != 1
                || !matches!(idx.const_of(module, r0[0]), Some(ConstVal::Bool(false)))
            {
                return None;
            }
            if let Some(bn) = idx.producer(ins[0])
                && node_kind(module, bn) == NodeKind::Prim(PrimOp::Lt)
            {
                return Some((r1[0], bn));
            }
            if let Some(bn) = idx.producer(r1[0])
                && node_kind(module, bn) == NodeKind::Prim(PrimOp::Lt)
            {
                return Some((ins[0], bn));
            }
            None
        }
        _ => None,
    }
}

fn classify_short_circuit(
    module: &ZirModule,
    idx: &ModuleIndex,
    theta_inputs: &[ValueId],
    params: &[ValueId],
    results: &[ValueId],
    cont_nid: NodeId,
) -> Option<ShortCircuitInfo> {
    let (keep_val, bounds_nid) = extract_sc_pair(module, idx, cont_nid)?;
    let ConstVal::Bool(init_bool) = *idx.const_of(module, *theta_inputs.get(1)?)? else {
        return None;
    };
    let extra = vec![bounds_nid];
    if !init_bool {
        classify_sc_false_init(module, idx, theta_inputs, params, results, keep_val, extra)
    } else {
        classify_sc_true_init(module, idx, theta_inputs, params, results, keep_val, extra)
    }
}

fn classify_sc_false_init(
    module: &ZirModule,
    idx: &ModuleIndex,
    theta_inputs: &[ValueId],
    params: &[ValueId],
    results: &[ValueId],
    keep_val: ValueId,
    mut extra: Vec<NodeId>,
) -> Option<ShortCircuitInfo> {
    let next_flag = results[2];
    let keep_nid = idx.producer(keep_val)?;
    let k_ins = node_ins(module, keep_nid);
    if node_kind(module, keep_nid) != NodeKind::Prim(PrimOp::Not)
        || k_ins.first().copied() != Some(next_flag)
    {
        return None;
    }
    let hit = k_ins[0];
    extra.push(keep_nid);
    if params.len() == 3 && results.len() == 4 {
        extra.extend(idx.producer(results[3]));
        return Some((
            StreamTerminalKind::Find,
            hit,
            vec![theta_inputs[1], theta_inputs[2]],
            vec![params[1], params[2]],
            vec![results[2], results[3]],
            extra,
        ));
    }
    if params.len() != 2 || results.len() != 3 {
        return None;
    }
    Some((
        StreamTerminalKind::Any,
        hit,
        vec![theta_inputs[1]],
        vec![params[1]],
        vec![next_flag],
        extra,
    ))
}

fn classify_sc_true_init(
    module: &ZirModule,
    idx: &ModuleIndex,
    theta_inputs: &[ValueId],
    params: &[ValueId],
    results: &[ValueId],
    keep_val: ValueId,
    mut extra: Vec<NodeId>,
) -> Option<ShortCircuitInfo> {
    if params.len() != 2 || results.len() != 3 {
        return None;
    }
    let next_flag = results[2];
    if keep_val != next_flag {
        return None;
    }
    if let Some(nf_nid) = idx.producer(next_flag)
        && node_kind(module, nf_nid) == NodeKind::Prim(PrimOp::Not)
    {
        let hit = node_ins(module, nf_nid)[0];
        extra.push(nf_nid);
        return Some((
            StreamTerminalKind::None,
            hit,
            vec![theta_inputs[1]],
            vec![params[1]],
            vec![next_flag],
            extra,
        ));
    }
    Some((
        StreamTerminalKind::All,
        next_flag,
        vec![theta_inputs[1]],
        vec![params[1]],
        vec![next_flag],
        extra,
    ))
}

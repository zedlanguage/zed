//! IR rewriting and dead-node neutralization helpers for [`crate::theta_unpack_state`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_span::Span;
use zed_zir::{
    ConstId, ConstVal, EdgeFact, IdSpan, Node, NodeId, NodeKind, PrimOp, RegionId, ValueId,
    ValueOrigin, ZirModule, ZirType,
};

use crate::theta_unpack_state::{
    AggregateShape, NextFieldSource, ThetaUnpackReport, UnpackPlan, collect_aggregate_projections,
    detect_theta_plans, extract_const_atom,
};
use crate::wave_o8_util::{
    alloc_value, push_child_regions, push_value_pool, rewrite_uses_in_region_tree,
    value_used_in_region_tree,
};

#[derive(Clone, Copy)]
struct ThetaCtx {
    parent_rid: RegionId,
    theta_nid: NodeId,
    body_rid: RegionId,
    span: Span,
}

#[derive(Default)]
struct ThetaRebuild {
    new_inputs: Vec<ValueId>,
    new_outputs: Vec<ValueId>,
    new_params: Vec<ValueId>,
    new_results: Vec<ValueId>,
    pre_nodes: Vec<NodeId>,
    post_nodes: Vec<NodeId>,
    dead_nodes: Vec<NodeId>,
    dead_makes: Vec<(NodeId, ValueId)>,
    proj_substs: Vec<(ValueId, ValueId)>,
}

fn count_uses_in_region_tree(module: &ZirModule, root: RegionId, needle: ValueId) -> usize {
    let (mut count, mut stack) = (0usize, vec![(root, false)]);
    while let Some((rid, _)) = stack.pop() {
        for reg in module.regions.get(rid).as_slice() {
            count += reg.results.iter().filter(|&&v| v == needle).count();
            for &nid in &reg.nodes {
                count += module
                    .node_inputs(nid)
                    .unwrap_or(&[])
                    .iter()
                    .filter(|&&v| v == needle)
                    .count();
                for node in module.nodes.get(nid).as_slice() {
                    push_child_regions(module, node.kind, false, &mut stack);
                }
            }
        }
    }
    count
}

fn try_reuse_local_init_make(
    module: &ZirModule,
    parent_rid: RegionId,
    init_val: ValueId,
    shape: &AggregateShape,
) -> Option<(NodeId, Vec<ValueId>)> {
    let def = module.values.get(init_val)?;
    if def.region != parent_rid || count_uses_in_region_tree(module, parent_rid, init_val) != 1 {
        return None;
    }
    let ValueOrigin::NodeOutput { node: nid, .. } = def.origin else {
        return None;
    };
    let (kind, ins) = (module.nodes.get(nid)?.kind, module.node_inputs(nid)?);
    match (shape, kind) {
        (AggregateShape::Tuple { arity }, NodeKind::Prim(PrimOp::TupleMake))
            if ins.len() == *arity =>
        {
            Some((nid, ins.to_vec()))
        }
        (AggregateShape::Record { keys }, NodeKind::Prim(PrimOp::RecordMake))
            if ins.len() == keys.len() * 2 =>
        {
            let mut vals = Vec::with_capacity(keys.len());
            for &want_sym in keys {
                let idx = (0..keys.len())
                    .find(|&j| extract_const_atom(module, ins[2 * j]) == Some(want_sym))?;
                vals.push(ins[2 * idx + 1]);
            }
            Some((nid, vals))
        }
        _ => None,
    }
}

fn emit_node_with_existing_output(
    module: &mut ZirModule,
    region: RegionId,
    kind: NodeKind,
    inputs: &[ValueId],
    out_v: ValueId,
    span: Span,
) -> NodeId {
    let (in_span, out_span) = (
        push_value_pool(module, inputs),
        push_value_pool(module, &[out_v]),
    );
    let pushed = module.nodes.push(Node {
        region,
        kind,
        inputs: in_span,
        outputs: out_span,
    });
    module.node_spans.push(span);
    if let Some(def) = module.values.get_mut(out_v) {
        def.region = region;
        def.origin = ValueOrigin::NodeOutput {
            node: pushed,
            index: 0,
        };
    }
    pushed
}

fn emit_single_output_node(
    module: &mut ZirModule,
    region: RegionId,
    kind: NodeKind,
    inputs: &[ValueId],
    out_fact: EdgeFact,
    span: Span,
) -> (NodeId, ValueId) {
    let nid = NodeId(u32::try_from(module.nodes.len()).unwrap_or(u32::MAX));
    let out_v = alloc_value(
        module,
        region,
        ValueOrigin::NodeOutput {
            node: nid,
            index: 0,
        },
        out_fact,
    );
    (
        emit_node_with_existing_output(module, region, kind, inputs, out_v, span),
        out_v,
    )
}

fn emit_entry_projections(
    module: &mut ZirModule,
    ctx: ThetaCtx,
    init_val: ValueId,
    shape: &AggregateShape,
    field_facts: &[EdgeFact],
    pre_nodes: &mut Vec<NodeId>,
) -> Vec<ValueId> {
    let mut vals = Vec::with_capacity(field_facts.len());
    for (idx, fact) in field_facts.iter().enumerate() {
        let op = match shape {
            AggregateShape::Tuple { .. } => {
                PrimOp::TupleGet(u32::try_from(idx).unwrap_or(u32::MAX))
            }
            AggregateShape::Record { keys } => PrimOp::RecordGet(keys[idx]),
        };
        let (nid, v) = emit_single_output_node(
            module,
            ctx.parent_rid,
            NodeKind::Prim(op),
            &[init_val],
            fact.clone(),
            ctx.span,
        );
        pre_nodes.push(nid);
        vals.push(v);
    }
    vals
}

fn emit_reconstructed_aggregate(
    module: &mut ZirModule,
    ctx: ThetaCtx,
    shape: &AggregateShape,
    fields: &[ValueId],
    exit_val: ValueId,
    post_nodes: &mut Vec<NodeId>,
) {
    match shape {
        AggregateShape::Tuple { .. } => post_nodes.push(emit_node_with_existing_output(
            module,
            ctx.parent_rid,
            NodeKind::Prim(PrimOp::TupleMake),
            fields,
            exit_val,
            ctx.span,
        )),
        AggregateShape::Record { keys } => {
            let mut args = Vec::with_capacity(keys.len() * 2);
            for (&sym, &fv) in keys.iter().zip(fields.iter()) {
                let cid = module.consts.push(ConstVal::Atom(sym));
                let (knid, kval) = emit_single_output_node(
                    module,
                    ctx.parent_rid,
                    NodeKind::Const(cid),
                    &[],
                    EdgeFact::typed(ZirType::Atom(Some(sym))),
                    ctx.span,
                );
                post_nodes.push(knid);
                args.push(kval);
                args.push(fv);
            }
            post_nodes.push(emit_node_with_existing_output(
                module,
                ctx.parent_rid,
                NodeKind::Prim(PrimOp::RecordMake),
                &args,
                exit_val,
                ctx.span,
            ));
        }
    }
}

fn alloc_unpacked_slot_values(
    module: &mut ZirModule,
    ctx: ThetaCtx,
    old_param: ValueId,
    field_facts: &[EdgeFact],
    rb: &mut ThetaRebuild,
) -> (Vec<ValueId>, Vec<ValueId>) {
    let (mut slot_params, mut slot_exits) = (
        Vec::with_capacity(field_facts.len()),
        Vec::with_capacity(field_facts.len()),
    );
    for (f_idx, fact) in field_facts.iter().enumerate() {
        let p_vid = if f_idx == 0 {
            if let Some(ef) = module.edge_facts.get_mut(old_param.index()) {
                *ef = fact.clone();
            }
            old_param
        } else {
            alloc_value(
                module,
                ctx.body_rid,
                ValueOrigin::RegionParam {
                    region: ctx.body_rid,
                    index: u32::try_from(rb.new_params.len()).unwrap_or(u32::MAX),
                },
                fact.clone(),
            )
        };
        let o_vid = alloc_value(
            module,
            ctx.parent_rid,
            ValueOrigin::NodeOutput {
                node: ctx.theta_nid,
                index: u32::try_from(rb.new_outputs.len()).unwrap_or(u32::MAX),
            },
            fact.clone(),
        );
        slot_params.push(p_vid);
        slot_exits.push(o_vid);
        rb.new_params.push(p_vid);
        rb.new_outputs.push(o_vid);
    }
    (slot_params, slot_exits)
}

fn apply_slot_unpack(
    module: &mut ZirModule,
    ctx: ThetaCtx,
    plan: UnpackPlan,
    slot_vals: (ValueId, ValueId, ValueId),
    rb: &mut ThetaRebuild,
    report: &mut ThetaUnpackReport,
) {
    let (init_val, old_param, exit_val) = slot_vals;
    let init_fields = if let Some((dead_init, vals)) =
        try_reuse_local_init_make(module, ctx.parent_rid, init_val, &plan.shape)
    {
        rb.dead_nodes.push(dead_init);
        vals
    } else {
        emit_entry_projections(
            module,
            ctx,
            init_val,
            &plan.shape,
            &plan.field_facts,
            &mut rb.pre_nodes,
        )
    };
    let (slot_params, slot_exits) =
        alloc_unpacked_slot_values(module, ctx, old_param, &plan.field_facts, rb);
    rb.new_inputs.extend_from_slice(&init_fields);
    for src in plan.next_fields {
        rb.new_results.push(match src {
            NextFieldSource::Value(v) => v,
            NextFieldSource::SelfParam(idx) => slot_params[idx],
        });
    }
    for (proj_rid, proj_nid, proj_out, f_idx) in plan.proj_nodes {
        rewrite_uses_in_region_tree(module, proj_rid, proj_out, slot_params[f_idx]);
        rb.proj_substs.push((proj_out, slot_params[f_idx]));
        rb.dead_nodes.push(proj_nid);
        report.projections_folded += 1;
    }
    rb.dead_makes.extend(plan.make_nids);
    if let Some(exit_projs) =
        collect_aggregate_projections(module, ctx.parent_rid, exit_val, &plan.shape, None, false)
    {
        for (proj_rid, proj_nid, proj_out, f_idx) in exit_projs {
            rewrite_uses_in_region_tree(module, proj_rid, proj_out, slot_exits[f_idx]);
            rb.dead_nodes.push(proj_nid);
            report.projections_folded += 1;
        }
        let unit_cid = module.consts.push(ConstVal::Unit);
        let k = NodeKind::Const(unit_cid);
        let nid =
            emit_node_with_existing_output(module, ctx.parent_rid, k, &[], exit_val, ctx.span);
        if let Some(ef) = module.edge_facts.get_mut(exit_val.index()) {
            *ef = EdgeFact::typed(ZirType::Unit);
        }
        rb.post_nodes.push(nid);
    } else {
        emit_reconstructed_aggregate(
            module,
            ctx,
            &plan.shape,
            &slot_exits,
            exit_val,
            &mut rb.post_nodes,
        );
    }
    report.slots_unpacked += 1;
    report.fields_unpacked += plan.field_facts.len();
}

fn neutralize_dead_node(module: &mut ZirModule, nid: NodeId, unit_cid: ConstId) {
    let outs: Vec<ValueId> = module.node_outputs(nid).unwrap_or(&[]).to_vec();
    if let Some(node) = module.nodes.get_mut(nid) {
        node.kind = NodeKind::Const(unit_cid);
        node.inputs = IdSpan::new(0, 0);
    }
    for vid in outs {
        if let Some(ef) = module.edge_facts.get_mut(vid.index()) {
            *ef = EdgeFact::typed(ZirType::Unit);
        }
    }
}

fn sync_body_return_inputs(module: &mut ZirModule, body_rid: RegionId) {
    let (nodes, results) = module
        .regions
        .get(body_rid)
        .map(|r| (r.nodes.clone(), r.results.clone()))
        .unwrap_or_default();
    for nid in nodes {
        if matches!(
            module.nodes.get(nid).map(|n| n.kind),
            Some(NodeKind::Return)
        ) {
            let sp = push_value_pool(module, &results);
            if let Some(n) = module.nodes.get_mut(nid) {
                n.inputs = sp;
            }
        }
    }
}

pub(crate) fn unpack_single_theta(
    module: &mut ZirModule,
    parent_rid: RegionId,
    theta_nid: NodeId,
    body_rid: RegionId,
    report: &mut ThetaUnpackReport,
) {
    let plans = detect_theta_plans(module, theta_nid, body_rid);
    if plans.is_empty() {
        return;
    }
    let span = module
        .node_spans
        .get(theta_nid.index())
        .copied()
        .unwrap_or_else(Span::synthetic);
    let old_inputs = module.node_inputs(theta_nid).unwrap_or(&[]).to_vec();
    let old_outputs = module.node_outputs(theta_nid).unwrap_or(&[]).to_vec();
    let (old_params, old_results) = module
        .regions
        .get(body_rid)
        .map(|r| (r.params.clone(), r.results.clone()))
        .unwrap_or_default();
    let mut plan_by_slot: FastHashMap<usize, UnpackPlan> =
        plans.into_iter().map(|p| (p.slot, p)).collect();
    let mut rb = ThetaRebuild {
        new_results: vec![old_results[0]],
        ..ThetaRebuild::default()
    };
    let ctx = ThetaCtx {
        parent_rid,
        theta_nid,
        body_rid,
        span,
    };
    for slot in 0..old_params.len() {
        if let Some(plan) = plan_by_slot.remove(&slot) {
            apply_slot_unpack(
                module,
                ctx,
                plan,
                (old_inputs[slot], old_params[slot], old_outputs[slot]),
                &mut rb,
                report,
            );
        } else {
            rb.new_inputs.push(old_inputs[slot]);
            rb.new_outputs.push(old_outputs[slot]);
            rb.new_params.push(old_params[slot]);
            rb.new_results.push(old_results[slot + 1]);
        }
    }
    commit_theta_unpack(module, ctx, &rb, report);
}

fn commit_theta_unpack(
    module: &mut ZirModule,
    ctx: ThetaCtx,
    rb: &ThetaRebuild,
    report: &mut ThetaUnpackReport,
) {
    for (idx, &p_vid) in rb.new_params.iter().enumerate() {
        if let Some(def) = module.values.get_mut(p_vid) {
            def.origin = ValueOrigin::RegionParam {
                region: ctx.body_rid,
                index: u32::try_from(idx).unwrap_or(u32::MAX),
            };
        }
    }
    for (idx, &o_vid) in rb.new_outputs.iter().enumerate() {
        if let Some(def) = module.values.get_mut(o_vid) {
            def.origin = ValueOrigin::NodeOutput {
                node: ctx.theta_nid,
                index: u32::try_from(idx).unwrap_or(u32::MAX),
            };
        }
    }
    let (in_span, out_span) = (
        push_value_pool(module, &rb.new_inputs),
        push_value_pool(module, &rb.new_outputs),
    );
    if let Some(node) = module.nodes.get_mut(ctx.theta_nid) {
        node.inputs = in_span;
        node.outputs = out_span;
    }
    if let Some(body_reg) = module.regions.get_mut(ctx.body_rid) {
        body_reg.params = rb.new_params.clone();
        let mut new_results = rb.new_results.clone();
        for &(from, to) in &rb.proj_substs {
            for res in &mut new_results {
                if *res == from {
                    *res = to;
                }
            }
        }
        body_reg.results = new_results;
    }
    sync_body_return_inputs(module, ctx.body_rid);
    let unit_cid = module.consts.push(ConstVal::Unit);
    for &nid in &rb.dead_nodes {
        neutralize_dead_node(module, nid, unit_cid);
    }
    for &(make_nid, make_val) in &rb.dead_makes {
        if !value_used_in_region_tree(module, ctx.body_rid, make_val) {
            neutralize_dead_node(module, make_nid, unit_cid);
            report.aggregates_eliminated += 1;
        }
    }
    if let Some(preg) = module.regions.get_mut(ctx.parent_rid) {
        let mut rebuilt =
            Vec::with_capacity(preg.nodes.len() + rb.pre_nodes.len() + rb.post_nodes.len());
        for &nid in &preg.nodes {
            if nid == ctx.theta_nid {
                rebuilt.extend_from_slice(&rb.pre_nodes);
                rebuilt.push(ctx.theta_nid);
                rebuilt.extend_from_slice(&rb.post_nodes);
            } else {
                rebuilt.push(nid);
            }
        }
        preg.nodes = rebuilt;
    }
}

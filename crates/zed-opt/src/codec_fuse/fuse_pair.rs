//! Product-automaton pairwise composition (`Stage_A ▷ Stage_B`).
//!
//! Replaces a producer `Theta`'s non-escaping intermediate buffer slot with the
//! consumer `Theta`'s finite state tuple, inlining the consumer's single-element
//! transition at every producer emit site (including inside `Gamma` branches and
//! nested inner `Theta` emit loops).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_span::Span;
use zed_zir::{
    ConstId, ConstVal, EdgeFact, IdSpan, Node, NodeId, NodeKind, RegionId, RegionKind, ValueDef,
    ValueId, ValueOrigin, ZirModule, ZirType,
};

use crate::codec_fuse::cert::CarrierKind;
use crate::codec_fuse::clone::{
    clone_node_into, create_empty_region, push_region_pool, remap_val, splice_node_inputs,
    splice_node_outputs, splice_region_params, splice_region_results,
};
use crate::codec_fuse::emit::{
    EmitSpec, collect_dead_emit_rhs, emit_const_before, emit_const_byte_in_region,
    ensure_init_in_enclosing, recognize_emit_op,
};
use crate::codec_fuse::graph::{ConsumerPlan, ProducerPlan};
use crate::codec_fuse::scan::node_tree_uses_val;
use crate::wave_o8_util::{push_value_pool, rewrite_uses_in_region_tree};

/// Fuses one verified `(prod, cons)` pair in `enclosing` into a single product
/// `Theta` loop, eliminating the intermediate buffer allocation completely.
pub(super) fn fuse_producer_consumer(
    module: &mut ZirModule,
    enclosing: RegionId,
    prod: &ProducerPlan,
    cons: &ConsumerPlan,
) -> Option<()> {
    hoist_independent_nodes_before_prod(module, enclosing, prod.outer_node, cons.outer_node)?;
    let unit_cid = module.consts.push(ConstVal::Unit);
    let mut init_tuple = Vec::with_capacity(cons.state_inits.len() + 1);
    for &iv in &cons.state_inits {
        init_tuple.push(ensure_init_in_enclosing(
            module,
            enclosing,
            cons.cons_t_br,
            prod.outer_node,
            iv,
        )?);
    }
    if cons.early_stop_pred.is_some() {
        let true_val = emit_const_before(
            module,
            enclosing,
            prod.outer_node,
            ConstVal::Bool(true),
            ZirType::Bool,
        );
        init_tuple.push(true_val);
    }
    let state_outs = rewrite_theta_buf_slot(
        module,
        prod.theta_node,
        prod.theta_body,
        prod.buf_slot,
        &init_tuple,
        prod.carrier,
        cons,
        unit_cid,
    )?;
    let outer_state_outs = if prod.outer_node == prod.theta_node {
        state_outs
    } else {
        let (Some(f_br), Some(t_br)) = (prod.guard_false_branch, prod.guard_true_branch) else {
            return None;
        };
        splice_region_results(module, f_br, prod.outer_buf_out_idx, &init_tuple);
        splice_region_results(module, t_br, prod.outer_buf_out_idx, &state_outs);
        splice_node_outputs(module, prod.outer_node, prod.outer_buf_out_idx, &init_tuple)
    };
    let cons_outs = module.node_outputs(cons.outer_node).unwrap_or(&[]).to_vec();
    for (ci, &old_out) in cons_outs.iter().enumerate() {
        let st_pos = cons.outer_out_to_state[ci];
        rewrite_uses_in_region_tree(module, enclosing, old_out, outer_state_outs[st_pos]);
    }
    neutralize_dead_consumer(module, enclosing, prod, cons, unit_cid);
    Some(())
}

pub(super) fn hoist_independent_nodes_before_prod(
    module: &mut ZirModule,
    enclosing: RegionId,
    prod_outer: NodeId,
    cons_outer: NodeId,
) -> Option<()> {
    let nodes = module
        .regions
        .get(enclosing)
        .map_or_else(Vec::new, |r| r.nodes.clone());
    let prod_pos = nodes.iter().position(|&n| n == prod_outer)?;
    let cons_pos = nodes.iter().position(|&n| n == cons_outer)?;
    if cons_pos <= prod_pos {
        return None;
    }
    let mut dep_vals = FastHashSet::default();
    for &v in module.node_outputs(prod_outer).unwrap_or(&[]) {
        dep_vals.insert(v);
    }
    let mut hoist = Vec::new();
    let mut keep_after = Vec::new();
    for &nid in &nodes[(prod_pos + 1)..cons_pos] {
        let depends = dep_vals.iter().any(|&v| node_tree_uses_val(module, nid, v));
        if depends {
            for &v in module.node_outputs(nid).unwrap_or(&[]) {
                dep_vals.insert(v);
            }
            keep_after.push(nid);
        } else {
            hoist.push(nid);
        }
    }
    let mut new_nodes = Vec::with_capacity(nodes.len());
    new_nodes.extend_from_slice(&nodes[..prod_pos]);
    new_nodes.extend_from_slice(&hoist);
    new_nodes.push(prod_outer);
    new_nodes.extend_from_slice(&keep_after);
    new_nodes.extend_from_slice(&nodes[cons_pos..]);
    for r in module.regions.get_mut(enclosing).as_mut_slice() {
        r.nodes = std::mem::take(&mut new_nodes);
    }
    Some(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal ZIR stage rewrite helper"
)]
fn rewrite_theta_buf_slot(
    module: &mut ZirModule,
    theta_node: NodeId,
    theta_body: RegionId,
    buf_slot: usize,
    init_tuple: &[ValueId],
    carrier: CarrierKind,
    cons: &ConsumerPlan,
    unit_cid: ConstId,
) -> Option<Vec<ValueId>> {
    splice_node_inputs(module, theta_node, buf_slot, init_tuple);
    let old_buf_param = *module
        .regions
        .get(theta_body)
        .and_then(|r| r.params.get(buf_slot))?;
    let state_params = splice_region_params(module, theta_body, buf_slot, init_tuple);
    let mut buf_map = FastHashMap::default();
    buf_map.insert(old_buf_param, state_params);
    rewrite_buf_in_region(module, theta_body, &mut buf_map, carrier, cons, unit_cid)?;
    let old_buf_res = *module
        .regions
        .get(theta_body)
        .and_then(|r| r.results.get(buf_slot + 1))?;
    let final_state = buf_map.get(&old_buf_res)?.clone();
    splice_region_results(module, theta_body, buf_slot + 1, &final_state);
    Some(splice_node_outputs(
        module, theta_node, buf_slot, init_tuple,
    ))
}

fn rewrite_buf_in_region(
    module: &mut ZirModule,
    rid: RegionId,
    buf_map: &mut FastHashMap<ValueId, Vec<ValueId>>,
    carrier: CarrierKind,
    cons: &ConsumerPlan,
    unit_cid: ConstId,
) -> Option<()> {
    let orig_nodes = module
        .regions
        .get(rid)
        .map_or_else(Vec::new, |r| r.nodes.clone());
    let dead_rhs = collect_dead_emit_rhs(module, &orig_nodes, buf_map, carrier);
    for r in module.regions.get_mut(rid).as_mut_slice() {
        r.nodes.clear();
    }
    for nid in orig_nodes {
        if dead_rhs.contains(&nid) {
            push_reg_node(module, rid, nid);
            continue;
        }
        let ins = module.node_inputs(nid).unwrap_or(&[]).to_vec();
        let outs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
        let mut tracked = FastHashSet::default();
        for &v in buf_map.keys() {
            tracked.insert(v);
        }
        if let Some(spec) = recognize_emit_op(module, nid, carrier, &tracked)
            && let Some(cur) = buf_map.get(&ins[0]).cloned()
        {
            let next = inline_emit_spec(module, rid, cur, &spec, cons)?;
            neutralize_1out_node(module, nid, unit_cid, ZirType::Unit);
            push_reg_node(module, rid, nid);
            buf_map.insert(outs[0], next);
            continue;
        }
        match module.nodes.get(nid).map(|n| n.kind) {
            Some(NodeKind::Gamma { branches }) => {
                let brs = module.gamma_branches(branches).unwrap_or(&[]).to_vec();
                rewrite_branched_buf_outputs(
                    module, rid, nid, &brs, &outs, buf_map, carrier, cons, unit_cid,
                )?;
            }
            Some(NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            }) => {
                let mut regs = vec![body];
                for arm in module.else_arms(arms).unwrap_or(&[]) {
                    regs.push(arm.handler);
                }
                if let Some(da) = default_arm {
                    regs.push(da);
                }
                rewrite_branched_buf_outputs(
                    module, rid, nid, &regs, &outs, buf_map, carrier, cons, unit_cid,
                )?;
            }
            Some(NodeKind::Theta { body })
                if let Some((slot, cur)) = ins
                    .iter()
                    .enumerate()
                    .find_map(|(i, v)| buf_map.get(v).cloned().map(|c| (i, c))) =>
            {
                let new_outs =
                    rewrite_theta_buf_slot(module, nid, body, slot, &cur, carrier, cons, unit_cid)?;
                buf_map.insert(outs[slot], new_outs);
                push_reg_node(module, rid, nid);
            }
            _ => push_reg_node(module, rid, nid),
        }
    }
    for dead_nid in dead_rhs {
        neutralize_1out_node(module, dead_nid, unit_cid, ZirType::Unit);
    }
    Some(())
}

fn push_reg_node(module: &mut ZirModule, rid: RegionId, nid: NodeId) {
    for r in module.regions.get_mut(rid).as_mut_slice() {
        r.nodes.push(nid);
    }
}

fn inline_emit_spec(
    module: &mut ZirModule,
    dst_region: RegionId,
    mut cur: Vec<ValueId>,
    spec: &EmitSpec,
    cons: &ConsumerPlan,
) -> Option<Vec<ValueId>> {
    match spec {
        EmitSpec::SingleVal(elem) => inline_consumer_step(module, dst_region, &cur, *elem, cons),
        EmitSpec::MultiVals { elems, .. } => {
            for &elem in elems {
                cur = inline_consumer_step(module, dst_region, &cur, elem, cons)?;
            }
            Some(cur)
        }
        EmitSpec::ConstBytes { bytes } => {
            for &b in bytes {
                let bv = emit_const_byte_in_region(module, dst_region, b);
                cur = inline_consumer_step(module, dst_region, &cur, bv, cons)?;
            }
            Some(cur)
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal ZIR stage rewrite helper"
)]
fn rewrite_branched_buf_outputs(
    module: &mut ZirModule,
    rid: RegionId,
    branch_nid: NodeId,
    brs: &[RegionId],
    outs: &[ValueId],
    buf_map: &mut FastHashMap<ValueId, Vec<ValueId>>,
    carrier: CarrierKind,
    cons: &ConsumerPlan,
    unit_cid: ConstId,
) -> Option<()> {
    let mut buf_out_idx: Option<usize> = None;
    let mut branch_states: Vec<Vec<ValueId>> = Vec::with_capacity(brs.len());
    for &br in brs {
        let mut local = buf_map.clone();
        rewrite_buf_in_region(module, br, &mut local, carrier, cons, unit_cid)?;
        let bres = module
            .regions
            .get(br)
            .map_or_else(Vec::new, |r| r.results.clone());
        if let Some((ri, st)) = bres
            .iter()
            .enumerate()
            .find_map(|(ri, v)| local.get(v).cloned().map(|s| (ri, s)))
        {
            buf_out_idx = Some(ri);
            branch_states.push(st);
        }
    }
    if let Some(ri) = buf_out_idx {
        for (&br, st) in brs.iter().zip(branch_states.iter()) {
            splice_region_results(module, br, ri, st);
        }
        let new_outs = splice_node_outputs(module, branch_nid, ri, &branch_states[0]);
        buf_map.insert(outs[ri], new_outs);
    }
    push_reg_node(module, rid, branch_nid);
    Some(())
}

fn inline_consumer_step(
    module: &mut ZirModule,
    dst_region: RegionId,
    cur_state: &[ValueId],
    elem_val: ValueId,
    cons: &ConsumerPlan,
) -> Option<Vec<ValueId>> {
    if cons.early_stop_pred.is_some() {
        let k = cons.state_slots.len();
        let cur_active = cur_state[k];
        let f_br = create_empty_region(module, RegionKind::GammaBranch);
        for r in module.regions.get_mut(f_br).as_mut_slice() {
            r.results = cur_state.to_vec();
        }
        let t_br = create_empty_region(module, RegionKind::GammaBranch);
        let mut next_vals = clone_step_body_into(module, t_br, &cur_state[..k], elem_val, cons)?;
        for r in module.regions.get_mut(t_br).as_mut_slice() {
            r.results = std::mem::take(&mut next_vals);
        }
        let br_span = push_region_pool(module, &[f_br, t_br]);
        let in_span = push_value_pool(module, &[cur_active]);
        let g_nid = module.nodes.push(Node {
            region: dst_region,
            kind: NodeKind::Gamma { branches: br_span },
            inputs: in_span,
            outputs: IdSpan::EMPTY,
        });
        module.node_spans.push(Span::synthetic());
        let mut g_outs = Vec::with_capacity(cur_state.len());
        for (idx, &st_v) in cur_state.iter().enumerate() {
            let fact = module
                .edge_facts
                .get(st_v.index())
                .cloned()
                .unwrap_or_default();
            let nv = module.values.push(ValueDef {
                region: dst_region,
                origin: ValueOrigin::NodeOutput {
                    node: g_nid,
                    index: idx as u32,
                },
                name: None,
            });
            module.edge_facts.push(fact);
            g_outs.push(nv);
        }
        let out_span = push_value_pool(module, &g_outs);
        for n in module.nodes.get_mut(g_nid).as_mut_slice() {
            n.outputs = out_span;
        }
        push_reg_node(module, dst_region, g_nid);
        Some(g_outs)
    } else {
        clone_step_body_into(module, dst_region, cur_state, elem_val, cons)
    }
}

fn clone_step_body_into(
    module: &mut ZirModule,
    dst_region: RegionId,
    cur_state: &[ValueId],
    elem_val: ValueId,
    cons: &ConsumerPlan,
) -> Option<Vec<ValueId>> {
    let breg = module.regions.get(cons.theta_body)?;
    let (body_params, body_nodes, body_results) = (
        breg.params.clone(),
        breg.nodes.clone(),
        breg.results.clone(),
    );
    let mut vmap = FastHashMap::default();
    vmap.insert(cons.elem_val, elem_val);
    for (st_pos, &slot) in cons.state_slots.iter().enumerate() {
        vmap.insert(body_params[slot], cur_state[st_pos]);
    }
    for nid in body_nodes {
        if nid == cons.elem_get_node
            || (!cons.keep_idx_state && nid == cons.next_idx_node)
            || nid == cons.bound_cmp_node
            || cons.cont_and_node == Some(nid)
        {
            continue;
        }
        clone_node_into(module, nid, dst_region, &mut vmap)?;
    }
    let mut out: Vec<ValueId> = cons
        .state_slots
        .iter()
        .map(|&slot| remap_val(&vmap, body_results[slot + 1]))
        .collect();
    if let Some(es) = cons.early_stop_pred {
        out.push(remap_val(&vmap, es));
    }
    Some(out)
}

fn neutralize_1out_node(module: &mut ZirModule, nid: NodeId, cid: ConstId, ty: ZirType) {
    for n in module.nodes.get_mut(nid).as_mut_slice() {
        n.kind = NodeKind::Const(cid);
        n.inputs = IdSpan::EMPTY;
    }
    for &ov in module.node_outputs(nid).unwrap_or(&[]).to_vec().iter() {
        for ef in module.edge_facts.get_mut(ov.index()).as_mut_slice() {
            **ef = EdgeFact::typed(ty.clone());
        }
    }
}

fn neutralize_dead_consumer(
    module: &mut ZirModule,
    enclosing: RegionId,
    prod: &ProducerPlan,
    cons: &ConsumerPlan,
    unit_cid: ConstId,
) {
    let false_cid = module.consts.push(ConstVal::Bool(false));
    if let Some(NodeKind::ElseHandle { body, arms, .. }) =
        module.nodes.get(cons.elem_get_node).map(|n| n.kind)
    {
        if let Some(inner_get) = module
            .regions
            .get(body)
            .and_then(|r| r.nodes.first().copied())
        {
            if let Some(atom) = module
                .else_arms(arms)
                .and_then(|s| s.first())
                .map(|a| a.atom)
            {
                let atom_cid = module.consts.push(ConstVal::Atom(atom));
                neutralize_1out_node(module, inner_get, atom_cid, ZirType::Atom(Some(atom)));
            } else {
                neutralize_1out_node(module, inner_get, unit_cid, ZirType::Unit);
            }
        }
    } else {
        neutralize_1out_node(module, cons.elem_get_node, unit_cid, ZirType::Unit);
    }
    neutralize_1out_node(module, cons.bound_cmp_node, false_cid, ZirType::Bool);
    neutralize_1out_node(module, cons.len_node, unit_cid, ZirType::Unit);
    for &gc in cons.guard_cond_node.as_slice() {
        neutralize_1out_node(module, gc, false_cid, ZirType::Bool);
    }
    let init_val = module
        .node_outputs(prod.init_buf_node)
        .and_then(|o| o.first().copied());
    for &iv in init_val.as_slice() {
        let still_used = module.regions.get(enclosing).is_some_and(|r| {
            r.results.contains(&iv) || r.nodes.iter().any(|&n| node_tree_uses_val(module, n, iv))
        });
        if !still_used {
            neutralize_1out_node(module, prod.init_buf_node, unit_cid, ZirType::Unit);
        }
    }
}

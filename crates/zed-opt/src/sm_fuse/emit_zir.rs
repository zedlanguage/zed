//! Low-level ZIR region/node constructors, repositioning, pruning, and call inlining.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, IdSpan, Node, NodeId, NodeKind, PrimOp, Region, RegionId,
    RegionKind, ValueId, ValueOrigin, ZirModule, ZirType,
};

use super::product::ProductCandidate;
use crate::inline_small_clone::{
    alloc_value_pub, apply_subst_in_region_tree, commit_inlined_module, resolve_subst,
};

use super::emit::{CollState, EmitCtx, rewrite_producer_region};
use super::emit_helpers::clone_plain_node;

pub(super) fn new_region(module: &mut ZirModule, kind: RegionKind) -> RegionId {
    module.regions.push(Region {
        kind,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    })
}

pub(super) fn emit_const_bool(
    module: &mut ZirModule,
    rid: RegionId,
    val: bool,
    span: Span,
) -> ValueId {
    let cid = module.consts.push(ConstVal::Bool(val));
    emit_raw_node(
        module,
        rid,
        NodeKind::Const(cid),
        &[],
        &[EdgeFact::typed(ZirType::Bool)],
        span,
    )
    .1[0]
}

pub(super) fn emit_prim_node(
    module: &mut ZirModule,
    rid: RegionId,
    op: PrimOp,
    ins: &[ValueId],
    fact: EdgeFact,
    span: Span,
) -> ValueId {
    emit_raw_node(module, rid, NodeKind::Prim(op), ins, &[fact], span).1[0]
}

pub(super) fn emit_theta_node(
    module: &mut ZirModule,
    rid: RegionId,
    body: RegionId,
    ins: &[ValueId],
    facts: &[EdgeFact],
    span: Span,
) -> (NodeId, Vec<ValueId>) {
    emit_raw_node(module, rid, NodeKind::Theta { body }, ins, facts, span)
}

pub(super) fn emit_gamma_node(
    module: &mut ZirModule,
    rid: RegionId,
    pred: ValueId,
    forwarded: &[ValueId],
    branches: &[RegionId],
    facts: &[EdgeFact],
    span: Span,
) -> (NodeId, Vec<ValueId>) {
    let br_start = module.region_pool.len() as u32;
    module.region_pool.extend_from_slice(branches);
    let br_span = IdSpan::new(br_start, branches.len() as u32);
    let mut all_ins = Vec::with_capacity(1 + forwarded.len());
    all_ins.push(pred);
    all_ins.extend_from_slice(forwarded);
    emit_raw_node(
        module,
        rid,
        NodeKind::Gamma { branches: br_span },
        &all_ins,
        facts,
        span,
    )
}

fn emit_raw_node(
    module: &mut ZirModule,
    rid: RegionId,
    kind: NodeKind,
    ins: &[ValueId],
    facts: &[EdgeFact],
    span: Span,
) -> (NodeId, Vec<ValueId>) {
    let in_start = module.value_pool.len() as u32;
    module.value_pool.extend_from_slice(ins);
    let in_span = IdSpan::new(in_start, ins.len() as u32);
    let nid = module.nodes.push(Node {
        region: rid,
        kind,
        inputs: in_span,
        outputs: IdSpan::EMPTY,
    });
    module.node_spans.push(span);
    let out_start = module.value_pool.len() as u32;
    let mut outs = Vec::with_capacity(facts.len());
    for (idx, fact) in facts.iter().enumerate() {
        let v = alloc_value_pub(
            module,
            rid,
            ValueOrigin::NodeOutput {
                node: nid,
                index: idx as u32,
            },
            None,
            fact.clone(),
        );
        module.value_pool.push(v);
        outs.push(v);
    }
    let out_span = IdSpan::new(out_start, outs.len() as u32);
    let _ = module.nodes.get_mut(nid).map(|n| n.outputs = out_span);
    let _ = module.regions.get_mut(rid).map(|r| r.nodes.push(nid));
    (nid, outs)
}

pub(super) fn reposition_fused_nodes(
    module: &mut ZirModule,
    rid: RegionId,
    anchor: NodeId,
    extra: Option<NodeId>,
    pre_nodes: &[NodeId],
    fused: NodeId,
) {
    let const_nodes: Vec<NodeId> = module
        .regions
        .get(rid)
        .map(|r| {
            r.nodes
                .iter()
                .copied()
                .filter(|&n| {
                    matches!(
                        module.nodes.get(n).map(|x| x.kind),
                        Some(NodeKind::Const(_))
                    )
                })
                .collect()
        })
        .unwrap_or_default();
    let const_set: FastHashSet<NodeId> = const_nodes.iter().copied().collect();
    let _ = module.regions.get_mut(rid).map(|reg| {
        reg.nodes.retain(|n| !const_set.contains(n));
        let pre_set: FastHashSet<NodeId> = pre_nodes.iter().copied().collect();
        reg.nodes
            .retain(|&n| n != fused && Some(n) != extra && !pre_set.contains(&n));
        let mut new_order = Vec::with_capacity(const_nodes.len() + reg.nodes.len() + 2);
        new_order.extend_from_slice(&const_nodes);
        let mut inserted = false;
        for &n in &reg.nodes {
            if n == anchor && !inserted {
                for pn in pre_nodes.iter().copied().chain(extra) {
                    if !const_set.contains(&pn) {
                        new_order.push(pn);
                    }
                }
                new_order.push(fused);
                inserted = true;
            }
            new_order.push(n);
        }
        reg.nodes = new_order;
    });
}

/// Iteratively removes unused pure nodes (e.g., dead `ArrayMake`, `ArrayLen` guards)
/// in `rid` after substitution.
pub(super) fn prune_dead_pure_nodes_in_region(
    module: &mut ZirModule,
    rid: RegionId,
    func_body: RegionId,
) {
    loop {
        let mut used: FastHashSet<ValueId> = FastHashSet::default();
        let mut stack = vec![func_body];
        while let Some(cur) = stack.pop() {
            let _ = module.regions.get(cur).map(|r| {
                used.extend(&r.results);
                for &nid in &r.nodes {
                    used.extend(module.node_inputs(nid).unwrap_or(&[]));
                    let _ = module.nodes.get(nid).map(|n| {
                        crate::inline_small_clone::push_child_regions(module, n.kind, &mut stack);
                    });
                }
            });
        }
        let to_remove: Vec<NodeId> = module
            .regions
            .get(rid)
            .into_iter()
            .flat_map(|reg| reg.nodes.iter().copied())
            .filter(|&nid| {
                let pure = matches!(
                    module.nodes.get(nid).map(|n| n.kind),
                    Some(NodeKind::Const(_) | NodeKind::Prim(_) | NodeKind::Gamma { .. })
                );
                let outs = module.node_outputs(nid).unwrap_or(&[]);
                pure && outs.iter().all(|v| !used.contains(v))
            })
            .collect();
        if to_remove.is_empty() {
            break;
        }
        let rem_set: FastHashSet<NodeId> = to_remove.into_iter().collect();
        let _ = module
            .regions
            .get_mut(rid)
            .map(|reg| reg.nodes.retain(|n| !rem_set.contains(n)));
    }
}

/// Inlines a single direct call `Apply { target: Direct(callee) }` inside `region`.
pub(crate) fn inline_direct_call_in_region(
    module: &mut ZirModule,
    func: FuncId,
    region: RegionId,
    call_nid: NodeId,
    callee: FuncId,
) -> Option<()> {
    let call_ins = module.node_inputs(call_nid)?.to_vec();
    let call_outs = module.node_outputs(call_nid)?.to_vec();
    let callee_body = module.funcs.get(callee)?.body;
    let callee_reg = module.regions.get(callee_body)?;
    let callee_params = callee_reg.params.clone();
    let callee_results = callee_reg.results.clone();
    let callee_nodes = callee_reg.nodes.clone();
    if call_ins.len() != callee_params.len() || call_outs.len() != callee_results.len() {
        return None;
    }

    let before_len = module.regions.get(region)?.nodes.len();
    let mut val_map: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    for (&p, &arg) in callee_params.iter().zip(call_ins.iter()) {
        val_map.insert(p, arg);
    }
    for cn in callee_nodes {
        clone_plain_node(module, cn, region, &mut val_map)?;
    }

    // Move newly appended nodes right before call_nid and drop call_nid.
    let _ = module.regions.get_mut(region).map(|reg| {
        let added: Vec<NodeId> = reg.nodes.drain(before_len..).collect();
        let _ = reg.nodes.iter().position(|&n| n == call_nid).map(|pos| {
            reg.nodes.remove(pos);
            for (offset, nid) in added.into_iter().enumerate() {
                reg.nodes.insert(pos + offset, nid);
            }
        });
    });

    let mut subst = FastHashMap::default();
    for (&co, &cr) in call_outs.iter().zip(callee_results.iter()) {
        subst.insert(co, resolve_subst(&val_map, cr));
    }
    let func_body = module.funcs.get(func)?.body;
    apply_subst_in_region_tree(module, func_body, &subst);
    Some(())
}

pub(super) fn emit_fused_outer_loop(
    module: &mut ZirModule,
    cand: &ProductCandidate,
    fused_body: RegionId,
    fused_inits: &[ValueId],
    fused_facts: &[EdgeFact],
    span: Span,
) -> (NodeId, Vec<ValueId>) {
    if let Some(guard_pred) = cand.producer.guard_pred {
        let br_zero = new_region(module, RegionKind::GammaBranch);
        let _ = module
            .regions
            .get_mut(br_zero)
            .map(|r| r.results = fused_inits.to_vec());
        let br_run = new_region(module, RegionKind::GammaBranch);
        let (_, theta_outs) =
            emit_theta_node(module, br_run, fused_body, fused_inits, fused_facts, span);
        let _ = module
            .regions
            .get_mut(br_run)
            .map(|r| r.results = theta_outs);
        emit_gamma_node(
            module,
            cand.region,
            guard_pred,
            &[],
            &[br_zero, br_run],
            fused_facts,
            span,
        )
    } else {
        emit_theta_node(
            module,
            cand.region,
            fused_body,
            fused_inits,
            fused_facts,
            span,
        )
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "fused loop wiring takes slot maps and init nodes"
)]
pub(super) fn finalize_fused_wiring(
    module: &mut ZirModule,
    cand: &ProductCandidate,
    fused_outer: NodeId,
    fused_outs: &[ValueId],
    pure_p_slots: &[usize],
    kept_c_slots: &[usize],
    init_alive_val: Option<ValueId>,
    init_alive_nodes: &[NodeId],
) -> Option<NodeId> {
    let init_const_node = init_alive_val
        .and_then(|v| super::extract::defining_node(module, v))
        .filter(|&n| {
            cand.consumer
                .early_exit
                .as_ref()
                .is_none_or(|ee| ee.init_alive.is_none())
                && module
                    .nodes
                    .get(n)
                    .is_some_and(|nd| nd.region == cand.region)
        });
    reposition_fused_nodes(
        module,
        cand.region,
        cand.producer.outer_node,
        init_const_node,
        init_alive_nodes,
        fused_outer,
    );
    let c_offset = pure_p_slots.len();
    let mut subst: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    let cons_outs = module.node_outputs(cand.consumer.outer_node)?.to_vec();
    for (outer_i, &c_slot) in cand.consumer.outer_to_theta_out.iter().enumerate() {
        if let Some(pos) = kept_c_slots.iter().position(|&s| s == c_slot) {
            subst.insert(cons_outs[outer_i], fused_outs[c_offset + pos]);
        }
    }
    let prod_outs = module.node_outputs(cand.producer.outer_node)?.to_vec();
    let _ = super::extract::unwrap_loop_node(module, cand.producer.outer_node).map(|p_uw| {
        for (outer_i, &p_slot) in p_uw.out_map.iter().enumerate() {
            if let Some(pos) = pure_p_slots.iter().position(|&s| s == p_slot) {
                subst.insert(prod_outs[outer_i], fused_outs[pos]);
            }
        }
    });
    let func_body = module.funcs.get(cand.func)?.body;
    apply_subst_in_region_tree(module, func_body, &subst);
    let mut dead = FastHashSet::default();
    dead.insert(cand.producer.outer_node);
    dead.insert(cand.consumer.outer_node);
    for &ln in &cand.consumer.len_nodes {
        dead.insert(ln);
    }
    let _ = module
        .regions
        .get_mut(cand.region)
        .map(|reg| reg.nodes.retain(|n| !dead.contains(n)));
    prune_dead_pure_nodes_in_region(module, cand.region, func_body);
    commit_inlined_module(module);
    Some(fused_outer)
}

pub(super) struct FusedBodyCtx<'a> {
    pub(super) cand: &'a ProductCandidate,
    pub(super) fused_body: RegionId,
    pub(super) fused_params: &'a [ValueId],
    pub(super) pure_p_slots: &'a [usize],
    pub(super) kept_c_slots: &'a [usize],
    pub(super) c_facts: &'a [EdgeFact],
    pub(super) has_early_exit: bool,
    pub(super) span: Span,
}

pub(super) fn populate_fused_body(
    module: &mut ZirModule,
    bctx: &mut FusedBodyCtx<'_>,
    p_body_params: &[ValueId],
    p_body_results: &[ValueId],
    bool_fact: &EdgeFact,
) -> Option<()> {
    let mut val_map: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    for &(bp, outer) in &bctx.cand.producer.gamma_param_map {
        val_map.insert(bp, outer);
    }
    for (k, &s) in bctx.pure_p_slots.iter().enumerate() {
        val_map.insert(p_body_params[s], bctx.fused_params[k]);
    }
    let c_offset = bctx.pure_p_slots.len();
    let init_c_params = bctx.fused_params[c_offset..c_offset + bctx.kept_c_slots.len()].to_vec();
    let init_alive_param = bctx
        .has_early_exit
        .then(|| *bctx.fused_params.last().unwrap_or(&ValueId(0)));
    let mut coll_map: FastHashMap<ValueId, CollState> = FastHashMap::default();
    coll_map.insert(
        p_body_params[bctx.cand.producer.coll_slot],
        CollState {
            c_vals: init_c_params,
            alive: init_alive_param,
        },
    );
    let ctx = EmitCtx {
        consumer: &bctx.cand.consumer,
        kept_c_slots: bctx.kept_c_slots.to_vec(),
        c_facts: bctx.c_facts.to_vec(),
        has_early_exit: bctx.has_early_exit,
        early_exit_short_circuit: bctx.cand.early_exit_short_circuit,
        span: bctx.span,
    };
    rewrite_producer_region(
        module,
        bctx.cand.producer.body_region,
        bctx.fused_body,
        &mut val_map,
        &mut coll_map,
        &ctx,
    )?;
    let cont_a = resolve_subst(&val_map, p_body_results[0]);
    let final_coll = coll_map
        .get(&p_body_results[1 + bctx.cand.producer.coll_slot])?
        .clone();
    let fused_cont = if bctx.cand.early_exit_short_circuit {
        let alive_v = final_coll.alive?;
        emit_prim_node(
            module,
            bctx.fused_body,
            PrimOp::And,
            &[cont_a, alive_v],
            bool_fact.clone(),
            bctx.span,
        )
    } else {
        cont_a
    };
    let mut body_results = Vec::with_capacity(1 + bctx.fused_params.len());
    body_results.push(fused_cont);
    for &s in bctx.pure_p_slots {
        body_results.push(resolve_subst(&val_map, p_body_results[1 + s]));
    }
    body_results.extend_from_slice(&final_coll.c_vals);
    if let Some(av) = final_coll.alive {
        body_results.push(av);
    }
    let _ = module
        .regions
        .get_mut(bctx.fused_body)
        .map(|reg| reg.results = body_results);
    Some(())
}

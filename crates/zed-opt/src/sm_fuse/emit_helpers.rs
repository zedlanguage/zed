//! Low-level ZIR synthesis helpers for Law M4 product state-machine emission.

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_span::Span;
use zed_zir::{
    EdgeFact, IdSpan, Node, NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueId, ValueOrigin,
    ZirModule, ZirType,
};

use crate::inline_small_clone::{alloc_value_pub, resolve_subst};

use super::emit::{CollState, EmitCtx, alloc_fused_body_region, rewrite_producer_region};
use super::emit_zir::{
    emit_const_bool, emit_gamma_node, emit_prim_node, emit_theta_node, new_region,
};

pub(super) fn emit_consumer_step_at_push(
    module: &mut ZirModule,
    dst_rid: RegionId,
    cur: &CollState,
    item_val: ValueId,
    ctx: &EmitCtx<'_>,
) -> Option<CollState> {
    if let Some(alive_v) = cur.alive {
        // Gate consumer step on alive_v: Gamma(alive_v, [br_dead, br_live]).
        let br_dead = new_region(module, RegionKind::GammaBranch);
        let false_v = emit_const_bool(module, br_dead, false, ctx.span);
        let mut dead_res = cur.c_vals.clone();
        dead_res.push(false_v);
        let _ = module
            .regions
            .get_mut(br_dead)
            .map(|r| r.results = dead_res);

        let br_live = new_region(module, RegionKind::GammaBranch);
        let live_state = inline_consumer_body(module, br_live, &cur.c_vals, item_val, ctx)?;
        let mut live_res = live_state.c_vals;
        let _ = live_state.alive.map(|a| live_res.push(a));
        let _ = module
            .regions
            .get_mut(br_live)
            .map(|r| r.results = live_res);

        let mut g_facts = ctx.c_facts.clone();
        g_facts.push(EdgeFact::typed(ZirType::Bool));
        let (_, g_outs) = emit_gamma_node(
            module,
            dst_rid,
            alive_v,
            &[],
            &[br_dead, br_live],
            &g_facts,
            ctx.span,
        );
        let split = ctx.kept_c_slots.len();
        Some(CollState {
            c_vals: g_outs[..split].to_vec(),
            alive: Some(g_outs[split]),
        })
    } else {
        inline_consumer_body(module, dst_rid, &cur.c_vals, item_val, ctx)
    }
}

fn inline_consumer_body(
    module: &mut ZirModule,
    dst_rid: RegionId,
    cur_c_vals: &[ValueId],
    item_val: ValueId,
    ctx: &EmitCtx<'_>,
) -> Option<CollState> {
    let c_body = ctx.consumer.body_region;
    let c_reg = module.regions.get(c_body)?;
    let c_params = c_reg.params.clone();
    let c_nodes = c_reg.nodes.clone();
    let c_results = c_reg.results.clone();

    let mut local_map: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    for &(bp, outer) in &ctx.consumer.gamma_param_map {
        local_map.insert(bp, outer);
    }
    for (pos, &slot) in ctx.kept_c_slots.iter().enumerate() {
        local_map.insert(c_params[slot], cur_c_vals[pos]);
    }
    let skip_cont = ctx
        .consumer
        .early_exit
        .as_ref()
        .map(|ee| &ee.cont_only_nodes);
    let cont_nid = super::extract::defining_node(module, c_results[0]);

    for &nid in &c_nodes {
        if ctx.consumer.item_get_nodes.contains(&nid) {
            let _ = module
                .node_outputs(nid)
                .and_then(|o| o.first())
                .map(|&out| local_map.insert(out, item_val));
            continue;
        }
        if !ctx.consumer.idx_used_in_body && nid == ctx.consumer.idx_inc_node {
            continue;
        }
        if ctx.consumer.len_nodes.contains(&nid)
            || skip_cont.is_some_and(|s| s.contains(&nid))
            || (skip_cont.is_none() && cont_nid == Some(nid))
        {
            continue;
        }
        let _ = clone_plain_node(module, nid, dst_rid, &mut local_map);
    }

    let next_c_vals: Vec<ValueId> = ctx
        .kept_c_slots
        .iter()
        .map(|&s| resolve_subst(&local_map, c_results[1 + s]))
        .collect();
    let next_alive = if let Some(ee) = &ctx.consumer.early_exit {
        if let Some((ar, ref g_args)) = ee.alive_region {
            let ar_reg = module.regions.get(ar)?;
            let ar_params = ar_reg.params.clone();
            let ar_nodes = ar_reg.nodes.clone();
            for (&p, &a) in ar_params.iter().zip(g_args.iter()) {
                local_map.insert(p, resolve_subst(&local_map, a));
            }
            for &an in &ar_nodes {
                let _ = clone_plain_node(module, an, dst_rid, &mut local_map);
            }
        }
        Some(resolve_subst(&local_map, ee.alive_next))
    } else {
        None
    };
    Some(CollState {
        c_vals: next_c_vals,
        alive: next_alive,
    })
}

/// Clones a single non-special ZIR node (including nested `Gamma` / `ElseHandle`) into `dst_rid`.
pub(super) fn clone_plain_node(
    module: &mut ZirModule,
    src_nid: NodeId,
    dst_rid: RegionId,
    val_map: &mut FastHashMap<ValueId, ValueId>,
) -> Option<NodeId> {
    let src_node = *module.nodes.get(src_nid)?;
    let span = module.node_span(src_nid).unwrap_or(Span::synthetic());
    let src_in = module.node_inputs(src_nid).unwrap_or(&[]).to_vec();
    let src_out = module.node_outputs(src_nid).unwrap_or(&[]).to_vec();
    let new_kind = clone_node_kind(module, src_node.kind, val_map);
    let mapped_in: Vec<ValueId> = src_in.iter().map(|&v| resolve_subst(val_map, v)).collect();
    let in_start = module.value_pool.len() as u32;
    module.value_pool.extend_from_slice(&mapped_in);
    let out_start = module.value_pool.len() as u32;
    let new_nid = module.nodes.push(Node {
        kind: new_kind,
        region: dst_rid,
        inputs: IdSpan {
            start: in_start,
            len: mapped_in.len() as u32,
        },
        outputs: IdSpan {
            start: out_start,
            len: src_out.len() as u32,
        },
    });
    if module.node_spans.len() < module.nodes.len() {
        module
            .node_spans
            .resize(module.nodes.len(), Span::synthetic());
    }
    let _ = module
        .node_spans
        .get_mut(new_nid.0 as usize)
        .map(|slot| *slot = span);
    crate::closure_defunc::copy_node_remap_info(module, src_nid, new_nid);
    for (oi, &old_v) in src_out.iter().enumerate() {
        let mut fact = module.edge_fact(old_v).cloned().unwrap_or_default();
        if !matches!(src_node.kind, NodeKind::Const(_)) {
            fact.domain = None;
            fact.fact_addr = None;
        }
        let origin = ValueOrigin::NodeOutput {
            node: new_nid,
            index: oi as u32,
        };
        let nv = alloc_value_pub(module, dst_rid, origin, None, fact);
        module.value_pool.push(nv);
        val_map.insert(old_v, nv);
    }
    let _ = module
        .regions
        .get_mut(dst_rid)
        .map(|r| r.nodes.push(new_nid));
    Some(new_nid)
}

fn clone_sub_region_with_map(
    module: &mut ZirModule,
    src_rid: RegionId,
    outer_map: &FastHashMap<ValueId, ValueId>,
) -> RegionId {
    let kind = module
        .regions
        .get(src_rid)
        .map_or(RegionKind::GammaBranch, |r| r.kind);
    let params = module
        .regions
        .get(src_rid)
        .map_or_else(Vec::new, |r| r.params.clone());
    let results = module
        .regions
        .get(src_rid)
        .map_or_else(Vec::new, |r| r.results.clone());
    let src_nodes = module
        .regions
        .get(src_rid)
        .map_or_else(Vec::new, |r| r.nodes.clone());
    let new_rid = new_region(module, kind);
    let mut local_map = outer_map.clone();
    let mut new_params = Vec::with_capacity(params.len());
    for (i, &p) in params.iter().enumerate() {
        let mut fact = module.edge_fact(p).cloned().unwrap_or_default();
        fact.domain = None;
        fact.fact_addr = None;
        let np = alloc_value_pub(
            module,
            new_rid,
            ValueOrigin::RegionParam {
                region: new_rid,
                index: i as u32,
            },
            None,
            fact,
        );
        local_map.insert(p, np);
        new_params.push(np);
    }
    let _ = module
        .regions
        .get_mut(new_rid)
        .map(|r| r.params = new_params);
    for sn in src_nodes {
        let _ = clone_plain_node(module, sn, new_rid, &mut local_map);
    }
    let new_res: Vec<ValueId> = results
        .iter()
        .map(|&v| resolve_subst(&local_map, v))
        .collect();
    let _ = module.regions.get_mut(new_rid).map(|r| r.results = new_res);
    new_rid
}

fn clone_node_kind(
    module: &mut ZirModule,
    kind: NodeKind,
    val_map: &mut FastHashMap<ValueId, ValueId>,
) -> NodeKind {
    match kind {
        NodeKind::Theta { body } => NodeKind::Theta {
            body: clone_sub_region_with_map(module, body, val_map),
        },
        NodeKind::Gamma { branches } => {
            let brs = module.gamma_branches(branches).unwrap_or(&[]).to_vec();
            let mut new_brs = Vec::with_capacity(brs.len());
            for br in brs {
                new_brs.push(clone_sub_region_with_map(module, br, val_map));
            }
            let start = module.region_pool.len() as u32;
            module.region_pool.extend_from_slice(&new_brs);
            NodeKind::Gamma {
                branches: IdSpan {
                    start,
                    len: new_brs.len() as u32,
                },
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            let new_body = clone_sub_region_with_map(module, body, val_map);
            let orig_arms = module.else_arms(arms).unwrap_or(&[]).to_vec();
            let mut new_arms = Vec::with_capacity(orig_arms.len());
            for mut arm in orig_arms {
                arm.handler = clone_sub_region_with_map(module, arm.handler, val_map);
                new_arms.push(arm);
            }
            let arm_start = module.else_arm_pool.len() as u32;
            module.else_arm_pool.extend_from_slice(&new_arms);
            let new_default = default_arm.map(|dr| clone_sub_region_with_map(module, dr, val_map));
            NodeKind::ElseHandle {
                body: new_body,
                arms: IdSpan {
                    start: arm_start,
                    len: new_arms.len() as u32,
                },
                default_arm: new_default,
            }
        }
        other => other,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "inner theta rewriter threads ZIR maps and consumer state context"
)]
pub(super) fn rewrite_producer_theta(
    module: &mut ZirModule,
    src_nid: NodeId,
    src_body: RegionId,
    src_ins: &[ValueId],
    src_outs: &[ValueId],
    dst_rid: RegionId,
    val_map: &mut FastHashMap<ValueId, ValueId>,
    coll_map: &mut FastHashMap<ValueId, CollState>,
    ctx: &EmitCtx<'_>,
) -> Option<()> {
    let span = module.node_span(src_nid).unwrap_or(ctx.span);
    let coll_slot = src_ins.iter().position(|v| coll_map.contains_key(v))?;
    let init_coll = coll_map.get(&src_ins[coll_slot])?.clone();
    let old_reg = module.regions.get(src_body)?;
    let old_params = old_reg.params.clone();
    let old_results = old_reg.results.clone();
    let pure_slots: Vec<usize> = (0..src_ins.len()).filter(|&s| s != coll_slot).collect();
    let (new_inits, new_facts) =
        build_inner_theta_inits(module, src_ins, &pure_slots, &init_coll, val_map, ctx);
    let (new_body, new_params) = alloc_fused_body_region(module, &new_facts);

    let c_off = pure_slots.len();
    let mut inner_val_map = val_map.clone();
    for (k, &s) in pure_slots.iter().enumerate() {
        inner_val_map.insert(old_params[s], new_params[k]);
    }
    let mut inner_coll_map = FastHashMap::default();
    inner_coll_map.insert(
        old_params[coll_slot],
        CollState {
            c_vals: new_params[c_off..c_off + ctx.kept_c_slots.len()].to_vec(),
            alive: ctx
                .has_early_exit
                .then(|| *new_params.last().unwrap_or(&ValueId(0))),
        },
    );
    rewrite_producer_region(
        module,
        src_body,
        new_body,
        &mut inner_val_map,
        &mut inner_coll_map,
        ctx,
    )?;
    finalize_inner_theta_results(
        module,
        new_body,
        &old_results,
        &pure_slots,
        coll_slot,
        &inner_val_map,
        &inner_coll_map,
        ctx,
        span,
    )?;
    let (_, new_outs) = emit_theta_node(module, dst_rid, new_body, &new_inits, &new_facts, span);
    for (k, &s) in pure_slots.iter().enumerate() {
        val_map.insert(src_outs[s], new_outs[k]);
    }
    let out_c_vals = new_outs[c_off..c_off + ctx.kept_c_slots.len()].to_vec();
    let out_alive = ctx
        .has_early_exit
        .then(|| new_outs[c_off + ctx.kept_c_slots.len()]);
    coll_map.insert(
        src_outs[coll_slot],
        CollState {
            c_vals: out_c_vals,
            alive: out_alive,
        },
    );
    Some(())
}

fn build_inner_theta_inits(
    module: &ZirModule,
    src_ins: &[ValueId],
    pure_slots: &[usize],
    init_coll: &CollState,
    val_map: &FastHashMap<ValueId, ValueId>,
    ctx: &EmitCtx<'_>,
) -> (Vec<ValueId>, Vec<EdgeFact>) {
    let cap = pure_slots.len() + ctx.c_facts.len() + usize::from(ctx.has_early_exit);
    let mut inits = Vec::with_capacity(cap);
    let mut facts = Vec::with_capacity(cap);
    for &s in pure_slots {
        inits.push(resolve_subst(val_map, src_ins[s]));
        let mut f = module.edge_fact(src_ins[s]).cloned().unwrap_or_default();
        f.domain = None;
        f.fact_addr = None;
        facts.push(f);
    }
    inits.extend_from_slice(&init_coll.c_vals);
    facts.extend(ctx.c_facts.iter().cloned());
    if let Some(av) = init_coll.alive {
        inits.push(av);
        facts.push(EdgeFact::typed(ZirType::Bool));
    }
    (inits, facts)
}

#[expect(
    clippy::too_many_arguments,
    reason = "inner theta result finalizer threads slot maps and early-exit context"
)]
fn finalize_inner_theta_results(
    module: &mut ZirModule,
    new_body: RegionId,
    old_results: &[ValueId],
    pure_slots: &[usize],
    coll_slot: usize,
    inner_val_map: &FastHashMap<ValueId, ValueId>,
    inner_coll_map: &FastHashMap<ValueId, CollState>,
    ctx: &EmitCtx<'_>,
    span: Span,
) -> Option<()> {
    let inner_cont = resolve_subst(inner_val_map, old_results[0]);
    let next_coll = inner_coll_map.get(&old_results[1 + coll_slot])?.clone();
    let new_cont = if ctx.early_exit_short_circuit {
        let av = next_coll.alive?;
        emit_prim_node(
            module,
            new_body,
            PrimOp::And,
            &[inner_cont, av],
            EdgeFact::typed(ZirType::Bool),
            span,
        )
    } else {
        inner_cont
    };
    let mut results = Vec::with_capacity(1 + pure_slots.len() + next_coll.c_vals.len() + 1);
    results.push(new_cont);
    for &s in pure_slots {
        results.push(resolve_subst(inner_val_map, old_results[1 + s]));
    }
    results.extend_from_slice(&next_coll.c_vals);
    if let Some(av) = next_coll.alive {
        results.push(av);
    }
    let _ = module
        .regions
        .get_mut(new_body)
        .map(|r| r.results = results);
    Some(())
}

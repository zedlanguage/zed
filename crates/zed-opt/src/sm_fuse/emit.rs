//! Product state-machine ZIR synthesis (`emit`) for Law M4.
//!
//! Transforms a validated [`ProductCandidate`] into a single fused `Theta`
//! (or guarded `Gamma([br_zero, br_run { Theta }])`), inlining consumer steps at
//! every producer `ArrayPush` site (0/1/k emissions per step, nested `Gamma`s,
//! early-exit short-circuiting or failure-preserving drain), and eliminating
//! the intermediate collection completely.

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_span::Span;
use zed_zir::{
    EdgeFact, IdSpan, NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueId, ValueOrigin,
    ZirModule, ZirType,
};

use crate::inline_small_clone::{alloc_value_pub, resolve_subst};

use super::emit_helpers::{clone_plain_node, emit_consumer_step_at_push, rewrite_producer_theta};
pub(crate) use super::emit_zir::inline_direct_call_in_region;
use super::emit_zir::{
    FusedBodyCtx, emit_const_bool, emit_fused_outer_loop, emit_gamma_node, finalize_fused_wiring,
    new_region, populate_fused_body,
};
use super::extract::ConsumerAutomaton;
use super::product::ProductCandidate;

/// Consumer state values carried in place of a producer's intermediate collection.
#[derive(Clone, Debug)]
pub(super) struct CollState {
    /// Values for `kept_c_slots` in canonical order.
    pub(super) c_vals: Vec<ValueId>,
    /// Optional `alive_B` boolean value when consumer has early exit.
    pub(super) alive: Option<ValueId>,
}

/// Shared context for rewriting producer regions during product synthesis.
pub(super) struct EmitCtx<'a> {
    pub(super) consumer: &'a ConsumerAutomaton,
    pub(super) kept_c_slots: Vec<usize>,
    pub(super) c_facts: Vec<EdgeFact>,
    pub(super) has_early_exit: bool,
    pub(super) early_exit_short_circuit: bool,
    pub(super) span: Span,
}

/// Synthesizes the fused product state machine in-place on `module`.
/// Returns `Some(fused_outer_node)` on success, or `None` if synthesis cannot proceed.
pub(crate) fn emit_fused_product(
    module: &mut ZirModule,
    cand: &ProductCandidate,
) -> Option<NodeId> {
    let span = module
        .node_span(cand.producer.outer_node)
        .unwrap_or(Span::synthetic());
    let p_ins = cand.producer.init_values.clone();
    let p_body_reg = module.regions.get(cand.producer.body_region)?;
    let p_body_params = p_body_reg.params.clone();
    let p_body_results = p_body_reg.results.clone();
    let c_ins = cand.consumer.init_values.clone();

    let pure_p_slots: Vec<usize> = (0..p_ins.len())
        .filter(|&s| s != cand.producer.coll_slot)
        .collect();
    let kept_c_slots: Vec<usize> = (0..c_ins.len())
        .filter(|&s| cand.consumer.idx_used_in_body || s != cand.consumer.idx_slot)
        .collect();

    let has_early_exit = cand.consumer.early_exit.is_some();
    let fact_of = |v| {
        let mut f = module.edge_fact(v).cloned().unwrap_or_default();
        f.domain = None;
        f.fact_addr = None;
        f
    };
    let c_facts: Vec<EdgeFact> = kept_c_slots.iter().map(|&s| fact_of(c_ins[s])).collect();
    let p_facts: Vec<EdgeFact> = pure_p_slots.iter().map(|&s| fact_of(p_ins[s])).collect();
    let bool_fact = EdgeFact::typed(ZirType::Bool);

    // Prepare initial values for the fused Theta.
    let mut fused_inits: Vec<ValueId> = pure_p_slots.iter().map(|&s| p_ins[s]).collect();
    for &s in &kept_c_slots {
        fused_inits.push(c_ins[s]);
    }
    let (init_alive_val, init_alive_nodes) =
        materialize_init_alive(module, cand, &mut fused_inits, span)?;

    let mut fused_facts = p_facts;
    fused_facts.extend(c_facts.iter().cloned());
    if has_early_exit {
        fused_facts.push(bool_fact.clone());
    }
    let (fused_body, fused_params) = alloc_fused_body_region(module, &fused_facts);

    let mut body_ctx = FusedBodyCtx {
        cand,
        fused_body,
        fused_params: &fused_params,
        pure_p_slots: &pure_p_slots,
        kept_c_slots: &kept_c_slots,
        c_facts: &c_facts,
        has_early_exit,
        span,
    };
    populate_fused_body(
        module,
        &mut body_ctx,
        &p_body_params,
        &p_body_results,
        &bool_fact,
    )?;
    let (fused_outer, fused_outs) =
        emit_fused_outer_loop(module, cand, fused_body, &fused_inits, &fused_facts, span);
    finalize_fused_wiring(
        module,
        cand,
        fused_outer,
        &fused_outs,
        &pure_p_slots,
        &kept_c_slots,
        init_alive_val,
        &init_alive_nodes,
    )
}

pub(super) fn rewrite_producer_region(
    module: &mut ZirModule,
    src_rid: RegionId,
    dst_rid: RegionId,
    val_map: &mut FastHashMap<ValueId, ValueId>,
    coll_map: &mut FastHashMap<ValueId, CollState>,
    ctx: &EmitCtx<'_>,
) -> Option<()> {
    let src_nodes = module.regions.get(src_rid)?.nodes.clone();
    for src_nid in src_nodes {
        let src_node = *module.nodes.get(src_nid)?;
        let src_ins = module.node_inputs(src_nid).unwrap_or(&[]).to_vec();
        let src_outs = module.node_outputs(src_nid).unwrap_or(&[]).to_vec();
        match src_node.kind {
            NodeKind::Prim(PrimOp::ArrayPush)
                if src_ins.len() == 2 && coll_map.contains_key(&src_ins[0]) =>
            {
                let cur_state = coll_map.get(&src_ins[0])?.clone();
                let item_val = resolve_subst(val_map, src_ins[1]);
                let next_state =
                    emit_consumer_step_at_push(module, dst_rid, &cur_state, item_val, ctx)?;
                let _ = src_outs
                    .first()
                    .map(|&out_v| coll_map.insert(out_v, next_state));
            }
            NodeKind::Gamma { branches } => {
                rewrite_producer_gamma(
                    module, src_nid, branches, &src_ins, &src_outs, dst_rid, val_map, coll_map, ctx,
                );
            }
            NodeKind::Theta { body } if src_ins.iter().any(|v| coll_map.contains_key(v)) => {
                rewrite_producer_theta(
                    module, src_nid, body, &src_ins, &src_outs, dst_rid, val_map, coll_map, ctx,
                )?;
            }
            _ => {
                let _ = clone_plain_node(module, src_nid, dst_rid, val_map);
            }
        }
    }
    Some(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "gamma rewriter threads ZIR maps and context"
)]
fn rewrite_producer_gamma(
    module: &mut ZirModule,
    src_nid: NodeId,
    branches: IdSpan,
    src_ins: &[ValueId],
    src_outs: &[ValueId],
    dst_rid: RegionId,
    val_map: &mut FastHashMap<ValueId, ValueId>,
    coll_map: &mut FastHashMap<ValueId, CollState>,
    ctx: &EmitCtx<'_>,
) {
    let span = module.node_span(src_nid).unwrap_or(ctx.span);
    let brs = module.gamma_branches(branches).unwrap_or(&[]).to_vec();
    let pred = resolve_subst(val_map, src_ins.first().copied().unwrap_or(ValueId(0)));
    let mut fwd_is_coll = Vec::with_capacity(src_ins.len().saturating_sub(1));
    let mut forwarded = Vec::with_capacity(src_ins.len().saturating_sub(1));
    for &v in &src_ins[1..] {
        if let Some(st) = coll_map.get(&v) {
            fwd_is_coll.push(true);
            forwarded.extend_from_slice(&st.c_vals);
            if let Some(av) = st.alive {
                forwarded.push(av);
            }
        } else {
            fwd_is_coll.push(false);
            forwarded.push(resolve_subst(val_map, v));
        }
    }

    let mut new_brs = Vec::with_capacity(brs.len());
    let mut br_coll_flags: Option<Vec<bool>> = None;
    for &br in &brs {
        let (new_br, flags) =
            rewrite_gamma_branch(module, br, &fwd_is_coll, val_map, coll_map, ctx);
        if br_coll_flags.is_none() {
            br_coll_flags = Some(flags);
        }
        new_brs.push(new_br);
    }
    let flags = br_coll_flags.unwrap_or_default();
    let mut out_facts = Vec::new();
    for (oi, &ov) in src_outs.iter().enumerate() {
        if flags.get(oi).copied().unwrap_or(false) {
            out_facts.extend(ctx.c_facts.iter().cloned());
            if ctx.has_early_exit {
                out_facts.push(EdgeFact::typed(ZirType::Bool));
            }
        } else {
            let mut f = module.edge_fact(ov).cloned().unwrap_or_default();
            f.domain = None;
            f.fact_addr = None;
            out_facts.push(f);
        }
    }
    let (_, new_outs) = emit_gamma_node(
        module, dst_rid, pred, &forwarded, &new_brs, &out_facts, span,
    );
    let mut cursor = 0usize;
    for (oi, &ov) in src_outs.iter().enumerate() {
        if flags.get(oi).copied().unwrap_or(false) {
            let c_vals = new_outs[cursor..cursor + ctx.kept_c_slots.len()].to_vec();
            cursor += ctx.kept_c_slots.len();
            let alive = if ctx.has_early_exit {
                let a = new_outs[cursor];
                cursor += 1;
                Some(a)
            } else {
                None
            };
            coll_map.insert(ov, CollState { c_vals, alive });
        } else {
            val_map.insert(ov, new_outs[cursor]);
            cursor += 1;
        }
    }
}

fn rewrite_gamma_branch(
    module: &mut ZirModule,
    br: RegionId,
    fwd_is_coll: &[bool],
    val_map: &FastHashMap<ValueId, ValueId>,
    coll_map: &FastHashMap<ValueId, CollState>,
    ctx: &EmitCtx<'_>,
) -> (RegionId, Vec<bool>) {
    let br_params = module
        .regions
        .get(br)
        .map_or_else(Vec::new, |r| r.params.clone());
    let br_results = module
        .regions
        .get(br)
        .map_or_else(Vec::new, |r| r.results.clone());
    let new_br = new_region(module, RegionKind::GammaBranch);
    let mut br_val_map = val_map.clone();
    let mut br_coll_map = coll_map.clone();
    let mut new_params = Vec::with_capacity(br_params.len());
    for (pi, &old_p) in br_params.iter().enumerate() {
        if fwd_is_coll.get(pi).copied().unwrap_or(false) {
            let c_vals = ctx
                .c_facts
                .iter()
                .map(|cf| push_region_param(module, new_br, &mut new_params, cf.clone()))
                .collect();
            let alive = ctx.has_early_exit.then(|| {
                push_region_param(
                    module,
                    new_br,
                    &mut new_params,
                    EdgeFact::typed(ZirType::Bool),
                )
            });
            br_coll_map.insert(old_p, CollState { c_vals, alive });
        } else {
            let fact = module.edge_fact(old_p).cloned().unwrap_or_default();
            let np = push_region_param(module, new_br, &mut new_params, fact);
            br_val_map.insert(old_p, np);
        }
    }
    let _ = module
        .regions
        .get_mut(new_br)
        .map(|r| r.params = new_params);
    let _ = rewrite_producer_region(module, br, new_br, &mut br_val_map, &mut br_coll_map, ctx);
    let mut flags = Vec::with_capacity(br_results.len());
    let mut new_res = Vec::new();
    for &rv in &br_results {
        if let Some(st) = br_coll_map.get(&rv) {
            flags.push(true);
            new_res.extend_from_slice(&st.c_vals);
            if let Some(av) = st.alive {
                new_res.push(av);
            }
        } else {
            flags.push(false);
            new_res.push(resolve_subst(&br_val_map, rv));
        }
    }
    let _ = module.regions.get_mut(new_br).map(|r| r.results = new_res);
    (new_br, flags)
}

fn push_region_param(
    module: &mut ZirModule,
    region: RegionId,
    params: &mut Vec<ValueId>,
    fact: EdgeFact,
) -> ValueId {
    let index = params.len() as u32;
    let v = alloc_value_pub(
        module,
        region,
        ValueOrigin::RegionParam { region, index },
        None,
        fact,
    );
    params.push(v);
    v
}

fn materialize_init_alive(
    module: &mut ZirModule,
    cand: &ProductCandidate,
    fused_inits: &mut Vec<ValueId>,
    span: Span,
) -> Option<(Option<ValueId>, Vec<NodeId>)> {
    let mut init_alive_nodes = Vec::new();
    let Some(ee) = &cand.consumer.early_exit else {
        return Some((None, init_alive_nodes));
    };
    let v = if let Some((ar, ref g_args)) = ee.init_alive_region {
        let ar_reg = module.regions.get(ar)?;
        let ar_params = ar_reg.params.clone();
        let ar_nodes = ar_reg.nodes.clone();
        let mut amap: FastHashMap<ValueId, ValueId> = FastHashMap::default();
        for (&p, &a) in ar_params.iter().zip(g_args.iter()) {
            amap.insert(p, a);
        }
        for &an in &ar_nodes {
            let _ = clone_plain_node(module, an, cand.region, &mut amap)
                .map(|n| init_alive_nodes.push(n));
        }
        resolve_subst(&amap, ee.init_alive?)
    } else {
        ee.init_alive
            .unwrap_or_else(|| emit_const_bool(module, cand.region, true, span))
    };
    fused_inits.push(v);
    Some((Some(v), init_alive_nodes))
}

pub(super) fn alloc_fused_body_region(
    module: &mut ZirModule,
    fused_facts: &[EdgeFact],
) -> (RegionId, Vec<ValueId>) {
    let fused_body = new_region(module, RegionKind::ThetaBody);
    let mut fused_params = Vec::with_capacity(fused_facts.len());
    for (idx, fact) in fused_facts.iter().enumerate() {
        let origin = ValueOrigin::RegionParam {
            region: fused_body,
            index: idx as u32,
        };
        fused_params.push(alloc_value_pub(
            module,
            fused_body,
            origin,
            None,
            fact.clone(),
        ));
    }
    let _ = module
        .regions
        .get_mut(fused_body)
        .map(|reg| reg.params = fused_params.clone());
    (fused_body, fused_params)
}

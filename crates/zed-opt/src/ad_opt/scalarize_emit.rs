//! Node and region emission helpers for `Theta` and `Gamma` tuple scalarization.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_span::Span;
use zed_zir::{EdgeFact, IdSpan, NodeId, NodeKind, ParamSpec, PrimOp, RegionId, ValueId, ZirType};

use super::{ScalarizeCtx, tuple_make_inputs_matching};
use crate::ad_opt::rebuild::{AdBuilder, CopyJob, emit_copied_node, region_param_specs};
use crate::ad_opt::rebuild_par::alloc_branch_regions;

pub(super) fn expand_tuple_results(
    ctx: &ScalarizeCtx<'_>,
    orig_rid: RegionId,
    results: &[ValueId],
    slots: &[Option<Vec<ZirType>>],
    out: &mut Vec<ValueId>,
) {
    for (&rv, slot) in results.iter().zip(slots.iter()) {
        if let Some(etys) = slot
            && let Some(ins) = tuple_make_inputs_matching(ctx.src, orig_rid, rv, etys)
        {
            out.extend(ins.iter().map(|v| ctx.val_map[v]));
        } else {
            out.push(ctx.val_map[&rv]);
        }
    }
}

pub(super) fn copy_scalarized_node(
    ctx: &mut ScalarizeCtx<'_>,
    b: &mut AdBuilder,
    dst_rid: RegionId,
    nid: NodeId,
    is_crypto: bool,
) {
    let kind = ctx.src.nodes.as_slice()[nid.index()].kind;
    let span = ctx.src.node_span(nid).unwrap_or(Span::synthetic());
    let orig_in = ctx.src.node_inputs(nid).unwrap_or(&[]);
    let orig_out = ctx.src.node_outputs(nid).unwrap_or(&[]);
    if let NodeKind::Prim(PrimOp::TupleGet(idx)) = kind
        && orig_in.len() == 1
        && let Some(elems) = ctx.unboxed_elems.get(&orig_in[0])
        && let Some(&dst_v) = elems.get(idx as usize)
        && let Some(&ov) = orig_out.first()
    {
        ctx.val_map.insert(ov, dst_v);
        return;
    }
    if let NodeKind::Theta { body } = kind
        && let Some(slots) = ctx.plan.theta_slots.get(&nid)
    {
        emit_scalarized_theta(ctx, b, dst_rid, body, orig_in, orig_out, slots, span);
        return;
    }
    if let NodeKind::Gamma { branches } = kind
        && let Some(slots) = ctx.plan.gamma_outs.get(&nid)
    {
        emit_scalarized_gamma(ctx, b, dst_rid, branches, orig_in, orig_out, slots, span);
        return;
    }
    let mapped_in: Vec<ValueId> = orig_in.iter().map(|v| ctx.val_map[v]).collect();
    let out_facts: Vec<EdgeFact> = orig_out
        .iter()
        .map(|&v| {
            ctx.src
                .edge_fact(v)
                .cloned()
                .unwrap_or_else(EdgeFact::unknown)
        })
        .collect();
    let dst_outs = emit_copied_node(
        ctx.src,
        b,
        dst_rid,
        (nid, kind),
        &mapped_in,
        &out_facts,
        span,
        is_crypto,
        &ctx.par_fork_plan_idx,
        &mut ctx.worklist,
    );
    for (&ov, &dv) in orig_out.iter().zip(dst_outs.iter()) {
        ctx.val_map.insert(ov, dv);
    }
}

#[expect(clippy::too_many_arguments, reason = "scalarized Theta emitter")]
fn emit_scalarized_theta(
    ctx: &mut ScalarizeCtx<'_>,
    b: &mut AdBuilder,
    dst_rid: RegionId,
    orig_body: RegionId,
    orig_in: &[ValueId],
    orig_out: &[ValueId],
    slots: &[Option<Vec<ZirType>>],
    span: Span,
) {
    let mut new_ins = Vec::with_capacity(orig_in.len());
    let mut new_param_specs = Vec::with_capacity(orig_in.len());
    let mut new_out_facts = Vec::with_capacity(orig_out.len());
    let orig_specs = region_param_specs(ctx.src, orig_body);
    for (s, slot) in slots.iter().enumerate() {
        let mapped_v = ctx.val_map[&orig_in[s]];
        if let Some(etys) = slot {
            for (j, ety) in etys.iter().enumerate() {
                let ef = EdgeFact::typed(ety.clone());
                let proj = b.emit_prim(
                    dst_rid,
                    PrimOp::TupleGet(j as u32),
                    &[mapped_v],
                    ef.clone(),
                    span,
                );
                new_ins.push(proj);
                new_param_specs.push(ParamSpec::new(ef.clone()));
                new_out_facts.push(ef);
            }
        } else {
            new_ins.push(mapped_v);
            new_param_specs.push(orig_specs[s].clone());
            let ef = ctx
                .src
                .edge_fact(orig_out[s])
                .cloned()
                .unwrap_or_else(EdgeFact::unknown);
            new_out_facts.push(ef);
        }
    }
    let kind = ctx.src.regions.as_slice()[orig_body.index()].kind;
    let (dst_body, dst_params) = b.create_region(kind, &new_param_specs);
    ctx.worklist.push(CopyJob {
        orig_rid: orig_body,
        dst_rid: dst_body,
        dst_params,
    });
    let dst_outs = b.emit_theta(dst_rid, dst_body, &new_ins, &new_out_facts, span);
    let mut o_idx = 0usize;
    for (s, slot) in slots.iter().enumerate() {
        if let Some(etys) = slot {
            let elems = &dst_outs[o_idx..o_idx + etys.len()];
            let ef = ctx
                .src
                .edge_fact(orig_out[s])
                .cloned()
                .unwrap_or_else(EdgeFact::unknown);
            let packed = b.emit_prim(dst_rid, PrimOp::TupleMake, elems, ef, span);
            ctx.val_map.insert(orig_out[s], packed);
            o_idx += etys.len();
        } else {
            ctx.val_map.insert(orig_out[s], dst_outs[o_idx]);
            o_idx += 1;
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "scalarized Gamma emitter")]
fn emit_scalarized_gamma(
    ctx: &mut ScalarizeCtx<'_>,
    b: &mut AdBuilder,
    dst_rid: RegionId,
    branches: IdSpan,
    orig_in: &[ValueId],
    orig_out: &[ValueId],
    slots: &[Option<Vec<ZirType>>],
    span: Span,
) {
    let brs = alloc_branch_regions(
        ctx.src,
        b,
        ctx.src.gamma_branches(branches),
        &mut ctx.worklist,
    );
    let mapped_in: Vec<ValueId> = orig_in.iter().map(|v| ctx.val_map[v]).collect();
    let mut new_out_facts = Vec::with_capacity(orig_out.len());
    for (s, slot) in slots.iter().enumerate() {
        if let Some(etys) = slot {
            for ety in etys {
                new_out_facts.push(EdgeFact::typed(ety.clone()));
            }
        } else {
            let ef = ctx
                .src
                .edge_fact(orig_out[s])
                .cloned()
                .unwrap_or_else(EdgeFact::unknown);
            new_out_facts.push(ef);
        }
    }
    let dst_outs = b.emit_gamma(
        dst_rid,
        mapped_in[0],
        &mapped_in[1..],
        &brs,
        &new_out_facts,
        span,
    );
    let mut o_idx = 0usize;
    for (s, slot) in slots.iter().enumerate() {
        if let Some(etys) = slot {
            let elems = dst_outs[o_idx..o_idx + etys.len()].to_vec();
            ctx.unboxed_elems.insert(orig_out[s], elems);
            o_idx += etys.len();
        } else {
            ctx.val_map.insert(orig_out[s], dst_outs[o_idx]);
            o_idx += 1;
        }
    }
}

//! Single-pass Value-Hole TRMC RVSDG `Theta` emitter (`design/05-01 §2.4.3(1)`).
//!
//! Lowers eligible constructor-tail self-recursive functions directly into a
//! single `O(1)`-stack `Theta` loop carrying `(orig_params..., root, hole_cell, has_root)`,
//! allocating each cell via [`PrimOp::BoxAllocZeroed`] (leaving `Unit` in the hole slot)
//! and patching the preceding cell's hole in-place via write-once [`PrimOp::WriteHoleSlot`].

use zed_num::Int;
use zed_span::Span;

use crate::builder::ParamSpec;
use crate::facts::{AliasClass, EdgeFact, Purity, ZirType};
use crate::ir::{
    ConstVal, NodeId, NodeKind, PrimOp, Region, RegionId, RegionKind, ValueId, ZirModule,
};
use crate::rc_liveness::ModuleLiveness;

use super::TrmcCandidate;
use super::clone::{CloneScratch, clone_node_iterative, region_topo_nodes};
use super::emit::TrmcEmitter;

struct TrmcEmitCtx<'a> {
    module: &'a ZirModule,
    liveness: &'a ModuleLiveness,
    cand: TrmcCandidate,
    orig_body: RegionId,
    orig_reg: &'a Region,
    brs: &'a [RegionId],
    ctor_op: PrimOp,
    ctor_out_fact: EdgeFact,
}

fn build_emit_ctx<'a>(
    module: &'a ZirModule,
    liveness: &'a ModuleLiveness,
    cand: TrmcCandidate,
    orig_body: RegionId,
    orig_reg: &'a Region,
) -> TrmcEmitCtx<'a> {
    let brs = match module.nodes.get(cand.gamma_node).map(|n| n.kind) {
        Some(NodeKind::Gamma { branches }) => module.gamma_branches(branches).unwrap_or(&[]),
        _ => &[],
    };
    let ctor_op = match module.nodes.get(cand.constructor_node).map(|n| n.kind) {
        Some(NodeKind::Prim(op)) => op,
        _ => PrimOp::TupleMake,
    };
    let mut ctor_out_fact = match module
        .node_outputs(cand.constructor_node)
        .and_then(|o| o.first())
        .and_then(|&v| module.edge_fact(v))
    {
        Some(ef) => ef.clone(),
        None => EdgeFact::typed(ZirType::Unknown),
    };
    ctor_out_fact.alias = AliasClass::Unknown;
    TrmcEmitCtx {
        module,
        liveness,
        cand,
        orig_body,
        orig_reg,
        brs,
        ctor_op,
        ctor_out_fact,
    }
}

pub(crate) struct TrmcFuncTarget<'a> {
    pub(crate) orig_body: RegionId,
    pub(crate) orig_reg: &'a Region,
    pub(crate) new_body: RegionId,
    pub(crate) new_params: &'a [ValueId],
}

pub(crate) fn emit_trmc_lowered_func(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    e: &mut TrmcEmitter,
    cand: TrmcCandidate,
    target: TrmcFuncTarget<'_>,
    scratch: &mut CloneScratch,
) -> NodeId {
    let TrmcFuncTarget {
        orig_body,
        orig_reg,
        new_body,
        new_params,
    } = target;
    let ctx = build_emit_ctx(module, liveness, cand, orig_body, orig_reg);
    let sp = Span::synthetic();
    let k = new_params.len();
    let unk = EdgeFact::typed(ZirType::Unknown);
    let b_fact = EdgeFact::typed(ZirType::Bool);

    let (_, init_root) = e.emit_const(new_body, ConstVal::Unit, unk.clone(), sp);
    let (_, init_hole) = e.emit_const(new_body, ConstVal::Unit, unk.clone(), sp);
    let (_, init_has_root) = e.emit_const(new_body, ConstVal::Bool(false), b_fact.clone(), sp);
    let mut theta_inits = Vec::with_capacity(k + 3);
    theta_inits.extend_from_slice(new_params);
    theta_inits.push(init_root);
    theta_inits.push(init_hole);
    theta_inits.push(init_has_root);

    let mut theta_out_facts: Vec<EdgeFact> = orig_reg
        .params
        .iter()
        .map(|&pv| module.edge_fact(pv).cloned().unwrap_or_default())
        .collect();
    theta_out_facts.push(unk.clone());
    theta_out_facts.push(unk);
    theta_out_facts.push(b_fact);
    let theta_specs: Vec<ParamSpec> = theta_out_facts
        .iter()
        .cloned()
        .map(ParamSpec::new)
        .collect();

    let (tb, tp) = e.create_region(RegionKind::ThetaBody, &theta_specs);
    clone_prefix_into_theta(&ctx, e, tb, &tp[..k], scratch);
    let g_outs = emit_trmc_theta_gamma(&ctx, e, tb, &tp, &theta_out_facts, scratch);
    e.set_region_results(tb, &g_outs);

    let (theta_node, theta_outs) = e.emit_theta(new_body, tb, &theta_inits, &theta_out_facts, sp);
    e.set_region_results(new_body, &[theta_outs[k]]);
    theta_node
}

fn clone_prefix_into_theta(
    ctx: &TrmcEmitCtx<'_>,
    e: &mut TrmcEmitter,
    tb: RegionId,
    cur_params: &[ValueId],
    scratch: &mut CloneScratch,
) {
    for (&old_p, &cur_p) in ctx.orig_reg.params.iter().zip(cur_params.iter()) {
        scratch.vmap.insert(old_p, cur_p);
    }
    for &nid in region_topo_nodes(ctx.liveness, ctx.orig_body) {
        if nid == ctx.cand.gamma_node {
            break;
        }
        clone_node_iterative(ctx.module, ctx.liveness, e, tb, nid, scratch);
    }
}

fn emit_trmc_theta_gamma(
    ctx: &TrmcEmitCtx<'_>,
    e: &mut TrmcEmitter,
    tb: RegionId,
    tp: &[ValueId],
    theta_out_facts: &[EdgeFact],
    scratch: &mut CloneScratch,
) -> Vec<ValueId> {
    let orig_gamma_ins = ctx.module.node_inputs(ctx.cand.gamma_node).unwrap_or(&[]);
    let mapped_pred = e.map_val(&scratch.vmap, orig_gamma_ins[0]);
    let mapped_fwds: Vec<ValueId> = orig_gamma_ins
        .iter()
        .skip(1)
        .map(|&fv| e.map_val(&scratch.vmap, fv))
        .collect();

    let mut g_fwd_vals = mapped_fwds.clone();
    g_fwd_vals.extend_from_slice(tp);
    let mut g_param_specs: Vec<ParamSpec> = orig_gamma_ins
        .iter()
        .skip(1)
        .map(|&ov| ParamSpec::new(ctx.module.edge_fact(ov).cloned().unwrap_or_default()))
        .collect();
    g_param_specs.extend(theta_out_facts.iter().cloned().map(ParamSpec::new));
    let mut g_out_facts = vec![EdgeFact::typed(ZirType::Bool)];
    g_out_facts.extend(theta_out_facts.iter().cloned());

    let rec_bi = ctx.cand.recursive_branch_index as usize;
    let base_bi = 1 - rec_bi;
    let mut built_brs = [RegionId(0); 2];
    built_brs[base_bi] = emit_trmc_branch_base(
        ctx,
        e,
        ctx.brs[base_bi],
        &g_param_specs,
        mapped_fwds.len(),
        scratch,
    );
    built_brs[rec_bi] = emit_trmc_branch_rec(
        ctx,
        e,
        ctx.brs[rec_bi],
        &g_param_specs,
        mapped_fwds.len(),
        scratch,
    );

    e.emit_gamma(
        tb,
        mapped_pred,
        &g_fwd_vals,
        &built_brs,
        &g_out_facts,
        Span::synthetic(),
    )
    .1
}

fn impure_unit_fact() -> EdgeFact {
    let mut ef = EdgeFact::typed(ZirType::Unit);
    ef.purity = Purity::Impure;
    ef
}

fn emit_trmc_branch_base(
    ctx: &TrmcEmitCtx<'_>,
    e: &mut TrmcEmitter,
    base_br: RegionId,
    g_param_specs: &[ParamSpec],
    fwd_len: usize,
    scratch: &mut CloneScratch,
) -> RegionId {
    let sp = Span::synthetic();
    let k = ctx.orig_reg.params.len();
    let unk = EdgeFact::typed(ZirType::Unknown);
    let (nb, bp) = e.create_region(RegionKind::GammaBranch, g_param_specs);
    if let Some(orig_b) = ctx.module.regions.get(base_br) {
        for (&op, &np) in orig_b.params.iter().zip(bp[..fwd_len].iter()) {
            scratch.vmap.insert(op, np);
        }
        for &nid in region_topo_nodes(ctx.liveness, base_br) {
            clone_node_iterative(ctx.module, ctx.liveness, e, nb, nid, scratch);
        }
        let b_res = e.map_val(&scratch.vmap, orig_b.results[0]);
        let cur_root = bp[fwd_len + k];
        let cur_hole = bp[fwd_len + k + 1];
        let cur_has_root = bp[fwd_len + k + 2];

        let inner_specs = [
            ParamSpec::new(unk.clone()),
            ParamSpec::new(unk.clone()),
            ParamSpec::new(unk.clone()),
        ];
        let (br_no_root, nrp) = e.create_region(RegionKind::GammaBranch, &inner_specs);
        e.set_region_results(br_no_root, &[nrp[2]]);

        let (br_patch, pp) = e.create_region(RegionKind::GammaBranch, &inner_specs);
        let (_, hole_idx) = e.emit_const(
            br_patch,
            ConstVal::Int(Int::from(i64::from(ctx.cand.hole_field_index))),
            EdgeFact::typed(ZirType::Int),
            sp,
        );
        let _ = e.emit_prim(
            br_patch,
            PrimOp::WriteHoleSlot,
            &[pp[1], hole_idx, pp[2]],
            impure_unit_fact(),
            sp,
        );
        e.set_region_results(br_patch, &[pp[0]]);

        let (_, final_roots) = e.emit_gamma(
            nb,
            cur_has_root,
            &[cur_root, cur_hole, b_res],
            &[br_no_root, br_patch],
            std::slice::from_ref(&unk),
            sp,
        );
        let (_, cont_f) = e.emit_const(
            nb,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp,
        );
        let (_, unit_h) = e.emit_const(nb, ConstVal::Unit, unk, sp);
        let mut res = Vec::with_capacity(k + 4);
        res.push(cont_f);
        res.extend_from_slice(&bp[fwd_len..fwd_len + k]);
        res.push(final_roots[0]);
        res.push(unit_h);
        res.push(cur_has_root);
        e.set_region_results(nb, &res);
    }
    nb
}

fn emit_box_alloc_zeroed(
    ctx: &TrmcEmitCtx<'_>,
    e: &mut TrmcEmitter,
    nr: RegionId,
    scratch: &CloneScratch,
) -> ValueId {
    let sp = Span::synthetic();
    let unk = EdgeFact::typed(ZirType::Unknown);
    let (desc_const, desc_fact) = match ctx.ctor_op {
        PrimOp::ArrayMake => (ConstVal::Int(Int::one()), EdgeFact::typed(ZirType::Int)),
        PrimOp::AtomWrap(sym) => (
            ConstVal::Atom(sym),
            EdgeFact::typed(ZirType::Atom(Some(sym))),
        ),
        _ => (ConstVal::Int(Int::zero()), EdgeFact::typed(ZirType::Int)),
    };
    let (_, desc_v) = e.emit_const(nr, desc_const, desc_fact, sp);
    let (_, hole_unit) = e.emit_const(nr, ConstVal::Unit, unk, sp);
    let ctor_ins = ctx
        .module
        .node_inputs(ctx.cand.constructor_node)
        .unwrap_or(&[]);
    let hole_i = ctx.cand.hole_field_index as usize;
    let mut box_ins = Vec::with_capacity(ctor_ins.len() + 1);
    box_ins.push(desc_v);
    for (slot, &iv) in ctor_ins.iter().enumerate() {
        if slot == hole_i {
            box_ins.push(hole_unit);
        } else {
            box_ins.push(e.map_val(&scratch.vmap, iv));
        }
    }
    e.emit_prim(
        nr,
        PrimOp::BoxAllocZeroed,
        &box_ins,
        ctx.ctor_out_fact.clone(),
        sp,
    )
    .1
}

fn emit_trmc_branch_rec(
    ctx: &TrmcEmitCtx<'_>,
    e: &mut TrmcEmitter,
    rec_br: RegionId,
    g_param_specs: &[ParamSpec],
    fwd_len: usize,
    scratch: &mut CloneScratch,
) -> RegionId {
    let sp = Span::synthetic();
    let k = ctx.orig_reg.params.len();
    let unk = EdgeFact::typed(ZirType::Unknown);
    let (nr, rp) = e.create_region(RegionKind::GammaBranch, g_param_specs);
    if let Some(orig_r) = ctx.module.regions.get(rec_br) {
        for (&op, &np) in orig_r.params.iter().zip(rp[..fwd_len].iter()) {
            scratch.vmap.insert(op, np);
        }
        for &nid in region_topo_nodes(ctx.liveness, rec_br) {
            if nid != ctx.cand.recursive_call_node && nid != ctx.cand.constructor_node {
                clone_node_iterative(ctx.module, ctx.liveness, e, nr, nid, scratch);
            }
        }
        let call_ins = ctx
            .module
            .node_inputs(ctx.cand.recursive_call_node)
            .unwrap_or(&[]);
        let next_args: Vec<ValueId> = call_ins
            .iter()
            .map(|&ci| e.map_val(&scratch.vmap, ci))
            .collect();
        let cell = emit_box_alloc_zeroed(ctx, e, nr, scratch);
        let cur_root = rp[fwd_len + k];
        let cur_hole = rp[fwd_len + k + 1];
        let cur_has_root = rp[fwd_len + k + 2];

        let inner_specs = [
            ParamSpec::new(unk.clone()),
            ParamSpec::new(unk.clone()),
            ParamSpec::new(unk.clone()),
        ];
        let (br_first, fp) = e.create_region(RegionKind::GammaBranch, &inner_specs);
        e.set_region_results(br_first, &[fp[2], fp[2]]);

        let (br_link, lp) = e.create_region(RegionKind::GammaBranch, &inner_specs);
        let (_, hole_idx) = e.emit_const(
            br_link,
            ConstVal::Int(Int::from(i64::from(ctx.cand.hole_field_index))),
            EdgeFact::typed(ZirType::Int),
            sp,
        );
        let _ = e.emit_prim(
            br_link,
            PrimOp::WriteHoleSlot,
            &[lp[1], hole_idx, lp[2]],
            impure_unit_fact(),
            sp,
        );
        e.set_region_results(br_link, &[lp[0], lp[2]]);

        let (_, linked) = e.emit_gamma(
            nr,
            cur_has_root,
            &[cur_root, cur_hole, cell],
            &[br_first, br_link],
            &[unk.clone(), unk],
            sp,
        );
        let (_, cont_t) =
            e.emit_const(nr, ConstVal::Bool(true), EdgeFact::typed(ZirType::Bool), sp);
        let (_, has_root_t) =
            e.emit_const(nr, ConstVal::Bool(true), EdgeFact::typed(ZirType::Bool), sp);
        let mut res = Vec::with_capacity(k + 4);
        res.push(cont_t);
        res.extend_from_slice(&next_args);
        res.push(linked[0]);
        res.push(linked[1]);
        res.push(has_root_t);
        e.set_region_results(nr, &res);
    }
    nr
}

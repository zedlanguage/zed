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
    let mut ctor_out_fact = if matches!(ctor_op, PrimOp::AtomWrap(_)) {
        EdgeFact::typed(ZirType::Unknown)
    } else {
        module
            .node_outputs(cand.constructor_node)
            .and_then(|o| o.first())
            .and_then(|&v| module.edge_fact(v))
            .cloned()
            .unwrap_or_else(|| EdgeFact::typed(ZirType::Unknown))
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
    let ctx = build_emit_ctx(module, liveness, cand, target.orig_body, target.orig_reg);
    let sp = Span::synthetic();
    let (new_body, new_params) = (target.new_body, target.new_params);
    let k = new_params.len();
    let (unk, b_fact) = (
        EdgeFact::typed(ZirType::Unknown),
        EdgeFact::typed(ZirType::Bool),
    );
    let (_, init_root) = e.emit_const(new_body, ConstVal::Unit, unk.clone(), sp);
    let (_, init_hole) = e.emit_const(new_body, ConstVal::Unit, unk.clone(), sp);
    let (_, init_has_root) = e.emit_const(new_body, ConstVal::Bool(false), b_fact.clone(), sp);
    let mut theta_inits = Vec::with_capacity(k + 3);
    theta_inits.extend_from_slice(new_params);
    theta_inits.extend_from_slice(&[init_root, init_hole, init_has_root]);
    let mut theta_out_facts: Vec<EdgeFact> = target
        .orig_reg
        .params
        .iter()
        .map(|&pv| module.edge_fact(pv).cloned().unwrap_or_default())
        .collect();
    theta_out_facts.extend([unk.clone(), unk, b_fact]);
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

fn impure_unk_fact() -> EdgeFact {
    let mut ef = EdgeFact::typed(ZirType::Unknown);
    ef.purity = Purity::Impure;
    ef
}

fn unk_param_specs(n: usize) -> Vec<ParamSpec> {
    vec![ParamSpec::new(EdgeFact::typed(ZirType::Unknown)); n]
}

fn emit_abort_step_results(e: &mut TrmcEmitter, r: RegionId, fail_val: ValueId, sp: Span) {
    let b_fact = EdgeFact::typed(ZirType::Bool);
    let (_, cf) = e.emit_const(r, ConstVal::Bool(false), b_fact.clone(), sp);
    let (_, uh) = e.emit_const(r, ConstVal::Unit, EdgeFact::typed(ZirType::Unknown), sp);
    let (_, hf) = e.emit_const(r, ConstVal::Bool(false), b_fact, sp);
    e.set_region_results(r, &[cf, fail_val, uh, hf]);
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
    let (unk, b_fact) = (
        EdgeFact::typed(ZirType::Unknown),
        EdgeFact::typed(ZirType::Bool),
    );
    let (nb, bp) = e.create_region(RegionKind::GammaBranch, g_param_specs);
    if let Some(orig_b) = ctx.module.regions.get(base_br) {
        for (&op, &np) in orig_b.params.iter().zip(bp[..fwd_len].iter()) {
            scratch.vmap.insert(op, np);
        }
        for &nid in region_topo_nodes(ctx.liveness, base_br) {
            clone_node_iterative(ctx.module, ctx.liveness, e, nb, nid, scratch);
        }
        let b_res = e.map_val(&scratch.vmap, orig_b.results[0]);
        let (cur_root, cur_hole, cur_has_root) =
            (bp[fwd_len + k], bp[fwd_len + k + 1], bp[fwd_len + k + 2]);
        let inner_specs = unk_param_specs(3);
        let (br_no_root, nrp) = e.create_region(RegionKind::GammaBranch, &inner_specs);
        e.set_region_results(br_no_root, &[nrp[2]]);

        let (br_patch, pp) = e.create_region(RegionKind::GammaBranch, &inner_specs);
        let (_, hole_idx) = e.emit_const(
            br_patch,
            ConstVal::Int(Int::from(i64::from(ctx.cand.hole_field_index))),
            EdgeFact::typed(ZirType::Int),
            sp,
        );
        let (_, ws) = e.emit_prim(
            br_patch,
            PrimOp::WriteHoleSlot,
            &[pp[1], hole_idx, pp[2]],
            impure_unk_fact(),
            sp,
        );
        let (_, ws_fail) = e.emit_prim(br_patch, PrimOp::IsAnyAtom, &[ws], b_fact.clone(), sp);
        let ws_specs = unk_param_specs(2);
        let (br_ws_ok, wop) = e.create_region(RegionKind::GammaBranch, &ws_specs);
        e.set_region_results(br_ws_ok, &[wop[0]]);
        let (br_ws_fail, wfp) = e.create_region(RegionKind::GammaBranch, &ws_specs);
        e.set_region_results(br_ws_fail, &[wfp[1]]);
        let (_, patched) = e.emit_gamma(
            br_patch,
            ws_fail,
            &[pp[0], ws],
            &[br_ws_ok, br_ws_fail],
            std::slice::from_ref(&unk),
            sp,
        );
        e.set_region_results(br_patch, &[patched[0]]);

        let (_, final_roots) = e.emit_gamma(
            nb,
            cur_has_root,
            &[cur_root, cur_hole, b_res],
            &[br_no_root, br_patch],
            std::slice::from_ref(&unk),
            sp,
        );
        let (_, cont_f) = e.emit_const(nb, ConstVal::Bool(false), b_fact, sp);
        let (_, unit_h) = e.emit_const(nb, ConstVal::Unit, unk, sp);
        let mut res = Vec::with_capacity(k + 4);
        res.push(cont_f);
        res.extend_from_slice(&bp[fwd_len..fwd_len + k]);
        res.extend_from_slice(&[final_roots[0], unit_h, cur_has_root]);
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

fn emit_alloc_oom_check(
    ctor_op: PrimOp,
    e: &mut TrmcEmitter,
    nr: RegionId,
    cell: ValueId,
    sp: Span,
) -> ValueId {
    let b_fact = EdgeFact::typed(ZirType::Bool);
    if matches!(ctor_op, PrimOp::AtomWrap(_)) {
        // Successful `BoxAllocZeroed` for `AtomWrap` holds payload `Unit` (non-atom);
        // OOM returns a bare failure atom whose `AtomPayload` fails with `#typeMismatch`.
        let (_, probe) = e.emit_prim(
            nr,
            PrimOp::AtomPayload,
            &[cell],
            EdgeFact::typed(ZirType::Unknown),
            sp,
        );
        e.emit_prim(nr, PrimOp::IsAnyAtom, &[probe], b_fact, sp).1
    } else {
        e.emit_prim(nr, PrimOp::IsAnyAtom, &[cell], b_fact, sp).1
    }
}

fn emit_trmc_link_branch(
    e: &mut TrmcEmitter,
    hole_field_index: u32,
    inner_specs: &[ParamSpec],
    step_out_facts: &[EdgeFact; 4],
    sp: Span,
) -> RegionId {
    let b_fact = EdgeFact::typed(ZirType::Bool);
    let (br_link, lp) = e.create_region(RegionKind::GammaBranch, inner_specs);
    let (_, hole_idx) = e.emit_const(
        br_link,
        ConstVal::Int(Int::from(i64::from(hole_field_index))),
        EdgeFact::typed(ZirType::Int),
        sp,
    );
    let (_, ws) = e.emit_prim(
        br_link,
        PrimOp::WriteHoleSlot,
        &[lp[1], hole_idx, lp[2]],
        impure_unk_fact(),
        sp,
    );
    let (_, ws_fail) = e.emit_prim(br_link, PrimOp::IsAnyAtom, &[ws], b_fact.clone(), sp);
    let ws_specs = unk_param_specs(3);
    let (br_ws_ok, wop) = e.create_region(RegionKind::GammaBranch, &ws_specs);
    let (_, ct) = e.emit_const(br_ws_ok, ConstVal::Bool(true), b_fact.clone(), sp);
    let (_, ht) = e.emit_const(br_ws_ok, ConstVal::Bool(true), b_fact, sp);
    e.set_region_results(br_ws_ok, &[ct, wop[0], wop[1], ht]);
    let (br_ws_fail, wfp) = e.create_region(RegionKind::GammaBranch, &ws_specs);
    emit_abort_step_results(e, br_ws_fail, wfp[2], sp);
    let (_, ws_out) = e.emit_gamma(
        br_link,
        ws_fail,
        &[lp[0], lp[2], ws],
        &[br_ws_ok, br_ws_fail],
        step_out_facts,
        sp,
    );
    e.set_region_results(br_link, &ws_out);
    br_link
}

fn emit_trmc_rec_step(
    ctx: &TrmcEmitCtx<'_>,
    e: &mut TrmcEmitter,
    nr: RegionId,
    state: [ValueId; 3],
    cell: ValueId,
    sp: Span,
) -> Vec<ValueId> {
    let (unk, b_fact) = (
        EdgeFact::typed(ZirType::Unknown),
        EdgeFact::typed(ZirType::Bool),
    );
    let step_out_facts = [b_fact.clone(), unk.clone(), unk.clone(), b_fact.clone()];
    let oom_specs = [
        ParamSpec::new(unk.clone()),
        ParamSpec::new(unk.clone()),
        ParamSpec::new(b_fact.clone()),
        ParamSpec::new(unk),
    ];
    let (br_ok, op) = e.create_region(RegionKind::GammaBranch, &oom_specs);
    let inner_specs = unk_param_specs(3);
    let (br_first, fp) = e.create_region(RegionKind::GammaBranch, &inner_specs);
    let (_, ct) = e.emit_const(br_first, ConstVal::Bool(true), b_fact.clone(), sp);
    let (_, ht) = e.emit_const(br_first, ConstVal::Bool(true), b_fact, sp);
    e.set_region_results(br_first, &[ct, fp[2], fp[2], ht]);
    let br_link = emit_trmc_link_branch(
        e,
        ctx.cand.hole_field_index,
        &inner_specs,
        &step_out_facts,
        sp,
    );
    let (_, linked) = e.emit_gamma(
        br_ok,
        op[2],
        &[op[0], op[1], op[3]],
        &[br_first, br_link],
        &step_out_facts,
        sp,
    );
    e.set_region_results(br_ok, &linked);
    let (br_oom, ep) = e.create_region(RegionKind::GammaBranch, &oom_specs);
    emit_abort_step_results(e, br_oom, ep[3], sp);
    let is_oom = emit_alloc_oom_check(ctx.ctor_op, e, nr, cell, sp);
    e.emit_gamma(
        nr,
        is_oom,
        &[state[0], state[1], state[2], cell],
        &[br_ok, br_oom],
        &step_out_facts,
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
        let state = [rp[fwd_len + k], rp[fwd_len + k + 1], rp[fwd_len + k + 2]];
        let step_out = emit_trmc_rec_step(ctx, e, nr, state, cell, sp);
        let mut res = Vec::with_capacity(k + 4);
        res.push(step_out[0]);
        res.extend_from_slice(&next_args);
        res.extend_from_slice(&step_out[1..4]);
        e.set_region_results(nr, &res);
    }
    nr
}

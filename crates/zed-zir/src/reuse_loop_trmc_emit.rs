//! RVSDG `Theta` loop emitters for Value-Hole TRMC lowering
//! (`Phase 1` frame capture + `Phase 2` `O(1)`-stack constructor reconstruction).

use zed_num::Int;
use zed_span::Span;

use crate::builder::ParamSpec;
use crate::facts::{EdgeFact, ZirType};
use crate::ir::{
    ConstVal, NodeId, NodeKind, PrimOp, Region, RegionId, RegionKind, ValueId, ZirModule,
};
use crate::rc_liveness::ModuleLiveness;

use super::TrmcCandidate;
use super::clone::{CloneScratch, clone_node_iterative, region_topo_nodes};
use super::emit::TrmcEmitter;

struct TrmcPhase1Meta<'a> {
    orig_body: RegionId,
    orig_reg: &'a Region,
    brs: &'a [RegionId],
    ctor_op: PrimOp,
    ctor_arity: usize,
    ret_fact: EdgeFact,
}

struct TrmcPhase1Out {
    theta_node: NodeId,
    final_frames: ValueId,
    final_base: ValueId,
    ctor_op: PrimOp,
    ctor_arity: usize,
    ret_fact: EdgeFact,
}

#[expect(
    clippy::too_many_arguments,
    reason = "TRMC emitter threads module, topological liveness, emitter, candidate, and scratch"
)]
pub(crate) fn emit_trmc_lowered_func(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    e: &mut TrmcEmitter,
    cand: TrmcCandidate,
    orig_body: RegionId,
    orig_reg: &Region,
    new_body: RegionId,
    new_params: &[ValueId],
    scratch: &mut CloneScratch,
) -> NodeId {
    let p1 = emit_trmc_phase1_theta(
        module, liveness, e, cand, orig_body, orig_reg, new_body, new_params, scratch,
    );
    let final_out = emit_trmc_phase2_reconstruct(e, cand, new_body, &p1);
    e.set_region_results(new_body, &[final_out]);
    p1.theta_node
}

fn extract_trmc_phase1_meta<'a>(
    module: &'a ZirModule,
    cand: TrmcCandidate,
    orig_body: RegionId,
    orig_reg: &'a Region,
) -> TrmcPhase1Meta<'a> {
    let brs = match module.nodes.get(cand.gamma_node).map(|n| n.kind) {
        Some(NodeKind::Gamma { branches }) => module.gamma_branches(branches).unwrap_or(&[]),
        _ => &[],
    };
    let ctor_op = match module.nodes.get(cand.constructor_node).map(|n| n.kind) {
        Some(NodeKind::Prim(op)) => op,
        _ => PrimOp::TupleMake,
    };
    let ctor_arity = module
        .node_inputs(cand.constructor_node)
        .map_or(0, <[ValueId]>::len);
    let ret_fact = orig_reg
        .results
        .first()
        .and_then(|&rv| module.edge_fact(rv))
        .cloned()
        .unwrap_or_default();
    TrmcPhase1Meta {
        orig_body,
        orig_reg,
        brs,
        ctor_op,
        ctor_arity,
        ret_fact,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "Phase 1 Theta lowering threads topological liveness, candidate, and clone scratch"
)]
fn emit_trmc_phase1_theta(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    e: &mut TrmcEmitter,
    cand: TrmcCandidate,
    orig_body: RegionId,
    orig_reg: &Region,
    new_body: RegionId,
    new_params: &[ValueId],
    scratch: &mut CloneScratch,
) -> TrmcPhase1Out {
    let meta = extract_trmc_phase1_meta(module, cand, orig_body, orig_reg);
    let sp = Span::synthetic();
    let k = new_params.len();
    let frames_fact = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Unknown)));
    let base_fact = EdgeFact::typed(ZirType::Unknown);

    let (_, init_frames) = e.emit_prim(new_body, PrimOp::ArrayMake, &[], frames_fact.clone(), sp);
    let (_, init_base) = e.emit_const(new_body, ConstVal::Unit, base_fact.clone(), sp);
    let mut theta1_inits = Vec::with_capacity(k + 2);
    theta1_inits.extend_from_slice(new_params);
    theta1_inits.push(init_frames);
    theta1_inits.push(init_base);

    let mut theta1_out_facts: Vec<EdgeFact> = meta
        .orig_reg
        .params
        .iter()
        .map(|&pv| module.edge_fact(pv).cloned().unwrap_or_default())
        .collect();
    theta1_out_facts.push(frames_fact.clone());
    theta1_out_facts.push(base_fact);
    let theta1_specs: Vec<ParamSpec> = theta1_out_facts
        .iter()
        .cloned()
        .map(ParamSpec::new)
        .collect();

    let (tb1, tp1) = e.create_region(RegionKind::ThetaBody, &theta1_specs);
    clone_prefix_into_theta(
        module,
        liveness,
        e,
        meta.orig_body,
        meta.orig_reg,
        cand.gamma_node,
        tb1,
        &tp1[..k],
        scratch,
    );
    let g1_outs = emit_trmc_phase1_gamma(
        module,
        liveness,
        e,
        cand,
        &meta,
        tb1,
        &tp1,
        &theta1_out_facts,
        &frames_fact,
        scratch,
    );
    e.set_region_results(tb1, &g1_outs);
    let (theta_node, theta1_outs) =
        e.emit_theta(new_body, tb1, &theta1_inits, &theta1_out_facts, sp);
    TrmcPhase1Out {
        theta_node,
        final_frames: theta1_outs[k],
        final_base: theta1_outs[k + 1],
        ctor_op: meta.ctor_op,
        ctor_arity: meta.ctor_arity,
        ret_fact: meta.ret_fact,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "Phase 1 Gamma emission threads Theta parameters, topological liveness, facts, and clone scratch"
)]
fn emit_trmc_phase1_gamma(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    e: &mut TrmcEmitter,
    cand: TrmcCandidate,
    meta: &TrmcPhase1Meta<'_>,
    tb1: RegionId,
    tp1: &[ValueId],
    theta1_out_facts: &[EdgeFact],
    frames_fact: &EdgeFact,
    scratch: &mut CloneScratch,
) -> Vec<ValueId> {
    let k = meta.orig_reg.params.len();
    let orig_gamma_ins = module.node_inputs(cand.gamma_node).unwrap_or(&[]);
    let mapped_pred = e.map_val(&scratch.vmap, orig_gamma_ins[0]);
    let mapped_fwds: Vec<ValueId> = orig_gamma_ins
        .iter()
        .skip(1)
        .map(|&fv| e.map_val(&scratch.vmap, fv))
        .collect();

    let mut g1_fwd_vals = mapped_fwds.clone();
    g1_fwd_vals.extend_from_slice(tp1);
    let mut g1_param_specs: Vec<ParamSpec> = orig_gamma_ins
        .iter()
        .skip(1)
        .map(|&ov| ParamSpec::new(module.edge_fact(ov).cloned().unwrap_or_default()))
        .collect();
    g1_param_specs.extend(theta1_out_facts.iter().cloned().map(ParamSpec::new));
    let mut g1_out_facts = vec![EdgeFact::typed(ZirType::Bool)];
    g1_out_facts.extend(theta1_out_facts.iter().cloned());

    let rec_bi = cand.recursive_branch_index as usize;
    let base_bi = 1 - rec_bi;
    let mut built_brs = [RegionId(0); 2];
    built_brs[base_bi] = emit_trmc_branch_base(
        module,
        liveness,
        e,
        meta.brs[base_bi],
        &g1_param_specs,
        mapped_fwds.len(),
        k,
        scratch,
    );
    built_brs[rec_bi] = emit_trmc_branch_rec(
        module,
        liveness,
        e,
        cand,
        meta.brs[rec_bi],
        &g1_param_specs,
        mapped_fwds.len(),
        k,
        meta.ctor_arity,
        frames_fact,
        scratch,
    );

    e.emit_gamma(
        tb1,
        mapped_pred,
        &g1_fwd_vals,
        &built_brs,
        &g1_out_facts,
        Span::synthetic(),
    )
    .1
}

#[expect(
    clippy::too_many_arguments,
    reason = "topological prefix cloner threads module, liveness, emitter, body region, and clone scratch"
)]
fn clone_prefix_into_theta(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    e: &mut TrmcEmitter,
    orig_body: RegionId,
    orig_reg: &Region,
    gamma_node: NodeId,
    tb1: RegionId,
    cur_params: &[ValueId],
    scratch: &mut CloneScratch,
) {
    for (&old_p, &cur_p) in orig_reg.params.iter().zip(cur_params.iter()) {
        scratch.vmap.insert(old_p, cur_p);
    }
    for &nid in region_topo_nodes(liveness, orig_body) {
        if nid == gamma_node {
            break;
        }
        clone_node_iterative(module, liveness, e, tb1, nid, scratch);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "TRMC base branch lowering threads topological liveness, forwarded params, and clone scratch"
)]
fn emit_trmc_branch_base(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    e: &mut TrmcEmitter,
    base_br: RegionId,
    g1_param_specs: &[ParamSpec],
    fwd_len: usize,
    k: usize,
    scratch: &mut CloneScratch,
) -> RegionId {
    let sp = Span::synthetic();
    let (nb, bp) = e.create_region(RegionKind::GammaBranch, g1_param_specs);
    if let Some(orig_b) = module.regions.get(base_br) {
        for (&op, &np) in orig_b.params.iter().zip(bp[..fwd_len].iter()) {
            scratch.vmap.insert(op, np);
        }
        for &nid in region_topo_nodes(liveness, base_br) {
            clone_node_iterative(module, liveness, e, nb, nid, scratch);
        }
        let b_res = e.map_val(&scratch.vmap, orig_b.results[0]);
        let (_, cont_f) = e.emit_const(
            nb,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp,
        );
        let mut res = Vec::with_capacity(k + 3);
        res.push(cont_f);
        res.extend_from_slice(&bp[fwd_len..fwd_len + k]);
        res.push(bp[fwd_len + k]);
        res.push(b_res);
        e.set_region_results(nb, &res);
    }
    nb
}

#[expect(
    clippy::too_many_arguments,
    reason = "TRMC recursive arm lowers topological pre-call nodes, packs sibling frame, and pushes to Theta work array"
)]
fn emit_trmc_branch_rec(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    e: &mut TrmcEmitter,
    cand: TrmcCandidate,
    rec_br: RegionId,
    g1_param_specs: &[ParamSpec],
    fwd_len: usize,
    k: usize,
    ctor_arity: usize,
    frames_fact: &EdgeFact,
    scratch: &mut CloneScratch,
) -> RegionId {
    let sp = Span::synthetic();
    let (nr, rp) = e.create_region(RegionKind::GammaBranch, g1_param_specs);
    if let Some(orig_r) = module.regions.get(rec_br) {
        for (&op, &np) in orig_r.params.iter().zip(rp[..fwd_len].iter()) {
            scratch.vmap.insert(op, np);
        }
        for &nid in region_topo_nodes(liveness, rec_br) {
            if nid != cand.recursive_call_node && nid != cand.constructor_node {
                clone_node_iterative(module, liveness, e, nr, nid, scratch);
            }
        }
        let call_ins = module.node_inputs(cand.recursive_call_node).unwrap_or(&[]);
        let next_args: Vec<ValueId> = call_ins
            .iter()
            .map(|&ci| e.map_val(&scratch.vmap, ci))
            .collect();
        let ctor_ins = module.node_inputs(cand.constructor_node).unwrap_or(&[]);
        let hole_i = cand.hole_field_index as usize;
        let mut sibs = Vec::with_capacity(ctor_arity.saturating_sub(1));
        for (slot, &iv) in ctor_ins.iter().enumerate() {
            if slot != hole_i {
                sibs.push(e.map_val(&scratch.vmap, iv));
            }
        }
        let frame_val = match sibs.as_slice() {
            [] => {
                e.emit_const(nr, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)
                    .1
            }
            [only] => *only,
            many => {
                e.emit_prim(
                    nr,
                    PrimOp::TupleMake,
                    many,
                    EdgeFact::typed(ZirType::Unknown),
                    sp,
                )
                .1
            }
        };
        let (_, next_frames) = e.emit_prim(
            nr,
            PrimOp::ArrayPush,
            &[rp[fwd_len + k], frame_val],
            frames_fact.clone(),
            sp,
        );
        let (_, cont_t) =
            e.emit_const(nr, ConstVal::Bool(true), EdgeFact::typed(ZirType::Bool), sp);
        let mut res = Vec::with_capacity(k + 3);
        res.push(cont_t);
        res.extend_from_slice(&next_args);
        res.push(next_frames);
        res.push(rp[fwd_len + k + 1]);
        e.set_region_results(nr, &res);
    }
    nr
}

fn emit_trmc_phase2_reconstruct(
    e: &mut TrmcEmitter,
    cand: TrmcCandidate,
    new_body: RegionId,
    p1: &TrmcPhase1Out,
) -> ValueId {
    let sp = Span::synthetic();
    let f_int = EdgeFact::typed(ZirType::Int);
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let frames_fact = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Unknown)));
    let base_fact = EdgeFact::typed(ZirType::Unknown);
    let (_, flen) = e.emit_prim(
        new_body,
        PrimOp::ArrayLen,
        &[p1.final_frames],
        f_int.clone(),
        sp,
    );
    let (_, zero) = e.emit_const(new_body, ConstVal::Int(Int::zero()), f_int.clone(), sp);
    let (_, has_frames) = e.emit_prim(new_body, PrimOp::Gt, &[flen, zero], f_bool.clone(), sp);

    let br_specs = [
        ParamSpec::new(frames_fact.clone()),
        ParamSpec::new(base_fact.clone()),
        ParamSpec::new(f_int.clone()),
    ];
    let (empty_br, ep) = e.create_region(RegionKind::GammaBranch, &br_specs);
    e.set_region_results(empty_br, &[ep[1]]);

    let (fill_br, fp) = e.create_region(RegionKind::GammaBranch, &br_specs);
    let (_, one_f) = e.emit_const(fill_br, ConstVal::Int(Int::one()), f_int.clone(), sp);
    let (_, start_idx) = e.emit_prim(fill_br, PrimOp::Sub, &[fp[2], one_f], f_int.clone(), sp);
    let (tb2, tp2) = e.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(f_int.clone()),
            ParamSpec::new(base_fact.clone()),
            ParamSpec::new(frames_fact.clone()),
        ],
    );
    let new_acc = emit_reconstruct_ctor(e, tb2, cand, p1, &tp2, &base_fact);
    let (_, zero2) = e.emit_const(tb2, ConstVal::Int(Int::zero()), f_int.clone(), sp);
    let (_, one2) = e.emit_const(tb2, ConstVal::Int(Int::one()), f_int.clone(), sp);
    let (_, cont2) = e.emit_prim(tb2, PrimOp::Gt, &[tp2[0], zero2], f_bool, sp);
    let (_, next_idx) = e.emit_prim(tb2, PrimOp::Sub, &[tp2[0], one2], f_int.clone(), sp);
    e.set_region_results(tb2, &[cont2, next_idx, new_acc, tp2[2]]);
    let (_, t2_outs) = e.emit_theta(
        fill_br,
        tb2,
        &[start_idx, fp[1], fp[0]],
        &[f_int, base_fact, frames_fact],
        sp,
    );
    e.set_region_results(fill_br, &[t2_outs[1]]);

    let (_, final_out) = e.emit_gamma(
        new_body,
        has_frames,
        &[p1.final_frames, p1.final_base, flen],
        &[empty_br, fill_br],
        std::slice::from_ref(&p1.ret_fact),
        sp,
    );
    final_out[0]
}

fn emit_reconstruct_ctor(
    e: &mut TrmcEmitter,
    tb2: RegionId,
    cand: TrmcCandidate,
    p1: &TrmcPhase1Out,
    tp2: &[ValueId],
    base_fact: &EdgeFact,
) -> ValueId {
    let sp = Span::synthetic();
    let hole_i = cand.hole_field_index as usize;
    let sib_count = p1.ctor_arity.saturating_sub(1);
    let frame_opt = (sib_count > 0).then(|| {
        e.emit_prim(
            tb2,
            PrimOp::ArrayGet,
            &[tp2[2], tp2[0]],
            base_fact.clone(),
            sp,
        )
        .1
    });
    let mut ctor_args = Vec::with_capacity(p1.ctor_arity);
    let mut sib_idx = 0u32;
    for slot in 0..p1.ctor_arity {
        if slot == hole_i {
            ctor_args.push(tp2[1]);
        } else if let Some(fv) = frame_opt {
            if sib_count == 1 {
                ctor_args.push(fv);
            } else {
                let (_, sv) =
                    e.emit_prim(tb2, PrimOp::TupleGet(sib_idx), &[fv], base_fact.clone(), sp);
                ctor_args.push(sv);
                sib_idx += 1;
            }
        }
    }
    e.emit_prim(tb2, p1.ctor_op, &ctor_args, base_fact.clone(), sp)
        .1
}

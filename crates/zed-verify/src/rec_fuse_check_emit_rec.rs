//! Canonical two-phase Value-Hole TRMC stage-fusion emitter for independent TCB
//! replay of [`super::RecFuseKind::TrmcStageFuse`].

use zed_ds::Id;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, NodeId, ParamSpec, PrimOp, Region, RegionId, RegionKind, ValueId,
    ZirModule, ZirType,
};

use super::emit::{VerifyCloneScratch, VerifyEmitter, clone_node_iterative, topo_nodes};
use super::precond::TrmcStagePlan;

/// Emits the fused two-phase Value-Hole TRMC `Theta` loop replacing `(stage1_call, stage2_call)`.
pub(crate) fn emit_fused_trmc_stage(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    e: &mut VerifyEmitter,
    dst_r: RegionId,
    plan: &TrmcStagePlan,
    scratch: &mut VerifyCloneScratch,
) -> NodeId {
    let sp = Span::synthetic();
    let frames_fact = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Unknown)));
    let (k, m, inits, theta_facts, s1_params) =
        build_trmc_stage_header(module, e, dst_r, plan, &frames_fact, scratch);
    let theta_specs: Vec<ParamSpec> = theta_facts.iter().cloned().map(ParamSpec::new).collect();
    let (tb1, tp1) = e.create_region(RegionKind::ThetaBody, &theta_specs);
    for (&op, &np) in s1_params.iter().zip(tp1[..k].iter()) {
        scratch.vmap.insert(op, np);
    }
    for &nid in topo_nodes(region_orders, plan.stage1.body) {
        if nid == plan.stage1.gamma_node {
            break;
        }
        clone_node_iterative(module, region_orders, e, tb1, nid, scratch);
    }
    let g_outs = emit_trmc_stage_gamma(
        module,
        region_orders,
        e,
        tb1,
        &tp1,
        &theta_facts,
        &frames_fact,
        k,
        m,
        plan,
        scratch,
    );
    e.set_region_results(tb1, &g_outs);
    let (theta1_nid, theta1_outs) = e.emit_theta(dst_r, tb1, &inits, &theta_facts, sp);
    let ret_fact = module
        .node_outputs(plan.stage2_call)
        .and_then(|o| o.first())
        .and_then(|&v| module.edge_fact(v))
        .cloned()
        .unwrap_or_default();
    let final_out = emit_trmc_phase2_list(
        e,
        dst_r,
        theta1_outs[k + m],
        theta1_outs[k + m + 1],
        &ret_fact,
    );
    if let Some(&orig_out) = module
        .node_outputs(plan.stage2_call)
        .and_then(|o| o.first())
    {
        scratch.vmap.insert(orig_out, final_out);
    }
    scratch.nmap.insert(plan.stage2_call, theta1_nid);
    theta1_nid
}

fn build_trmc_stage_header<'a>(
    module: &'a ZirModule,
    e: &mut VerifyEmitter,
    dst_r: RegionId,
    plan: &TrmcStagePlan,
    frames_fact: &EdgeFact,
    scratch: &VerifyCloneScratch,
) -> (usize, usize, Vec<ValueId>, Vec<EdgeFact>, &'a [ValueId]) {
    let sp = Span::synthetic();
    let s1_ins = module.node_inputs(plan.stage1_call).unwrap_or(&[]);
    let s2_ins = module.node_inputs(plan.stage2_call).unwrap_or(&[]);
    let (k, m) = (s1_ins.len(), s2_ins.len().saturating_sub(1));
    let base_fact = EdgeFact::typed(ZirType::Unknown);
    let (_, init_frames) = e.emit_prim(dst_r, PrimOp::ArrayMake, &[], frames_fact.clone(), sp);
    let (_, init_base) = e.emit_const(dst_r, ConstVal::Unit, base_fact.clone(), sp);
    let mut inits: Vec<ValueId> = s1_ins
        .iter()
        .chain(s2_ins[1..].iter())
        .map(|&v| e.map_val(&scratch.vmap, v))
        .collect();
    inits.push(init_frames);
    inits.push(init_base);
    let s1_params = module
        .regions
        .get(plan.stage1.body)
        .map_or(&[][..], |r| r.params.as_slice());
    let s2_params = module
        .regions
        .get(plan.stage2.trmc.body)
        .map_or(&[][..], |r| r.params.as_slice());
    let mut theta_facts: Vec<EdgeFact> = s1_params
        .iter()
        .chain(s2_params[1..].iter())
        .map(|&pv| module.edge_fact(pv).cloned().unwrap_or_default())
        .collect();
    theta_facts.push(frames_fact.clone());
    theta_facts.push(base_fact);
    (k, m, inits, theta_facts, s1_params)
}

#[expect(
    clippy::too_many_arguments,
    reason = "emits composed stage1->stage2 Value-Hole Gamma inside Phase-1 ThetaBody"
)]
fn emit_trmc_stage_gamma(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    e: &mut VerifyEmitter,
    tb1: RegionId,
    tp1: &[ValueId],
    theta_facts: &[EdgeFact],
    frames_fact: &EdgeFact,
    k: usize,
    m: usize,
    plan: &TrmcStagePlan,
    scratch: &mut VerifyCloneScratch,
) -> Vec<ValueId> {
    let g1_ins = module.node_inputs(plan.stage1.gamma_node).unwrap_or(&[]);
    let mapped_pred = e.map_val(&scratch.vmap, g1_ins[0]);
    let mapped_fwds: Vec<ValueId> = g1_ins[1..]
        .iter()
        .map(|&v| e.map_val(&scratch.vmap, v))
        .collect();
    let fwd_len = mapped_fwds.len();
    let mut g_fwds = mapped_fwds;
    g_fwds.extend_from_slice(tp1);
    let mut g_specs: Vec<ParamSpec> = g1_ins[1..]
        .iter()
        .map(|&v| ParamSpec::new(module.edge_fact(v).cloned().unwrap_or_default()))
        .collect();
    g_specs.extend(theta_facts.iter().cloned().map(ParamSpec::new));
    let mut g_facts = vec![EdgeFact::typed(ZirType::Bool)];
    g_facts.extend(theta_facts.iter().cloned());

    let mut built_brs = [RegionId(0); 2];
    built_brs[plan.stage1.base_bi] = emit_trmc_stage_base_br(
        module,
        region_orders,
        e,
        &g_specs,
        fwd_len,
        k,
        m,
        plan,
        scratch,
    );
    built_brs[plan.stage1.rec_bi] = emit_trmc_stage_rec_br(
        module,
        region_orders,
        e,
        &g_specs,
        frames_fact,
        fwd_len,
        k,
        m,
        plan,
        scratch,
    );
    e.emit_gamma(
        tb1,
        mapped_pred,
        &g_fwds,
        &built_brs,
        &g_facts,
        Span::synthetic(),
    )
    .1
}

#[expect(
    clippy::too_many_arguments,
    reason = "emits TRMC fused stage base branch"
)]
fn emit_trmc_stage_base_br(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    e: &mut VerifyEmitter,
    g_specs: &[ParamSpec],
    fwd_len: usize,
    k: usize,
    m: usize,
    plan: &TrmcStagePlan,
    scratch: &mut VerifyCloneScratch,
) -> RegionId {
    let sp = Span::synthetic();
    let (nb, bp) = e.create_region(RegionKind::GammaBranch, g_specs);
    for (&op, &np) in plan
        .stage2
        .base_extra_params
        .iter()
        .zip(bp[fwd_len + k..fwd_len + k + m].iter())
    {
        scratch.vmap.insert(op, np);
    }
    for &nid in topo_nodes(region_orders, plan.stage2.trmc.base_br) {
        clone_node_iterative(module, region_orders, e, nb, nid, scratch);
    }
    let s2_base_old = module
        .regions
        .get(plan.stage2.trmc.base_br)
        .and_then(|r| r.results.first())
        .copied()
        .unwrap_or(ValueId(0));
    let base_res = e.map_val(&scratch.vmap, s2_base_old);
    let (_, cont_f) = e.emit_const(
        nb,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    );
    let mut b_res = Vec::with_capacity(k + m + 3);
    b_res.push(cont_f);
    b_res.extend_from_slice(&bp[fwd_len..fwd_len + k + m]);
    b_res.push(bp[fwd_len + k + m]);
    b_res.push(base_res);
    e.set_region_results(nb, &b_res);
    nb
}

#[expect(
    clippy::too_many_arguments,
    reason = "emits TRMC fused stage1->stage2 recursive branch"
)]
fn emit_trmc_stage_rec_br(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    e: &mut VerifyEmitter,
    g_specs: &[ParamSpec],
    frames_fact: &EdgeFact,
    fwd_len: usize,
    k: usize,
    m: usize,
    plan: &TrmcStagePlan,
    scratch: &mut VerifyCloneScratch,
) -> RegionId {
    let sp = Span::synthetic();
    let (nr, rp) = e.create_region(RegionKind::GammaBranch, g_specs);
    if let Some(orig_r1) = module.regions.get(plan.stage1.rec_br) {
        for (&op, &np) in orig_r1.params.iter().zip(rp[..fwd_len].iter()) {
            scratch.vmap.insert(op, np);
        }
    }
    for &nid in topo_nodes(region_orders, plan.stage1.rec_br) {
        if nid != plan.stage1.call_node && nid != plan.stage1.ctor_node {
            clone_node_iterative(module, region_orders, e, nr, nid, scratch);
        }
    }
    let elem1 = e.map_val(
        &scratch.vmap,
        module.node_inputs(plan.stage1.ctor_node).unwrap_or(&[])[0],
    );
    let next_s1: Vec<ValueId> = module
        .node_inputs(plan.stage1.call_node)
        .unwrap_or(&[])
        .iter()
        .map(|&v| e.map_val(&scratch.vmap, v))
        .collect();
    scratch.vmap.insert(plan.stage2.hd_val, elem1);
    for (&op, &np) in plan
        .stage2
        .rec_extra_params
        .iter()
        .zip(rp[fwd_len + k..fwd_len + k + m].iter())
    {
        scratch.vmap.insert(op, np);
    }
    for &nid in topo_nodes(region_orders, plan.stage2.trmc.rec_br) {
        if nid != plan.stage2.hd_node
            && nid != plan.stage2.tl_node
            && nid != plan.stage2.trmc.call_node
            && nid != plan.stage2.trmc.ctor_node
        {
            clone_node_iterative(module, region_orders, e, nr, nid, scratch);
        }
    }
    let elem2 = e.map_val(
        &scratch.vmap,
        module
            .node_inputs(plan.stage2.trmc.ctor_node)
            .unwrap_or(&[])[0],
    );
    let (_, next_frames) = e.emit_prim(
        nr,
        PrimOp::ArrayPush,
        &[rp[fwd_len + k + m], elem2],
        frames_fact.clone(),
        sp,
    );
    let (_, cont_t) = e.emit_const(nr, ConstVal::Bool(true), EdgeFact::typed(ZirType::Bool), sp);
    let mut r_res = Vec::with_capacity(k + m + 3);
    r_res.push(cont_t);
    r_res.extend_from_slice(&next_s1);
    r_res.extend_from_slice(&rp[fwd_len + k..fwd_len + k + m]);
    r_res.push(next_frames);
    r_res.push(rp[fwd_len + k + m + 1]);
    e.set_region_results(nr, &r_res);
    nr
}

fn emit_trmc_phase2_list(
    e: &mut VerifyEmitter,
    dst_r: RegionId,
    final_frames: ValueId,
    final_base: ValueId,
    ret_fact: &EdgeFact,
) -> ValueId {
    let sp = Span::synthetic();
    let f_int = EdgeFact::typed(ZirType::Int);
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let frames_fact = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Unknown)));
    let base_fact = EdgeFact::typed(ZirType::Unknown);
    let (_, flen) = e.emit_prim(dst_r, PrimOp::ArrayLen, &[final_frames], f_int.clone(), sp);
    let (_, zero) = e.emit_const(dst_r, ConstVal::Int(Int::zero()), f_int.clone(), sp);
    let (_, has_frames) = e.emit_prim(dst_r, PrimOp::Gt, &[flen, zero], f_bool.clone(), sp);

    let br_specs = [
        ParamSpec::new(frames_fact),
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
        ],
    );
    let (_, elem) = e.emit_prim(
        tb2,
        PrimOp::ArrayGet,
        &[fp[0], tp2[0]],
        base_fact.clone(),
        sp,
    );
    let (_, cell) = e.emit_prim(
        tb2,
        PrimOp::TupleMake,
        &[elem, tp2[1]],
        ret_fact.clone(),
        sp,
    );
    let (_, one_t) = e.emit_const(tb2, ConstVal::Int(Int::one()), f_int.clone(), sp);
    let (_, next_idx) = e.emit_prim(tb2, PrimOp::Sub, &[tp2[0], one_t], f_int.clone(), sp);
    let (_, z_t) = e.emit_const(tb2, ConstVal::Int(Int::zero()), f_int.clone(), sp);
    let (_, cont2) = e.emit_prim(tb2, PrimOp::Ge, &[next_idx, z_t], f_bool, sp);
    e.set_region_results(tb2, &[cont2, next_idx, cell]);
    let (_, t2_outs) = e.emit_theta(fill_br, tb2, &[start_idx, fp[1]], &[f_int, base_fact], sp);
    e.set_region_results(fill_br, &[t2_outs[1]]);

    e.emit_gamma(
        dst_r,
        has_frames,
        &[final_frames, final_base, flen],
        &[empty_br, fill_br],
        std::slice::from_ref(ret_fact),
        sp,
    )
    .1[0]
}

/// Resolves the cons-cell list value inside `rec_br` for either explicitly
/// forwarded (`g_fwds`) or lexically captured (`g_fwds.is_empty()`) `Gamma`s.
pub(crate) fn resolve_cons_xs_param(
    module: &ZirModule,
    body: RegionId,
    gamma_node: NodeId,
    rec_br: RegionId,
) -> Option<ValueId> {
    let p0 = module.regions.as_slice()[body.index()].params[0];
    let g_fwds = &module.node_inputs(gamma_node).unwrap_or(&[])[1..];
    if g_fwds.is_empty() {
        return Some(p0);
    }
    let lp = g_fwds.iter().position(|&v| v == p0)?;
    module.regions.as_slice()[rec_br.index()]
        .params
        .get(lp)
        .copied()
}

/// Resolves `(xs_fwd, base_extra_params, rec_extra_params, expected_tail_extras)`
/// for a TRMC stage-2 `Gamma` supporting both forwarded and lexically captured branches.
#[expect(
    clippy::type_complexity,
    reason = "returns cons scrutinee, base/rec extra parameter lists, and expected recursive tail args"
)]
pub(crate) fn resolve_trmc_stage2_gamma_params<'a>(
    module: &ZirModule,
    use_counts: &[u32],
    body_reg: &'a Region,
    gamma_node: NodeId,
    base_reg: &'a Region,
    rec_reg: &'a Region,
) -> Option<(ValueId, Vec<ValueId>, Vec<ValueId>, &'a [ValueId])> {
    let g_fwds = &module.node_inputs(gamma_node).unwrap_or(&[])[1..];
    let xs_p = body_reg.params[0];
    if g_fwds.is_empty() {
        let ok = base_reg.params.is_empty()
            && rec_reg.params.is_empty()
            && use_counts[xs_p.index()] == 3;
        return ok.then(|| {
            (
                xs_p,
                body_reg.params[1..].to_vec(),
                body_reg.params[1..].to_vec(),
                &body_reg.params[1..],
            )
        });
    }
    let ok = g_fwds == body_reg.params.as_slice()
        && use_counts[xs_p.index()] == 2
        && body_reg.params[1..]
            .iter()
            .all(|&p| use_counts[p.index()] == 1)
        && use_counts[base_reg.params[0].index()] == 0
        && use_counts[rec_reg.params[0].index()] == 2;
    ok.then(|| {
        (
            rec_reg.params[0],
            base_reg.params[1..].to_vec(),
            rec_reg.params[1..].to_vec(),
            &rec_reg.params[1..],
        )
    })
}

/// Returns `true` when `stage1_func == stage2_func` with lexically captured extra params.
pub(crate) fn has_self_stage_capture_conflict(
    module: &ZirModule,
    stage1_func: zed_zir::FuncId,
    stage2_func: zed_zir::FuncId,
    stage2: &super::precond::TrmcStage2Info,
) -> bool {
    stage1_func == stage2_func
        && !stage2.base_extra_params.is_empty()
        && module
            .node_inputs(stage2.trmc.gamma_node)
            .unwrap_or(&[])
            .len()
            == 1
}

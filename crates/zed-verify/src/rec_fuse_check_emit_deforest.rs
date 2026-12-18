//! Canonical RVSDG `Theta` deforestation emitter for independent TCB replay of
//! [`super::RecFuseKind::RecDeforest`].

use zed_ds::Id;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, NodeId, ParamSpec, Region, RegionId, RegionKind, ValueId, ZirModule,
    ZirType,
};

use super::emit::{VerifyCloneScratch, VerifyEmitter, clone_node_iterative, topo_nodes};
use super::precond::DeforestPlan;

/// Emits the single `O(1)`-stack deforested `Theta` loop replacing `(prod_call, cons_call)`.
pub(crate) fn emit_deforested_theta(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    e: &mut VerifyEmitter,
    dst_r: RegionId,
    plan: &DeforestPlan,
    scratch: &mut VerifyCloneScratch,
) -> NodeId {
    let sp = Span::synthetic();
    let prod_ins = module.node_inputs(plan.prod_call).unwrap_or(&[]);
    let cons_ins = module.node_inputs(plan.cons_call).unwrap_or(&[]);
    let init_acc = e.map_val(&scratch.vmap, cons_ins[plan.cons.acc_slot]);
    let (k, m) = (prod_ins.len(), cons_ins.len().saturating_sub(2));

    let mut inits: Vec<ValueId> = prod_ins
        .iter()
        .chain(cons_ins[2..].iter())
        .map(|&v| e.map_val(&scratch.vmap, v))
        .collect();
    inits.push(init_acc);

    let orig_prod_params = module
        .regions
        .get(plan.prod.body)
        .map_or(&[][..], |r| r.params.as_slice());
    let orig_cons_params = module
        .regions
        .get(plan.cons.body)
        .map_or(&[][..], |r| r.params.as_slice());
    let acc_fact = orig_cons_params
        .get(plan.cons.acc_slot)
        .and_then(|&v| module.edge_fact(v))
        .cloned()
        .unwrap_or_default();
    let mut theta_facts: Vec<EdgeFact> = orig_prod_params
        .iter()
        .chain(orig_cons_params[2..].iter())
        .map(|&pv| module.edge_fact(pv).cloned().unwrap_or_default())
        .collect();
    theta_facts.push(acc_fact);
    let theta_specs: Vec<ParamSpec> = theta_facts.iter().cloned().map(ParamSpec::new).collect();

    let (tb, tp) = e.create_region(RegionKind::ThetaBody, &theta_specs);
    for (&op, &np) in orig_prod_params.iter().zip(tp[..k].iter()) {
        scratch.vmap.insert(op, np);
    }
    for &nid in topo_nodes(region_orders, plan.prod.body) {
        if nid == plan.prod.gamma_node {
            break;
        }
        clone_node_iterative(module, region_orders, e, tb, nid, scratch);
    }
    let g_outs = emit_deforest_gamma(
        module,
        region_orders,
        e,
        tb,
        &tp,
        &theta_facts,
        k,
        m,
        plan,
        scratch,
    );
    e.set_region_results(tb, &g_outs);
    let (theta_nid, theta_outs) = e.emit_theta(dst_r, tb, &inits, &theta_facts, sp);
    if let Some(&orig_out) = module.node_outputs(plan.cons_call).and_then(|o| o.first()) {
        scratch.vmap.insert(orig_out, theta_outs[k + m]);
    }
    scratch.nmap.insert(plan.cons_call, theta_nid);
    theta_nid
}

#[expect(
    clippy::too_many_arguments,
    reason = "emits merged producer-consumer Gamma inside deforested ThetaBody"
)]
fn emit_deforest_gamma(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    e: &mut VerifyEmitter,
    tb: RegionId,
    tp: &[ValueId],
    theta_facts: &[EdgeFact],
    k: usize,
    m: usize,
    plan: &DeforestPlan,
    scratch: &mut VerifyCloneScratch,
) -> Vec<ValueId> {
    let pg_ins = module.node_inputs(plan.prod.gamma_node).unwrap_or(&[]);
    let mapped_pred = e.map_val(&scratch.vmap, pg_ins[0]);
    let mapped_fwds: Vec<ValueId> = pg_ins[1..]
        .iter()
        .map(|&v| e.map_val(&scratch.vmap, v))
        .collect();
    let fwd_len = mapped_fwds.len();
    let mut g_fwds = mapped_fwds;
    g_fwds.extend_from_slice(tp);
    let mut g_specs: Vec<ParamSpec> = pg_ins[1..]
        .iter()
        .map(|&v| ParamSpec::new(module.edge_fact(v).cloned().unwrap_or_default()))
        .collect();
    g_specs.extend(theta_facts.iter().cloned().map(ParamSpec::new));
    let mut g_facts = vec![EdgeFact::typed(ZirType::Bool)];
    g_facts.extend(theta_facts.iter().cloned());

    let mut built_brs = [RegionId(0); 2];
    built_brs[plan.prod.base_bi] = emit_deforest_base_br(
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
    built_brs[plan.prod.rec_bi] = emit_deforest_rec_br(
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
    e.emit_gamma(
        tb,
        mapped_pred,
        &g_fwds,
        &built_brs,
        &g_facts,
        Span::synthetic(),
    )
    .1
}

#[expect(clippy::too_many_arguments, reason = "emits deforested base branch")]
fn emit_deforest_base_br(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    e: &mut VerifyEmitter,
    g_specs: &[ParamSpec],
    fwd_len: usize,
    k: usize,
    m: usize,
    plan: &DeforestPlan,
    scratch: &mut VerifyCloneScratch,
) -> RegionId {
    let sp = Span::synthetic();
    let (nb, bp) = e.create_region(RegionKind::GammaBranch, g_specs);
    for (&op, &np) in plan
        .cons
        .base_extra_params
        .iter()
        .zip(bp[fwd_len + k..fwd_len + k + m].iter())
    {
        scratch.vmap.insert(op, np);
    }
    scratch
        .vmap
        .insert(plan.cons.base_acc_param, bp[fwd_len + k + m]);
    for &nid in topo_nodes(region_orders, plan.cons.base_br) {
        clone_node_iterative(module, region_orders, e, nb, nid, scratch);
    }
    let base_res_old = module
        .regions
        .get(plan.cons.base_br)
        .and_then(|r| r.results.first())
        .copied()
        .unwrap_or(ValueId(0));
    let base_res = e.map_val(&scratch.vmap, base_res_old);
    let (_, cont_f) = e.emit_const(
        nb,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    );
    let mut b_res = Vec::with_capacity(k + m + 2);
    b_res.push(cont_f);
    b_res.extend_from_slice(&bp[fwd_len..fwd_len + k + m]);
    b_res.push(base_res);
    e.set_region_results(nb, &b_res);
    nb
}

#[expect(
    clippy::too_many_arguments,
    reason = "emits deforested recursive step branch"
)]
fn emit_deforest_rec_br(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    e: &mut VerifyEmitter,
    g_specs: &[ParamSpec],
    fwd_len: usize,
    k: usize,
    m: usize,
    plan: &DeforestPlan,
    scratch: &mut VerifyCloneScratch,
) -> RegionId {
    let sp = Span::synthetic();
    let (nr, rp) = e.create_region(RegionKind::GammaBranch, g_specs);
    if let Some(orig_pr) = module.regions.get(plan.prod.rec_br) {
        for (&op, &np) in orig_pr.params.iter().zip(rp[..fwd_len].iter()) {
            scratch.vmap.insert(op, np);
        }
    }
    for &nid in topo_nodes(region_orders, plan.prod.rec_br) {
        if nid != plan.prod.call_node && nid != plan.prod.ctor_node {
            clone_node_iterative(module, region_orders, e, nr, nid, scratch);
        }
    }
    let elem = e.map_val(
        &scratch.vmap,
        module.node_inputs(plan.prod.ctor_node).unwrap_or(&[])[0],
    );
    let next_prod_args: Vec<ValueId> = module
        .node_inputs(plan.prod.call_node)
        .unwrap_or(&[])
        .iter()
        .map(|&v| e.map_val(&scratch.vmap, v))
        .collect();
    if let Some(hv) = plan.cons.hd_val {
        scratch.vmap.insert(hv, elem);
    }
    for (&op, &np) in plan
        .cons
        .rec_extra_params
        .iter()
        .zip(rp[fwd_len + k..fwd_len + k + m].iter())
    {
        scratch.vmap.insert(op, np);
    }
    scratch
        .vmap
        .insert(plan.cons.rec_acc_param, rp[fwd_len + k + m]);
    for &nid in topo_nodes(region_orders, plan.cons.rec_br) {
        if Some(nid) != plan.cons.hd_node && nid != plan.cons.tl_node && nid != plan.cons.tail_call
        {
            clone_node_iterative(module, region_orders, e, nr, nid, scratch);
        }
    }
    let next_acc = e.map_val(
        &scratch.vmap,
        module.node_inputs(plan.cons.tail_call).unwrap_or(&[])[plan.cons.acc_slot],
    );
    let (_, cont_t) = e.emit_const(nr, ConstVal::Bool(true), EdgeFact::typed(ZirType::Bool), sp);
    let mut r_res = Vec::with_capacity(k + m + 2);
    r_res.push(cont_t);
    r_res.extend_from_slice(&next_prod_args);
    r_res.extend_from_slice(&rp[fwd_len + k..fwd_len + k + m]);
    r_res.push(next_acc);
    e.set_region_results(nr, &r_res);
    nr
}

/// Resolves `(xs_fwd, base_acc, rec_acc, base_extras, rec_extras, is_captured)` for a fold `Gamma`.
#[expect(
    clippy::type_complexity,
    reason = "returns cons scrutinee, base/rec acc params, base/rec extra params, and capture flag"
)]
pub(crate) fn resolve_fold_gamma_params(
    module: &ZirModule,
    use_counts: &[u32],
    reg: &Region,
    gamma_node: NodeId,
    base_reg: &Region,
    rec_reg: &Region,
    list_slot: usize,
) -> Option<(ValueId, ValueId, ValueId, Vec<ValueId>, Vec<ValueId>, bool)> {
    let acc_slot = 1 - list_slot;
    let (xs_p, acc_p) = (reg.params[list_slot], reg.params[acc_slot]);
    let g_fwds = &module.node_inputs(gamma_node).unwrap_or(&[])[1..];
    if g_fwds.is_empty() {
        let ok = base_reg.params.is_empty() && rec_reg.params.is_empty();
        let ex = reg.params[2..].to_vec();
        return ok.then(|| (xs_p, acc_p, acc_p, ex.clone(), ex, true));
    }
    if g_fwds.len() != reg.params.len()
        || use_counts[xs_p.index()] != 2
        || use_counts[acc_p.index()] != 1
        || reg.params[2..].iter().any(|&p| use_counts[p.index()] != 1)
    {
        return None;
    }
    let lp = g_fwds.iter().position(|&v| v == xs_p)?;
    let ap = g_fwds.iter().position(|&v| v == acc_p)?;
    if use_counts[base_reg.params[lp].index()] != 0 {
        return None;
    }
    let (mut bex, mut rex) = (Vec::with_capacity(reg.params.len() - 2), Vec::new());
    for &ep in &reg.params[2..] {
        let pos = g_fwds.iter().position(|&v| v == ep)?;
        bex.push(base_reg.params[pos]);
        rex.push(rec_reg.params[pos]);
    }
    Some((
        rec_reg.params[lp],
        base_reg.params[ap],
        rec_reg.params[ap],
        bex,
        rex,
        false,
    ))
}

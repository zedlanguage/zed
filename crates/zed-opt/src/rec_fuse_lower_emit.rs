//! RVSDG `Theta` deforestation emitter for [`super::RecFuseKind::RecDeforest`]
//! in `zed-opt::rec_fuse`.

use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, NodeId, ParamSpec, RegionId, RegionKind, ValueId, ZirModule, ZirType,
};

use super::analyze::{DeforestCand, topo_nodes};
use super::lower::{OptCloneScratch, OptEmitter, clone_node_opt};

/// Emits the single `O(1)`-stack deforested `Theta` loop replacing `(prod_call, cons_call)`.
pub(crate) fn emit_opt_deforest_theta(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    e: &mut OptEmitter,
    dst_r: RegionId,
    c: &DeforestCand,
    scratch: &mut OptCloneScratch,
) -> NodeId {
    let sp = Span::synthetic();
    let prod_ins = module.node_inputs(c.prod_call).unwrap_or(&[]);
    let cons_ins = module.node_inputs(c.cons_call).unwrap_or(&[]);
    let init_acc = e.map_val(&scratch.vmap, cons_ins[c.cons.acc_slot]);
    let (k, m) = (prod_ins.len(), cons_ins.len().saturating_sub(2));

    let mut inits: Vec<ValueId> = prod_ins
        .iter()
        .chain(cons_ins[2..].iter())
        .map(|&v| e.map_val(&scratch.vmap, v))
        .collect();
    inits.push(init_acc);

    let orig_prod_params = module
        .regions
        .get(c.prod.body)
        .map_or(&[][..], |r| r.params.as_slice());
    let orig_cons_params = module
        .regions
        .get(c.cons.body)
        .map_or(&[][..], |r| r.params.as_slice());
    let acc_fact = orig_cons_params
        .get(c.cons.acc_slot)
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
    for &nid in topo_nodes(region_orders, c.prod.body) {
        if nid == c.prod.gamma_node {
            break;
        }
        clone_node_opt(module, region_orders, e, tb, nid, scratch);
    }
    let g_outs = emit_opt_deforest_gamma(
        module,
        region_orders,
        e,
        tb,
        &tp,
        &theta_facts,
        k,
        m,
        c,
        scratch,
    );
    e.set_region_results(tb, &g_outs);
    let (theta_nid, theta_outs) = e.emit_theta(dst_r, tb, &inits, &theta_facts, sp);
    if let Some(&orig_out) = module.node_outputs(c.cons_call).and_then(|o| o.first()) {
        scratch.vmap.insert(orig_out, theta_outs[k + m]);
    }
    scratch.nmap.insert(c.cons_call, theta_nid);
    theta_nid
}

#[expect(
    clippy::too_many_arguments,
    reason = "emits merged producer-consumer Gamma inside deforested ThetaBody"
)]
fn emit_opt_deforest_gamma(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    e: &mut OptEmitter,
    tb: RegionId,
    tp: &[ValueId],
    theta_facts: &[EdgeFact],
    k: usize,
    m: usize,
    c: &DeforestCand,
    scratch: &mut OptCloneScratch,
) -> Vec<ValueId> {
    let pg_ins = module.node_inputs(c.prod.gamma_node).unwrap_or(&[]);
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
    built_brs[c.prod.base_bi] = emit_deforest_base(
        module,
        region_orders,
        e,
        &g_specs,
        fwd_len,
        k,
        m,
        c,
        scratch,
    );
    built_brs[c.prod.rec_bi] = emit_deforest_rec(
        module,
        region_orders,
        e,
        &g_specs,
        fwd_len,
        k,
        m,
        c,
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
fn emit_deforest_base(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    e: &mut OptEmitter,
    g_specs: &[ParamSpec],
    fwd_len: usize,
    k: usize,
    m: usize,
    c: &DeforestCand,
    scratch: &mut OptCloneScratch,
) -> RegionId {
    let sp = Span::synthetic();
    let (nb, bp) = e.create_region(RegionKind::GammaBranch, g_specs);
    for (&op, &np) in c
        .cons
        .base_extra_params
        .iter()
        .zip(bp[fwd_len + k..fwd_len + k + m].iter())
    {
        scratch.vmap.insert(op, np);
    }
    scratch
        .vmap
        .insert(c.cons.base_acc_param, bp[fwd_len + k + m]);
    for &nid in topo_nodes(region_orders, c.cons.base_br) {
        clone_node_opt(module, region_orders, e, nb, nid, scratch);
    }
    let base_res_old = module
        .regions
        .get(c.cons.base_br)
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
fn emit_deforest_rec(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    e: &mut OptEmitter,
    g_specs: &[ParamSpec],
    fwd_len: usize,
    k: usize,
    m: usize,
    c: &DeforestCand,
    scratch: &mut OptCloneScratch,
) -> RegionId {
    let sp = Span::synthetic();
    let (nr, rp) = e.create_region(RegionKind::GammaBranch, g_specs);
    if let Some(orig_pr) = module.regions.get(c.prod.rec_br) {
        for (&op, &np) in orig_pr.params.iter().zip(rp[..fwd_len].iter()) {
            scratch.vmap.insert(op, np);
        }
    }
    for &nid in topo_nodes(region_orders, c.prod.rec_br) {
        if nid != c.prod.call_node && nid != c.prod.ctor_node {
            clone_node_opt(module, region_orders, e, nr, nid, scratch);
        }
    }
    let elem = e.map_val(
        &scratch.vmap,
        module.node_inputs(c.prod.ctor_node).unwrap_or(&[])[0],
    );
    let next_prod: Vec<ValueId> = module
        .node_inputs(c.prod.call_node)
        .unwrap_or(&[])
        .iter()
        .map(|&v| e.map_val(&scratch.vmap, v))
        .collect();
    if let Some(hv) = c.cons.hd_val {
        scratch.vmap.insert(hv, elem);
    }
    for (&op, &np) in c
        .cons
        .rec_extra_params
        .iter()
        .zip(rp[fwd_len + k..fwd_len + k + m].iter())
    {
        scratch.vmap.insert(op, np);
    }
    scratch
        .vmap
        .insert(c.cons.rec_acc_param, rp[fwd_len + k + m]);
    for &nid in topo_nodes(region_orders, c.cons.rec_br) {
        if Some(nid) != c.cons.hd_node && nid != c.cons.tl_node && nid != c.cons.tail_call {
            clone_node_opt(module, region_orders, e, nr, nid, scratch);
        }
    }
    let next_acc = e.map_val(
        &scratch.vmap,
        module.node_inputs(c.cons.tail_call).unwrap_or(&[])[c.cons.acc_slot],
    );
    let (_, cont_t) = e.emit_const(nr, ConstVal::Bool(true), EdgeFact::typed(ZirType::Bool), sp);
    let mut r_res = Vec::with_capacity(k + m + 2);
    r_res.push(cont_t);
    r_res.extend_from_slice(&next_prod);
    r_res.extend_from_slice(&rp[fwd_len + k..fwd_len + k + m]);
    r_res.push(next_acc);
    e.set_region_results(nr, &r_res);
    nr
}

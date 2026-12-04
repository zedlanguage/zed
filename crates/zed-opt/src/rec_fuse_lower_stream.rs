//! RVSDG `Theta` stream-to-fold emitter for `ThetaStreamToFold` in `zed-opt::rec_fuse`.

use zed_span::Span;
use zed_zir::{EdgeFact, NodeId, NodeKind, ParamSpec, RegionId, RegionKind, ValueId, ZirModule};

use super::analyze::topo_nodes;
use super::analyze_stream::ThetaStreamCand;
use super::lower::{OptCloneScratch, OptEmitter, clone_node_opt};

/// Emits the single fused `Theta` replacing `prod_theta` + guarded `cons_gamma`.
pub(crate) fn emit_opt_stream_theta(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    e: &mut OptEmitter,
    dst_r: RegionId,
    c: ThetaStreamCand,
    scratch: &mut OptCloneScratch,
) -> NodeId {
    let sp = Span::synthetic();
    let prod_ins = module.node_inputs(c.prod_theta).unwrap_or(&[]);
    let k = c.prod_arr_slot;
    let init_acc = e.map_val(&scratch.vmap, c.cons_init_acc);
    let acc_fact = module
        .edge_fact(c.cons_init_acc)
        .cloned()
        .unwrap_or_default();

    let mut inits: Vec<ValueId> = prod_ins[..k]
        .iter()
        .map(|&v| e.map_val(&scratch.vmap, v))
        .collect();
    inits.push(init_acc);

    let orig_tb = module.regions.get(c.prod_body);
    let orig_tp = orig_tb.map_or(&[][..], |r| r.params.as_slice());
    let mut theta_facts: Vec<EdgeFact> = orig_tp[..k]
        .iter()
        .map(|&pv| module.edge_fact(pv).cloned().unwrap_or_default())
        .collect();
    theta_facts.push(acc_fact.clone());
    let theta_specs: Vec<ParamSpec> = theta_facts.iter().cloned().map(ParamSpec::new).collect();

    let (tb_f, tp_f) = e.create_region(RegionKind::ThetaBody, &theta_specs);
    for (&op, &np) in orig_tp.iter().zip(tp_f.iter()) {
        scratch.vmap.insert(op, np);
    }
    let arr_orig_param = orig_tp[k];
    for &nid in topo_nodes(region_orders, c.prod_body) {
        if nid == c.prod_push_node {
            inline_opt_fold_step(module, region_orders, e, tb_f, nid, c, scratch);
        } else if let Some(brs) = opt_gamma_branches_for_push(module, nid, c.prod_push_node) {
            emit_opt_filter_gamma(
                module,
                region_orders,
                e,
                tb_f,
                nid,
                brs,
                arr_orig_param,
                &acc_fact,
                c,
                scratch,
            );
        } else {
            clone_node_opt(module, region_orders, e, tb_f, nid, scratch);
        }
    }
    let res: Vec<ValueId> = orig_tb
        .map_or(&[][..], |r| r.results.as_slice())
        .iter()
        .map(|&rv| e.map_val(&scratch.vmap, rv))
        .collect();
    e.set_region_results(tb_f, &res);
    let (theta_nid, theta_outs) = e.emit_theta(dst_r, tb_f, &inits, &theta_facts, sp);
    if let Some(&orig_out) = module.node_outputs(c.cons_gamma).and_then(|o| o.first()) {
        scratch.vmap.insert(orig_out, theta_outs[k]);
    }
    scratch.nmap.insert(c.cons_gamma, theta_nid);
    theta_nid
}

fn opt_gamma_branches_for_push(
    module: &ZirModule,
    nid: NodeId,
    push_node: NodeId,
) -> Option<&[RegionId]> {
    let NodeKind::Gamma { branches } = module.nodes.get(nid)?.kind else {
        return None;
    };
    let brs = module.gamma_branches(branches)?;
    let target_r = module.nodes.get(push_node)?.region;
    brs.contains(&target_r).then_some(brs)
}

#[expect(
    clippy::too_many_arguments,
    reason = "rewrites filter Gamma inside ThetaStreamToFold replacing ArrayPush with consumer fold step"
)]
fn emit_opt_filter_gamma(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    e: &mut OptEmitter,
    tb_f: RegionId,
    gamma_nid: NodeId,
    brs: &[RegionId],
    arr_orig_param: ValueId,
    acc_fact: &EdgeFact,
    c: ThetaStreamCand,
    scratch: &mut OptCloneScratch,
) {
    let sp = Span::synthetic();
    let g_ins = module.node_inputs(gamma_nid).unwrap_or(&[]);
    let g_outs_orig = module.node_outputs(gamma_nid).unwrap_or(&[]);
    let mapped_pred = e.map_val(&scratch.vmap, g_ins[0]);
    let mapped_fwds: Vec<ValueId> = g_ins[1..]
        .iter()
        .map(|&v| e.map_val(&scratch.vmap, v))
        .collect();
    let arr_fwd_idx = g_ins[1..].iter().position(|&v| v == arr_orig_param);
    let specs: Vec<ParamSpec> = g_ins[1..]
        .iter()
        .enumerate()
        .map(|(i, &v)| {
            if Some(i) == arr_fwd_idx {
                ParamSpec::new(acc_fact.clone())
            } else {
                ParamSpec::new(module.edge_fact(v).cloned().unwrap_or_default())
            }
        })
        .collect();
    let arr_orig_res = module
        .regions
        .get(c.prod_body)
        .and_then(|r| r.results.get(1 + c.prod_arr_slot))
        .copied();
    let out_facts: Vec<EdgeFact> = g_outs_orig
        .iter()
        .map(|&ov| {
            if Some(ov) == arr_orig_res {
                acc_fact.clone()
            } else {
                module.edge_fact(ov).cloned().unwrap_or_default()
            }
        })
        .collect();
    let mut new_brs = Vec::with_capacity(brs.len());
    for &br in brs {
        let (nb, bp) = e.create_region(RegionKind::GammaBranch, &specs);
        if let Some(orig_b) = module.regions.get(br) {
            for (&op, &np) in orig_b.params.iter().zip(bp.iter()) {
                scratch.vmap.insert(op, np);
            }
            for &cnid in topo_nodes(region_orders, br) {
                if cnid == c.prod_push_node {
                    inline_opt_fold_step(module, region_orders, e, nb, cnid, c, scratch);
                } else {
                    clone_node_opt(module, region_orders, e, nb, cnid, scratch);
                }
            }
            let res: Vec<ValueId> = orig_b
                .results
                .iter()
                .map(|&rv| e.map_val(&scratch.vmap, rv))
                .collect();
            e.set_region_results(nb, &res);
        }
        new_brs.push(nb);
    }
    let (ng, nouts) = e.emit_gamma(tb_f, mapped_pred, &mapped_fwds, &new_brs, &out_facts, sp);
    scratch.nmap.insert(gamma_nid, ng);
    for (&oo, &no) in g_outs_orig.iter().zip(nouts.iter()) {
        scratch.vmap.insert(oo, no);
    }
}

fn inline_opt_fold_step(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    e: &mut OptEmitter,
    dst_r: RegionId,
    push_nid: NodeId,
    c: ThetaStreamCand,
    scratch: &mut OptCloneScratch,
) {
    let push_ins = module.node_inputs(push_nid).unwrap_or(&[]);
    let cur_acc = e.map_val(&scratch.vmap, push_ins[0]);
    let elem = e.map_val(&scratch.vmap, push_ins[1]);
    scratch.vmap.insert(c.cons_acc_param, cur_acc);
    scratch.vmap.insert(c.cons_elem_val, elem);
    for &cnid in topo_nodes(region_orders, c.cons_body) {
        if cnid != c.cons_get_node && !c.cons_step_skip.contains(&cnid) {
            clone_node_opt(module, region_orders, e, dst_r, cnid, scratch);
        }
    }
    let next_acc = e.map_val(&scratch.vmap, c.cons_next_acc);
    if let Some(&push_out) = module.node_outputs(push_nid).and_then(|o| o.first()) {
        scratch.vmap.insert(push_out, next_acc);
    }
}

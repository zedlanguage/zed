//! Strictly `O(|func|)` `ThetaStreamToFold` matcher for `zed-opt::rec_fuse`.

use zed_ds::Id;
use zed_num::Int;
use zed_zir::{
    ConstVal, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule,
};

use super::analyze::{
    AnalyzeIdx, OptEffect, is_strictly_forced_in_region, region_effect, region_has_meta, topo_nodes,
};
use super::batch::OptCallerOrder;

/// Matched `ThetaStreamToFold` candidate.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ThetaStreamCand {
    pub(crate) caller_func: FuncId,
    pub(crate) caller_region: RegionId,
    pub(crate) arr_init_node: NodeId,
    pub(crate) prod_theta: NodeId,
    pub(crate) prod_body: RegionId,
    pub(crate) prod_arr_slot: usize,
    pub(crate) prod_push_node: NodeId,
    pub(crate) mid_arr: ValueId,
    pub(crate) len_node: NodeId,
    pub(crate) guard_cmp_node: NodeId,
    pub(crate) cons_gamma: NodeId,
    pub(crate) cons_body: RegionId,
    pub(crate) cons_get_node: NodeId,
    pub(crate) cons_elem_val: ValueId,
    pub(crate) cons_acc_param: ValueId,
    pub(crate) cons_next_acc: ValueId,
    pub(crate) cons_init_acc: ValueId,
    pub(crate) cons_step_skip: [NodeId; 3],
}

/// Extracted canonical `0..len` `ArrayGet` fold `Theta`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ExtractedOptFold {
    pub(crate) theta_node: NodeId,
    pub(crate) body: RegionId,
    pub(crate) get_node: NodeId,
    pub(crate) elem_val: ValueId,
    pub(crate) acc_param: ValueId,
    pub(crate) next_acc: ValueId,
    pub(crate) step_skip: [NodeId; 3],
}

/// Attempts to match a sound `ThetaStreamToFold` candidate rooted at `cons_gamma`.
pub(crate) fn match_theta_stream_at(
    module: &ZirModule,
    idx: &AnalyzeIdx,
    order: &[NodeId],
    co: &mut OptCallerOrder,
    caller_func: FuncId,
    caller_region: RegionId,
    cons_gamma: NodeId,
) -> Option<ThetaStreamCand> {
    let NodeKind::Gamma { branches } = module.nodes.as_slice()[cons_gamma.index()].kind else {
        return None;
    };
    let brs = module.gamma_branches(branches).unwrap_or(&[]);
    let c_ins = module.node_inputs(cons_gamma).unwrap_or(&[]);
    if brs.len() != 2 || c_ins.len() != 4 {
        return None;
    }
    let (pred_v, mid_arr, len_v, init_acc) = (c_ins[0], c_ins[1], c_ins[2], c_ins[3]);
    let (len_node, guard_cmp_node) =
        match_stream_guard(module, idx, caller_region, pred_v, mid_arr, len_v)?;
    let (arr_init_node, prod_theta, prod_body, prod_arr_slot, prod_push_node, prod_eff) =
        match_stream_producer(module, idx, caller_region, mid_arr)?;
    let empty_reg = &module.regions.as_slice()[brs[0].index()];
    if region_has_meta(module, idx, brs[1])
        || !co.intervening_order_ok(
            module,
            &idx.func_impure,
            order,
            prod_theta,
            cons_gamma,
            prod_eff,
        )
        || !empty_reg.nodes.is_empty()
        || empty_reg.results != vec![empty_reg.params[2]]
    {
        return None;
    }
    // Extract canonical `0..len` fold `Theta` + in-bounds `ArrayGet` BEFORE classifying
    // `run_br` effect so the guarded loop & in-bounds load are exempted safely.
    let cons = extract_fold_theta(module, &idx.region_orders, brs[1], &idx.use_counts)?;
    let exempt = [cons.theta_node, cons.get_node];
    let cons_eff = region_effect(module, &idx.func_impure, brs[1], None, &exempt);
    if cons_eff == OptEffect::Impure
        || (prod_eff == OptEffect::MayFailPure && cons_eff == OptEffect::MayFailPure)
    {
        return None;
    }
    if prod_eff != OptEffect::TotalPure
        && !is_strictly_forced_in_region(
            module,
            &idx.region_orders,
            cons.body,
            cons.elem_val,
            cons.next_acc,
        )
    {
        return None;
    }
    Some(ThetaStreamCand {
        caller_func,
        caller_region,
        arr_init_node,
        prod_theta,
        prod_body,
        prod_arr_slot,
        prod_push_node,
        mid_arr,
        len_node,
        guard_cmp_node,
        cons_gamma,
        cons_body: cons.body,
        cons_get_node: cons.get_node,
        cons_elem_val: cons.elem_val,
        cons_acc_param: cons.acc_param,
        cons_next_acc: cons.next_acc,
        cons_init_acc: init_acc,
        cons_step_skip: cons.step_skip,
    })
}

fn match_stream_guard(
    module: &ZirModule,
    idx: &AnalyzeIdx,
    caller_region: RegionId,
    pred_v: ValueId,
    mid_arr: ValueId,
    len_v: ValueId,
) -> Option<(NodeId, NodeId)> {
    let ValueOrigin::NodeOutput {
        node: len_node,
        index: 0,
    } = module.values.as_slice()[len_v.index()].origin
    else {
        return None;
    };
    let ok = idx.use_counts[mid_arr.index()] == 2
        && idx.use_counts[len_v.index()] == 2
        && idx.use_counts[pred_v.index()] == 1
        && module.nodes.as_slice()[len_node.index()].region == caller_region
        && module.nodes.as_slice()[len_node.index()].kind == NodeKind::Prim(PrimOp::ArrayLen)
        && module.node_inputs(len_node) == Some(&[mid_arr]);
    ok.then(|| match_gt_zero(module, pred_v, len_v))
        .flatten()
        .filter(|&g| module.nodes.as_slice()[g.index()].region == caller_region)
        .map(|g| (len_node, g))
}

fn match_stream_producer(
    module: &ZirModule,
    idx: &AnalyzeIdx,
    caller_region: RegionId,
    mid_arr: ValueId,
) -> Option<(NodeId, NodeId, RegionId, usize, NodeId, OptEffect)> {
    let ValueOrigin::NodeOutput {
        node: prod_theta,
        index: out_i,
    } = module.values.as_slice()[mid_arr.index()].origin
    else {
        return None;
    };
    let pnode = &module.nodes.as_slice()[prod_theta.index()];
    let NodeKind::Theta { body: prod_body } = pnode.kind else {
        return None;
    };
    let prod_ins = module.node_inputs(prod_theta).unwrap_or(&[]);
    let prod_outs = module.node_outputs(prod_theta).unwrap_or(&[]);
    if pnode.region != caller_region
        || prod_ins.is_empty()
        || (out_i as usize) + 1 != prod_ins.len()
        || prod_outs[..prod_outs.len() - 1]
            .iter()
            .any(|&v| idx.use_counts[v.index()] != 0)
    {
        return None;
    }
    let prod_arr_slot = prod_ins.len() - 1;
    let arr_init_val = prod_ins[prod_arr_slot];
    let ValueOrigin::NodeOutput {
        node: arr_init_node,
        index: 0,
    } = module.values.as_slice()[arr_init_val.index()].origin
    else {
        return None;
    };
    let prod_eff = region_effect(module, &idx.func_impure, prod_body, None, &[]);
    let init_node = &module.nodes.as_slice()[arr_init_node.index()];
    let ok = init_node.region == caller_region
        && init_node.kind == NodeKind::Prim(PrimOp::ArrayMake)
        && module.node_inputs(arr_init_node).unwrap_or(&[]).is_empty()
        && idx.use_counts[arr_init_val.index()] == 1
        && prod_eff != OptEffect::Impure
        && !region_has_meta(module, idx, prod_body);
    if !ok {
        return None;
    }
    let prod_push_node = find_single_push(module, prod_body, prod_arr_slot, &idx.use_counts)?;
    Some((
        arr_init_node,
        prod_theta,
        prod_body,
        prod_arr_slot,
        prod_push_node,
        prod_eff,
    ))
}

fn find_single_push(
    module: &ZirModule,
    tb: RegionId,
    arr_slot: usize,
    use_counts: &[u32],
) -> Option<NodeId> {
    let reg = &module.regions.as_slice()[tb.index()];
    let (arr_p, arr_res) = (reg.params[arr_slot], reg.results[1 + arr_slot]);
    if use_counts[arr_p.index()] != 1 || use_counts[arr_res.index()] != 1 {
        return None;
    }
    if let Some(pn) = match_push_of(module, arr_res, arr_p) {
        return Some(pn);
    }
    let ValueOrigin::NodeOutput { node: gn, index } =
        module.values.as_slice()[arr_res.index()].origin
    else {
        return None;
    };
    let NodeKind::Gamma { branches } = module.nodes.as_slice()[gn.index()].kind else {
        return None;
    };
    let brs = module.gamma_branches(branches).unwrap_or(&[]);
    let arr_fwd_i = module.node_inputs(gn).unwrap_or(&[])[1..]
        .iter()
        .position(|&v| v == arr_p)?;
    let (mut push_n, mut pass_cnt) = (None, 0usize);
    for &br in brs {
        let breg = &module.regions.as_slice()[br.index()];
        let (bp, br_v) = (breg.params[arr_fwd_i], breg.results[index as usize]);
        if use_counts[bp.index()] != 1 || use_counts[br_v.index()] != 1 {
            return None;
        }
        if br_v == bp {
            pass_cnt += 1;
        } else if let Some(pn) = match_push_of(module, br_v, bp) {
            push_n = Some(pn);
        }
    }
    (brs.len() == 2 && pass_cnt == 1)
        .then_some(push_n)
        .flatten()
}

fn match_push_of(module: &ZirModule, out_v: ValueId, arr_v: ValueId) -> Option<NodeId> {
    match module.values.as_slice()[out_v.index()].origin {
        ValueOrigin::NodeOutput { node, index: 0 }
            if module.nodes.as_slice()[node.index()].kind == NodeKind::Prim(PrimOp::ArrayPush)
                && module.node_inputs(node).unwrap_or(&[]).first() == Some(&arr_v) =>
        {
            Some(node)
        }
        _ => None,
    }
}

pub(crate) fn match_gt_zero(module: &ZirModule, pred_v: ValueId, len_v: ValueId) -> Option<NodeId> {
    let ValueOrigin::NodeOutput { node, index: 0 } =
        module.values.as_slice()[pred_v.index()].origin
    else {
        return None;
    };
    let ins = module.node_inputs(node).unwrap_or(&[]);
    let ok = ins.len() == 2
        && match module.nodes.as_slice()[node.index()].kind {
            NodeKind::Prim(PrimOp::Gt) => {
                ins[0] == len_v && const_int_node(module, ins[1], 0).is_some()
            }
            NodeKind::Prim(PrimOp::Lt) => {
                const_int_node(module, ins[0], 0).is_some() && ins[1] == len_v
            }
            NodeKind::Prim(PrimOp::Ne) => {
                (ins[0] == len_v && const_int_node(module, ins[1], 0).is_some())
                    || (const_int_node(module, ins[0], 0).is_some() && ins[1] == len_v)
            }
            NodeKind::Prim(PrimOp::Ge) => {
                ins[0] == len_v && const_int_node(module, ins[1], 1).is_some()
            }
            NodeKind::Prim(PrimOp::Le) => {
                const_int_node(module, ins[0], 1).is_some() && ins[1] == len_v
            }
            _ => false,
        };
    ok.then_some(node)
}

fn const_int_node(module: &ZirModule, v: ValueId, expected: i64) -> Option<NodeId> {
    match module.values.as_slice()[v.index()].origin {
        ValueOrigin::NodeOutput { node, index: 0 }
            if matches!(
                module.nodes.as_slice()[node.index()].kind,
                NodeKind::Const(cid)
                    if module.consts.as_slice()[cid.index()]
                        == ConstVal::Int(Int::from(expected))
            ) =>
        {
            Some(node)
        }
        _ => None,
    }
}

pub(crate) fn extract_fold_theta(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    run_br: RegionId,
    use_counts: &[u32],
) -> Option<ExtractedOptFold> {
    let rreg = &module.regions.as_slice()[run_br.index()];
    let &theta_node = topo_nodes(region_orders, run_br).last()?;
    let NodeKind::Theta { body } = module.nodes.as_slice()[theta_node.index()].kind else {
        return None;
    };
    let (tins, touts) = (
        module.node_inputs(theta_node).unwrap_or(&[]),
        module.node_outputs(theta_node).unwrap_or(&[]),
    );
    let breg = &module.regions.as_slice()[body.index()];
    let zero_n = tins.first().and_then(|&v| const_int_node(module, v, 0))?;
    if rreg.params.len() != 3
        || rreg.results.len() != 1
        || rreg.nodes.len() != 2
        || tins.len() != 2
        || module.nodes.as_slice()[zero_n.index()].region != run_br
        || use_counts[tins[0].index()] != 1
        || tins[1] != rreg.params[2]
        || use_counts[rreg.params[2].index()] != 1
        || use_counts[touts[0].index()] != 0
        || touts[1] != rreg.results[0]
        || use_counts[touts[1].index()] != 1
        || breg.params.len() != 2
        || breg.results.len() != 3
    {
        return None;
    }
    let (idx_p, acc_p) = (breg.params[0], breg.params[1]);
    let step_skip = match_fold_counter(
        module,
        body,
        use_counts,
        idx_p,
        rreg.params[1],
        breg.results[0],
        breg.results[1],
    )?;
    let mut get_node = None;
    for &nid in topo_nodes(region_orders, body) {
        if module.nodes.as_slice()[nid.index()].kind == NodeKind::Prim(PrimOp::ArrayGet)
            && module.node_inputs(nid) == Some(&[rreg.params[0], idx_p])
        {
            if get_node.is_some() {
                return None;
            }
            get_node = Some((nid, module.node_outputs(nid).unwrap_or(&[])[0]));
        }
    }
    let (gn, elem_val) = get_node?;
    let counts_ok = use_counts[idx_p.index()] == 2
        && use_counts[rreg.params[0].index()] == 1
        && use_counts[rreg.params[1].index()] == 1;
    counts_ok.then_some(ExtractedOptFold {
        theta_node,
        body,
        get_node: gn,
        elem_val,
        acc_param: acc_p,
        next_acc: breg.results[2],
        step_skip,
    })
}

fn match_fold_counter(
    module: &ZirModule,
    body: RegionId,
    use_counts: &[u32],
    idx_p: ValueId,
    len_p: ValueId,
    cont_v: ValueId,
    next_idx_v: ValueId,
) -> Option<[NodeId; 3]> {
    let ValueOrigin::NodeOutput {
        node: next_idx_n,
        index: 0,
    } = module.values.as_slice()[next_idx_v.index()].origin
    else {
        return None;
    };
    let add_ins = module.node_inputs(next_idx_n).unwrap_or(&[]);
    if module.nodes.as_slice()[next_idx_n.index()].region != body
        || module.nodes.as_slice()[next_idx_n.index()].kind != NodeKind::Prim(PrimOp::Add)
        || add_ins.len() != 2
    {
        return None;
    }
    let one_v = if add_ins[0] == idx_p {
        add_ins[1]
    } else if add_ins[1] == idx_p {
        add_ins[0]
    } else {
        return None;
    };
    let one_n = const_int_node(module, one_v, 1)?;
    let ValueOrigin::NodeOutput {
        node: cont_n,
        index: 0,
    } = module.values.as_slice()[cont_v.index()].origin
    else {
        return None;
    };
    let cont_ok = match module.nodes.as_slice()[cont_n.index()].kind {
        NodeKind::Prim(PrimOp::Lt) => module.node_inputs(cont_n) == Some(&[next_idx_v, len_p]),
        NodeKind::Prim(PrimOp::Gt) => module.node_inputs(cont_n) == Some(&[len_p, next_idx_v]),
        _ => false,
    };
    (module.nodes.as_slice()[one_n.index()].region == body
        && module.nodes.as_slice()[cont_n.index()].region == body
        && cont_ok
        && use_counts[one_v.index()] == 1
        && use_counts[next_idx_v.index()] == 2
        && use_counts[cont_v.index()] == 1)
        .then_some([one_n, next_idx_n, cont_n])
}

#[cfg(test)]
mod tests {
    use super::{match_fold_counter, match_gt_zero};
    use zed_ds::Id;
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_span::Span;
    use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ValueId, ZirType};

    #[test]
    fn guard_and_counter_commuted_variants() {
        let sp = Span::synthetic();
        let (fi, fb) = (
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::Bool),
        );
        let (mut int, mut b) = (Interner::new(), ModuleBuilder::new());
        let ps = [ParamSpec::new(fi.clone()), ParamSpec::new(fi.clone())];
        let (_, body, p) = b
            .begin_function(int.intern("f"), &ps, true, sp)
            .unwrap_or_default();
        let val = |r: Result<(_, ValueId), _>| r.map_or(ValueId(0), |x| x.1);
        let z0 = val(b.emit_const(body, ConstVal::Int(Int::from(0)), fi.clone(), sp));
        let o1 = val(b.emit_const(body, ConstVal::Int(Int::from(1)), fi.clone(), sp));
        let g1 = val(b.emit_prim(body, PrimOp::Ne, &[p[0], z0], fb.clone(), sp));
        let g2 = val(b.emit_prim(body, PrimOp::Ne, &[z0, p[0]], fb.clone(), sp));
        let g3 = val(b.emit_prim(body, PrimOp::Ge, &[p[0], o1], fb.clone(), sp));
        let g4 = val(b.emit_prim(body, PrimOp::Le, &[o1, p[0]], fb.clone(), sp));
        let g5 = val(b.emit_prim(body, PrimOp::Eq, &[p[0], z0], fb.clone(), sp));
        let c1 = val(b.emit_const(body, ConstVal::Int(Int::from(1)), fi.clone(), sp));
        let nx = val(b.emit_prim(body, PrimOp::Add, &[c1, p[1]], fi.clone(), sp));
        let bad_nx = val(b.emit_prim(body, PrimOp::Add, &[c1, c1], fi, sp));
        let ct = val(b.emit_prim(body, PrimOp::Gt, &[p[0], nx], fb.clone(), sp));
        let bad_ct = val(b.emit_prim(body, PrimOp::Eq, &[nx, p[0]], fb, sp));
        let _ = b.set_region_results(body, &[ct]);
        let m = b.finish();
        assert!(match_gt_zero(&m, g1, p[0]).is_some() && match_gt_zero(&m, g2, p[0]).is_some());
        assert!(match_gt_zero(&m, g3, p[0]).is_some() && match_gt_zero(&m, g4, p[0]).is_some());
        assert!(match_gt_zero(&m, g5, p[0]).is_none());
        let mut uses = vec![1u32; m.values.len()];
        uses[nx.index()] = 2;
        assert!(match_fold_counter(&m, body, &uses, p[1], p[0], ct, nx).is_some());
        assert!(match_fold_counter(&m, body, &uses, p[1], p[0], ct, bad_nx).is_none());
        assert!(match_fold_counter(&m, body, &uses, p[1], p[0], bad_ct, nx).is_none());
    }
}

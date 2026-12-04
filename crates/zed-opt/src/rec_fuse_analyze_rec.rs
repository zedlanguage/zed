//! Recursive producer, fold-consumer, and TRMC stage-2 matchers for `zed-opt::rec_fuse`.

use zed_ds::Id;
use zed_intern::SymId;
use zed_zir::{ApplyTarget, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueOrigin, ZirModule};

use super::analyze::{
    AnalyzeIdx, DeforestCand, OptEffect, OptFoldFunc, OptTrmcFunc, OptTrmcStage2, TrmcStageCand,
    const_atom_node, detect_nil_dispatch, extract_cons_unpack, intervening_order_ok,
    is_strictly_forced_in_region, nil_dispatch_body_ok, region_effect, region_has_meta,
    region_has_self, region_uses_except, topo_nodes,
};
use super::analyze_effects::trmc_control_paths_total_pure;

pub(crate) fn detect_trmc_list(
    module: &ZirModule,
    idx: &AnalyzeIdx,
    fid: FuncId,
) -> Option<OptTrmcFunc> {
    let body = module.funcs.as_slice()[fid.index()].body;
    let reg = &module.regions.as_slice()[body.index()];
    let raw_eff = region_effect(module, &idx.func_impure, body, Some(fid), &[]);
    let order = topo_nodes(&idx.region_orders, body);
    let &gamma_node = order.last()?;
    let NodeKind::Gamma { branches } = module.nodes.as_slice()[gamma_node.index()].kind else {
        return None;
    };
    let brs = module.gamma_branches(branches).unwrap_or(&[]);
    let header_ok = !reg.params.is_empty()
        && reg.results.len() == 1
        && !region_has_meta(module, idx, body)
        && raw_eff != OptEffect::Impure
        && brs.len() == 2
        && module.node_outputs(gamma_node) == Some(&[reg.results[0]])
        && !order[..order.len() - 1].iter().any(|&n| {
            matches!(
                module.nodes.as_slice()[n.index()].kind,
                NodeKind::Apply { target: ApplyTarget::Direct(c) } if c == fid
            )
        });
    let (r0, r1) = (
        header_ok && region_has_self(module, fid, brs[0]),
        header_ok && region_has_self(module, fid, brs[1]),
    );
    if !header_ok || r0 == r1 {
        return None;
    }
    let (rec_bi, base_bi) = (usize::from(r1), 1 - usize::from(r1));
    let (call_node, ctor_node, call_pos) =
        match_trmc_rec(module, &idx.region_orders, fid, brs[rec_bi])?;
    let base_reg = &module.regions.as_slice()[brs[base_bi].index()];
    if base_reg.results.len() != 1 || base_reg.nodes.len() != 1 {
        return None;
    }
    let (base_nil_node, nil_tag) = const_atom_node(module, base_reg.results[0])?;
    if module.nodes.as_slice()[base_nil_node.index()].region != brs[base_bi] {
        return None;
    }
    let pred_nil = find_pred_nil(module, idx, body, gamma_node, reg.params[0], nil_tag);
    if !trmc_control_paths_total_pure(
        module,
        &idx.region_orders,
        &idx.func_impure,
        fid,
        body,
        brs[rec_bi],
        call_node,
        call_pos,
        pred_nil,
    ) {
        return None;
    }
    let effect = trmc_effective_effect(module, idx, fid, body, base_nil_node, pred_nil, raw_eff);
    Some(OptTrmcFunc {
        body,
        gamma_node,
        rec_bi,
        base_bi,
        rec_br: brs[rec_bi],
        base_br: brs[base_bi],
        call_node,
        ctor_node,
        nil_tag,
        effect,
    })
}

fn find_pred_nil(
    module: &ZirModule,
    idx: &AnalyzeIdx,
    body: RegionId,
    gamma_node: NodeId,
    param0: zed_zir::ValueId,
    nil_tag: SymId,
) -> Option<NodeId> {
    detect_nil_dispatch(module, gamma_node, param0)
        .filter(|&(s, _, pn, _)| s == nil_tag && module.nodes.as_slice()[pn.index()].region == body)
        .and_then(|(_, _, _, opt)| opt)
        .filter(|&(nc, nv)| {
            module.nodes.as_slice()[nc.index()].region == body && idx.use_counts[nv.index()] == 1
        })
        .map(|(nc, _)| nc)
}

fn trmc_effective_effect(
    module: &ZirModule,
    idx: &AnalyzeIdx,
    fid: FuncId,
    body: RegionId,
    base_nil_node: NodeId,
    pred_nil: Option<NodeId>,
    raw_eff: OptEffect,
) -> OptEffect {
    if raw_eff != OptEffect::MayFailPure {
        return raw_eff;
    }
    let exempt: &[NodeId] = match pred_nil {
        Some(pn) => &[base_nil_node, pn],
        None => &[base_nil_node],
    };
    region_effect(module, &idx.func_impure, body, Some(fid), exempt)
}

fn match_trmc_rec(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    fid: FuncId,
    br: RegionId,
) -> Option<(NodeId, NodeId, usize)> {
    let reg = &module.regions.as_slice()[br.index()];
    let order = topo_nodes(region_orders, br);
    let mut call_n = None;
    for (pos, &nid) in order.iter().enumerate() {
        if matches!(
            module.nodes.as_slice()[nid.index()].kind,
            NodeKind::Apply { target: ApplyTarget::Direct(c) } if c == fid
        ) {
            if call_n.is_some() {
                return None;
            }
            call_n = Some((nid, pos));
        }
    }
    let (call_node, call_pos) = call_n?;
    let call_outs = module.node_outputs(call_node).unwrap_or(&[]);
    let &ctor_node = order.last()?;
    let cins = module.node_inputs(ctor_node).unwrap_or(&[]);
    let ok = call_outs.len() == 1
        && ctor_node != call_node
        && reg.results.len() == 1
        && module.node_outputs(ctor_node) == Some(&[reg.results[0]])
        && module.nodes.as_slice()[ctor_node.index()].kind == NodeKind::Prim(PrimOp::TupleMake)
        && cins.len() == 2
        && cins[1] == call_outs[0]
        && cins[0] != call_outs[0]
        && !region_uses_except(module, br, call_outs[0], Some(ctor_node))
        && !region_uses_except(module, br, reg.results[0], None);
    ok.then_some((call_node, ctor_node, call_pos))
}

pub(crate) fn detect_fold_consumer(
    module: &ZirModule,
    idx: &AnalyzeIdx,
    fid: FuncId,
) -> Option<OptFoldFunc> {
    let body = module.funcs.as_slice()[fid.index()].body;
    let reg = &module.regions.as_slice()[body.index()];
    let raw_eff = region_effect(module, &idx.func_impure, body, Some(fid), &[]);
    let &gamma_node = topo_nodes(&idx.region_orders, body).last()?;
    let NodeKind::Gamma { branches } = module.nodes.as_slice()[gamma_node.index()].kind else {
        return None;
    };
    let brs = module.gamma_branches(branches).unwrap_or(&[]);
    if reg.params.len() != 2
        || reg.results.len() != 1
        || region_has_meta(module, idx, body)
        || raw_eff == OptEffect::Impure
        || brs.len() != 2
        || module.node_outputs(gamma_node) != Some(&[reg.results[0]])
    {
        return None;
    }
    for list_slot in [0usize, 1usize] {
        let Some((nil_tag, is_eq, pred_node, opt_nil)) =
            detect_nil_dispatch(module, gamma_node, reg.params[list_slot])
        else {
            continue;
        };
        if !nil_dispatch_body_ok(module, &idx.use_counts, body, pred_node, opt_nil) {
            continue;
        }
        let effect = if raw_eff == OptEffect::MayFailPure
            && let Some((nc, _)) = opt_nil
        {
            region_effect(module, &idx.func_impure, body, Some(fid), &[nc])
        } else {
            raw_eff
        };
        let (base_bi, rec_bi) = (usize::from(is_eq), 1 - usize::from(is_eq));
        if let Some(info) = match_fold_branches(
            module,
            idx,
            fid,
            body,
            gamma_node,
            brs[base_bi],
            brs[rec_bi],
            list_slot,
            nil_tag,
            effect,
        ) {
            return Some(info);
        }
    }
    None
}

#[expect(
    clippy::too_many_arguments,
    reason = "matches fold consumer base and recursive branches"
)]
fn match_fold_branches(
    module: &ZirModule,
    idx: &AnalyzeIdx,
    fid: FuncId,
    body: RegionId,
    gamma_node: NodeId,
    base_br: RegionId,
    rec_br: RegionId,
    list_slot: usize,
    nil_tag: SymId,
    effect: OptEffect,
) -> Option<OptFoldFunc> {
    let reg = &module.regions.as_slice()[body.index()];
    let acc_slot = 1 - list_slot;
    let g_fwds = &module.node_inputs(gamma_node).unwrap_or(&[])[1..];
    if g_fwds.len() != 2
        || idx.use_counts[reg.params[list_slot].index()] != 2
        || idx.use_counts[reg.params[acc_slot].index()] != 1
    {
        return None;
    }
    let lp = g_fwds.iter().position(|&v| v == reg.params[list_slot])?;
    let ap = g_fwds.iter().position(|&v| v == reg.params[acc_slot])?;
    let (base_reg, rec_reg) = (
        &module.regions.as_slice()[base_br.index()],
        &module.regions.as_slice()[rec_br.index()],
    );
    let &tail_call = topo_nodes(&idx.region_orders, rec_br).last()?;
    let xs_fwd = rec_reg.params[lp];
    let (hd_node, hd_val, tl_node, tl_val) =
        extract_cons_unpack(module, &idx.region_orders, rec_br, xs_fwd, tail_call)?;
    let tc_ins = module.node_inputs(tail_call).unwrap_or(&[]);
    let ok = !region_has_self(module, fid, base_br)
        && base_reg.results.len() == 1
        && idx.use_counts[base_reg.params[lp].index()] == 0
        && matches!(
            module.nodes.as_slice()[tail_call.index()].kind,
            NodeKind::Apply { target: ApplyTarget::Direct(c) } if c == fid
        )
        && module.node_outputs(tail_call) == Some(&[rec_reg.results[0]])
        && tc_ins.len() == 2
        && tc_ins[list_slot] == tl_val
        && idx.use_counts[xs_fwd.index()] == 2
        && idx.use_counts[tl_val.index()] == 1;
    ok.then_some(OptFoldFunc {
        body,
        base_br,
        rec_br,
        list_slot,
        acc_slot,
        nil_tag,
        base_acc_param: base_reg.params[ap],
        rec_acc_param: rec_reg.params[ap],
        hd_node,
        hd_val,
        tl_node,
        tail_call,
        effect,
    })
}

pub(crate) fn detect_trmc_stage2(
    module: &ZirModule,
    idx: &AnalyzeIdx,
    trmc: OptTrmcFunc,
) -> Option<OptTrmcStage2> {
    let body_reg = &module.regions.as_slice()[trmc.body.index()];
    let (nil_tag, is_eq, pred_node, opt_nil) =
        detect_nil_dispatch(module, trmc.gamma_node, body_reg.params[0])?;
    if !nil_dispatch_body_ok(module, &idx.use_counts, trmc.body, pred_node, opt_nil) {
        return None;
    }
    let (base_reg, rec_reg) = (
        &module.regions.as_slice()[trmc.base_br.index()],
        &module.regions.as_slice()[trmc.rec_br.index()],
    );
    let xs_fwd = rec_reg.params[0];
    let (hd_node, hd_val, tl_node, tl_val) = extract_cons_unpack(
        module,
        &idx.region_orders,
        trmc.rec_br,
        xs_fwd,
        trmc.call_node,
    )?;
    let g_fwds = &module.node_inputs(trmc.gamma_node).unwrap_or(&[])[1..];
    let call_ins = module.node_inputs(trmc.call_node).unwrap_or(&[]);
    let ok = nil_tag == trmc.nil_tag
        && usize::from(is_eq) == trmc.base_bi
        && g_fwds == body_reg.params.as_slice()
        && idx.use_counts[body_reg.params[0].index()] == 2
        && body_reg.params[1..]
            .iter()
            .all(|&p| idx.use_counts[p.index()] == 1)
        && idx.use_counts[base_reg.params[0].index()] == 0
        && call_ins.len() == body_reg.params.len()
        && call_ins[0] == tl_val
        && call_ins[1..] == rec_reg.params[1..]
        && idx.use_counts[xs_fwd.index()] == 2
        && idx.use_counts[tl_val.index()] == 1;
    ok.then(|| OptTrmcStage2 {
        trmc,
        base_extra_params: base_reg.params[1..].to_vec(),
        rec_extra_params: rec_reg.params[1..].to_vec(),
        hd_node,
        hd_val,
        tl_node,
    })
}

pub(crate) fn find_deforest_in_region(
    module: &ZirModule,
    idx: &AnalyzeIdx,
    trmcs: &[Option<OptTrmcFunc>],
    folds: &[Option<OptFoldFunc>],
    caller_func: FuncId,
    caller_region: RegionId,
) -> Option<DeforestCand> {
    let order = topo_nodes(&idx.region_orders, caller_region);
    for &cons_call in order {
        let NodeKind::Apply {
            target: ApplyTarget::Direct(cons_fid),
        } = module.nodes.as_slice()[cons_call.index()].kind
        else {
            continue;
        };
        let Some(cons) = folds[cons_fid.index()] else {
            continue;
        };
        let mid_val = module.node_inputs(cons_call).unwrap_or(&[])[cons.list_slot];
        let ValueOrigin::NodeOutput {
            node: prod_call,
            index: 0,
        } = module.values.as_slice()[mid_val.index()].origin
        else {
            continue;
        };
        let pnode = &module.nodes.as_slice()[prod_call.index()];
        let NodeKind::Apply {
            target: ApplyTarget::Direct(prod_fid),
        } = pnode.kind
        else {
            continue;
        };
        let Some(prod) = trmcs[prod_fid.index()] else {
            continue;
        };
        let next_acc = module.node_inputs(cons.tail_call).unwrap_or(&[])[cons.acc_slot];
        if idx.use_counts[mid_val.index()] == 1
            && pnode.region == caller_region
            && prod_fid != cons_fid
            && prod.nil_tag == cons.nil_tag
            && !(prod.effect == OptEffect::MayFailPure && cons.effect == OptEffect::MayFailPure)
            && (prod.effect == OptEffect::TotalPure
                || is_strictly_forced_in_region(
                    module,
                    &idx.region_orders,
                    cons.rec_br,
                    cons.hd_val,
                    next_acc,
                ))
            && intervening_order_ok(
                module,
                &idx.func_impure,
                order,
                prod_call,
                cons_call,
                prod.effect,
            )
        {
            return Some(DeforestCand {
                caller_func,
                caller_region,
                producer_func: prod_fid,
                consumer_func: cons_fid,
                prod_call,
                cons_call,
                mid_val,
                prod,
                cons,
            });
        }
    }
    None
}

pub(crate) fn find_trmc_stage_in_region(
    module: &ZirModule,
    idx: &AnalyzeIdx,
    trmcs: &[Option<OptTrmcFunc>],
    stage2s: &[Option<OptTrmcStage2>],
    caller_func: FuncId,
    caller_region: RegionId,
) -> Option<TrmcStageCand> {
    let order = topo_nodes(&idx.region_orders, caller_region);
    for &s2_call in order {
        let NodeKind::Apply {
            target: ApplyTarget::Direct(s2_fid),
        } = module.nodes.as_slice()[s2_call.index()].kind
        else {
            continue;
        };
        let Some(s2) = stage2s[s2_fid.index()].as_ref() else {
            continue;
        };
        let mid_val = module.node_inputs(s2_call).unwrap_or(&[])[0];
        let ValueOrigin::NodeOutput {
            node: s1_call,
            index: 0,
        } = module.values.as_slice()[mid_val.index()].origin
        else {
            continue;
        };
        let pnode = &module.nodes.as_slice()[s1_call.index()];
        let NodeKind::Apply {
            target: ApplyTarget::Direct(s1_fid),
        } = pnode.kind
        else {
            continue;
        };
        let Some(s1) = trmcs[s1_fid.index()] else {
            continue;
        };
        let s2_new_hd = module.node_inputs(s2.trmc.ctor_node).unwrap_or(&[])[0];
        if idx.use_counts[mid_val.index()] == 1
            && pnode.region == caller_region
            && s1.nil_tag == s2.trmc.nil_tag
            && !(s1.effect == OptEffect::MayFailPure && s2.trmc.effect == OptEffect::MayFailPure)
            && (s1.effect == OptEffect::TotalPure
                || is_strictly_forced_in_region(
                    module,
                    &idx.region_orders,
                    s2.trmc.rec_br,
                    s2.hd_val,
                    s2_new_hd,
                ))
            && intervening_order_ok(module, &idx.func_impure, order, s1_call, s2_call, s1.effect)
        {
            return Some(TrmcStageCand {
                caller_func,
                caller_region,
                stage1_func: s1_fid,
                stage2_func: s2_fid,
                stage1_call: s1_call,
                stage2_call: s2_call,
                mid_val,
                stage1: s1,
                stage2: s2.clone(),
            });
        }
    }
    None
}

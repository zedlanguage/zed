//! Recursive producer, fold-consumer, and TRMC stage-2 matchers for `zed-opt::rec_fuse`.

use zed_ds::Id;
use zed_intern::SymId;
use zed_zir::{ApplyTarget, FuncId, NodeId, NodeKind, PrimOp, RegionId, ZirModule};

use super::analyze::{
    AnalyzeIdx, OptEffect, OptFoldFunc, OptTrmcFunc, OptTrmcStage2, const_atom_node,
    detect_nil_dispatch, extract_cons_unpack, nil_dispatch_body_ok, region_effect, region_has_meta,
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
    let (gamma_node, brs, rec_bi, base_bi) = match_trmc_header(module, idx, fid, body, raw_eff)?;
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
    let cons_tl = find_cons_tail_node(
        module,
        idx,
        body,
        gamma_node,
        brs[rec_bi],
        base_bi,
        call_node,
        nil_tag,
    );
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
        cons_tl,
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

fn match_trmc_header(
    module: &ZirModule,
    idx: &AnalyzeIdx,
    fid: FuncId,
    body: RegionId,
    raw_eff: OptEffect,
) -> Option<(NodeId, [RegionId; 2], usize, usize)> {
    let reg = &module.regions.as_slice()[body.index()];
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
    (header_ok && r0 != r1).then(|| {
        (
            gamma_node,
            [brs[0], brs[1]],
            usize::from(r1),
            1 - usize::from(r1),
        )
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "matches structural nil-dispatched cons tail TupleGet(1) feeding recursive call_ins[0]"
)]
fn find_cons_tail_node(
    module: &ZirModule,
    idx: &AnalyzeIdx,
    body: RegionId,
    gamma_node: NodeId,
    rec_br: RegionId,
    base_bi: usize,
    call_node: NodeId,
    nil_tag: SymId,
) -> Option<NodeId> {
    let breg = &module.regions.as_slice()[body.index()];
    let (s, is_eq, _, _) = detect_nil_dispatch(module, gamma_node, breg.params[0])?;
    if s != nil_tag || usize::from(is_eq) != base_bi {
        return None;
    }
    let g_fwds = &module.node_inputs(gamma_node).unwrap_or(&[])[1..];
    let lp = g_fwds.iter().position(|&v| v == breg.params[0])?;
    let xs_fwd = module.regions.as_slice()[rec_br.index()].params[lp];
    let (_, _, tl_node, tl_val) =
        extract_cons_unpack(module, &idx.region_orders, rec_br, xs_fwd, call_node)?;
    (module.node_inputs(call_node).and_then(|ins| ins.first()) == Some(&tl_val)).then_some(tl_node)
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
        let (base_bi, rec_bi) = (usize::from(is_eq), 1 - usize::from(is_eq));
        if let Some(mut info) = match_fold_branches(
            module,
            idx,
            fid,
            body,
            gamma_node,
            brs[base_bi],
            brs[rec_bi],
            list_slot,
            nil_tag,
            raw_eff,
        ) {
            if raw_eff == OptEffect::MayFailPure {
                let ex: &[NodeId] = match opt_nil {
                    Some((nc, _)) => &[nc, info.hd_node, info.tl_node],
                    None => &[info.hd_node, info.tl_node],
                };
                info.effect = region_effect(module, &idx.func_impure, body, Some(fid), ex);
            }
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
    ok.then(|| {
        let mut trmc = trmc;
        if trmc.effect == OptEffect::MayFailPure {
            let base_nil = module.regions.as_slice()[trmc.base_br.index()].nodes[0];
            let mut ex = vec![base_nil, hd_node, tl_node];
            if let Some((nc, _)) = opt_nil {
                ex.push(nc);
            }
            let fid = module
                .funcs
                .iter_enumerated()
                .find_map(|(f, fd)| (fd.body == trmc.body).then_some(f));
            trmc.effect = region_effect(module, &idx.func_impure, trmc.body, fid, &ex);
        }
        OptTrmcStage2 {
            trmc,
            base_extra_params: base_reg.params[1..].to_vec(),
            rec_extra_params: rec_reg.params[1..].to_vec(),
            hd_node,
            hd_val,
            tl_node,
        }
    })
}

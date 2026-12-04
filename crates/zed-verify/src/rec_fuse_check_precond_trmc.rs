//! Value-Hole TRMC structural linearity, nil-sentinel dispatch, cons-unpack,
//! and caller-order precondition helpers for `zed-verify::rec_fuse_check`.

use zed_ds::Id;
use zed_intern::SymId;
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin,
    ZirModule,
};

use super::emit::topo_nodes;
use super::precond::{
    EffectKind, PrecondCtx, TrmcListFuncInfo, TrmcStage2Info, TrmcStagePlan,
    backward_slice_is_total_pure, classify_node_subtree_effect, classify_region_effect,
    region_has_metadata, region_uses_val_except,
};
use super::precond_rec::{
    check_caller_pair_order_pos, check_trmc_stage_failure_safety, err_witness,
    region_has_self_call, verify_direct_call_pair,
};
use super::{RecFuseCheckError, RecFuseWitness};

const fn err_trmc(step_index: usize, reason: &'static str) -> RecFuseCheckError {
    RecFuseCheckError::InvalidTrmcLinearity { step_index, reason }
}

const fn err_fail(step_index: usize, reason: &'static str) -> RecFuseCheckError {
    RecFuseCheckError::FailureOrderViolation { step_index, reason }
}

pub(crate) fn verify_trmc_list_func(
    ctx: PrecondCtx<'_>,
    fid: FuncId,
    step_index: usize,
) -> Result<TrmcListFuncInfo, RecFuseCheckError> {
    let body = ctx.module.funcs.as_slice()[fid.index()].body;
    let raw_eff = classify_region_effect(ctx.module, ctx.func_impure, body, Some(fid), &[])
        .map_err(|node| RecFuseCheckError::ImpureReorderForbidden { step_index, node })?;
    let (mut info, base_nil_node, call_pos) = match_trmc_list_struct(ctx, fid, body, raw_eff)
        .ok_or_else(|| {
            err_trmc(
                step_index,
                "invalid Value-Hole TRMC list-builder linearity or base nil atom",
            )
        })?;
    let pred_nil = find_structural_pred_nil(ctx, body, info.gamma_node, info.nil_tag);
    let cons_tl = find_structural_cons_tail(ctx, body, info);
    check_trmc_producer_control_totality(ctx, fid, info, call_pos, pred_nil, cons_tl, step_index)?;
    if raw_eff == EffectKind::MayFailPure {
        let exempt: &[NodeId] = match pred_nil {
            Some(pn) => &[base_nil_node, pn],
            None => &[base_nil_node],
        };
        info.effect = classify_region_effect(ctx.module, ctx.func_impure, body, Some(fid), exempt)
            .unwrap_or(raw_eff);
    }
    Ok(info)
}

fn find_structural_pred_nil(
    ctx: PrecondCtx<'_>,
    body: RegionId,
    g: NodeId,
    nil: SymId,
) -> Option<NodeId> {
    let p0 = ctx.module.regions.as_slice()[body.index()].params[0];
    let (_, pn, opt) = match_nil_gamma_dispatch(ctx.module, g, p0, nil)?;
    let (nc, nv) = (ctx.module.nodes.as_slice()[pn.index()].region == body).then_some(opt)??;
    (ctx.module.nodes.as_slice()[nc.index()].region == body && ctx.use_counts[nv.index()] == 1)
        .then_some(nc)
}

fn find_structural_cons_tail(
    ctx: PrecondCtx<'_>,
    body: RegionId,
    info: TrmcListFuncInfo,
) -> Option<NodeId> {
    let p0 = ctx.module.regions.as_slice()[body.index()].params[0];
    let (is_eq, _, _) = match_nil_gamma_dispatch(ctx.module, info.gamma_node, p0, info.nil_tag)?;
    if usize::from(is_eq) != info.base_bi {
        return None;
    }
    let lp = ctx.module.node_inputs(info.gamma_node).unwrap_or(&[])[1..]
        .iter()
        .position(|&v| v == p0)?;
    let xs = ctx.module.regions.as_slice()[info.rec_br.index()].params[lp];
    let (_, _, tl_n, tl_v) = extract_cons_unpack(
        ctx.module,
        ctx.region_orders,
        info.rec_br,
        xs,
        info.call_node,
    )?;
    (ctx.module
        .node_inputs(info.call_node)
        .and_then(|ins| ins.first())
        == Some(&tl_v))
    .then_some(tl_n)
}

/// Enforces that producer pre-`Gamma` header, recursive-call arguments
/// (`next_prod_args`), and post-call nodes are all `TotalPure`.
fn check_trmc_producer_control_totality(
    ctx: PrecondCtx<'_>,
    fid: FuncId,
    info: TrmcListFuncInfo,
    call_pos: usize,
    pred_nil: Option<NodeId>,
    cons_tl: Option<NodeId>,
    step_index: usize,
) -> Result<(), RecFuseCheckError> {
    let (m, fi) = (ctx.module, ctx.func_impure);
    let hdr_ex = pred_nil.as_slice();
    let bo = topo_nodes(ctx.region_orders, info.body);
    let is_tot = |n, ex: &[NodeId]| {
        classify_node_subtree_effect(m, fi, n, Some(fid), ex) == Ok(EffectKind::TotalPure)
    };
    if bo[..bo.len().saturating_sub(1)]
        .iter()
        .any(|&n| !is_tot(n, hdr_ex))
    {
        return Err(err_fail(step_index, "may-fail op in TRMC pre-Gamma header"));
    }
    let call_ins = m.node_inputs(info.call_node).unwrap_or(&[]);
    let tl_ex = cons_tl.as_slice();
    if !backward_slice_is_total_pure(m, fi, info.rec_br, call_ins, Some(fid), tl_ex) {
        return Err(err_fail(
            step_index,
            "may-fail op in TRMC recursive-call args",
        ));
    }
    if topo_nodes(ctx.region_orders, info.rec_br)[call_pos + 1..]
        .iter()
        .any(|&n| !is_tot(n, &[]))
    {
        return Err(err_fail(
            step_index,
            "may-fail op after recursive call in TRMC branch",
        ));
    }
    Ok(())
}

fn match_trmc_list_struct(
    ctx: PrecondCtx<'_>,
    fid: FuncId,
    body: RegionId,
    effect: EffectKind,
) -> Option<(TrmcListFuncInfo, NodeId, usize)> {
    let m = ctx.module;
    let reg = &m.regions.as_slice()[body.index()];
    let order = topo_nodes(ctx.region_orders, body);
    let &gamma_node = order.last()?;
    let NodeKind::Gamma { branches } = m.nodes.as_slice()[gamma_node.index()].kind else {
        return None;
    };
    let brs = m.gamma_branches(branches).unwrap_or(&[]);
    let header_ok = !reg.params.is_empty()
        && reg.results.len() == 1
        && !region_has_metadata(m, body, ctx.remap_index, ctx.keypath_regions)
        && brs.len() == 2
        && m.node_outputs(gamma_node) == Some(&[reg.results[0]])
        && !order[..order.len() - 1].iter().any(|&nid| {
            matches!(
                m.nodes.as_slice()[nid.index()].kind,
                NodeKind::Apply { target: ApplyTarget::Direct(c) } if c == fid
            )
        });
    let (r0, r1) = (
        header_ok && region_has_self_call(m, fid, brs[0]),
        header_ok && region_has_self_call(m, fid, brs[1]),
    );
    if !header_ok || r0 == r1 {
        return None;
    }
    let (rec_bi, base_bi) = (usize::from(r1), 1 - usize::from(r1));
    let (call_node, ctor_node, call_pos) =
        match_trmc_rec_branch(m, ctx.region_orders, fid, brs[rec_bi])?;
    let base_reg = &m.regions.as_slice()[brs[base_bi].index()];
    if base_reg.results.len() != 1 || base_reg.nodes.len() != 1 {
        return None;
    }
    let (base_nil_node, nil_tag) = const_atom_node(m, base_reg.results[0])?;
    (m.nodes.as_slice()[base_nil_node.index()].region == brs[base_bi]).then_some((
        TrmcListFuncInfo {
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
        },
        base_nil_node,
        call_pos,
    ))
}

fn match_trmc_rec_branch(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    fid: FuncId,
    br: RegionId,
) -> Option<(NodeId, NodeId, usize)> {
    let reg = &module.regions.as_slice()[br.index()];
    let order = topo_nodes(region_orders, br);
    let mut found_call: Option<(NodeId, usize)> = None;
    for (pos, &nid) in order.iter().enumerate() {
        if matches!(
            module.nodes.as_slice()[nid.index()].kind,
            NodeKind::Apply { target: ApplyTarget::Direct(c) } if c == fid
        ) {
            if found_call.is_some() {
                return None;
            }
            found_call = Some((nid, pos));
        }
    }
    let (call_node, call_pos) = found_call?;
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
        && !region_uses_val_except(module, br, call_outs[0], Some(ctor_node))
        && !region_uses_val_except(module, br, reg.results[0], None);
    ok.then_some((call_node, ctor_node, call_pos))
}

pub(crate) fn const_atom_node(module: &ZirModule, v: ValueId) -> Option<(NodeId, SymId)> {
    let ValueOrigin::NodeOutput { node, index: 0 } = module.values.as_slice()[v.index()].origin
    else {
        return None;
    };
    let NodeKind::Const(cid) = module.nodes.as_slice()[node.index()].kind else {
        return None;
    };
    match module.consts.as_slice()[cid.index()] {
        ConstVal::Atom(sym) => Some((node, sym)),
        _ => None,
    }
}

#[expect(
    clippy::type_complexity,
    reason = "returns nil polarity, pred node, optional nil const"
)]
pub(crate) fn match_nil_gamma_dispatch(
    module: &ZirModule,
    gamma_node: NodeId,
    target_val: ValueId,
    nil_tag: SymId,
) -> Option<(bool, NodeId, Option<(NodeId, ValueId)>)> {
    let pred = module.node_inputs(gamma_node).unwrap_or(&[])[0];
    let ValueOrigin::NodeOutput { node, index: 0 } = module.values.as_slice()[pred.index()].origin
    else {
        return None;
    };
    let ins = module.node_inputs(node).unwrap_or(&[]);
    let is_eq = match module.nodes.as_slice()[node.index()].kind {
        NodeKind::Prim(PrimOp::AtomIs(sym)) => {
            return (sym == nil_tag && ins == [target_val]).then_some((true, node, None));
        }
        NodeKind::Prim(PrimOp::Eq) => true,
        NodeKind::Prim(PrimOp::Ne) => false,
        _ => return None,
    };
    let nil_val = if ins[0] == target_val {
        ins[1]
    } else if ins[1] == target_val {
        ins[0]
    } else {
        return None;
    };
    let (nil_node, sym) = const_atom_node(module, nil_val)?;
    (sym == nil_tag).then_some((is_eq, node, Some((nil_node, nil_val))))
}

pub(crate) fn nil_dispatch_body_ok(
    module: &ZirModule,
    use_counts: &[u32],
    body: RegionId,
    pred_node: NodeId,
    opt_nil: Option<(NodeId, ValueId)>,
) -> bool {
    let reg = &module.regions.as_slice()[body.index()];
    let pred_val = module.node_outputs(pred_node).unwrap_or(&[])[0];
    if module.nodes.as_slice()[pred_node.index()].region != body
        || use_counts[pred_val.index()] != 1
    {
        return false;
    }
    match opt_nil {
        Some((nc, nv)) => {
            module.nodes.as_slice()[nc.index()].region == body
                && use_counts[nv.index()] == 1
                && reg.nodes.len() == 3
        }
        None => reg.nodes.len() == 2,
    }
}

/// Locates unique `TupleGet(0/1, xs_fwd)` in `br` with zero extra uses of `tl_val`.
pub(crate) fn extract_cons_unpack(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    br: RegionId,
    xs_fwd: ValueId,
    allowed_tl_consumer: NodeId,
) -> Option<(NodeId, ValueId, NodeId, ValueId)> {
    let (mut hd, mut tl) = (None, None);
    for &nid in topo_nodes(region_orders, br) {
        if module.node_inputs(nid).unwrap_or(&[]).contains(&xs_fwd) {
            let out0 = module.node_outputs(nid).unwrap_or(&[])[0];
            match module.nodes.as_slice()[nid.index()].kind {
                NodeKind::Prim(PrimOp::TupleGet(0)) if hd.is_none() => hd = Some((nid, out0)),
                NodeKind::Prim(PrimOp::TupleGet(1)) if tl.is_none() => tl = Some((nid, out0)),
                _ => return None,
            }
        }
    }
    let ((hd_n, hd_v), (tl_n, tl_v)) = (hd?, tl?);
    (!region_uses_val_except(module, br, tl_v, Some(allowed_tl_consumer)))
        .then_some((hd_n, hd_v, tl_n, tl_v))
}

/// Verifies all soundness preconditions for [`RecFuseWitness::TrmcStageFuse`].
pub(crate) fn verify_trmc_stage_precond(
    ctx: PrecondCtx<'_>,
    witness: RecFuseWitness,
    step_index: usize,
) -> Result<TrmcStagePlan, RecFuseCheckError> {
    let RecFuseWitness::TrmcStageFuse {
        caller_func,
        caller_region,
        stage1_func,
        stage2_func,
        stage1_call,
        stage2_call,
        intermediate_value,
        hole_field_index,
        deforested_allocs,
        ..
    } = witness
    else {
        return Err(err_witness(step_index, "expected TrmcStageFuse witness"));
    };
    if hole_field_index != 1 {
        return Err(err_trmc(
            step_index,
            "TRMC stage fusion requires hole_field_index == 1",
        ));
    }
    if deforested_allocs != 1 {
        return Err(err_witness(
            step_index,
            "TrmcStageFuse deforested_allocs must equal 1",
        ));
    }
    verify_direct_call_pair(
        ctx.module,
        ctx.use_counts,
        caller_func,
        caller_region,
        stage1_func,
        stage2_func,
        stage1_call,
        stage2_call,
        intermediate_value,
        0,
        step_index,
    )?;
    let stage1 = verify_trmc_list_func(ctx, stage1_func, step_index)?;
    let stage2 = verify_trmc_stage2_func(ctx, stage2_func, stage1.nil_tag, step_index)?;
    check_trmc_stage_failure_safety(ctx, stage1, &stage2, step_index)?;
    check_caller_pair_order_pos(
        ctx.module,
        ctx.region_orders,
        ctx.func_impure,
        ctx.caller_order,
        caller_region,
        stage1_call,
        stage2_call,
        stage1.effect,
        step_index,
    )?;
    Ok(TrmcStagePlan {
        caller_func,
        caller_region,
        stage1_call,
        stage2_call,
        stage1,
        stage2,
    })
}

fn verify_trmc_stage2_func(
    ctx: PrecondCtx<'_>,
    fid: FuncId,
    expected_nil: SymId,
    step_index: usize,
) -> Result<TrmcStage2Info, RecFuseCheckError> {
    let trmc = verify_trmc_list_func(ctx, fid, step_index)?;
    let body_reg = &ctx.module.regions.as_slice()[trmc.body.index()];
    let (is_eq, pred_node, opt_nil) = match_nil_gamma_dispatch(
        ctx.module,
        trmc.gamma_node,
        body_reg.params[0],
        expected_nil,
    )
    .ok_or_else(|| {
        err_fail(
            step_index,
            "stage2 nil sentinel does not match stage1 base atom",
        )
    })?;
    if usize::from(is_eq) != trmc.base_bi {
        return Err(err_fail(
            step_index,
            "stage2 nil branch polarity disagrees with TRMC base branch",
        ));
    }
    if !nil_dispatch_body_ok(ctx.module, ctx.use_counts, trmc.body, pred_node, opt_nil) {
        return Err(err_trmc(
            step_index,
            "stage2 body contains dropped pre-Gamma nodes or captured predicate",
        ));
    }
    let mut s2 = match_trmc_stage2_struct(ctx, trmc, body_reg).ok_or_else(|| {
        err_trmc(
            step_index,
            "invalid stage2 Gamma forwarding, cons unpack, or recursive args",
        )
    })?;
    if s2.trmc.effect == EffectKind::MayFailPure {
        let base_nil = ctx.module.regions.as_slice()[s2.trmc.base_br.index()].nodes[0];
        let ex: &[NodeId] = match opt_nil {
            Some((nc, _)) => &[base_nil, nc, s2.hd_node, s2.tl_node],
            None => &[base_nil, s2.hd_node, s2.tl_node],
        };
        s2.trmc.effect =
            classify_region_effect(ctx.module, ctx.func_impure, s2.trmc.body, Some(fid), ex)
                .unwrap_or(s2.trmc.effect);
    }
    Ok(s2)
}

fn match_trmc_stage2_struct(
    ctx: PrecondCtx<'_>,
    trmc: TrmcListFuncInfo,
    body_reg: &zed_zir::Region,
) -> Option<TrmcStage2Info> {
    let (module, use_counts) = (ctx.module, ctx.use_counts);
    let g_fwds = &module.node_inputs(trmc.gamma_node).unwrap_or(&[])[1..];
    let (base_reg, rec_reg) = (
        &module.regions.as_slice()[trmc.base_br.index()],
        &module.regions.as_slice()[trmc.rec_br.index()],
    );
    let xs_fwd = rec_reg.params[0];
    let (hd_node, hd_val, tl_node, tl_val) = extract_cons_unpack(
        module,
        ctx.region_orders,
        trmc.rec_br,
        xs_fwd,
        trmc.call_node,
    )?;
    let call_ins = module.node_inputs(trmc.call_node).unwrap_or(&[]);
    let ok = g_fwds == body_reg.params.as_slice()
        && use_counts[body_reg.params[0].index()] == 2
        && body_reg.params[1..]
            .iter()
            .all(|&p| use_counts[p.index()] == 1)
        && use_counts[base_reg.params[0].index()] == 0
        && call_ins.len() == body_reg.params.len()
        && call_ins[0] == tl_val
        && call_ins[1..] == rec_reg.params[1..]
        && use_counts[xs_fwd.index()] == 2
        && use_counts[tl_val.index()] == 1;
    ok.then(|| TrmcStage2Info {
        trmc,
        base_extra_params: base_reg.params[1..].to_vec(),
        rec_extra_params: rec_reg.params[1..].to_vec(),
        hd_node,
        hd_val,
        tl_node,
    })
}

//! Independent precondition verifier for [`super::ContainerFuseSubKind::ThetaStreamToFold`]
//! (`Theta` array-building stream producer -> guarded `Theta` fold consumer).

use zed_ds::Id;
use zed_num::Int;
use zed_zir::rc_liveness::ModuleLiveness;
use zed_zir::{
    ConstVal, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule,
};

use super::emit::topo_nodes;
use super::precond::{EffectKind, PrecondCtx, classify_region_effect, region_has_metadata};
use super::precond_rec::{err_witness, is_strictly_forced_in_region};
use super::precond_trmc::check_caller_pair_order;
use super::{RecFuseCheckError, RecFuseWitness};

/// Verified plan for [`super::ContainerFuseSubKind::ThetaStreamToFold`].
#[derive(Clone, Copy, Debug)]
pub(crate) struct ThetaStreamPlan {
    pub(crate) caller_func: FuncId,
    pub(crate) caller_region: RegionId,
    pub(crate) arr_init_node: NodeId,
    pub(crate) prod_theta: NodeId,
    pub(crate) prod_body: RegionId,
    pub(crate) prod_arr_slot: usize,
    pub(crate) prod_push_node: NodeId,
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

/// Verifies all soundness preconditions for `ThetaStreamToFold`.
pub(crate) fn verify_theta_stream_precond(
    ctx: PrecondCtx<'_>,
    witness: RecFuseWitness,
    step_index: usize,
) -> Result<ThetaStreamPlan, RecFuseCheckError> {
    let RecFuseWitness::RecContainerFuse {
        caller_func,
        caller_region,
        producer_node,
        consumer_node,
        intermediate_value,
        aux_node: Some(len_node),
        uses_linear_stride: false,
        deforested_allocs,
        ..
    } = witness
    else {
        return Err(err_witness(
            step_index,
            "invalid ThetaStreamToFold witness or flags",
        ));
    };
    if deforested_allocs == 0
        || ctx.module.funcs.get(caller_func).map(|f| f.body) != Some(caller_region)
    {
        return Err(err_witness(
            step_index,
            "invalid ThetaStreamToFold allocs or caller",
        ));
    }
    let prod = verify_stream_producer(
        ctx,
        caller_region,
        producer_node,
        intermediate_value,
        step_index,
    )?;
    let (guard_cmp_node, empty_br, run_br, cons_init_acc) = verify_stream_guard_wiring(
        ctx.module,
        ctx.use_counts,
        caller_region,
        intermediate_value,
        len_node,
        consumer_node,
        step_index,
    )?;
    let cons = verify_stream_consumer_branches(ctx, prod.4, empty_br, run_br, step_index)?;
    check_caller_pair_order(
        ctx.module,
        ctx.liveness,
        ctx.func_impure,
        caller_region,
        producer_node,
        consumer_node,
        prod.4,
        step_index,
    )?;
    Ok(ThetaStreamPlan {
        caller_func,
        caller_region,
        arr_init_node: prod.2,
        prod_theta: producer_node,
        prod_body: prod.0,
        prod_arr_slot: prod.1,
        prod_push_node: prod.3,
        len_node,
        guard_cmp_node,
        cons_gamma: consumer_node,
        cons_body: cons.0,
        cons_get_node: cons.1,
        cons_elem_val: cons.2,
        cons_acc_param: cons.3,
        cons_next_acc: cons.4,
        cons_init_acc,
        cons_step_skip: cons.5,
    })
}

#[expect(
    clippy::type_complexity,
    reason = "returns unpacked empty/run consumer handles for ThetaStreamToFold"
)]
fn verify_stream_consumer_branches(
    ctx: PrecondCtx<'_>,
    prod_eff: EffectKind,
    empty_br: RegionId,
    run_br: RegionId,
    step_index: usize,
) -> Result<(RegionId, NodeId, ValueId, ValueId, ValueId, [NodeId; 3]), RecFuseCheckError> {
    let cons_eff = classify_region_effect(ctx.module, ctx.func_impure, run_br, None, &[])
        .map_err(|node| RecFuseCheckError::ImpureReorderForbidden { step_index, node })?;
    if prod_eff == EffectKind::MayFailPure && cons_eff == EffectKind::MayFailPure {
        return Err(RecFuseCheckError::FailureOrderViolation {
            step_index,
            reason: "both stream producer and consumer may fail",
        });
    }
    let empty_reg = &ctx.module.regions.as_slice()[(empty_br).index()];
    if !empty_reg.nodes.is_empty()
        || empty_reg.results != vec![empty_reg.params[2]]
        || region_has_metadata(ctx.module, run_br, ctx.remap_nodes, ctx.keypath_regions)
    {
        return Err(err_witness(
            step_index,
            "invalid empty branch or consumer metadata",
        ));
    }
    let cons = extract_array_fold_theta(ctx.module, ctx.liveness, run_br, ctx.use_counts).ok_or(
        RecFuseCheckError::InvalidStepWitness {
            step_index,
            reason: "consumer run_br must be canonical ArrayGet fold Theta",
        },
    )?;
    if prod_eff != EffectKind::TotalPure
        && !is_strictly_forced_in_region(ctx.module, ctx.liveness, cons.0, cons.2, cons.4)
    {
        return Err(RecFuseCheckError::FailureOrderViolation {
            step_index,
            reason: "MayFailPure stream element must be strictly forced by consumer fold",
        });
    }
    Ok(cons)
}

fn verify_stream_producer(
    ctx: PrecondCtx<'_>,
    caller_region: RegionId,
    producer_node: NodeId,
    intermediate_value: ValueId,
    step_index: usize,
) -> Result<(RegionId, usize, NodeId, NodeId, EffectKind), RecFuseCheckError> {
    let (prod_body, prod_arr_slot, arr_init_node, prod_push_node) =
        match_stream_producer_struct(ctx, caller_region, producer_node, intermediate_value).ok_or(
            RecFuseCheckError::InvalidStepWitness {
                step_index,
                reason: "invalid ThetaStreamToFold producer shape or metadata",
            },
        )?;
    let prod_eff = classify_region_effect(ctx.module, ctx.func_impure, prod_body, None, &[])
        .map_err(|node| RecFuseCheckError::ImpureReorderForbidden { step_index, node })?;
    Ok((
        prod_body,
        prod_arr_slot,
        arr_init_node,
        prod_push_node,
        prod_eff,
    ))
}

fn match_stream_producer_struct(
    ctx: PrecondCtx<'_>,
    caller_region: RegionId,
    producer_node: NodeId,
    intermediate_value: ValueId,
) -> Option<(RegionId, usize, NodeId, NodeId)> {
    let NodeKind::Theta { body: prod_body } = ctx.module.nodes.get(producer_node)?.kind else {
        return None;
    };
    let prod_ins = ctx.module.node_inputs(producer_node).unwrap_or(&[]);
    let prod_outs = ctx.module.node_outputs(producer_node).unwrap_or(&[]);
    if prod_ins.is_empty()
        || prod_outs.last() != Some(&intermediate_value)
        || prod_outs[..prod_outs.len() - 1]
            .iter()
            .any(|&v| ctx.use_counts[v.index()] != 0)
    {
        return None;
    }
    let prod_arr_slot = prod_ins.len() - 1;
    let arr_init_val = prod_ins[prod_arr_slot];
    let ValueOrigin::NodeOutput {
        node: arr_init_node,
        index: 0,
    } = ctx.module.values.as_slice()[(arr_init_val).index()].origin
    else {
        return None;
    };
    let init_node = &ctx.module.nodes.as_slice()[(arr_init_node).index()];
    let init_ok = init_node.region == caller_region
        && init_node.kind == NodeKind::Prim(PrimOp::ArrayMake)
        && ctx
            .module
            .node_inputs(arr_init_node)
            .unwrap_or(&[])
            .is_empty()
        && ctx.use_counts[arr_init_val.index()] == 1
        && !region_has_metadata(ctx.module, prod_body, ctx.remap_nodes, ctx.keypath_regions);
    init_ok
        .then(|| find_single_array_push(ctx.module, prod_body, prod_arr_slot, ctx.use_counts))
        .flatten()
        .map(|push_n| (prod_body, prod_arr_slot, arr_init_node, push_n))
}

fn verify_stream_guard_wiring(
    module: &ZirModule,
    use_counts: &[u32],
    caller_region: RegionId,
    mid_arr: ValueId,
    len_node: NodeId,
    consumer_node: NodeId,
    step_index: usize,
) -> Result<(NodeId, RegionId, RegionId, ValueId), RecFuseCheckError> {
    if module.nodes.get(len_node).map(|n| (n.region, n.kind))
        != Some((caller_region, NodeKind::Prim(PrimOp::ArrayLen)))
        || module.node_inputs(len_node) != Some(&[mid_arr])
        || use_counts.get(mid_arr.index()).copied() != Some(2)
    {
        return Err(RecFuseCheckError::IntermediateEscapes {
            step_index,
            value: mid_arr,
        });
    }
    match_stream_guard_gamma(
        module,
        use_counts,
        caller_region,
        mid_arr,
        len_node,
        consumer_node,
    )
    .ok_or(RecFuseCheckError::InvalidStepWitness {
        step_index,
        reason: "consumer Gamma must guard [mid_arr, len, init_acc] on len > 0",
    })
}

fn match_stream_guard_gamma(
    module: &ZirModule,
    use_counts: &[u32],
    caller_region: RegionId,
    mid_arr: ValueId,
    len_node: NodeId,
    consumer_node: NodeId,
) -> Option<(NodeId, RegionId, RegionId, ValueId)> {
    let len_val = module.node_outputs(len_node).unwrap_or(&[])[0];
    let NodeKind::Gamma { branches: c_brs } = module.nodes.get(consumer_node)?.kind else {
        return None;
    };
    let c_ins = module.node_inputs(consumer_node).unwrap_or(&[]);
    let brs = module.gamma_branches(c_brs).unwrap_or(&[]);
    let ok = c_ins.len() == 4
        && brs.len() == 2
        && c_ins[1] == mid_arr
        && c_ins[2] == len_val
        && use_counts[len_val.index()] == 2
        && use_counts[c_ins[0].index()] == 1;
    ok.then(|| match_gt_zero_node(module, c_ins[0], len_val))
        .flatten()
        .filter(|&g| module.nodes.as_slice()[g.index()].region == caller_region)
        .map(|g| (g, brs[0], brs[1], c_ins[3]))
}

fn find_single_array_push(
    module: &ZirModule,
    tb: RegionId,
    arr_slot: usize,
    use_counts: &[u32],
) -> Option<NodeId> {
    let reg = &module.regions.as_slice()[(tb).index()];
    let (arr_p, arr_res) = (reg.params[arr_slot], reg.results[1 + arr_slot]);
    if use_counts[arr_p.index()] != 1 || use_counts[arr_res.index()] != 1 {
        return None;
    }
    if let Some(pn) = is_push_of(module, arr_res, arr_p) {
        return Some(pn);
    }
    let ValueOrigin::NodeOutput { node: gn, index } =
        module.values.as_slice()[(arr_res).index()].origin
    else {
        return None;
    };
    let NodeKind::Gamma { branches } = module.nodes.as_slice()[(gn).index()].kind else {
        return None;
    };
    let brs = module.gamma_branches(branches).unwrap_or(&[]);
    let arr_fwd_i = module.node_inputs(gn).unwrap_or(&[])[1..]
        .iter()
        .position(|&v| v == arr_p)?;
    let (mut push_n, mut pass_cnt) = (None, 0usize);
    for &br in brs {
        let breg = &module.regions.as_slice()[(br).index()];
        let (bp, br_v) = (breg.params[arr_fwd_i], breg.results[index as usize]);
        if use_counts[bp.index()] != 1 || use_counts[br_v.index()] != 1 {
            return None;
        }
        if br_v == bp {
            pass_cnt += 1;
        } else if let Some(pn) = is_push_of(module, br_v, bp) {
            push_n = Some(pn);
        }
    }
    (brs.len() == 2 && pass_cnt == 1)
        .then_some(push_n)
        .flatten()
}

fn is_push_of(module: &ZirModule, out_val: ValueId, arr_val: ValueId) -> Option<NodeId> {
    match module.values.as_slice()[(out_val).index()].origin {
        ValueOrigin::NodeOutput { node, index: 0 }
            if module.nodes.as_slice()[(node).index()].kind
                == NodeKind::Prim(PrimOp::ArrayPush)
                && module.node_inputs(node).unwrap_or(&[]).first() == Some(&arr_val) =>
        {
            Some(node)
        }
        _ => None,
    }
}

pub(crate) fn match_gt_zero_node(
    module: &ZirModule,
    pred_val: ValueId,
    len_val: ValueId,
) -> Option<NodeId> {
    let ValueOrigin::NodeOutput { node, index: 0 } =
        module.values.as_slice()[(pred_val).index()].origin
    else {
        return None;
    };
    let ins = module.node_inputs(node).unwrap_or(&[]);
    let ok = ins.len() == 2
        && match module.nodes.as_slice()[(node).index()].kind {
            NodeKind::Prim(PrimOp::Gt) => ins[0] == len_val && is_const_int(module, ins[1], 0),
            NodeKind::Prim(PrimOp::Lt) => is_const_int(module, ins[0], 0) && ins[1] == len_val,
            _ => false,
        };
    ok.then_some(node)
}

fn const_int_node(module: &ZirModule, v: ValueId, expected: i64) -> Option<NodeId> {
    match module.values.as_slice()[(v).index()].origin {
        ValueOrigin::NodeOutput { node, index: 0 }
            if matches!(
                module.nodes.as_slice()[(node).index()].kind,
                NodeKind::Const(cid) if module.consts.as_slice()[(cid).index()] == ConstVal::Int(Int::from(expected))
            ) =>
        {
            Some(node)
        }
        _ => None,
    }
}

/// Returns `true` iff `v` is produced by `ConstVal::Int(expected)`.
pub(crate) fn is_const_int(module: &ZirModule, v: ValueId, expected: i64) -> bool {
    const_int_node(module, v, expected).is_some()
}

/// Extracts canonical index `0..len` `ArrayGet` fold `Theta` from `run_br`.
pub(crate) fn extract_array_fold_theta(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    run_br: RegionId,
    use_counts: &[u32],
) -> Option<(RegionId, NodeId, ValueId, ValueId, ValueId, [NodeId; 3])> {
    let rreg = &module.regions.as_slice()[(run_br).index()];
    let &theta_node = topo_nodes(liveness, run_br).last()?;
    let NodeKind::Theta { body } = module.nodes.as_slice()[(theta_node).index()].kind else {
        return None;
    };
    let (tins, touts) = (
        module.node_inputs(theta_node).unwrap_or(&[]),
        module.node_outputs(theta_node).unwrap_or(&[]),
    );
    let breg = &module.regions.as_slice()[(body).index()];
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
    let [one_node, next_idx_n, cont_n] = match_fold_loop_counter(
        module,
        body,
        use_counts,
        idx_p,
        rreg.params[1],
        breg.results[0],
        breg.results[1],
    )?;
    let mut get_node: Option<(NodeId, ValueId)> = None;
    for &nid in topo_nodes(liveness, body) {
        if module.nodes.as_slice()[(nid).index()].kind == NodeKind::Prim(PrimOp::ArrayGet)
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
    counts_ok.then_some((
        body,
        gn,
        elem_val,
        acc_p,
        breg.results[2],
        [one_node, next_idx_n, cont_n],
    ))
}

fn match_fold_loop_counter(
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
    } = module.values.as_slice()[(next_idx_v).index()].origin
    else {
        return None;
    };
    let add_ins = module.node_inputs(next_idx_n).unwrap_or(&[]);
    if module.nodes.as_slice()[(next_idx_n).index()].region != body
        || module.nodes.as_slice()[(next_idx_n).index()].kind != NodeKind::Prim(PrimOp::Add)
        || add_ins.len() != 2
        || add_ins[0] != idx_p
    {
        return None;
    }
    let one_node = const_int_node(module, add_ins[1], 1)?;
    let ValueOrigin::NodeOutput {
        node: cont_n,
        index: 0,
    } = module.values.as_slice()[(cont_v).index()].origin
    else {
        return None;
    };
    (module.nodes.as_slice()[one_node.index()].region == body
        && module.nodes.as_slice()[cont_n.index()].region == body
        && module.nodes.as_slice()[(cont_n).index()].kind == NodeKind::Prim(PrimOp::Lt)
        && module.node_inputs(cont_n) == Some(&[next_idx_v, len_p])
        && use_counts[add_ins[1].index()] == 1
        && use_counts[next_idx_v.index()] == 2
        && use_counts[cont_v.index()] == 1)
        .then_some([one_node, next_idx_n, cont_n])
}

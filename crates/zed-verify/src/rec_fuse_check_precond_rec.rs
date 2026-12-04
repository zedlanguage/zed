//! Independent precondition verifier for [`super::RecFuseKind::RecDeforest`].

use std::collections::BTreeSet;

use zed_ds::Id;
use zed_zir::{ApplyTarget, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};

use super::emit::{collect_kind_children, topo_nodes};
use super::precond::{
    CallerOrder, DeforestPlan, EffectKind, FoldConsumerInfo, PrecondCtx,
    classify_node_subtree_effect, classify_region_effect, region_has_metadata,
};
use super::precond_trmc::{
    extract_cons_unpack, match_nil_gamma_dispatch, nil_dispatch_body_ok, verify_trmc_list_func,
};
use super::{RecFuseCheckError, RecFuseWitness};

pub(crate) const fn err_witness(step_index: usize, reason: &'static str) -> RecFuseCheckError {
    RecFuseCheckError::InvalidStepWitness { step_index, reason }
}

#[expect(
    clippy::too_many_arguments,
    reason = "delegates to O(1)-indexed caller pair order check"
)]
pub(crate) fn check_caller_pair_order(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    func_impure: &[bool],
    caller_region: RegionId,
    first_call: NodeId,
    second_call: NodeId,
    first_effect: EffectKind,
    step_index: usize,
) -> Result<(), RecFuseCheckError> {
    check_caller_pair_order_pos(
        module,
        region_orders,
        func_impure,
        None,
        caller_region,
        first_call,
        second_call,
        first_effect,
        step_index,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "O(1) order/prefix check or linear fallback"
)]
pub(crate) fn check_caller_pair_order_pos(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    func_impure: &[bool],
    caller_order: Option<CallerOrder<'_>>,
    caller_region: RegionId,
    first_call: NodeId,
    second_call: NodeId,
    first_effect: EffectKind,
    step_index: usize,
) -> Result<(), RecFuseCheckError> {
    let order = topo_nodes(region_orders, caller_region);
    let pair = match caller_order {
        Some(co) => co
            .pos
            .get(&first_call)
            .copied()
            .zip(co.pos.get(&second_call).copied()),
        None => order
            .iter()
            .position(|&n| n == first_call)
            .zip(order.iter().position(|&n| n == second_call)),
    };
    let Some((i1, i2)) = pair.filter(|&(a, b)| a < b) else {
        return Err(err_witness(
            step_index,
            "producer and consumer nodes must appear in topological order in caller_region",
        ));
    };
    if first_effect == EffectKind::TotalPure || i1 + 1 == i2 {
        return Ok(());
    }
    if let Some(co) = caller_order
        && co.non_total_prefix[i2] == co.non_total_prefix[i1 + 1]
    {
        return Ok(());
    }
    for &mid_nid in &order[i1 + 1..i2] {
        match classify_node_subtree_effect(module, func_impure, mid_nid, None, &[]) {
            Err(node) => {
                return Err(RecFuseCheckError::ImpureReorderForbidden { step_index, node });
            }
            Ok(EffectKind::TotalPure) => {}
            Ok(_) => {
                return Err(RecFuseCheckError::FailureOrderViolation {
                    step_index,
                    reason: "may-fail node between producer and consumer forbids reordering",
                });
            }
        }
    }
    Ok(())
}

/// Returns `true` iff `root` or any descendant contains a direct self-call to `fid`.
pub(crate) fn region_has_self_call(module: &ZirModule, fid: FuncId, root: RegionId) -> bool {
    let mut stack = vec![root];
    let mut child_buf = Vec::new();
    while let Some(rid) = stack.pop() {
        for &nid in &module.regions.as_slice()[rid.index()].nodes {
            if matches!(
                module.nodes.as_slice()[nid.index()].kind,
                NodeKind::Apply { target: ApplyTarget::Direct(c) } if c == fid
            ) {
                return true;
            }
            child_buf.clear();
            collect_kind_children(
                module,
                module.nodes.as_slice()[nid.index()].kind,
                &mut child_buf,
            );
            stack.extend_from_slice(&child_buf);
        }
    }
    false
}

/// Returns `true` iff `src_val` is unconditionally forced in strict atom-bubbling
/// operand position reaching `target_val` within `region`.
pub(crate) fn is_strictly_forced_in_region(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    region: RegionId,
    src_val: ValueId,
    target_val: ValueId,
) -> bool {
    if src_val == target_val {
        return true;
    }
    let mut forced = BTreeSet::new();
    forced.insert(src_val);
    for &nid in topo_nodes(region_orders, region) {
        if let NodeKind::Prim(op) = module.nodes.as_slice()[nid.index()].kind
            && module
                .node_inputs(nid)
                .unwrap_or(&[])
                .iter()
                .enumerate()
                .any(|(idx, v)| forced.contains(v) && prim_strictly_bubbles_operand(op, idx))
        {
            for &ov in module.node_outputs(nid).unwrap_or(&[]) {
                forced.insert(ov);
            }
        }
    }
    forced.contains(&target_val)
}

const fn prim_strictly_bubbles_operand(op: PrimOp, input_idx: usize) -> bool {
    matches!(
        op,
        PrimOp::Add
            | PrimOp::Sub
            | PrimOp::Mul
            | PrimOp::Div
            | PrimOp::Mod
            | PrimOp::Neg
            | PrimOp::Abs
            | PrimOp::Lt
            | PrimOp::Le
            | PrimOp::Gt
            | PrimOp::Ge
            | PrimOp::Not
            | PrimOp::Xor
            | PrimOp::BitAnd
            | PrimOp::BitOr
            | PrimOp::BitXor
            | PrimOp::BitNot
            | PrimOp::Shl
            | PrimOp::Shr
            | PrimOp::Pow
            | PrimOp::TupleGet(_)
            | PrimOp::ArrayGet
            | PrimOp::ArrayLen
    ) || (matches!(op, PrimOp::ArrayPush) && input_idx == 0)
}

/// Verifies direct call pair handles, single-use intermediate value, and caller ownership.
#[expect(
    clippy::too_many_arguments,
    reason = "verifies direct call pair handles, single-use intermediate, and region ownership"
)]
pub(crate) fn verify_direct_call_pair(
    module: &ZirModule,
    use_counts: &[u32],
    caller_func: FuncId,
    caller_region: RegionId,
    first_func: FuncId,
    second_func: FuncId,
    first_call: NodeId,
    second_call: NodeId,
    mid_val: ValueId,
    second_slot: usize,
    step_index: usize,
) -> Result<(), RecFuseCheckError> {
    let pair_ok = module.funcs.get(caller_func).map(|f| f.body) == Some(caller_region)
        && match (module.nodes.get(first_call), module.nodes.get(second_call)) {
            (Some(n1), Some(n2)) => {
                n1.region == caller_region
                    && n2.region == caller_region
                    && matches!(n1.kind, NodeKind::Apply { target: ApplyTarget::Direct(f) } if f == first_func)
                    && matches!(n2.kind, NodeKind::Apply { target: ApplyTarget::Direct(f) } if f == second_func)
            }
            _ => false,
        }
        && module.node_outputs(first_call) == Some(&[mid_val])
        && module
            .node_inputs(second_call)
            .and_then(|ins| ins.get(second_slot))
            == Some(&mid_val);
    if !pair_ok {
        return Err(err_witness(
            step_index,
            "invalid call pair region, target, or intermediate wiring",
        ));
    }
    if use_counts.get(mid_val.index()).copied().unwrap_or(0) != 1 {
        return Err(RecFuseCheckError::IntermediateEscapes {
            step_index,
            value: mid_val,
        });
    }
    Ok(())
}

/// Verifies all soundness preconditions for [`RecFuseWitness::RecDeforest`].
pub(crate) fn verify_deforest_precond(
    ctx: PrecondCtx<'_>,
    witness: RecFuseWitness,
    step_index: usize,
) -> Result<DeforestPlan, RecFuseCheckError> {
    let RecFuseWitness::RecDeforest {
        caller_func,
        caller_region,
        producer_func,
        consumer_func,
        producer_call,
        consumer_call,
        intermediate_value,
        consumer_list_slot,
        deforested_allocs,
        ..
    } = witness
    else {
        return Err(err_witness(step_index, "expected RecDeforest witness"));
    };
    if deforested_allocs != 1 || consumer_list_slot > 1 || producer_func == consumer_func {
        return Err(err_witness(
            step_index,
            "invalid RecDeforest slot/allocs/funcs (deforested_allocs must equal derived 1)",
        ));
    }
    verify_direct_call_pair(
        ctx.module,
        ctx.use_counts,
        caller_func,
        caller_region,
        producer_func,
        consumer_func,
        producer_call,
        consumer_call,
        intermediate_value,
        consumer_list_slot as usize,
        step_index,
    )?;
    let prod = verify_trmc_list_func(ctx, producer_func, step_index)?;
    let cons = verify_fold_consumer_func(
        ctx,
        consumer_func,
        consumer_list_slot as usize,
        prod.nil_tag,
        step_index,
    )?;
    check_deforest_failure_safety(ctx, prod, cons, step_index)?;
    check_caller_pair_order_pos(
        ctx.module,
        ctx.region_orders,
        ctx.func_impure,
        ctx.caller_order,
        caller_region,
        producer_call,
        consumer_call,
        prod.effect,
        step_index,
    )?;
    Ok(DeforestPlan {
        caller_func,
        caller_region,
        prod_call: producer_call,
        cons_call: consumer_call,
        prod,
        cons,
    })
}

fn check_deforest_failure_safety(
    ctx: PrecondCtx<'_>,
    prod: super::precond::TrmcListFuncInfo,
    cons: FoldConsumerInfo,
    step_index: usize,
) -> Result<(), RecFuseCheckError> {
    if prod.effect == EffectKind::MayFailPure && cons.effect == EffectKind::MayFailPure {
        return Err(RecFuseCheckError::FailureOrderViolation {
            step_index,
            reason: "both producer and consumer may fail; deforestation could reorder failure atoms",
        });
    }
    let next_acc = ctx.module.node_inputs(cons.tail_call).unwrap_or(&[])[cons.acc_slot];
    if prod.effect != EffectKind::TotalPure
        && !is_strictly_forced_in_region(
            ctx.module,
            ctx.region_orders,
            cons.rec_br,
            cons.hd_val,
            next_acc,
        )
    {
        return Err(RecFuseCheckError::FailureOrderViolation {
            step_index,
            reason: "MayFailPure producer element must be strictly forced by consumer step",
        });
    }
    Ok(())
}

pub(crate) fn check_trmc_stage_failure_safety(
    ctx: PrecondCtx<'_>,
    stage1: super::precond::TrmcListFuncInfo,
    stage2: &super::precond::TrmcStage2Info,
    step_index: usize,
) -> Result<(), RecFuseCheckError> {
    if stage1.effect == EffectKind::MayFailPure && stage2.trmc.effect == EffectKind::MayFailPure {
        return Err(RecFuseCheckError::FailureOrderViolation {
            step_index,
            reason: "both TRMC stages may fail; stage fusion could reorder failure atoms",
        });
    }
    let s2_new_hd = ctx.module.node_inputs(stage2.trmc.ctor_node).unwrap_or(&[])[0];
    if stage1.effect != EffectKind::TotalPure
        && !is_strictly_forced_in_region(
            ctx.module,
            ctx.region_orders,
            stage2.trmc.rec_br,
            stage2.hd_val,
            s2_new_hd,
        )
    {
        return Err(RecFuseCheckError::FailureOrderViolation {
            step_index,
            reason: "MayFailPure stage1 element must be strictly forced by stage2 head",
        });
    }
    Ok(())
}

fn verify_fold_consumer_func(
    ctx: PrecondCtx<'_>,
    fid: FuncId,
    list_slot: usize,
    expected_nil: zed_intern::SymId,
    step_index: usize,
) -> Result<FoldConsumerInfo, RecFuseCheckError> {
    let m = ctx.module;
    let body = m.funcs.as_slice()[fid.index()].body;
    let raw_eff = classify_region_effect(m, ctx.func_impure, body, Some(fid), &[])
        .map_err(|node| RecFuseCheckError::ImpureReorderForbidden { step_index, node })?;
    let (gamma_node, brs, reg_list_param) =
        match_fold_header(ctx, body, list_slot).ok_or_else(|| {
            err_witness(
                step_index,
                "invalid fold consumer signature, metadata, or terminal Gamma",
            )
        })?;
    let (is_eq, pred_node, opt_nil) =
        match_nil_gamma_dispatch(m, gamma_node, reg_list_param, expected_nil).ok_or(
            RecFuseCheckError::FailureOrderViolation {
                step_index,
                reason: "consumer nil sentinel does not match producer base atom",
            },
        )?;
    if !nil_dispatch_body_ok(m, ctx.use_counts, body, pred_node, opt_nil) {
        return Err(err_witness(
            step_index,
            "fold consumer body contains dropped pre-Gamma nodes or captured predicate",
        ));
    }
    let mut info = match_fold_branches(ctx, fid, body, gamma_node, brs, is_eq, list_slot, raw_eff)
        .ok_or_else(|| {
            err_witness(
                step_index,
                "invalid fold consumer Gamma branches or tail self-call",
            )
        })?;
    if raw_eff == EffectKind::MayFailPure {
        let exempt: &[NodeId] = match opt_nil {
            Some((nil_n, _)) => &[nil_n, info.hd_node, info.tl_node],
            None => &[info.hd_node, info.tl_node],
        };
        info.effect =
            classify_region_effect(m, ctx.func_impure, body, Some(fid), exempt).unwrap_or(raw_eff);
    }
    Ok(info)
}

fn match_fold_header(
    ctx: PrecondCtx<'_>,
    body: RegionId,
    list_slot: usize,
) -> Option<(NodeId, [RegionId; 2], ValueId)> {
    let m = ctx.module;
    let reg = &m.regions.as_slice()[body.index()];
    let &gamma_node = topo_nodes(ctx.region_orders, body).last()?;
    let NodeKind::Gamma { branches } = m.nodes.as_slice()[gamma_node.index()].kind else {
        return None;
    };
    let brs = m.gamma_branches(branches).unwrap_or(&[]);
    let ok = reg.params.len() == 2
        && reg.results.len() == 1
        && !region_has_metadata(m, body, ctx.remap_index, ctx.keypath_regions)
        && brs.len() == 2
        && m.node_outputs(gamma_node) == Some(&[reg.results[0]]);
    ok.then(|| (gamma_node, [brs[0], brs[1]], reg.params[list_slot]))
}

#[expect(
    clippy::too_many_arguments,
    reason = "verifies fold consumer base/rec branches"
)]
fn match_fold_branches(
    ctx: PrecondCtx<'_>,
    fid: FuncId,
    body: RegionId,
    gamma_node: NodeId,
    brs: [RegionId; 2],
    is_eq: bool,
    list_slot: usize,
    effect: EffectKind,
) -> Option<FoldConsumerInfo> {
    let (m, use_counts) = (ctx.module, ctx.use_counts);
    let (base_bi, rec_bi) = (usize::from(is_eq), 1 - usize::from(is_eq));
    let (base_br, rec_br) = (brs[base_bi], brs[rec_bi]);
    let reg = &m.regions.as_slice()[body.index()];
    let acc_slot = 1 - list_slot;
    let g_fwds = &m.node_inputs(gamma_node).unwrap_or(&[])[1..];
    if g_fwds.len() != 2
        || use_counts[reg.params[list_slot].index()] != 2
        || use_counts[reg.params[acc_slot].index()] != 1
    {
        return None;
    }
    let lp = g_fwds.iter().position(|&v| v == reg.params[list_slot])?;
    let ap = g_fwds.iter().position(|&v| v == reg.params[acc_slot])?;
    let (base_reg, rec_reg) = (
        &m.regions.as_slice()[base_br.index()],
        &m.regions.as_slice()[rec_br.index()],
    );
    let xs_fwd = rec_reg.params[lp];
    let &tail_call = topo_nodes(ctx.region_orders, rec_br).last()?;
    let (hd_node, hd_val, tl_node, tl_val) =
        extract_cons_unpack(m, ctx.region_orders, rec_br, xs_fwd, tail_call)?;
    let tc_ins = m.node_inputs(tail_call).unwrap_or(&[]);
    let ok = !region_has_self_call(m, fid, base_br)
        && base_reg.results.len() == 1
        && use_counts[base_reg.params[lp].index()] == 0
        && matches!(
            m.nodes.as_slice()[tail_call.index()].kind,
            NodeKind::Apply { target: ApplyTarget::Direct(c) } if c == fid
        )
        && m.node_outputs(tail_call) == Some(&[rec_reg.results[0]])
        && tc_ins.len() == 2
        && tc_ins[list_slot] == tl_val
        && use_counts[xs_fwd.index()] == 2
        && use_counts[tl_val.index()] == 1;
    ok.then_some(FoldConsumerInfo {
        body,
        base_br,
        rec_br,
        acc_slot,
        base_acc_param: base_reg.params[ap],
        rec_acc_param: rec_reg.params[ap],
        hd_node,
        hd_val,
        tl_node,
        tail_call,
        effect,
    })
}

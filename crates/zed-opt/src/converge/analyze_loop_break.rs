//! Break-guarded fixpoint loop (`loop { initial cur = v; p = step(env..., cur);
//! if p == cur { break; }; cur' = p; }.cur`) RVSDG matcher for [`crate::converge`].

use zed_ds::Id;
use zed_zir::{FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};

use super::analyze::{
    ArgSlot, ConvergeTarget, FixpointMatch, ModuleSummary, def_of, gamma_brs, match_bool_const,
    match_int_const, node_ins, node_kind, node_outs, peel_load_param, resolve_in_region,
    single_result,
};
use super::analyze_loop::{
    cmp_pair, extract_gen_var_result, extract_theta_from_gen_buf, is_fixpoint_continue_pred,
    verify_step_apply_val,
};
use super::cert::ConvergeKind;

pub(crate) fn match_loop_break_fixpoint(
    module: &ZirModule,
    summary: &ModuleSummary,
    fid: FuncId,
    fbody: RegionId,
) -> Option<FixpointMatch> {
    let reg = module.regions.get(fbody).filter(|r| r.results.len() == 1)?;
    let (gen_buf_v, slot_idx) = extract_gen_var_result(module, summary, reg.results[0])?;
    extract_theta_from_gen_buf(module, summary, &reg.params, gen_buf_v, slot_idx).and_then(
        |(th_nid, tbody, gs_slot, cur_param_idx)| {
            extract_break_theta_step(module, summary, fid, &reg.params, tbody, gs_slot, slot_idx)
                .map(|(step_callee, call_arg_map)| FixpointMatch {
                    fid,
                    step_callee,
                    cur_param_idx,
                    call_arg_map,
                    cur_ty: module.edge_facts[reg.results[0].index()].ty.clone(),
                    kind: ConvergeKind::LoopBreakFixpoint,
                    target: ConvergeTarget::Unbounded,
                    allowed_map_get: None,
                    matched_theta: Some(th_nid),
                    matched_rec_apply: None,
                })
        },
    )
}

fn extract_break_theta_step(
    module: &ZirModule,
    summary: &ModuleSummary,
    fid: FuncId,
    fn_params: &[ValueId],
    tbody: RegionId,
    gs_slot: usize,
    slot_idx: Option<usize>,
) -> Option<(FuncId, Vec<ArgSlot>)> {
    let treg = module
        .regions
        .get(tbody)
        .filter(|r| r.params.len() > gs_slot && r.results.len() > gs_slot + 1)?;
    let p_gs = treg.params[gs_slot];
    def_of(&summary.def_node, treg.results[gs_slot + 1])
        .and_then(|g_nid| match node_kind(module, g_nid) {
            Some(NodeKind::Gamma { branches }) => Some((g_nid, branches)),
            _ => None,
        })
        .and_then(|(g_nid, branches)| {
            let g_ins = node_ins(module, g_nid);
            let g_outs = node_outs(module, g_nid);
            let brs = gamma_brs(module, branches);
            let cont_pos = g_outs.iter().position(|&o| o == treg.results[0])?;
            let gs_pos = g_outs
                .iter()
                .position(|&o| o == treg.results[gs_slot + 1])?;
            let (br_cont, br_brk, eq_breaks) = (brs.len() == 2 && !g_ins.is_empty())
                .then(|| classify_break_gamma_branches(module, &summary.def_node, brs, cont_pos))
                .flatten()?;
            let fwd = &g_ins[1..];
            let brk_keeps_gs = module
                .regions
                .get(br_brk)
                .and_then(|r| r.results.get(gs_pos))
                .is_some_and(|&v| {
                    resolve_in_region(module, &summary.def_node, br_brk, v, fwd) == p_gs
                });
            brk_keeps_gs
                .then(|| {
                    module
                        .regions
                        .get(br_cont)
                        .and_then(|r| r.results.get(gs_pos))
                        .copied()
                })
                .flatten()
                .and_then(|next_gs_v| {
                    extract_updated_slot_in_branch(
                        module,
                        &summary.def_node,
                        (br_cont, fwd, next_gs_v, p_gs, slot_idx),
                    )
                })
                .and_then(|next_v| {
                    verify_break_pred_and_step(
                        module,
                        summary,
                        (fid, p_gs, slot_idx, next_v, g_ins[0], eq_breaks),
                        fn_params,
                    )
                })
        })
}

fn verify_break_pred_and_step(
    module: &ZirModule,
    summary: &ModuleSummary,
    ctx: (FuncId, ValueId, Option<usize>, ValueId, ValueId, bool),
    fn_params: &[ValueId],
) -> Option<(FuncId, Vec<ArgSlot>)> {
    let (fid, p_gs, slot_idx, next_v, raw_pred, eq_breaks) = ctx;
    verify_step_apply_val(module, summary, fid, fn_params, p_gs, slot_idx, next_v)
        .filter(|&(_, _, old_cur)| {
            let pred_v = peel_bool_identity_gamma(module, &summary.def_node, raw_pred);
            if eq_breaks {
                is_fixpoint_stop_pred(module, &summary.def_node, pred_v, old_cur, next_v)
            } else {
                is_fixpoint_continue_pred(module, &summary.def_node, pred_v, old_cur, next_v)
            }
        })
        .map(|(step_callee, call_arg_map, _)| (step_callee, call_arg_map))
}

fn classify_break_gamma_branches(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    brs: &[RegionId],
    cont_pos: usize,
) -> Option<(RegionId, RegionId, bool)> {
    let c0 = module
        .regions
        .get(brs[0])
        .and_then(|r| r.results.get(cont_pos))
        .and_then(|&v| match_bool_const(module, def_node, v));
    let c1 = module
        .regions
        .get(brs[1])
        .and_then(|r| r.results.get(cont_pos))
        .and_then(|&v| match_bool_const(module, def_node, v));
    match (c0, c1) {
        (Some(true), Some(false)) => Some((brs[0], brs[1], true)),
        (Some(false), Some(true)) => Some((brs[1], brs[0], false)),
        _ => None,
    }
}

fn extract_updated_slot_in_branch(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    ctx: (RegionId, &[ValueId], ValueId, ValueId, Option<usize>),
) -> Option<ValueId> {
    let (rid, fwd, next_gs_v, p_gs, slot_idx) = ctx;
    let raw = match slot_idx {
        None => Some(resolve_in_region(module, def_node, rid, next_gs_v, fwd)),
        Some(idx) => def_of(def_node, next_gs_v).and_then(|set_nid| {
            let sins = node_ins(module, set_nid);
            match node_kind(module, set_nid) {
                Some(NodeKind::Prim(PrimOp::ArraySet))
                    if sins.len() == 3
                        && resolve_in_region(module, def_node, rid, sins[0], fwd) == p_gs
                        && match_int_const(module, def_node, sins[1])
                            == i64::try_from(idx).ok() =>
                {
                    Some(resolve_in_region(module, def_node, rid, sins[2], fwd))
                }
                Some(NodeKind::Prim(PrimOp::ArrayMake)) => sins
                    .get(idx)
                    .map(|&v| resolve_in_region(module, def_node, rid, v, fwd)),
                _ => None,
            }
        }),
    };
    raw.map(|r| peel_local_buf_get(module, def_node, rid, fwd, r))
}

fn peel_local_buf_get(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    rid: RegionId,
    fwd: &[ValueId],
    val: ValueId,
) -> ValueId {
    def_of(def_node, val)
        .and_then(|gn| {
            let gins = node_ins(module, gn);
            (node_kind(module, gn) == Some(NodeKind::Prim(PrimOp::ArrayGet)) && gins.len() == 2)
                .then(|| match_int_const(module, def_node, gins[1]))
                .flatten()
                .filter(|&idx| idx >= 0)
                .and_then(|idx| {
                    let buf = resolve_in_region(module, def_node, rid, gins[0], fwd);
                    def_of(def_node, buf).and_then(|sn| {
                        let sins = node_ins(module, sn);
                        match node_kind(module, sn) {
                            Some(NodeKind::Prim(PrimOp::ArraySet))
                                if sins.len() == 3
                                    && match_int_const(module, def_node, sins[1]) == Some(idx) =>
                            {
                                Some(peel_load_param(module, def_node, sins[2]))
                            }
                            _ => None,
                        }
                    })
                })
        })
        .unwrap_or(val)
}

fn peel_bool_identity_gamma(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    val: ValueId,
) -> ValueId {
    def_of(def_node, val)
        .and_then(|gn| match node_kind(module, gn) {
            Some(NodeKind::Gamma { branches }) => {
                let brs = gamma_brs(module, branches);
                let ins = node_ins(module, gn);
                (brs.len() == 2
                    && !ins.is_empty()
                    && single_result(module, brs[0])
                        .and_then(|v| match_bool_const(module, def_node, v))
                        == Some(false)
                    && single_result(module, brs[1])
                        .and_then(|v| match_bool_const(module, def_node, v))
                        == Some(true))
                .then(|| peel_load_param(module, def_node, ins[0]))
            }
            _ => None,
        })
        .unwrap_or(val)
}

fn is_fixpoint_stop_pred(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    stop_v: ValueId,
    old_cur: ValueId,
    next_v: ValueId,
) -> bool {
    def_of(def_node, stop_v).is_some_and(|nid| match node_kind(module, nid) {
        Some(NodeKind::Prim(PrimOp::Eq)) => cmp_pair(module, def_node, nid, old_cur, next_v),
        Some(NodeKind::Prim(PrimOp::Not)) => node_ins(module, nid)
            .first()
            .and_then(|&inner| def_of(def_node, inner))
            .is_some_and(|inid| {
                node_kind(module, inid) == Some(NodeKind::Prim(PrimOp::Ne))
                    && cmp_pair(module, def_node, inid, old_cur, next_v)
            }),
        _ => false,
    })
}

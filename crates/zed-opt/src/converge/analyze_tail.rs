//! Tail-recursive fixed-point RVSDG matcher for [`crate::converge`].

use zed_ds::Id;
use zed_zir::{ApplyTarget, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};

use super::analyze::{
    ConvergeTarget, FixpointMatch, ModuleSummary, def_of, gamma_brs, map_call_args_to_slots,
    node_ins, node_kind, peel_load_param, resolve_in_region,
};
use super::cert::ConvergeKind;

pub(crate) fn match_tail_rec_fixpoint(
    module: &ZirModule,
    summary: &ModuleSummary,
    fid: FuncId,
    fbody: RegionId,
) -> Option<FixpointMatch> {
    let reg = module.regions.get(fbody).filter(|r| r.results.len() == 1)?;
    let res = peel_load_param(module, &summary.def_node, reg.results[0]);
    let (fwd, stop_br, rec_br, cur_param_idx, next_v) =
        extract_tail_rec_guard(module, &summary.def_node, &reg.params, res)?;
    let app_nid = def_of(&summary.def_node, next_v)?;
    let Some(NodeKind::Apply {
        target: ApplyTarget::Direct(step_callee),
    }) = node_kind(module, app_nid)
    else {
        return None;
    };
    let step_args: Vec<ValueId> = (step_callee != fid && summary.is_pure_nonrec(step_callee))
        .then(|| {
            node_ins(module, app_nid)
                .iter()
                .map(|&v| peel_load_param(module, &summary.def_node, v))
                .collect()
        })?;
    let call_arg_map = map_call_args_to_slots(&step_args, &reg.params, reg.params[cur_param_idx])?;
    verify_tail_rec_branches(
        module,
        &summary.def_node,
        fid,
        &reg.params,
        cur_param_idx,
        (fwd, stop_br, rec_br, next_v, step_callee, &step_args),
    )
    .map(|rec_nid| FixpointMatch {
        fid,
        step_callee,
        cur_param_idx,
        call_arg_map,
        cur_ty: module.edge_facts[reg.results[0].index()].ty.clone(),
        kind: ConvergeKind::TailRecFixpoint,
        target: ConvergeTarget::Unbounded,
        allowed_map_get: None,
        matched_theta: None,
        matched_rec_apply: Some(rec_nid),
    })
}

fn extract_tail_rec_guard<'a>(
    module: &'a ZirModule,
    def_node: &[Option<NodeId>],
    fn_params: &[ValueId],
    res: ValueId,
) -> Option<(&'a [ValueId], RegionId, RegionId, usize, ValueId)> {
    let g_nid = def_of(def_node, res)?;
    let Some(NodeKind::Gamma { branches }) = node_kind(module, g_nid) else {
        return None;
    };
    let g_ins = node_ins(module, g_nid);
    let brs = gamma_brs(module, branches);
    let sel_nid = (brs.len() == 2 && !g_ins.is_empty())
        .then(|| def_of(def_node, g_ins[0]))
        .flatten()?;
    let is_eq = match node_kind(module, sel_nid) {
        Some(NodeKind::Prim(PrimOp::Eq)) => true,
        Some(NodeKind::Prim(PrimOp::Ne)) => false,
        _ => return None,
    };
    let sel_ins = node_ins(module, sel_nid);
    let (a, b) = (sel_ins.len() == 2).then(|| {
        (
            peel_load_param(module, def_node, sel_ins[0]),
            peel_load_param(module, def_node, sel_ins[1]),
        )
    })?;
    let (cur_param_idx, next_v) = if let Some(idx) = fn_params.iter().position(|&p| p == a) {
        (idx, b)
    } else {
        let idx = fn_params.iter().position(|&p| p == b)?;
        (idx, a)
    };
    let (stop_br, rec_br) = if is_eq {
        (brs[1], brs[0])
    } else {
        (brs[0], brs[1])
    };
    Some((&g_ins[1..], stop_br, rec_br, cur_param_idx, next_v))
}

fn verify_tail_rec_branches(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    fid: FuncId,
    fn_params: &[ValueId],
    cur_param_idx: usize,
    ctx: (&[ValueId], RegionId, RegionId, ValueId, FuncId, &[ValueId]),
) -> Option<NodeId> {
    let (fwd, stop_br, rec_br, next_v, step_callee, step_args) = ctx;
    module
        .regions
        .get(stop_br)
        .zip(module.regions.get(rec_br))
        .and_then(|(stop_reg, rec_reg)| {
            let stop_ok = stop_reg.results.len() == 1
                && rec_reg.results.len() == 1
                && matches!(
                    resolve_in_region(module, def_node, stop_br, stop_reg.results[0], fwd),
                    v if v == fn_params[cur_param_idx] || v == next_v
                );
            stop_ok
                .then(|| {
                    def_of(
                        def_node,
                        peel_load_param(module, def_node, rec_reg.results[0]),
                    )
                })
                .flatten()
                .filter(|&rec_nid| {
                    let rec_ins = node_ins(module, rec_nid);
                    matches!(
                        node_kind(module, rec_nid),
                        Some(NodeKind::Apply { target: ApplyTarget::Direct(c) }) if c == fid
                    ) && rec_ins.len() == fn_params.len()
                        && rec_ins.iter().enumerate().all(|(idx, &rarg)| {
                            let rv = resolve_in_region(module, def_node, rec_br, rarg, fwd);
                            if idx == cur_param_idx {
                                rv == next_v
                                    || is_same_step_call(
                                        module,
                                        def_node,
                                        rec_br,
                                        rv,
                                        fwd,
                                        step_callee,
                                        step_args,
                                    )
                            } else {
                                rv == fn_params[idx]
                            }
                        })
                })
        })
}

fn is_same_step_call(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    rid: RegionId,
    val: ValueId,
    fwd: &[ValueId],
    callee: FuncId,
    want_args: &[ValueId],
) -> bool {
    def_of(def_node, val).is_some_and(|nid| {
        let ins = node_ins(module, nid);
        matches!(
            node_kind(module, nid),
            Some(NodeKind::Apply { target: ApplyTarget::Direct(c) }) if c == callee
        ) && ins.len() == want_args.len()
            && ins
                .iter()
                .zip(want_args.iter())
                .all(|(&a, &w)| resolve_in_region(module, def_node, rid, a, fwd) == w)
    })
}

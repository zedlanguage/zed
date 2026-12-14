//! Fixpoint `loop { until }` and counted `par.len`-bounded `loop t { while t < par.len }`
//! RVSDG matchers for [`crate::converge`].

use zed_ds::Id;
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule,
};

use super::analyze::{
    ArgSlot, ConvergeTarget, FixpointMatch, ModuleSummary, def_of, gamma_brs,
    map_call_args_to_slots, match_container_len, match_int_const, node_ins, node_kind, node_outs,
    peel_load_param, resolve_in_region,
};
use super::cert::ConvergeKind;

pub(crate) fn match_loop_until_fixpoint(
    module: &ZirModule,
    summary: &ModuleSummary,
    fid: FuncId,
    fbody: RegionId,
) -> Option<FixpointMatch> {
    let reg = module.regions.get(fbody).filter(|r| r.results.len() == 1)?;
    let (gen_buf_v, slot_idx) = extract_gen_var_result(module, summary, reg.results[0])?;
    extract_theta_from_gen_buf(module, summary, &reg.params, gen_buf_v, slot_idx).and_then(
        |(th_nid, tbody, gs_slot, cur_param_idx)| {
            extract_gen_theta_step(module, summary, fid, &reg.params, tbody, gs_slot, slot_idx)
                .zip(module.regions.get(tbody).map(|r| r.results[0]))
                .filter(|((_, _, old_cur, next_v), cont_v)| {
                    is_fixpoint_continue_pred(module, &summary.def_node, *cont_v, *old_cur, *next_v)
                })
                .map(|((step_callee, call_arg_map, _, _), _)| FixpointMatch {
                    fid,
                    step_callee,
                    cur_param_idx,
                    call_arg_map,
                    cur_ty: module.edge_facts[reg.results[0].index()].ty.clone(),
                    kind: ConvergeKind::LoopUntilFixpoint,
                    target: ConvergeTarget::Unbounded,
                    allowed_map_get: None,
                    matched_theta: Some(th_nid),
                    matched_rec_apply: None,
                })
        },
    )
}

pub(crate) fn match_bounded_ancestor_loop(
    module: &ZirModule,
    summary: &ModuleSummary,
    fid: FuncId,
    fbody: RegionId,
) -> Option<FixpointMatch> {
    let reg = module.regions.get(fbody).filter(|r| r.results.len() == 1)?;
    let (gen_buf_v, slot_idx) = extract_gen_var_result(module, summary, reg.results[0])?;
    extract_bounded_loop_gamma(module, summary, gen_buf_v).and_then(
        |((th_nid, tbody), gs_slot, init_gs, bound_par_vid, len_op)| {
            let bound_par_idx = reg.params.iter().position(|&p| p == bound_par_vid)?;
            let cur_param_vid =
                extract_array_elem_init(module, &summary.def_node, init_gs, slot_idx)?;
            let cur_param_idx = reg.params.iter().position(|&p| p == cur_param_vid)?;
            extract_gen_theta_step(module, summary, fid, &reg.params, tbody, gs_slot, slot_idx)
                .zip(module.regions.get(tbody))
                .and_then(|((step_callee, call_arg_map, _, _), treg)| {
                    let (par_slot, _) = summary
                        .parent_lookup_args
                        .get(step_callee.index())
                        .copied()
                        .flatten()?;
                    (call_arg_map.get(par_slot) == Some(&ArgSlot::OuterParam(bound_par_idx))
                        && is_counted_while_lt_bound(
                            module,
                            &summary.def_node,
                            treg,
                            bound_par_vid,
                        ))
                    .then(|| FixpointMatch {
                        fid,
                        step_callee,
                        cur_param_idx,
                        call_arg_map,
                        cur_ty: module.edge_facts[reg.results[0].index()].ty.clone(),
                        kind: ConvergeKind::BoundedAncestorLoop,
                        target: ConvergeTarget::BoundedLen {
                            bound_par_idx,
                            len_op,
                        },
                        allowed_map_get: None,
                        matched_theta: Some(th_nid),
                        matched_rec_apply: None,
                    })
                })
        },
    )
}

pub(crate) fn extract_theta_from_gen_buf(
    module: &ZirModule,
    summary: &ModuleSummary,
    fn_params: &[ValueId],
    gen_buf_v: ValueId,
    slot_idx: Option<usize>,
) -> Option<(NodeId, RegionId, usize, usize)> {
    def_of(&summary.def_node, gen_buf_v)
        .and_then(|th_nid| match node_kind(module, th_nid) {
            Some(NodeKind::Theta { body: tbody }) => Some((th_nid, tbody)),
            _ => None,
        })
        .and_then(|(th_nid, tbody)| {
            let gs_slot = node_outs(module, th_nid)
                .iter()
                .position(|&o| o == gen_buf_v)?;
            let init_gs = *node_ins(module, th_nid).get(gs_slot)?;
            let cur_param_vid =
                extract_array_elem_init(module, &summary.def_node, init_gs, slot_idx)?;
            let cur_param_idx = fn_params.iter().position(|&p| p == cur_param_vid)?;
            Some((th_nid, tbody, gs_slot, cur_param_idx))
        })
}

type BoundedGammaTheta = ((NodeId, RegionId), usize, ValueId, ValueId, PrimOp);

fn extract_bounded_loop_gamma(
    module: &ZirModule,
    summary: &ModuleSummary,
    gen_buf_v: ValueId,
) -> Option<BoundedGammaTheta> {
    def_of(&summary.def_node, gen_buf_v)
        .and_then(|g_nid| match node_kind(module, g_nid) {
            Some(NodeKind::Gamma { branches }) => Some((g_nid, branches)),
            _ => None,
        })
        .and_then(|(g_nid, branches)| {
            let g_ins = node_ins(module, g_nid);
            let brs = gamma_brs(module, branches);
            let out_pos = (brs.len() == 2)
                .then(|| {
                    node_outs(module, g_nid)
                        .iter()
                        .position(|&o| o == gen_buf_v)
                })
                .flatten();
            let bound = g_ins
                .first()
                .and_then(|&p| def_of(&summary.def_node, p))
                .and_then(|pred_nid| {
                    let pins = node_ins(module, pred_nid);
                    (node_kind(module, pred_nid) == Some(NodeKind::Prim(PrimOp::Lt))
                        && pins.len() == 2
                        && match_int_const(module, &summary.def_node, pins[0]) == Some(0))
                    .then(|| match_container_len(module, &summary.def_node, pins[1]))
                    .flatten()
                });
            out_pos.zip(bound).and_then(|(pos, (par_vid, len_op))| {
                extract_bounded_gamma_theta(
                    module,
                    summary,
                    brs,
                    &g_ins[1..],
                    pos,
                    (par_vid, len_op),
                )
            })
        })
}

fn extract_bounded_gamma_theta(
    module: &ZirModule,
    summary: &ModuleSummary,
    brs: &[RegionId],
    g_fwd: &[ValueId],
    pos: usize,
    bound: (ValueId, PrimOp),
) -> Option<BoundedGammaTheta> {
    let (par_vid, len_op) = bound;
    let zero_out = module
        .regions
        .get(brs[0])
        .and_then(|r| r.results.get(pos))
        .map(|&v| resolve_in_region(module, &summary.def_node, brs[0], v, g_fwd));
    let run_out = module
        .regions
        .get(brs[1])
        .and_then(|r| r.results.get(pos))
        .copied();
    zero_out.zip(run_out).and_then(|(z_gs, r_gs)| {
        def_of(&summary.def_node, r_gs)
            .and_then(|th_nid| match node_kind(module, th_nid) {
                Some(NodeKind::Theta { body: tbody }) => Some((th_nid, tbody)),
                _ => None,
            })
            .and_then(|(th_nid, tbody)| {
                let th_ins = node_ins(module, th_nid);
                let init_t_zero = th_ins.first().is_some_and(|&t0| {
                    let resolved = resolve_in_region(module, &summary.def_node, brs[1], t0, g_fwd);
                    match_int_const(module, &summary.def_node, resolved) == Some(0)
                });
                init_t_zero
                    .then(|| node_outs(module, th_nid).iter().position(|&o| o == r_gs))
                    .flatten()
                    .and_then(|gs_slot| {
                        th_ins.get(gs_slot).map(|&iv| {
                            (
                                gs_slot,
                                resolve_in_region(module, &summary.def_node, brs[1], iv, g_fwd),
                            )
                        })
                    })
                    .filter(|&(_, init_gs)| z_gs == init_gs)
                    .map(|(gs_slot, init_gs)| ((th_nid, tbody), gs_slot, init_gs, par_vid, len_op))
            })
    })
}

fn extract_gen_theta_step(
    module: &ZirModule,
    summary: &ModuleSummary,
    fid: FuncId,
    fn_params: &[ValueId],
    tbody: RegionId,
    gs_slot: usize,
    slot_idx: Option<usize>,
) -> Option<(FuncId, Vec<ArgSlot>, ValueId, ValueId)> {
    module
        .regions
        .get(tbody)
        .filter(|r| {
            r.params.len() > gs_slot
                && r.results.len() > gs_slot + 1
                && !r.nodes.iter().any(|&nid| {
                    matches!(
                        node_kind(module, nid),
                        Some(NodeKind::Gamma { .. } | NodeKind::Theta { .. })
                    )
                })
        })
        .and_then(|treg| {
            let p_gs = treg.params[gs_slot];
            let next_v = match slot_idx {
                None => Some(peel_load_param(
                    module,
                    &summary.def_node,
                    treg.results[gs_slot + 1],
                )),
                Some(idx) => {
                    def_of(&summary.def_node, treg.results[gs_slot + 1]).and_then(|set_nid| {
                        let sins = node_ins(module, set_nid);
                        match node_kind(module, set_nid) {
                            Some(NodeKind::Prim(PrimOp::ArraySet))
                                if sins.len() == 3
                                    && peel_load_param(module, &summary.def_node, sins[0])
                                        == p_gs
                                    && match_int_const(module, &summary.def_node, sins[1])
                                        == i64::try_from(idx).ok() =>
                            {
                                Some(peel_load_param(module, &summary.def_node, sins[2]))
                            }
                            Some(NodeKind::Prim(PrimOp::ArrayMake)) => sins
                                .get(idx)
                                .map(|&v| peel_load_param(module, &summary.def_node, v)),
                            _ => None,
                        }
                    })
                }
            };
            next_v.and_then(|nv| {
                verify_step_apply_val(module, summary, fid, fn_params, p_gs, slot_idx, nv)
                    .map(|(callee, slots, old_cur)| (callee, slots, old_cur, nv))
            })
        })
}

pub(crate) fn verify_step_apply_val(
    module: &ZirModule,
    summary: &ModuleSummary,
    fid: FuncId,
    fn_params: &[ValueId],
    p_gs: ValueId,
    slot_idx: Option<usize>,
    next_v: ValueId,
) -> Option<(FuncId, Vec<ArgSlot>, ValueId)> {
    def_of(&summary.def_node, next_v)
        .and_then(|app_nid| match node_kind(module, app_nid) {
            Some(NodeKind::Apply {
                target: ApplyTarget::Direct(step_callee),
            }) if step_callee != fid && summary.is_pure_nonrec(step_callee) => {
                Some((app_nid, step_callee))
            }
            _ => None,
        })
        .and_then(|(app_nid, step_callee)| {
            let app_ins: Vec<ValueId> = node_ins(module, app_nid)
                .iter()
                .map(|&v| peel_load_param(module, &summary.def_node, v))
                .collect();
            app_ins
                .iter()
                .copied()
                .find(|&v| is_array_get_slot(module, &summary.def_node, v, p_gs, slot_idx))
                .and_then(|old_cur| {
                    map_call_args_to_slots(&app_ins, fn_params, old_cur)
                        .map(|slots| (step_callee, slots, old_cur))
                })
        })
}

pub(crate) fn is_fixpoint_continue_pred(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    cont_v: ValueId,
    old_cur: ValueId,
    next_v: ValueId,
) -> bool {
    def_of(def_node, cont_v).is_some_and(|nid| match node_kind(module, nid) {
        Some(NodeKind::Prim(PrimOp::Ne)) => cmp_pair(module, def_node, nid, old_cur, next_v),
        Some(NodeKind::Prim(PrimOp::Not)) => node_ins(module, nid)
            .first()
            .and_then(|&inner| def_of(def_node, inner))
            .is_some_and(|inid| {
                node_kind(module, inid) == Some(NodeKind::Prim(PrimOp::Eq))
                    && cmp_pair(module, def_node, inid, old_cur, next_v)
            }),
        _ => false,
    })
}

fn is_counted_while_lt_bound(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    treg: &zed_zir::Region,
    bound_par_vid: ValueId,
) -> bool {
    treg.params
        .first()
        .zip(treg.results.get(1))
        .is_some_and(|(&p_t, &next_t)| {
            def_of(def_node, next_t).is_some_and(|nt_nid| {
                let i = node_ins(module, nt_nid);
                node_kind(module, nt_nid) == Some(NodeKind::Prim(PrimOp::Add))
                    && i.len() == 2
                    && peel_load_param(module, def_node, i[0]) == p_t
                    && match_int_const(module, def_node, i[1]) == Some(1)
            }) && def_of(def_node, treg.results[0]).is_some_and(|c_nid| {
                let ci = node_ins(module, c_nid);
                node_kind(module, c_nid) == Some(NodeKind::Prim(PrimOp::Lt))
                    && ci.len() == 2
                    && peel_load_param(module, def_node, ci[0]) == next_t
                    && match_container_len(module, def_node, ci[1]).map(|(p, _)| p)
                        == Some(bound_par_vid)
            })
        })
}

pub(crate) fn cmp_pair(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    nid: NodeId,
    x: ValueId,
    y: ValueId,
) -> bool {
    let ins = node_ins(module, nid);
    ins.len() == 2 && {
        let a = peel_load_param(module, def_node, ins[0]);
        let b = peel_load_param(module, def_node, ins[1]);
        (a == x && b == y) || (a == y && b == x)
    }
}

pub(crate) fn extract_gen_var_result(
    module: &ZirModule,
    summary: &ModuleSummary,
    res_vid: ValueId,
) -> Option<(ValueId, Option<usize>)> {
    let mut cur = peel_load_param(module, &summary.def_node, res_vid);
    if let Some(nid) = def_of(&summary.def_node, cur)
        && let Some(NodeKind::Prim(PrimOp::RecordGet(field_sym))) = node_kind(module, nid)
        && let Some(&rec_v) = node_ins(module, nid).first()
        && let Some(rnid) = def_of(&summary.def_node, rec_v)
        && node_kind(module, rnid) == Some(NodeKind::Prim(PrimOp::RecordMake))
    {
        cur = node_ins(module, rnid)
            .as_chunks::<2>()
            .0
            .iter()
            .find(|p| match_atom_const(module, &summary.def_node, p[0]) == Some(field_sym))
            .map_or(cur, |p| peel_load_param(module, &summary.def_node, p[1]));
    }
    let get_nid = def_of(&summary.def_node, cur)?;
    let gins = node_ins(module, get_nid);
    if node_kind(module, get_nid) == Some(NodeKind::Prim(PrimOp::ArrayGet)) && gins.len() == 2 {
        match_int_const(module, &summary.def_node, gins[1])
            .and_then(|v| usize::try_from(v).ok())
            .map(|idx| {
                (
                    peel_load_param(module, &summary.def_node, gins[0]),
                    Some(idx),
                )
            })
    } else {
        Some((cur, None))
    }
}

fn extract_array_elem_init(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    arr_val: ValueId,
    slot_idx: Option<usize>,
) -> Option<ValueId> {
    let Some(idx) = slot_idx else {
        return Some(peel_load_param(module, def_node, arr_val));
    };
    def_of(def_node, arr_val).and_then(|nid| {
        (node_kind(module, nid) == Some(NodeKind::Prim(PrimOp::ArrayMake)))
            .then(|| node_ins(module, nid).get(idx))
            .flatten()
            .map(|&v| peel_load_param(module, def_node, v))
    })
}

fn is_array_get_slot(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    val: ValueId,
    arr_val: ValueId,
    slot_idx: Option<usize>,
) -> bool {
    let Some(idx) = slot_idx else {
        return peel_load_param(module, def_node, val) == arr_val;
    };
    def_of(def_node, val).is_some_and(|nid| {
        let ins = node_ins(module, nid);
        node_kind(module, nid) == Some(NodeKind::Prim(PrimOp::ArrayGet))
            && ins.len() == 2
            && peel_load_param(module, def_node, ins[0]) == arr_val
            && match_int_const(module, def_node, ins[1]) == i64::try_from(idx).ok()
    })
}

pub(crate) fn match_atom_const(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    val: ValueId,
) -> Option<zed_intern::SymId> {
    def_of(def_node, val).and_then(|nid| match node_kind(module, nid) {
        Some(NodeKind::Const(cid)) => match module.const_val(cid) {
            Some(ConstVal::Atom(s)) => Some(*s),
            _ => None,
        },
        _ => None,
    })
}

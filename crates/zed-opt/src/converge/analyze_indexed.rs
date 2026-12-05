//! Bounded indexed ancestor family
//! (`anc[k in 1..=par.len] with anc[0] = v` and `anc[k in 0..=par.len]`)
//! RVSDG pattern analysis for [`crate::converge`].

use zed_ds::Id;
use zed_intern::SymId;
use zed_zir::{ApplyTarget, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};

use super::analyze::{
    ArgSlot, ConvergeTarget, FixpointMatch, ModuleSummary, def_of, gamma_brs,
    map_call_args_to_slots, match_container_len, match_int_const, node_ins, node_kind,
    peel_load_param, resolve_in_region, single_result,
};
use super::analyze_parent::resolve_child_val;
use super::cert::ConvergeKind;

pub(crate) fn match_bounded_ancestor_indexed(
    module: &ZirModule,
    summary: &ModuleSummary,
    fid: FuncId,
    fbody: RegionId,
) -> Option<FixpointMatch> {
    let reg = module.regions.get(fbody).filter(|r| r.results.len() == 1)?;
    let res = peel_load_param(module, &summary.def_node, reg.results[0]);
    let (map_val, lookup_key, outer_fb, _) =
        extract_map_get(module, &summary.def_node, summary.not_found_sym, res)?;
    match_container_len(module, &summary.def_node, lookup_key).and_then(
        |(bound_par_vid, len_op)| {
            let bound_par_idx = reg.params.iter().position(|&p| p == bound_par_vid)?;
            extract_indexed_outer_gamma(module, &summary.def_node, map_val, bound_par_vid, outer_fb)
                .and_then(|(start_k, th_nid, tbody, cur_param_vid)| {
                    let cur_param_idx = reg.params.iter().position(|&p| p == cur_param_vid)?;
                    verify_indexed_theta_body(
                        module,
                        summary,
                        fid,
                        &reg.params,
                        tbody,
                        (start_k, bound_par_vid, cur_param_idx, bound_par_idx),
                    )
                    .map(|(step_callee, call_arg_map, allowed_map_get)| {
                        FixpointMatch {
                            fid,
                            step_callee,
                            cur_param_idx,
                            call_arg_map,
                            cur_ty: module.edge_facts[reg.results[0].index()].ty.clone(),
                            kind: ConvergeKind::BoundedAncestorIndexed,
                            target: ConvergeTarget::BoundedLen {
                                bound_par_idx,
                                len_op,
                            },
                            allowed_map_get,
                            matched_theta: Some(th_nid),
                            matched_rec_apply: None,
                        }
                    })
                })
        },
    )
}

fn extract_indexed_outer_gamma(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    map_val: ValueId,
    bound_par_vid: ValueId,
    outer_fb: Option<ValueId>,
) -> Option<(i64, NodeId, RegionId, ValueId)> {
    def_of(def_node, map_val).and_then(|g_nid| {
        let NodeKind::Gamma { branches } = node_kind(module, g_nid)? else {
            return None;
        };
        let g_ins = node_ins(module, g_nid);
        let brs = gamma_brs(module, branches);
        let start_k = (brs.len() == 2)
            .then(|| g_ins.first().copied())
            .flatten()
            .and_then(|p| def_of(def_node, p))
            .and_then(|pred_nid| {
                let pins = node_ins(module, pred_nid);
                (node_kind(module, pred_nid) == Some(NodeKind::Prim(PrimOp::Le))
                    && pins.len() == 2
                    && match_container_len(module, def_node, pins[1]).map(|(pv, _)| pv)
                        == Some(bound_par_vid))
                .then(|| match_int_const(module, def_node, pins[0]))
                .flatten()
                .filter(|&k| k == 0 || k == 1)
            });
        start_k.and_then(|k| {
            single_result(module, brs[1])
                .and_then(|r| def_of(def_node, peel_load_param(module, def_node, r)))
                .and_then(|th_nid| match node_kind(module, th_nid) {
                    Some(NodeKind::Theta { body: tbody }) => Some((th_nid, tbody)),
                    _ => None,
                })
                .and_then(|(th_nid, tbody)| {
                    let th_ins = node_ins(module, th_nid);
                    (th_ins.len() == 2 && match_int_const(module, def_node, th_ins[0]) == Some(k))
                        .then(|| {
                            resolve_in_region(module, def_node, brs[1], th_ins[1], &g_ins[1..])
                        })
                        .and_then(|init_map| {
                            verify_indexed_init_map(
                                module,
                                def_node,
                                k,
                                init_map,
                                brs[0],
                                &g_ins[1..],
                                outer_fb,
                            )
                            .map(|cur_param_vid| (k, th_nid, tbody, cur_param_vid))
                        })
                })
        })
    })
}

fn verify_indexed_init_map(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    start_k: i64,
    init_map: ValueId,
    br_zero: RegionId,
    g_fwd: &[ValueId],
    outer_fb: Option<ValueId>,
) -> Option<ValueId> {
    single_result(module, br_zero)
        .filter(|&r0| resolve_in_region(module, def_node, br_zero, r0, g_fwd) == init_map)
        .and_then(|_| def_of(def_node, init_map))
        .and_then(|init_nid| match node_kind(module, init_nid) {
            Some(NodeKind::Prim(PrimOp::MapMake))
                if start_k == 0 && node_ins(module, init_nid).is_empty() =>
            {
                outer_fb
            }
            Some(NodeKind::Prim(PrimOp::MapSet)) => {
                let ins = node_ins(module, init_nid);
                (ins.len() == 3)
                    .then(|| def_of(def_node, peel_load_param(module, def_node, ins[0])))
                    .flatten()
                    .filter(|&b| {
                        node_kind(module, b) == Some(NodeKind::Prim(PrimOp::MapMake))
                            && node_ins(module, b).is_empty()
                    })
                    .and_then(|_| match_int_const(module, def_node, ins[1]))
                    .and_then(|seed_k| {
                        let seed_v = peel_load_param(module, def_node, ins[2]);
                        matches!((start_k, seed_k), (1, 0) | (0, -1))
                            .then(|| outer_fb.is_none_or(|fb| fb == seed_v).then_some(seed_v))
                            .flatten()
                    })
            }
            _ => None,
        })
}

fn extract_map_get(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    not_found_sym: Option<SymId>,
    val: ValueId,
) -> Option<(ValueId, ValueId, Option<ValueId>, Option<NodeId>)> {
    let nid = def_of(def_node, val)?;
    match node_kind(module, nid) {
        Some(NodeKind::Prim(PrimOp::MapGet)) => {
            let gins = node_ins(module, nid);
            (gins.len() == 2).then(|| {
                (
                    peel_load_param(module, def_node, gins[0]),
                    peel_load_param(module, def_node, gins[1]),
                    None,
                    Some(nid),
                )
            })
        }
        Some(NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        }) => {
            let ins = node_ins(module, nid);
            let handler = module
                .else_arms(arms)
                .unwrap_or(&[])
                .iter()
                .find(|a| Some(a.atom) == not_found_sym)
                .map(|a| a.handler)
                .or(default_arm);
            single_result(module, body)
                .and_then(|r| def_of(def_node, peel_load_param(module, def_node, r)))
                .and_then(|get_nid| {
                    let gins = node_ins(module, get_nid);
                    (node_kind(module, get_nid) == Some(NodeKind::Prim(PrimOp::MapGet))
                        && gins.len() == 2)
                        .then(|| {
                            (
                                resolve_child_val(module, def_node, body, gins[0], ins, false),
                                resolve_child_val(module, def_node, body, gins[1], ins, false),
                            )
                        })
                })
                .zip(handler.and_then(|h| single_result(module, h).map(|hr| (h, hr))))
                .map(|((map_v, key_v), (h, hr))| {
                    (
                        map_v,
                        key_v,
                        Some(resolve_child_val(module, def_node, h, hr, ins, true)),
                        None,
                    )
                })
        }
        _ => None,
    }
}

fn verify_indexed_theta_body(
    module: &ZirModule,
    summary: &ModuleSummary,
    fid: FuncId,
    fn_params: &[ValueId],
    tbody: RegionId,
    spec: (i64, ValueId, usize, usize),
) -> Option<(FuncId, Vec<ArgSlot>, Option<NodeId>)> {
    let (start_k, bound_par_vid, cur_param_idx, bound_par_idx) = spec;
    module
        .regions
        .get(tbody)
        .filter(|r| r.params.len() == 2 && r.results.len() == 3)
        .and_then(|treg| {
            let (p_k, p_map) = (treg.params[0], treg.params[1]);
            is_add_one_and_le(
                module,
                &summary.def_node,
                p_k,
                treg.results[1],
                treg.results[0],
                bound_par_vid,
            )
            .then(|| def_of(&summary.def_node, treg.results[2]))
            .flatten()
            .and_then(|set_nid| {
                let sins = node_ins(module, set_nid);
                (node_kind(module, set_nid) == Some(NodeKind::Prim(PrimOp::MapSet))
                    && sins.len() == 3
                    && peel_load_param(module, &summary.def_node, sins[0]) == p_map
                    && peel_load_param(module, &summary.def_node, sins[1]) == p_k)
                    .then(|| peel_load_param(module, &summary.def_node, sins[2]))
            })
            .and_then(|rhs_v| {
                if start_k == 1 {
                    verify_indexed_step_apply(
                        module,
                        summary,
                        fid,
                        fn_params,
                        (tbody, &[], rhs_v, p_k, p_map, cur_param_idx, bound_par_idx),
                    )
                } else {
                    verify_k_eq_zero_gamma(
                        module,
                        summary,
                        fid,
                        fn_params,
                        (rhs_v, p_k, p_map, cur_param_idx, bound_par_idx),
                    )
                }
            })
        })
}

fn verify_k_eq_zero_gamma(
    module: &ZirModule,
    summary: &ModuleSummary,
    fid: FuncId,
    fn_params: &[ValueId],
    ctx: (ValueId, ValueId, ValueId, usize, usize),
) -> Option<(FuncId, Vec<ArgSlot>, Option<NodeId>)> {
    let (rhs_v, p_k, p_map, cur_param_idx, bound_par_idx) = ctx;
    def_of(&summary.def_node, rhs_v)
        .and_then(|rhs_nid| match node_kind(module, rhs_nid) {
            Some(NodeKind::Gamma { branches }) => Some((rhs_nid, branches)),
            _ => None,
        })
        .and_then(|(rhs_nid, branches)| {
            let g_ins = node_ins(module, rhs_nid);
            let brs = gamma_brs(module, branches);
            (brs.len() == 2)
                .then(|| g_ins.first().copied())
                .flatten()
                .and_then(|p| def_of(&summary.def_node, p))
                .and_then(|eq_nid| {
                    let is_eq = match node_kind(module, eq_nid) {
                        Some(NodeKind::Prim(PrimOp::Eq)) => Some(true),
                        Some(NodeKind::Prim(PrimOp::Ne)) => Some(false),
                        _ => None,
                    }?;
                    let eins = node_ins(module, eq_nid);
                    let cmp_k0 = eins.len() == 2 && {
                        let ea = peel_load_param(module, &summary.def_node, eins[0]);
                        let eb = peel_load_param(module, &summary.def_node, eins[1]);
                        (ea == p_k && match_int_const(module, &summary.def_node, eb) == Some(0))
                            || (eb == p_k
                                && match_int_const(module, &summary.def_node, ea) == Some(0))
                    };
                    let (base_br, step_br) = if is_eq {
                        (brs[1], brs[0])
                    } else {
                        (brs[0], brs[1])
                    };
                    let base_ok = cmp_k0
                        && single_result(module, base_br).is_some_and(|r0| {
                            resolve_in_region(module, &summary.def_node, base_br, r0, &g_ins[1..])
                                == fn_params[cur_param_idx]
                        });
                    base_ok
                        .then(|| single_result(module, step_br))
                        .flatten()
                        .and_then(|step_res| {
                            verify_indexed_step_apply(
                                module,
                                summary,
                                fid,
                                fn_params,
                                (
                                    step_br,
                                    &g_ins[1..],
                                    step_res,
                                    p_k,
                                    p_map,
                                    cur_param_idx,
                                    bound_par_idx,
                                ),
                            )
                        })
                })
        })
}

fn verify_indexed_step_apply(
    module: &ZirModule,
    summary: &ModuleSummary,
    fid: FuncId,
    fn_params: &[ValueId],
    ctx: (
        RegionId,
        &[ValueId],
        ValueId,
        ValueId,
        ValueId,
        usize,
        usize,
    ),
) -> Option<(FuncId, Vec<ArgSlot>, Option<NodeId>)> {
    let (rid, fwd, res_v, p_k, p_map, cur_param_idx, bound_par_idx) = ctx;
    def_of(
        &summary.def_node,
        peel_load_param(module, &summary.def_node, res_v),
    )
    .and_then(|app_nid| match node_kind(module, app_nid) {
        Some(NodeKind::Apply {
            target: ApplyTarget::Direct(step_callee),
        }) if step_callee != fid && summary.is_pure_nonrec(step_callee) => summary
            .parent_lookup_args
            .get(step_callee.index())
            .copied()
            .flatten()
            .map(|(par_slot, _)| (app_nid, step_callee, par_slot)),
        _ => None,
    })
    .and_then(|(app_nid, step_callee, par_slot)| {
        let resolved_args: Vec<ValueId> = node_ins(module, app_nid)
            .iter()
            .map(|&a| resolve_in_region(module, &summary.def_node, rid, a, fwd))
            .collect();
        resolved_args
            .iter()
            .copied()
            .find_map(|ra| {
                extract_map_get(module, &summary.def_node, summary.not_found_sym, ra).and_then(
                    |(m_v, k_v, fb_v, raw_nid)| {
                        (m_v == p_map
                            && fb_v.is_none_or(|fb| fb == fn_params[cur_param_idx])
                            && is_sub_const_one(module, &summary.def_node, k_v, p_k))
                        .then_some((ra, raw_nid))
                    },
                )
            })
            .and_then(|(prev_v, raw_nid)| {
                map_call_args_to_slots(&resolved_args, fn_params, prev_v)
                    .filter(|slots| {
                        slots.get(par_slot) == Some(&ArgSlot::OuterParam(bound_par_idx))
                    })
                    .map(|slots| (step_callee, slots, raw_nid))
            })
    })
}

fn is_add_one_and_le(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    p_k: ValueId,
    next_k_v: ValueId,
    cont_v: ValueId,
    bound_par_vid: ValueId,
) -> bool {
    def_of(def_node, next_k_v).is_some_and(|nk_nid| {
        let i = node_ins(module, nk_nid);
        node_kind(module, nk_nid) == Some(NodeKind::Prim(PrimOp::Add))
            && i.len() == 2
            && peel_load_param(module, def_node, i[0]) == p_k
            && match_int_const(module, def_node, i[1]) == Some(1)
    }) && def_of(def_node, cont_v).is_some_and(|c_nid| {
        let ci = node_ins(module, c_nid);
        node_kind(module, c_nid) == Some(NodeKind::Prim(PrimOp::Le))
            && ci.len() == 2
            && peel_load_param(module, def_node, ci[0]) == next_k_v
            && match_container_len(module, def_node, ci[1]).map(|(p, _)| p) == Some(bound_par_vid)
    })
}

fn is_sub_const_one(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    val: ValueId,
    p_k: ValueId,
) -> bool {
    def_of(def_node, val).is_some_and(|nid| {
        let ins = node_ins(module, nid);
        node_kind(module, nid) == Some(NodeKind::Prim(PrimOp::Sub))
            && ins.len() == 2
            && peel_load_param(module, def_node, ins[0]) == p_k
            && match_int_const(module, def_node, ins[1]) == Some(1)
    })
}

//! `d == 1` rolling-register lowering (`Wave O22A`) and 2D `Ring2` analyzer (`W6`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    EdgeFact, FuncId, NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueId, ValueOrigin,
    ZirModule, ZirType,
};

use super::affine_solve::ring2_clone::{collect_dead_nids, peel_point_zero};
use super::affine_wf::ring2_types::{CellExpr, Ring2Index, Ring2Plan, Row0ZeroSpec, SliceExpr};
use super::analyze::RecDpPlan;
use super::emit::{CallImpl, Em, clone_body, dummy_value, int_fact, param_map};
use super::guard::const_int_of;
use super::guard::ring2_match::{
    is_minus_one, is_plus_c, match_ge_pred, match_le_bound, prim_of, same_int_expr, strip_zero_off,
};
pub(crate) use super::lower_matrix::attach_ring_plan;
use super::{collect_tree_regs_and_aliases, resolve_alias, slice_region_for_value};
use crate::contify_scc_clone::{direct_child_regions, sanitize_fact};

pub(crate) fn lower_rolling(
    src: &ZirModule,
    em: &mut Em<'_>,
    plan: &RecDpPlan,
    (dp_r, fparams, p): (RegionId, &[ValueId], &[ValueId]),
    interner: &Interner,
) -> (ValueId, bool) {
    let lags_o = plan
        .dims
        .first()
        .and_then(|d| usize::try_from(d.max_lag).ok())
        .filter(|&l| l > 0);
    let Some((((&dim, &end), anchor), lags)) = plan
        .dims
        .first()
        .zip(p.first())
        .and_then(|x| Some((x, x.0.anchor?)))
        .zip(lags_o)
    else {
        em.fail();
        return (ValueId(0), false);
    };
    let (start, dummy) = (em.int(dp_r, anchor), em.int(dp_r, dummy_value(plan)));
    let init: Vec<ValueId> = std::iter::once(start)
        .chain(std::iter::repeat_n(dummy, lags))
        .collect();
    let facts = vec![int_fact(); lags + 1];
    let (body, ps) = em.region(RegionKind::ThetaBody, &facts);
    let (q, regs) = ([ps[0]], &ps[1..]);
    let (pm, ci) = (param_map(plan, fparams, &q), CallImpl::Registers(regs));
    let v = clone_body(src, em, plan, body, &pm, &ci);
    let next = em.add_const(body, ps[0], dim.sigma);
    let cont = em.cmp(
        body,
        [PrimOp::Ge, PrimOp::Le][usize::from(dim.sigma > 0)],
        next,
        end,
    );
    let mut res = Vec::with_capacity(lags + 2);
    res.extend([cont, next, v]);
    res.extend_from_slice(&regs[..lags - 1]);
    em.set_results(body, &res);
    let outs = em.theta(dp_r, body, &init, &facts);
    let value = outs.get(1).copied().unwrap_or(ValueId(0));
    let Some(fdef) = src.funcs.get(plan.func) else {
        em.fail();
        return (value, false);
    };
    let ring = u32::try_from(lags).unwrap_or(1);
    let ok = attach_ring_plan(em, (fdef.name, ZirType::Int), (ring, ring), None, interner);
    (value, ok)
}

pub(crate) fn analyze_ring2_plans(src: &ZirModule, special: &[bool]) -> Vec<Ring2Plan> {
    let idx = Ring2Index::build(src);
    let (mut plans, mut claimed) = (Vec::new(), FastHashSet::default());
    for (fid, fdef) in src.funcs.iter_enumerated() {
        if special.get(fid.index()).copied().unwrap_or(true) {
            continue;
        }
        let mut rstack = vec![fdef.body];
        while let Some(rid) = rstack.pop() {
            let Some(reg) = src.regions.get(rid) else {
                continue;
            };
            for &nid in &reg.nodes {
                if let Some(plan) = try_match_ring2_at(src, &idx, fid, rid, nid)
                    && plan.dead_nids.iter().all(|d| !claimed.contains(d))
                {
                    claimed.extend(plan.dead_nids.iter().copied());
                    plans.push(plan);
                } else if let Some(node) = src.nodes.get(nid) {
                    rstack.extend(direct_child_regions(src, node.kind));
                }
            }
        }
    }
    plans
}

fn unwrap_guarded_theta(
    src: &ZirModule,
    node: NodeId,
    arity: usize,
) -> Option<(RegionId, &[ValueId], &[ValueId])> {
    let (Some(NodeKind::Gamma { branches }), Some(gins)) =
        (src.nodes.get(node).map(|n| n.kind), src.node_inputs(node))
    else {
        return None;
    };
    let (&[b0, b1], true) = (src.gamma_branches(branches)?, gins.len() == arity + 1) else {
        return None;
    };
    let (bz, br) = src.regions.get(b0).zip(src.regions.get(b1))?;
    let ok_g = bz.params.len() == arity
        && bz.nodes.is_empty()
        && bz.results.as_slice() == [bz.params[0]]
        && br.params.len() == arity;
    let tnid = match br.results.as_slice() {
        &[r0] if ok_g => match src.values.get(r0).map(|d| d.origin) {
            Some(ValueOrigin::NodeOutput { node, index: 1 }) => node,
            _ => return None,
        },
        _ => return None,
    };
    let (Some(NodeKind::Theta { body }), Some(tins)) =
        (src.nodes.get(tnid).map(|n| n.kind), src.node_inputs(tnid))
    else {
        return None;
    };
    (tins.len() == arity + 1 && tins[1..] == br.params[..]).then_some((body, gins, tins))
}

fn unwrap_1d_theta(
    src: &ZirModule,
    out_v: ValueId,
    exp_lo: Option<i64>,
) -> Option<(NodeId, RegionId, i64, ValueId, ValueId)> {
    let Some(ValueOrigin::NodeOutput { node, index: 0 }) = src.values.get(out_v).map(|v| v.origin)
    else {
        return None;
    };
    let (body, gins, tins) = unwrap_guarded_theta(src, node, 1)?;
    let lo = const_int_of(src, tins[0]).filter(|&lo| exp_lo.is_none_or(|e| e == lo))?;
    Some((node, body, lo, match_ge_pred(src, gins[0], lo)?, gins[1]))
}

fn match_prefill(src: &ZirModule, arr_v: ValueId) -> Option<(NodeId, ValueId, ValueId, i64)> {
    let Some(ValueOrigin::NodeOutput { node, index: 0 }) = src.values.get(arr_v).map(|v| v.origin)
    else {
        return None;
    };
    let (tbody, gins, tins) = unwrap_guarded_theta(src, node, 1)?;
    let len_g = match_ge_pred(src, gins[0], 1).or_else(|| match_ge_pred(src, gins[0], 0))?;
    let treg = src.regions.get(tbody)?;
    let (&[tp0, tp1], &[tr0, tr1, tr2], Some((_, PrimOp::ArrayMake, mk_ins))) = (
        treg.params.as_slice(),
        treg.results.as_slice(),
        prim_of(src, gins[1]),
    ) else {
        return None;
    };
    let (Some((_, PrimOp::Lt, lt_ins)), Some((_, PrimOp::ArrayPush, ps_ins))) =
        (prim_of(src, tr0), prim_of(src, tr2))
    else {
        return None;
    };
    (const_int_of(src, tins[0]) == Some(0)
        && mk_ins.is_empty()
        && is_plus_c(src, tr1, tp0, 1)
        && lt_ins.len() == 2
        && lt_ins[0] == tr1
        && same_int_expr(src, len_g, lt_ins[1], 2)
        && ps_ins.len() == 2
        && ps_ins[0] == tp1)
        .then(|| const_int_of(src, ps_ins[1]).map(|c| (node, lt_ins[1], ps_ins[1], c)))
        .flatten()
}

fn match_1d_set_body(
    src: &ZirModule,
    tbody: RegionId,
    hi1_v: ValueId,
    aliases: &FastHashMap<ValueId, ValueId>,
) -> Option<(NodeId, ValueId, ValueId, ValueId)> {
    let reg = src.regions.get(tbody)?;
    let (&[rp0, rp1], &[rr0, rr1, rr2]) = (reg.params.as_slice(), reg.results.as_slice()) else {
        return None;
    };
    let Some((set_nid, PrimOp::ArraySet, &[s0, s1, s2])) = prim_of(src, rr2) else {
        return None;
    };
    (is_plus_c(src, rr1, rp0, 1)
        && match_le_bound(src, rr0, rr1).is_some_and(|h| same_int_expr(src, h, hi1_v, 2))
        && s0 == rp1
        && strip_zero_off(src, aliases, s1) == rp0)
        .then_some((set_nid, rp0, rp1, s2))
}

fn try_match_ring2_at(
    src: &ZirModule,
    idx: &Ring2Index,
    func: FuncId,
    reg_id: RegionId,
    entry_nid: NodeId,
) -> Option<Ring2Plan> {
    let (obody, gins, tins) = unwrap_guarded_theta(src, entry_nid, 2)?;
    let (Some(&[final_row]), Some(hi0_v), Some((&[p_i, p_prev, p_cur], &[or0, or1, or2, or3]))) = (
        src.node_outputs(entry_nid),
        match_ge_pred(src, gins[0], 1),
        src.regions
            .get(obody)
            .map(|r| (r.params.as_slice(), r.results.as_slice())),
    ) else {
        return None;
    };
    let (row_fact, hi0_bound) = (
        sanitize_fact(src.edge_fact(final_row)),
        match_le_bound(src, or0, or1)?,
    );
    let (_, ibody, _, hi1_v, cur_pre) = unwrap_1d_theta(src, or2, Some(1))?;
    let Some((_, PrimOp::ArraySet, &[c0_arr, c0_idx, c0_val])) = prim_of(src, cur_pre) else {
        return None;
    };
    let entry_pos = idx.node_pos[entry_nid.index()];
    let priv1 = |v: ValueId| idx.base.use_counts[v.index()] == 1 && !idx.in_results[v.index()];
    let ok = const_int_of(src, tins[0]) == Some(1)
        && matches!(&row_fact.ty, ZirType::Array(inner) if matches!(inner.as_ref(), ZirType::Int))
        && !idx.in_results[final_row.index()]
        && !idx.users[final_row.index()].is_empty()
        && priv1(gins[1])
        && priv1(gins[2])
        && same_int_expr(src, hi0_v, hi0_bound, 2)
        && or3 == p_prev
        && is_plus_c(src, or1, p_i, 1)
        && idx.base.use_counts[p_cur.index()] == 1
        && idx.dominates(src, hi0_v, reg_id, entry_pos)
        && idx.dominates(src, hi1_v, reg_id, entry_pos)
        && c0_arr == p_cur
        && const_int_of(src, c0_idx) == Some(0);
    if !ok {
        return None;
    }
    let post_gets = collect_corner_gets(src, &idx.users[final_row.index()], final_row, hi1_v)?;
    finish_ring2(
        src,
        idx,
        (func, reg_id, entry_nid, obody, ibody),
        (gins[1], gins[2], hi0_v, hi1_v, c0_val),
        row_fact,
        post_gets,
    )
}

fn finish_ring2(
    src: &ZirModule,
    idx: &Ring2Index,
    (func, reg_id, entry_nid, obody, ibody): (FuncId, RegionId, NodeId, RegionId, RegionId),
    (row0_v, scratch_v, hi0_v, hi1_v, c0_res): (ValueId, ValueId, ValueId, ValueId, ValueId),
    row_fact: EdgeFact,
    post_gets: Vec<(RegionId, NodeId, ValueId, EdgeFact)>,
) -> Option<Ring2Plan> {
    let oreg = src.regions.get(obody)?;
    let mut ext_vals = vec![hi0_v, hi1_v];
    let c0_nodes = slice_region_for_value(
        src,
        obody,
        &[c0_res],
        &[oreg.params[0]].into_iter().collect(),
        &[oreg.params[1], oreg.params[2], oreg.results[2]],
        &mut ext_vals,
    )?;
    let c0_step = SliceExpr {
        param: oreg.params[0],
        nodes: c0_nodes,
        result: c0_res,
    };
    let cell = match_cell_body(src, idx, obody, ibody, hi1_v, &mut ext_vals)?;
    let (scratch_nid, _, _, dummy_val) =
        match_prefill(src, scratch_v).filter(|&(n, st, _, _)| {
            is_plus_c(src, st, hi1_v, 1) && src.nodes.get(n).is_some_and(|x| x.region == reg_id)
        })?;
    let mut chain_nids = vec![entry_nid, scratch_nid];
    let (r0_zero, r0_step) = match_row0_chain(
        src,
        idx,
        reg_id,
        row0_v,
        hi1_v,
        &mut chain_nids,
        &mut ext_vals,
    )?;
    let entry_pos = idx.node_pos[entry_nid.index()];
    ext_vals
        .iter()
        .all(|&ev| idx.dominates(src, ev, reg_id, entry_pos))
        .then_some(())?;
    let dead_nids = collect_dead_nids(src, idx, reg_id, entry_pos, &chain_nids, &ext_vals);
    let (ef, ifact, jfact) = (
        sanitize_fact(src.edge_fact(cell.result)),
        sanitize_fact(src.edge_fact(cell.params.0)),
        sanitize_fact(src.edge_fact(cell.params.1)),
    );
    Some(Ring2Plan {
        func,
        reg_id,
        entry_nid,
        span: src.node_span(entry_nid).unwrap_or(Span::synthetic()),
        bounds: (hi0_v, hi1_v),
        facts: (row_fact, ef, ifact, jfact),
        dummy_val,
        r0_zero,
        steps: (r0_step, c0_step),
        cell,
        post_gets,
        dead_nids,
    })
}

fn match_row0_chain(
    src: &ZirModule,
    idx: &Ring2Index,
    reg_id: RegionId,
    row0_v: ValueId,
    hi1_v: ValueId,
    chain_nids: &mut Vec<NodeId>,
    ext_vals: &mut Vec<ValueId>,
) -> Option<(Row0ZeroSpec, SliceExpr)> {
    let (cur_v, mut outer_p0) = peel_point_zero(src, idx, reg_id, row0_v, chain_nids)?;
    let (fill_nid, r0_tbody, lo_k, r0_hi, base0) = unwrap_1d_theta(src, cur_v, None)?;
    if (lo_k != 0 && lo_k != 1)
        || !same_int_expr(src, r0_hi, hi1_v, 2)
        || src.nodes.get(fill_nid)?.region != reg_id
        || idx.base.use_counts[base0.index()] != 1
        || idx.in_results[base0.index()]
    {
        return None;
    }
    chain_nids.push(fill_nid);
    let (base_v, inner_p0) = peel_point_zero(src, idx, reg_id, base0, chain_nids)?;
    if lo_k == 1 && outer_p0.is_none() {
        outer_p0 = inner_p0;
    }
    let (pre_nid, _, dummy_v, _) = match_prefill(src, base_v).filter(|&(n, st, _, _)| {
        is_plus_c(src, st, hi1_v, 1) && src.nodes.get(n).is_some_and(|x| x.region == reg_id)
    })?;
    chain_nids.push(pre_nid);
    let (_, p_k, p_arr, rhs) = match_1d_set_body(src, r0_tbody, hi1_v, &FastHashMap::default())
        .filter(|&(_, _, a, _)| idx.base.use_counts[a.index()] == 1)?;
    let nodes = slice_region_for_value(
        src,
        r0_tbody,
        &[rhs],
        &[p_k].into_iter().collect(),
        &[p_arr],
        ext_vals,
    )?;
    let r0_zero = if let Some(v0) = outer_p0.or_else(|| (lo_k != 0).then_some(dummy_v)) {
        ext_vals.push(v0);
        Row0ZeroSpec::OuterVal(v0)
    } else {
        Row0ZeroSpec::EvalStepAtZero
    };
    Some((
        r0_zero,
        SliceExpr {
            param: p_k,
            nodes,
            result: rhs,
        },
    ))
}

fn match_cell_body(
    src: &ZirModule,
    idx: &Ring2Index,
    obody: RegionId,
    ibody: RegionId,
    hi1_v: ValueId,
    ext_vals: &mut Vec<ValueId>,
) -> Option<CellExpr> {
    let oreg = src.regions.get(obody)?;
    let (mut ibody_regs, mut aliases) = (FastHashSet::default(), FastHashMap::default());
    collect_tree_regs_and_aliases(src, ibody, true, &mut ibody_regs, &mut aliases);
    let (set_nid, p_j, p_cur_in, rhs) = match_1d_set_body(src, ibody, hi1_v, &aliases)?;
    let (p_i, p_prev, p_cur) = (oreg.params[0], oreg.params[1], oreg.params[2]);
    let gets = collect_stencil_gets(
        src,
        idx,
        (p_prev, p_cur_in, p_j, set_nid),
        &ibody_regs,
        &aliases,
    )?;
    let mut stop_ij: FastHashSet<ValueId> = [p_i, p_j, p_prev, p_cur_in].into_iter().collect();
    stop_ij.extend(gets.iter().flatten().map(|&(_, gv)| gv));
    let mut ib_ext = Vec::new();
    let ibody_nodes = slice_region_for_value(src, ibody, &[rhs], &stop_ij, &[p_cur], &mut ib_ext)?;
    let mut ob_roots = Vec::new();
    for v in ib_ext {
        if src.values.get(v).is_some_and(|d| d.region == obody) {
            ob_roots.push(v);
        } else {
            ext_vals.push(v);
        }
    }
    let forbid = [p_prev, p_cur, oreg.results[2]];
    let mut nodes = slice_region_for_value(
        src,
        obody,
        &ob_roots,
        &[p_i].into_iter().collect(),
        &forbid,
        ext_vals,
    )?;
    nodes.extend(ibody_nodes);
    Some(CellExpr {
        params: (p_i, p_j, p_prev, p_cur_in),
        nodes,
        gets,
        result: rhs,
    })
}

fn collect_stencil_gets(
    src: &ZirModule,
    idx: &Ring2Index,
    (p_prev, p_cur_in, p_j, set_nid): (ValueId, ValueId, ValueId, NodeId),
    ibody_regs: &FastHashSet<RegionId>,
    aliases: &FastHashMap<ValueId, ValueId>,
) -> Option<[Vec<(NodeId, ValueId)>; 3]> {
    let (mut gets, mut seen) = ([Vec::new(), Vec::new(), Vec::new()], FastHashSet::default());
    for (carrier, is_prev) in [(p_prev, true), (p_cur_in, false)] {
        for &(ur, unid) in &idx.users[carrier.index()] {
            if !is_prev && unid == set_nid {
                continue;
            }
            let (Some(&[g0, g1]), Some(&[go0])) = (src.node_inputs(unid), src.node_outputs(unid))
            else {
                return None;
            };
            if !ibody_regs.contains(&ur)
                || !matches!(
                    src.nodes.get(unid).map(|n| n.kind),
                    Some(NodeKind::Prim(PrimOp::ArrayGet))
                )
                || !seen.insert(unid)
                || resolve_alias(aliases, g0) != carrier
            {
                return None;
            }
            let k_v = strip_zero_off(src, aliases, g1);
            let slot = match (is_prev, k_v == p_j, is_minus_one(src, aliases, k_v, p_j)) {
                (true, true, _) => 0,
                (false, _, true) => 1,
                (true, false, true) => 2,
                _ => return None,
            };
            gets[slot].push((unid, go0));
        }
    }
    Some(gets)
}

fn collect_corner_gets(
    src: &ZirModule,
    users: &[(RegionId, NodeId)],
    final_row: ValueId,
    hi1_v: ValueId,
) -> Option<Vec<(RegionId, NodeId, ValueId, EdgeFact)>> {
    users
        .iter()
        .map(|&(gr, gnid)| {
            let (Some(&[g0, g1]), Some(&[go0])) = (src.node_inputs(gnid), src.node_outputs(gnid))
            else {
                return None;
            };
            (matches!(
                src.nodes.get(gnid).map(|n| n.kind),
                Some(NodeKind::Prim(PrimOp::ArrayGet))
            ) && g0 == final_row
                && same_int_expr(src, g1, hi1_v, 2))
            .then(|| (gr, gnid, go0, sanitize_fact(src.edge_fact(go0))))
        })
        .collect()
}

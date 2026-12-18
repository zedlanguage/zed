//! Bounded-trip-count and invariant-recurrence `Theta` accumulator refinement
//! helpers for [`crate::theta_iv_refine`] (`O(V + E)`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_zir::{NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};

use crate::theta_iv_eval::{
    b_at, extract_asc_step, extract_asc_step_aliased, extract_desc_step, find_dir_bound, fits_i64,
    is_pure_int, norm_lt_cmp, peel_load_param, resolve_barrier_slot, update_bound, walk_guard_cmps,
};

const MAX_IV_STEP: i128 = 1_000_000;
const MAX_EXPR_DEPTH: usize = 8;

fn val_node_ki(m: &ZirModule, v: ValueId) -> Option<(NodeKind, &[ValueId], u32)> {
    let ValueOrigin::NodeOutput { node, index } = m.values.get(v).map(|d| d.origin)? else {
        return None;
    };
    Some((
        m.nodes.get(node)?.kind,
        m.node_inputs(node).unwrap_or(&[]),
        index,
    ))
}

pub(crate) fn tighten_half_at(
    m: &ZirModule,
    vid: ValueId,
    bounds: &mut [Option<(i128, i128)>],
    halves: &mut [(Option<i128>, Option<i128>)],
    (lo, hi): (Option<i128>, Option<i128>),
) {
    let i = vid.index();
    if i >= bounds.len() || !is_pure_int(m, vid) {
        return;
    }
    let (cl, ch) = halves[i];
    let nl = lo.map_or(cl, |l| Some(cl.map_or(l, |c| c.max(l))));
    let nh = hi.map_or(ch, |h| Some(ch.map_or(h, |c| c.min(h))));
    halves[i] = (nl, nh);
    if let (Some(l), Some(h)) = (nl, nh)
        && fits_i64(l, h)
    {
        let _ = update_bound(bounds, vid, (l, h));
    }
}

pub(crate) fn collect_guard_narrowings(
    m: &ZirModule,
    sel: ValueId,
    want_true: bool,
    halves: &[(Option<i128>, Option<i128>)],
) -> Vec<(ValueId, Option<i128>, Option<i128>)> {
    let mut ns = Vec::new();
    walk_guard_cmps(m, sel, !want_true, &mut |op, a, b, neg| {
        let Some((lhs, rhs, strict)) = norm_lt_cmp(op, a, b, neg) else {
            return;
        };
        let adj = i128::from(strict);
        if let Some(nh) = halves.get(rhs.index()).and_then(|h| h.1?.checked_sub(adj)) {
            ns.push((peel_load_param(m, lhs), None, Some(nh)));
        }
        if let Some(nl) = halves.get(lhs.index()).and_then(|l| l.0?.checked_add(adj)) {
            ns.push((peel_load_param(m, rhs), Some(nl), None));
        }
    });
    ns
}

/// Computes sound `(min_trips, max_trips)` bounds on the iteration count of a `Theta` loop.
#[must_use]
pub(crate) fn theta_trip_bounds(
    m: &ZirModule,
    ins: &[ValueId],
    body: RegionId,
    cont_cond: Option<ValueId>,
    bounds: &[Option<(i128, i128)>],
    halves: &[(Option<i128>, Option<i128>)],
) -> Option<(i128, i128)> {
    let (cond, breg) = (cont_cond?, m.regions.get(body)?);
    let (mut best_max, mut best_min) = (None::<i128>, 1i128);
    let mut acc_max = |t: i128| best_max = Some(best_max.map_or(t, |cur| cur.min(t)));
    for (slot, &pv) in breg.params.iter().enumerate() {
        let (Some(&iv), Some(&nv)) = (ins.get(slot), breg.results.get(slot + 1)) else {
            continue;
        };
        let Some((ilo, ihi)) = b_at(bounds, iv) else {
            continue;
        };
        if let Some((slo, shi)) = extract_asc_step(m, pv, nv, bounds)
            && (1..=MAX_IV_STEP).contains(&slo)
            && shi <= MAX_IV_STEP
            && let Some(hi) = find_dir_bound(m, (cond, true, shi), (pv, None, nv), bounds, halves)
            && let Some(t) = (hi.saturating_sub(ilo).max(0) / slo).checked_add(1)
        {
            acc_max(t);
            if (slo, shi) == (1, 1)
                && let Some(mt) = exact_unit_min_trips(m, cond, nv, ihi, bounds)
            {
                best_min = best_min.max(mt);
            }
            continue;
        }
        if let Some((crv, al)) = resolve_barrier_slot(m, cond, pv, nv)
            && let Some((slo, shi)) = extract_asc_step_aliased(m, (pv, al), crv, bounds)
            && (1..=MAX_IV_STEP).contains(&slo)
            && shi <= MAX_IV_STEP
            && let Some(hi) = find_dir_bound(m, (cond, true, shi), (pv, al, crv), bounds, halves)
        {
            let chi = hi.saturating_sub(shi);
            let act = if chi < ilo {
                Some(0)
            } else {
                ((chi - ilo) / slo).checked_add(1)
            };
            if let Some(t) = act.and_then(|a| a.checked_add(1)) {
                acc_max(t);
            }
            continue;
        }
        if let Some((slo, shi)) = extract_desc_step(m, pv, nv, bounds)
            && (1..=MAX_IV_STEP).contains(&slo)
            && shi <= MAX_IV_STEP
            && let Some(lo) = find_dir_bound(m, (cond, false, shi), (pv, None, nv), bounds, halves)
            && let Some(t) = (ihi.saturating_sub(lo).max(0) / slo).checked_add(1)
        {
            acc_max(t);
        }
    }
    best_max.map(|mx| (best_min.min(mx), mx))
}

fn exact_unit_min_trips(
    m: &ZirModule,
    cond: ValueId,
    nv: ValueId,
    ihi: i128,
    bounds: &[Option<(i128, i128)>],
) -> Option<i128> {
    let (NodeKind::Prim(op @ (PrimOp::Lt | PrimOp::Le)), [a, b], _) =
        val_node_ki(m, peel_load_param(m, cond))?
    else {
        return None;
    };
    (peel_load_param(m, *a) == peel_load_param(m, nv))
        .then(|| {
            let lim = b_at(bounds, *b)?
                .0
                .checked_sub(i128::from(op == PrimOp::Lt))?;
            (lim >= ihi).then(|| lim.checked_sub(ihi)?.checked_add(1))?
        })
        .flatten()
}

/// Refines pure `Int` accumulator slots in a `Theta` via 1-step invariants or `max_trips`.
pub(crate) fn refine_theta_accumulators(
    m: &ZirModule,
    (body, cont_cond, max_trips): (RegionId, Option<ValueId>, Option<i128>),
    (ins, outs): (&[ValueId], &[ValueId]),
    bounds: &mut [Option<(i128, i128)>],
    ivs_refined: &mut usize,
) -> bool {
    let Some(breg) = m.regions.get(body) else {
        return false;
    };
    let mut changed = false;
    for (slot, &pv) in breg.params.iter().enumerate() {
        let (Some(&iv), Some(&nv)) = (ins.get(slot), breg.results.get(slot + 1)) else {
            continue;
        };
        let Some((ilo, ihi)) = (is_pure_int(m, pv) && peel_load_param(m, nv) != pv)
            .then(|| b_at(bounds, iv).filter(|&(l, h)| fits_i64(l, h)))
            .flatten()
        else {
            continue;
        };
        let inv = b_at(bounds, pv)
            .is_none()
            .then(|| b_at(bounds, nv).map(|(nl, nh)| (ilo.min(nl), ihi.max(nh))))
            .flatten();
        let trip = max_trips.and_then(|mt| {
            let bar = cont_cond
                .and_then(|c| resolve_barrier_slot(m, c, pv, nv))
                .is_some();
            let eff = mt.saturating_sub(i128::from(bar));
            additive_acc_bounds(m, pv, nv, (ilo, ihi), eff, bounds)
                .or_else(|| min_clamped_acc_bounds(m, pv, nv, (ilo, ihi), eff, bounds))
        });
        let Some((alo, ahi)) = inv.or(trip).filter(|&(l, h)| fits_i64(l, h)) else {
            continue;
        };
        if update_bound(bounds, pv, (alo, ahi)) {
            *ivs_refined += 1;
            changed = true;
        }
        changed |= update_bound(bounds, nv, (alo, ahi));
        changed |= outs
            .get(slot)
            .is_some_and(|&ov| update_bound(bounds, ov, (alo, ahi)));
    }
    changed
}

fn additive_acc_bounds(
    m: &ZirModule,
    pv: ValueId,
    nv: ValueId,
    (ilo, ihi): (i128, i128),
    mt: i128,
    bounds: &[Option<(i128, i128)>],
) -> Option<(i128, i128)> {
    let (dlo, dhi) = extract_additive_delta(m, pv, nv, None, bounds, 0)?;
    ilo.checked_add(mt.checked_mul(dlo.min(0))?)
        .zip(ihi.checked_add(mt.checked_mul(dhi.max(0))?))
}

fn extract_additive_delta(
    m: &ZirModule,
    pv: ValueId,
    vid: ValueId,
    alias: Option<ValueId>,
    bounds: &[Option<(i128, i128)>],
    d: usize,
) -> Option<(i128, i128)> {
    let (vp, pp, ap) = (
        peel_load_param(m, vid),
        peel_load_param(m, pv),
        alias.map(|a| peel_load_param(m, a)),
    );
    if vp == pp || Some(vp) == ap {
        return Some((0, 0));
    }
    let (kind, ins, index) = (d < MAX_EXPR_DEPTH).then(|| val_node_ki(m, vp)).flatten()?;
    match (kind, ins) {
        (NodeKind::Prim(PrimOp::Add), [a, b]) => {
            if let Some((blo, bhi)) = b_at(bounds, *b)
                && let Some((alo, ahi)) = extract_additive_delta(m, pv, *a, alias, bounds, d + 1)
            {
                return alo.checked_add(blo).zip(ahi.checked_add(bhi));
            }
            let (alo, ahi) = b_at(bounds, *a)?;
            let (blo, bhi) = extract_additive_delta(m, pv, *b, alias, bounds, d + 1)?;
            alo.checked_add(blo).zip(ahi.checked_add(bhi))
        }
        (NodeKind::Prim(PrimOp::Sub), [a, b]) => {
            let (blo, bhi) = b_at(bounds, *b)?;
            let (alo, ahi) = extract_additive_delta(m, pv, *a, alias, bounds, d + 1)?;
            alo.checked_sub(bhi).zip(ahi.checked_sub(blo))
        }
        (NodeKind::Gamma { branches }, _) => {
            let brs = m.gamma_branches(branches).filter(|s| !s.is_empty())?;
            let fwd = ins.get(1..).unwrap_or(&[]);
            brs.iter()
                .try_fold(None::<(i128, i128)>, |acc, &br| {
                    let reg = m.regions.get(br)?;
                    let rv = *reg.results.get(index as usize)?;
                    let bal = fwd
                        .iter()
                        .position(|&f| {
                            let fp = peel_load_param(m, f);
                            fp == pp || Some(fp) == ap
                        })
                        .and_then(|pos| reg.params.get(pos).copied())
                        .or(alias);
                    let (d0, d1) = extract_additive_delta(m, pv, rv, bal, bounds, d + 1)?;
                    Some(Some(acc.map_or((d0, d1), |(l, h)| (l.min(d0), h.max(d1)))))
                })
                .flatten()
        }
        _ => None,
    }
}

fn min_clamped_acc_bounds(
    m: &ZirModule,
    pv: ValueId,
    nv: ValueId,
    (ilo, ihi): (i128, i128),
    mt: i128,
    bounds: &[Option<(i128, i128)>],
) -> Option<(i128, i128)> {
    let step_hi = (ilo >= 0).then(|| upper_delta_from_slot(m, nv, pv, bounds, 0))??;
    (step_hi >= 0 && is_nonneg_assuming_slot(m, nv, pv, bounds, 0))
        .then(|| Some((0, ihi.checked_add(mt.checked_mul(step_hi)?)?)))
        .flatten()
}

fn upper_delta_from_slot(
    m: &ZirModule,
    vid: ValueId,
    pv: ValueId,
    bounds: &[Option<(i128, i128)>],
    d: usize,
) -> Option<i128> {
    let vp = peel_load_param(m, vid);
    if vp == peel_load_param(m, pv) {
        return Some(0);
    }
    let (kind, ins, _) = (d < MAX_EXPR_DEPTH).then(|| val_node_ki(m, vp)).flatten()?;
    if let Some((a, b)) = match_gamma_min(m, kind, ins) {
        return match (
            upper_delta_from_slot(m, a, pv, bounds, d + 1),
            upper_delta_from_slot(m, b, pv, bounds, d + 1),
        ) {
            (Some(x), Some(y)) => Some(x.min(y)),
            (x, y) => x.or(y),
        };
    }
    let (NodeKind::Prim(PrimOp::Add), [a, b]) = (kind, ins) else {
        return None;
    };
    if let Some((_, bhi)) = b_at(bounds, *b)
        && let Some(da) = upper_delta_from_slot(m, *a, pv, bounds, d + 1)
    {
        return da.checked_add(bhi);
    }
    b_at(bounds, *a)?
        .1
        .checked_add(upper_delta_from_slot(m, *b, pv, bounds, d + 1)?)
}

fn is_nonneg_assuming_slot(
    m: &ZirModule,
    vid: ValueId,
    pv: ValueId,
    bounds: &[Option<(i128, i128)>],
    d: usize,
) -> bool {
    let vp = peel_load_param(m, vid);
    if vp == peel_load_param(m, pv) || b_at(bounds, vp).is_some_and(|(lo, _)| lo >= 0) {
        return true;
    }
    let Some((kind, ins, _)) = (d < MAX_EXPR_DEPTH).then(|| val_node_ki(m, vp)).flatten() else {
        return false;
    };
    if let Some((a, b)) = match_gamma_min(m, kind, ins) {
        return is_nonneg_assuming_slot(m, a, pv, bounds, d + 1)
            && is_nonneg_assuming_slot(m, b, pv, bounds, d + 1);
    }
    matches!(
        (kind, ins),
        (NodeKind::Prim(PrimOp::Add), [a, b])
            if is_nonneg_assuming_slot(m, *a, pv, bounds, d + 1)
                && is_nonneg_assuming_slot(m, *b, pv, bounds, d + 1)
    )
}

pub(crate) fn join_branch_outputs(
    m: &ZirModule,
    brs: &[RegionId],
    outs: &[ValueId],
    bounds: &mut [Option<(i128, i128)>],
) -> bool {
    let mut changed = false;
    for (i, &out) in outs
        .iter()
        .enumerate()
        .filter(|_| !brs.is_empty())
        .filter(|(_, o)| is_pure_int(m, **o))
    {
        let joined = brs.iter().try_fold(None::<(i128, i128)>, |acc, &br| {
            let (lo, hi) = b_at(bounds, *m.regions.get(br)?.results.get(i)?)?;
            Some(Some(acc.map_or((lo, hi), |(a, b)| (a.min(lo), b.max(hi)))))
        });
        if let Some(Some(iv)) = joined {
            changed |= update_bound(bounds, out, iv);
        }
    }
    changed
}

pub(crate) fn refine_min_gamma_output(
    m: &ZirModule,
    kind: NodeKind,
    ins: &[ValueId],
    outs: &[ValueId],
    bounds: &mut [Option<(i128, i128)>],
) -> bool {
    let [out] = outs else { return false };
    is_pure_int(m, *out)
        && match_gamma_min(m, kind, ins)
            .and_then(|(a, b)| b_at(bounds, a).zip(b_at(bounds, b)))
            .is_some_and(|((a0, a1), (b0, b1))| {
                update_bound(bounds, *out, (a0.min(b0), a1.min(b1)))
            })
}

fn match_gamma_min(m: &ZirModule, kind: NodeKind, ins: &[ValueId]) -> Option<(ValueId, ValueId)> {
    let NodeKind::Gamma { branches } = kind else {
        return None;
    };
    let ([fr, tr], Some((&sel, fwd))) = (m.gamma_branches(branches)?, ins.split_first()) else {
        return None;
    };
    let (fv, tv) = resolve_br_outer(m, *fr, fwd).zip(resolve_br_outer(m, *tr, fwd))?;
    let (NodeKind::Prim(op), [lhs, rhs], _) = val_node_ki(m, sel)? else {
        return None;
    };
    let ok = (matches!(op, PrimOp::Lt | PrimOp::Le)
        && same_expr(m, *lhs, tv, 0)
        && same_expr(m, *rhs, fv, 0))
        || (matches!(op, PrimOp::Gt | PrimOp::Ge)
            && same_expr(m, *lhs, fv, 0)
            && same_expr(m, *rhs, tv, 0));
    ok.then_some((tv, fv))
}

fn same_expr(m: &ZirModule, a: ValueId, b: ValueId, d: usize) -> bool {
    a == b || (d < 4 && same_expr_opt(m, a, b, d).unwrap_or(false))
}

fn same_expr_opt(m: &ZirModule, a: ValueId, b: ValueId, d: usize) -> Option<bool> {
    let ((ka, xa, ia), (kb, xb, ib)) = val_node_ki(m, a).zip(val_node_ki(m, b))?;
    if ia != ib {
        return Some(false);
    }
    match (ka, kb) {
        (NodeKind::Const(ca), NodeKind::Const(cb)) => Some(m.const_val(ca) == m.const_val(cb)),
        (NodeKind::Prim(pa), NodeKind::Prim(pb)) if pa == pb => Some(
            xa.len() == xb.len() && xa.iter().zip(xb).all(|(&x, &y)| same_expr(m, x, y, d + 1)),
        ),
        (NodeKind::Gamma { branches: ba }, NodeKind::Gamma { branches: bb }) => {
            let (bra, brb) = (m.gamma_branches(ba)?, m.gamma_branches(bb)?);
            Some(
                !xa.is_empty()
                    && !xb.is_empty()
                    && bra.len() == brb.len()
                    && same_expr(m, xa[0], xb[0], d + 1)
                    && bra.iter().zip(brb).all(|(&ra, &rb)| {
                        resolve_br_outer(m, ra, &xa[1..])
                            .zip(resolve_br_outer(m, rb, &xb[1..]))
                            .is_some_and(|(va, vb)| same_expr(m, va, vb, d + 1))
                    }),
            )
        }
        _ => Some(false),
    }
}

fn resolve_br_outer(m: &ZirModule, br: RegionId, fwd: &[ValueId]) -> Option<ValueId> {
    let reg = m.regions.get(br)?;
    let rv = peel_load_param(m, *reg.results.first()?);
    if let Some(ValueOrigin::RegionParam { region, index }) = m.values.get(rv).map(|v| v.origin)
        && region == br
    {
        return fwd.get(index as usize).copied();
    }
    (reg.nodes.is_empty() && m.values.get(rv).is_some_and(|v| v.region != br)).then_some(rv)
}

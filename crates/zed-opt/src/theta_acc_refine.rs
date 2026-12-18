//! Bounded-trip-count `Theta` accumulator and local-array-element interval
//! refinement helpers for [`crate::theta_iv_refine`] (`O(V + E)`).
//!
//! Strictly sound, iterative, and `#![forbid(unsafe_code)]`.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_zir::{NodeKind, PrimOp, Purity, RegionId, ValueId, ValueOrigin, ZirModule, ZirType};

use crate::theta_iv_eval::{extract_asc_step, find_upper_bound, fits_i64, update_bound};

/// Sound runtime upper bound for any in-memory collection length on 64-bit targets.
pub(crate) const MAX_RUNTIME_COLL_LEN: i128 = 1i128 << 60;

const MAX_IV_STEP: i128 = 1_000_000;
const MAX_EXPR_DEPTH: usize = 8;

/// Evaluates `PrimOp` bounds not covered by `theta_iv_eval::eval_prim_interval`
/// (non-negative collection length queries).
#[must_use]
pub(crate) fn eval_extra_prim_interval(
    op: PrimOp,
    _inputs: &[ValueId],
    _bounds: &[Option<(i128, i128)>],
) -> Option<(i128, i128)> {
    use PrimOp as P;
    matches!(
        op,
        P::ArrayLen | P::BytesLen | P::StrLen | P::StrByteLen | P::MapLen | P::SetLen | P::RangeLen
    )
    .then_some((0, MAX_RUNTIME_COLL_LEN))
}

/// Computes a sound upper bound on the trip count of a `Theta` loop from any
/// ascending induction variable whose step is `>= 1` and whose continuation
/// condition provides a finite upper bound.
#[must_use]
pub(crate) fn theta_max_trips(
    module: &ZirModule,
    inputs: &[ValueId],
    body: RegionId,
    cont_cond: Option<ValueId>,
    bounds: &[Option<(i128, i128)>],
) -> Option<i128> {
    let cond = cont_cond?;
    let breg = module.regions.get(body)?;
    let mut best: Option<i128> = None;
    for (slot, &pvid) in breg.params.iter().enumerate() {
        let (Some(&init_v), Some(&next_v)) = (inputs.get(slot), breg.results.get(slot + 1)) else {
            continue;
        };
        let Some((ilo, _)) = bounds[init_v.index()] else {
            continue;
        };
        let Some((slo, shi)) = extract_asc_step(module, pvid, next_v, bounds) else {
            continue;
        };
        if slo < 1 || shi > MAX_IV_STEP {
            continue;
        }
        let Some(hi_bound) = find_upper_bound(module, cond, pvid, next_v, shi, bounds) else {
            continue;
        };
        let span = hi_bound.saturating_sub(ilo).max(0);
        if let Some(trips) = (span / slo).checked_add(1) {
            best = Some(best.map_or(trips, |cur| cur.min(trips)));
        }
    }
    best
}

/// Refines non-IV pure `Int` accumulator slots in a `Theta` with a proven
/// finite trip-count bound `max_trips`.
pub(crate) fn refine_theta_accumulators(
    module: &ZirModule,
    inputs: &[ValueId],
    outputs: &[ValueId],
    body: RegionId,
    max_trips: i128,
    bounds: &mut [Option<(i128, i128)>],
    ivs_refined: &mut usize,
) -> bool {
    let mut changed = false;
    for (slot, &pvid) in module
        .regions
        .get(body)
        .map_or(&[][..], |r| &r.params)
        .iter()
        .enumerate()
    {
        let Some((&init_v, &next_v)) = is_pure_int(module, pvid)
            .then(|| {
                inputs
                    .get(slot)
                    .zip(module.regions.get(body)?.results.get(slot + 1))
            })
            .flatten()
        else {
            continue;
        };
        let Some((ilo, ihi)) = (next_v != pvid)
            .then(|| bounds[init_v.index()].filter(|&(lo, hi)| fits_i64(lo, hi)))
            .flatten()
        else {
            continue;
        };
        let cand = additive_acc_bounds(module, pvid, next_v, (ilo, ihi), max_trips, bounds)
            .or_else(|| {
                min_clamped_acc_bounds(module, pvid, next_v, (ilo, ihi), max_trips, bounds)
            });
        let Some((acc_lo, acc_hi)) = cand else {
            continue;
        };
        if !fits_i64(acc_lo, acc_hi) {
            continue;
        }
        if update_bound(bounds, pvid, (acc_lo, acc_hi)) {
            *ivs_refined += 1;
            changed = true;
        }
        changed |= update_bound(bounds, next_v, (acc_lo, acc_hi));
        changed |= outputs
            .get(slot)
            .is_some_and(|&out_v| update_bound(bounds, out_v, (acc_lo, acc_hi)));
    }
    changed
}

fn additive_acc_bounds(
    module: &ZirModule,
    pvid: ValueId,
    next_v: ValueId,
    (ilo, ihi): (i128, i128),
    max_trips: i128,
    bounds: &[Option<(i128, i128)>],
) -> Option<(i128, i128)> {
    let (dlo, dhi) = extract_additive_delta(module, pvid, next_v, bounds)?;
    let lo_delta = max_trips.checked_mul(dlo.min(0))?;
    let hi_delta = max_trips.checked_mul(dhi.max(0))?;
    let acc_lo = ilo.checked_add(lo_delta)?;
    let acc_hi = ihi.checked_add(hi_delta)?;
    Some((acc_lo, acc_hi))
}

fn extract_additive_delta(
    module: &ZirModule,
    pvid: ValueId,
    next_v: ValueId,
    bounds: &[Option<(i128, i128)>],
) -> Option<(i128, i128)> {
    let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(next_v).map(|v| v.origin)
    else {
        return None;
    };
    let (Some(kind), [a, b]) = (
        module.nodes.get(node).map(|n| n.kind),
        module.node_inputs(node).unwrap_or(&[]),
    ) else {
        return None;
    };
    match kind {
        NodeKind::Prim(PrimOp::Add) => {
            if *a == pvid {
                bounds[b.index()]
            } else if *b == pvid {
                bounds[a.index()]
            } else {
                None
            }
        }
        NodeKind::Prim(PrimOp::Sub) if *a == pvid => {
            let (blo, bhi) = bounds[b.index()]?;
            bhi.checked_neg().zip(blo.checked_neg())
        }
        _ => None,
    }
}

fn min_clamped_acc_bounds(
    module: &ZirModule,
    pvid: ValueId,
    next_v: ValueId,
    (ilo, ihi): (i128, i128),
    max_trips: i128,
    bounds: &[Option<(i128, i128)>],
) -> Option<(i128, i128)> {
    if ilo < 0 {
        return None;
    }
    let step_hi = upper_delta_from_slot(module, next_v, pvid, bounds, 0)?;
    if step_hi < 0 || !is_nonneg_assuming_slot(module, next_v, pvid, bounds, 0) {
        return None;
    }
    let acc_hi = ihi.checked_add(max_trips.checked_mul(step_hi)?)?;
    Some((0, acc_hi))
}

/// Returns `Some(c)` if `vid <= pvid + c` is mathematically guaranteed for all values.
fn upper_delta_from_slot(
    module: &ZirModule,
    vid: ValueId,
    pvid: ValueId,
    bounds: &[Option<(i128, i128)>],
    depth: usize,
) -> Option<i128> {
    if vid == pvid {
        return Some(0);
    }
    let Some(ValueOrigin::NodeOutput { node, .. }) = (depth < MAX_EXPR_DEPTH)
        .then(|| module.values.get(vid).map(|v| v.origin))
        .flatten()
    else {
        return None;
    };
    let kind = module.nodes.get(node).map(|n| n.kind)?;
    let ins = module.node_inputs(node).unwrap_or(&[]);
    if let Some((a, b)) = match_gamma_min(module, kind, ins) {
        let da = upper_delta_from_slot(module, a, pvid, bounds, depth + 1);
        let db = upper_delta_from_slot(module, b, pvid, bounds, depth + 1);
        return match (da, db) {
            (Some(x), Some(y)) => Some(x.min(y)),
            (Some(x), None) | (None, Some(x)) => Some(x),
            (None, None) => None,
        };
    }
    match (kind, ins) {
        (NodeKind::Prim(PrimOp::Add), [a, b]) => {
            if let Some((_, bhi)) = bounds[b.index()]
                && let Some(da) = upper_delta_from_slot(module, *a, pvid, bounds, depth + 1)
            {
                return da.checked_add(bhi);
            }
            if let Some((_, ahi)) = bounds[a.index()]
                && let Some(db) = upper_delta_from_slot(module, *b, pvid, bounds, depth + 1)
            {
                return db.checked_add(ahi);
            }
            None
        }
        _ => None,
    }
}

/// Returns `true` if `vid >= 0` assuming `pvid >= 0`.
fn is_nonneg_assuming_slot(
    module: &ZirModule,
    vid: ValueId,
    pvid: ValueId,
    bounds: &[Option<(i128, i128)>],
    depth: usize,
) -> bool {
    if vid == pvid || bounds[vid.index()].is_some_and(|(lo, _)| lo >= 0) {
        return true;
    }
    let Some(kind) = (depth < MAX_EXPR_DEPTH)
        .then(|| module.values.get(vid).map(|v| v.origin))
        .flatten()
        .and_then(|o| match o {
            ValueOrigin::NodeOutput { node, .. } => module.nodes.get(node).map(|n| (node, n.kind)),
            _ => None,
        })
    else {
        return false;
    };
    let (node, kind) = kind;
    let ins = module.node_inputs(node).unwrap_or(&[]);
    if let Some((a, b)) = match_gamma_min(module, kind, ins) {
        return is_nonneg_assuming_slot(module, a, pvid, bounds, depth + 1)
            && is_nonneg_assuming_slot(module, b, pvid, bounds, depth + 1);
    }
    if let NodeKind::Gamma { branches } = kind
        && let Some(brs) = module.gamma_branches(branches)
        && !brs.is_empty()
    {
        for &br in brs {
            let ok = module
                .regions
                .get(br)
                .and_then(|r| r.results.first().copied())
                .is_some_and(|rv| is_nonneg_assuming_slot(module, rv, pvid, bounds, depth + 1));
            if !ok {
                return false;
            }
        }
        return true;
    }
    match (kind, ins) {
        (NodeKind::Prim(PrimOp::Add), [a, b]) => {
            is_nonneg_assuming_slot(module, *a, pvid, bounds, depth + 1)
                && is_nonneg_assuming_slot(module, *b, pvid, bounds, depth + 1)
        }
        _ => false,
    }
}

/// Joins pure `Int` output bounds across `Gamma`/`ElseHandle` branch regions.
pub(crate) fn join_branch_outputs(
    module: &ZirModule,
    branches: &[RegionId],
    outputs: &[ValueId],
    bounds: &mut [Option<(i128, i128)>],
) -> bool {
    if branches.is_empty() {
        return false;
    }
    let mut changed = false;
    for (i, &out) in outputs.iter().enumerate() {
        if !is_pure_int(module, out) {
            continue;
        }
        let mut acc: Option<(i128, i128)> = None;
        let mut all_ok = true;
        for &br in branches {
            let Some(rv) = module
                .regions
                .get(br)
                .and_then(|r| r.results.get(i).copied())
            else {
                all_ok = false;
                break;
            };
            let Some((lo, hi)) = bounds[rv.index()] else {
                all_ok = false;
                break;
            };
            acc = Some(acc.map_or((lo, hi), |(alo, ahi)| (alo.min(lo), ahi.max(hi))));
        }
        if all_ok && let Some((lo, hi)) = acc {
            changed |= update_bound(bounds, out, (lo, hi));
        }
    }
    changed
}

/// Refines a single-output `min(a, b)` `Gamma` output interval to
/// `[min(a.lo, b.lo), min(a.hi, b.hi)]` (strictly tighter than branch join).
pub(crate) fn refine_min_gamma_output(
    module: &ZirModule,
    kind: NodeKind,
    inputs: &[ValueId],
    outputs: &[ValueId],
    bounds: &mut [Option<(i128, i128)>],
) -> bool {
    let [out] = outputs else {
        return false;
    };
    if !is_pure_int(module, *out) {
        return false;
    }
    let Some((a, b)) = match_gamma_min(module, kind, inputs) else {
        return false;
    };
    match (bounds[a.index()], bounds[b.index()]) {
        (Some((alo, ahi)), Some((blo, bhi))) => {
            update_bound(bounds, *out, (alo.min(blo), ahi.min(bhi)))
        }
        _ => false,
    }
}

fn match_gamma_min(
    module: &ZirModule,
    kind: NodeKind,
    ins: &[ValueId],
) -> Option<(ValueId, ValueId)> {
    let NodeKind::Gamma { branches } = kind else {
        return None;
    };
    let ([false_r, true_r], Some((&sel, fwd))) = (
        module.gamma_branches(branches).unwrap_or(&[]),
        ins.split_first(),
    ) else {
        return None;
    };
    let (false_v, true_v) = resolve_branch_result_to_outer(module, *false_r, fwd)
        .zip(resolve_branch_result_to_outer(module, *true_r, fwd))?;
    let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(sel).map(|v| v.origin)
    else {
        return None;
    };
    let (Some(NodeKind::Prim(op)), [lhs, rhs]) = (
        module.nodes.get(node).map(|n| n.kind),
        module.node_inputs(node).unwrap_or(&[]),
    ) else {
        return None;
    };
    let is_min = matches!(op, PrimOp::Lt | PrimOp::Le)
        && same_pure_expr(module, *lhs, true_v, 0)
        && same_pure_expr(module, *rhs, false_v, 0)
        || matches!(op, PrimOp::Gt | PrimOp::Ge)
            && same_pure_expr(module, *lhs, false_v, 0)
            && same_pure_expr(module, *rhs, true_v, 0);
    is_min.then_some((true_v, false_v))
}

fn same_pure_expr(module: &ZirModule, a: ValueId, b: ValueId, depth: usize) -> bool {
    a == b || (depth < 4 && same_pure_expr_opt(module, a, b, depth).unwrap_or(false))
}

fn same_pure_expr_opt(module: &ZirModule, a: ValueId, b: ValueId, depth: usize) -> Option<bool> {
    let (
        Some(ValueOrigin::NodeOutput {
            node: na,
            index: ia,
        }),
        Some(ValueOrigin::NodeOutput {
            node: nb,
            index: ib,
        }),
    ) = (
        module.values.get(a).map(|v| v.origin),
        module.values.get(b).map(|v| v.origin),
    )
    else {
        return None;
    };
    if ia != ib {
        return Some(false);
    }
    let ka = module.nodes.get(na).map(|n| n.kind);
    let kb = module.nodes.get(nb).map(|n| n.kind);
    let xa = module.node_inputs(na).unwrap_or(&[]);
    let xb = module.node_inputs(nb).unwrap_or(&[]);
    match (ka, kb) {
        (Some(NodeKind::Const(ca)), Some(NodeKind::Const(cb))) => {
            Some(module.const_val(ca) == module.const_val(cb))
        }
        (Some(NodeKind::Prim(pa)), Some(NodeKind::Prim(pb))) if pa == pb => Some(
            xa.len() == xb.len()
                && xa
                    .iter()
                    .zip(xb.iter())
                    .all(|(&x, &y)| same_pure_expr(module, x, y, depth + 1)),
        ),
        (Some(NodeKind::Gamma { branches: ba }), Some(NodeKind::Gamma { branches: bb })) => {
            let bra = module.gamma_branches(ba).unwrap_or(&[]);
            let brb = module.gamma_branches(bb).unwrap_or(&[]);
            Some(
                !xa.is_empty()
                    && !xb.is_empty()
                    && bra.len() == brb.len()
                    && same_pure_expr(module, xa[0], xb[0], depth + 1)
                    && bra.iter().zip(brb.iter()).all(|(&ra, &rb)| {
                        resolve_branch_result_to_outer(module, ra, &xa[1..])
                            .zip(resolve_branch_result_to_outer(module, rb, &xb[1..]))
                            .is_some_and(|(va, vb)| same_pure_expr(module, va, vb, depth + 1))
                    }),
            )
        }
        _ => Some(false),
    }
}

fn resolve_branch_result_to_outer(
    module: &ZirModule,
    br: RegionId,
    fwd: &[ValueId],
) -> Option<ValueId> {
    let reg = module.regions.get(br)?;
    let rv = *reg.results.first()?;
    if let Some(ValueOrigin::RegionParam { region, index }) =
        module.values.get(rv).map(|v| v.origin)
        && region == br
    {
        return fwd.get(index as usize).copied();
    }
    (reg.nodes.is_empty() && module.values.get(rv).is_some_and(|v| v.region != br)).then_some(rv)
}

fn is_pure_int(module: &ZirModule, vid: ValueId) -> bool {
    module
        .edge_fact(vid)
        .is_some_and(|f| f.purity == Purity::Pure && f.ty == ZirType::Int)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn extra_prim_intervals_cover_all_collection_lens() {
        use PrimOp as P;
        for op in [
            P::ArrayLen,
            P::BytesLen,
            P::StrLen,
            P::StrByteLen,
            P::MapLen,
            P::SetLen,
            P::RangeLen,
        ] {
            assert_eq!(
                eval_extra_prim_interval(op, &[], &[]),
                Some((0, MAX_RUNTIME_COLL_LEN))
            );
        }
        assert_eq!(eval_extra_prim_interval(P::Div, &[], &[]), None);
    }
}

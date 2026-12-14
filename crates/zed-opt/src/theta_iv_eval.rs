//! Interval transfer functions and induction-variable pattern matchers for
//! [`crate::theta_iv_refine`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_zir::{NodeKind, PrimOp, ValueId, ValueOrigin, ZirModule};

pub(crate) const I64_MIN_128: i128 = i64::MIN as i128;
pub(crate) const I64_MAX_128: i128 = i64::MAX as i128;
pub(crate) const U32_MAX_128: i128 = u32::MAX as i128;

pub(crate) const fn fits_i64(lo: i128, hi: i128) -> bool {
    lo <= hi && lo >= I64_MIN_128 && hi <= I64_MAX_128
}

pub(crate) fn update_bound(
    bounds: &mut [Option<(i128, i128)>],
    vid: ValueId,
    new_b: (i128, i128),
) -> bool {
    if !fits_i64(new_b.0, new_b.1) {
        return false;
    }
    let idx = vid.index();
    let merged = match bounds[idx] {
        Some((olo, ohi)) => {
            let (lo, hi) = (olo.max(new_b.0), ohi.min(new_b.1));
            if lo > hi || (lo == olo && hi == ohi) {
                return false;
            }
            (lo, hi)
        }
        None => new_b,
    };
    bounds[idx] = Some(merged);
    true
}

pub(crate) fn extract_asc_step(
    module: &ZirModule,
    pvid: ValueId,
    next_v: ValueId,
    bounds: &[Option<(i128, i128)>],
) -> Option<(i128, i128)> {
    let ValueOrigin::NodeOutput { node, .. } = module.values.get(next_v)?.origin else {
        return None;
    };
    if module.nodes.get(node)?.kind == NodeKind::Prim(PrimOp::Add)
        && let [a, b] = module.node_inputs(node)?
    {
        if *a == pvid {
            return bounds[b.index()];
        }
        if *b == pvid {
            return bounds[a.index()];
        }
    }
    None
}

pub(crate) fn find_upper_bound(
    module: &ZirModule,
    cond: ValueId,
    pvid: ValueId,
    next_v: ValueId,
    step_hi: i128,
    bounds: &[Option<(i128, i128)>],
) -> Option<i128> {
    let mut stack = vec![cond];
    let mut best: Option<i128> = None;
    let mut visited = 0usize;
    while let Some(v) = stack.pop() {
        visited += 1;
        if visited > 32 {
            break;
        }
        let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(v).map(|d| d.origin)
        else {
            continue;
        };
        let Some(NodeKind::Prim(op)) = module.nodes.get(node).map(|n| n.kind) else {
            continue;
        };
        let ins = module.node_inputs(node).unwrap_or(&[]);
        if op == PrimOp::And {
            stack.extend_from_slice(ins);
            continue;
        }
        let [a, b] = ins else {
            continue;
        };
        let cand = match op {
            PrimOp::Lt => bound_from_lt(*a, *b, pvid, next_v, step_hi, bounds, true),
            PrimOp::Le => bound_from_lt(*a, *b, pvid, next_v, step_hi, bounds, false),
            PrimOp::Gt => bound_from_lt(*b, *a, pvid, next_v, step_hi, bounds, true),
            PrimOp::Ge => bound_from_lt(*b, *a, pvid, next_v, step_hi, bounds, false),
            _ => None,
        };
        if let Some(hi) = cand {
            best = Some(best.map_or(hi, |cur| cur.min(hi)));
        }
    }
    best
}

fn bound_from_lt(
    lhs: ValueId,
    rhs: ValueId,
    pvid: ValueId,
    next_v: ValueId,
    step_hi: i128,
    bounds: &[Option<(i128, i128)>],
    strict: bool,
) -> Option<i128> {
    let (_, lim_hi) = bounds[rhs.index()]?;
    let adj = i128::from(strict);
    if lhs == next_v {
        lim_hi.checked_sub(adj)
    } else if lhs == pvid {
        lim_hi.checked_sub(adj)?.checked_add(step_hi)
    } else {
        None
    }
}

/// Whether a non-negative shrinking recurrence stays `>= 0` on loop exit too.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum NonNegShrinkKind {
    /// `Shr` / `Div` on non-negative dividend: both body param and exit value stay `>= 0`.
    AlwaysNonNeg,
    /// `Sub` guarded by `next >= 0` continuation: body param stays `>= 0`, exit value may be `< 0`.
    EntryOnly,
}

pub(crate) fn nonneg_shrink_kind(
    module: &ZirModule,
    pvid: ValueId,
    next_v: ValueId,
    cont_cond: Option<ValueId>,
    bounds: &[Option<(i128, i128)>],
) -> Option<NonNegShrinkKind> {
    let ValueOrigin::NodeOutput { node, .. } = module.values.get(next_v)?.origin else {
        return None;
    };
    let NodeKind::Prim(op) = module.nodes.get(node)?.kind else {
        return None;
    };
    let [a, b] = module.node_inputs(node).unwrap_or(&[]) else {
        return None;
    };
    if *a != pvid {
        return None;
    }
    match op {
        PrimOp::Shr if bounds[b.index()].is_some_and(|(lo, hi)| lo >= 0 && hi <= 62) => {
            Some(NonNegShrinkKind::AlwaysNonNeg)
        }
        PrimOp::Div if bounds[b.index()].is_some_and(|(lo, _)| lo >= 1) => {
            Some(NonNegShrinkKind::AlwaysNonNeg)
        }
        PrimOp::Sub
            if bounds[b.index()].is_some_and(|(lo, _)| lo >= 0)
                && cont_cond.is_some_and(|c| cond_proves_nonneg(module, c, next_v, bounds)) =>
        {
            Some(NonNegShrinkKind::EntryOnly)
        }
        _ => None,
    }
}

fn cond_proves_nonneg(
    module: &ZirModule,
    cond: ValueId,
    target: ValueId,
    bounds: &[Option<(i128, i128)>],
) -> bool {
    let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(cond).map(|d| d.origin)
    else {
        return false;
    };
    let Some(NodeKind::Prim(op)) = module.nodes.get(node).map(|n| n.kind) else {
        return false;
    };
    let [a, b] = module.node_inputs(node).unwrap_or(&[]) else {
        return false;
    };
    match op {
        PrimOp::Gt | PrimOp::Ge if *a == target => bounds[b.index()].is_some_and(|(lo, _)| lo >= 0),
        PrimOp::Lt | PrimOp::Le if *b == target => bounds[a.index()].is_some_and(|(lo, _)| lo >= 0),
        _ => false,
    }
}

pub(crate) fn eval_prim_interval(
    op: PrimOp,
    inputs: &[ValueId],
    bounds: &[Option<(i128, i128)>],
) -> Option<(i128, i128)> {
    use PrimOp as P;
    match op {
        P::ArrayLen
        | P::BytesLen
        | P::StrLen
        | P::StrByteLen
        | P::MapLen
        | P::SetLen
        | P::RangeLen => Some((0, U32_MAX_128)),
        P::BitAnd => {
            let [a, b] = inputs else { return None };
            let fb = bounds[b.index()]
                .filter(|(lo, _)| *lo >= 0)
                .map(|(_, hi)| (0, hi));
            let fa = bounds[a.index()]
                .filter(|(lo, _)| *lo >= 0)
                .map(|(_, hi)| (0, hi));
            match (fa, fb) {
                (Some((_, ha)), Some((_, hb))) => Some((0, ha.min(hb))),
                (x, y) => x.or(y),
            }
        }
        P::Mod => {
            let [_, b] = inputs else { return None };
            let (blo, bhi) = bounds[b.index()]?;
            (blo >= 1 && fits_i64(0, bhi - 1)).then_some((0, bhi - 1))
        }
        P::Neg => {
            let [a] = inputs else { return None };
            let (alo, ahi) = bounds[a.index()]?;
            let (lo, hi) = (ahi.checked_neg()?, alo.checked_neg()?);
            fits_i64(lo, hi).then_some((lo, hi))
        }
        P::Abs => {
            let [a] = inputs else { return None };
            let (alo, ahi) = bounds[a.index()]?;
            let (lo, hi) = if alo >= 0 {
                (alo, ahi)
            } else if ahi <= 0 {
                (ahi.checked_neg()?, alo.checked_neg()?)
            } else {
                (0, ahi.max(alo.checked_neg()?))
            };
            fits_i64(lo, hi).then_some((lo, hi))
        }
        _ => eval_binary_interval(op, inputs, bounds),
    }
}

fn eval_binary_interval(
    op: PrimOp,
    inputs: &[ValueId],
    bounds: &[Option<(i128, i128)>],
) -> Option<(i128, i128)> {
    use PrimOp as P;
    let [a, b] = inputs else { return None };
    let (alo, ahi) = bounds[a.index()]?;
    let (blo, bhi) = bounds[b.index()]?;
    let (lo, hi) = match op {
        P::Add => (alo.checked_add(blo)?, ahi.checked_add(bhi)?),
        P::Sub => (alo.checked_sub(bhi)?, ahi.checked_sub(blo)?),
        P::Mul => {
            let cs = [
                alo.checked_mul(blo)?,
                alo.checked_mul(bhi)?,
                ahi.checked_mul(blo)?,
                ahi.checked_mul(bhi)?,
            ];
            (*cs.iter().min()?, *cs.iter().max()?)
        }
        P::Div if alo >= 0 && blo >= 1 => (alo / bhi, ahi / blo),
        P::Shr if blo >= 0 && bhi <= 62 => {
            let (s0, s1) = (blo as u32, bhi as u32);
            ((alo >> s0).min(alo >> s1), (ahi >> s0).max(ahi >> s1))
        }
        P::Shl if alo >= 0 && blo >= 0 && bhi <= 31 => (
            alo.checked_mul(1i128 << (blo as u32))?,
            ahi.checked_mul(1i128 << (bhi as u32))?,
        ),
        P::BitOr | P::BitXor if alo >= 0 && blo >= 0 => {
            let bits = 128 - (ahi | bhi).leading_zeros();
            if bits > 62 {
                return None;
            }
            (0, if bits == 0 { 0 } else { (1i128 << bits) - 1 })
        }
        _ => return None,
    };
    fits_i64(lo, hi).then_some((lo, hi))
}

#[cfg(test)]
pub(crate) fn is_nonneg_shrinking(
    module: &ZirModule,
    pvid: ValueId,
    next_v: ValueId,
    cont_cond: Option<ValueId>,
    bounds: &[Option<(i128, i128)>],
) -> bool {
    nonneg_shrink_kind(module, pvid, next_v, cont_cond, bounds).is_some()
}

#[cfg(test)]
mod theta_iv_eval_unit_tests {
    use super::*;

    #[test]
    fn shl_large_i128_overflow_returns_none_instead_of_wrapping() {
        let bounds = vec![Some((0_i128, 1_i128 << 97)), Some((31_i128, 31_i128))];
        assert_eq!(
            eval_prim_interval(PrimOp::Shl, &[ValueId(0), ValueId(1)], &bounds),
            None
        );

        let valid = vec![Some((1_i128, 7_i128)), Some((2_i128, 3_i128))];
        assert_eq!(
            eval_prim_interval(PrimOp::Shl, &[ValueId(0), ValueId(1)], &valid),
            Some((4_i128, 56_i128))
        );
    }
}

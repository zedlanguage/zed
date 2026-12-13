//! Extended runtime collection-length bounds and step-variable offset matching
//! for [`super::bounds_prop`] (`Wave O2-B`).

#![forbid(unsafe_code)]

#[cfg(test)]
#[path = "bounds_prop_ext_tests.rs"]
mod tests;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_syntax::ast::{AstArena, BinOp, Expr, ExprId};

use crate::coll_ops::CollectionOp;
use crate::env::TypedUnit;
use crate::gen_check::boundary_expr::extract_const_i64;

/// Sound runtime upper bound for any in-memory collection `.len`/`.count` on 64-bit targets.
///
/// Leaves ample signed `i64` headroom for `+ 1` / `+ k` loop arithmetic without overflow.
pub(crate) const MAX_RUNTIME_COLL_LEN: i64 = 1i64 << 60;

/// Returns `true` when `op` computes the non-negative length of an in-memory collection.
#[must_use]
pub(crate) const fn is_runtime_coll_len_op(op: CollectionOp) -> bool {
    matches!(
        op,
        CollectionOp::ArrayLen
            | CollectionOp::BytesLen
            | CollectionOp::StrLen
            | CollectionOp::StrByteLen
            | CollectionOp::SetLen
            | CollectionOp::MapLen
            | CollectionOp::IntervalSetLen
    )
}

/// Tightens `(lo, hi)` bounds of a typed expression when it is a runtime collection
/// length op whose semantic type is unbounded `int[0..]`.
#[must_use]
pub(crate) fn tighten_runtime_len_bounds(
    typed: &TypedUnit,
    eid: ExprId,
    base: Option<(Option<Int>, Option<Int>)>,
) -> Option<(Option<Int>, Option<Int>)> {
    if typed
        .coll_ops
        .get(&eid)
        .is_some_and(|&op| is_runtime_coll_len_op(op))
    {
        let (lo, hi) = base.unwrap_or((Some(Int::zero()), None));
        Some((
            lo.or_else(|| Some(Int::zero())),
            hi.or_else(|| Some(Int::from(MAX_RUNTIME_COLL_LEN))),
        ))
    } else {
        base
    }
}

/// Extracts a constant integer offset `k` when `eid` has the form `sv`, `sv + k`,
/// `k + sv`, or `sv - k`.
#[must_use]
pub(crate) fn step_var_const_offset(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
    sv: SymId,
) -> Option<i64> {
    match ast.expr(eid)? {
        Expr::Name(s) if *s == sv => Some(0),
        Expr::Binary {
            op: op @ (BinOp::Add | BinOp::Sub),
            lhs,
            rhs,
        } => {
            if matches!(ast.expr(*lhs), Some(Expr::Name(s)) if *s == sv) {
                let k = extract_const_i64(ast, interner, *rhs)?;
                return if *op == BinOp::Add {
                    Some(k)
                } else {
                    k.checked_neg()
                };
            }
            if *op == BinOp::Add && matches!(ast.expr(*rhs), Some(Expr::Name(s)) if *s == sv) {
                return extract_const_i64(ast, interner, *lhs);
            }
            None
        }
        _ => None,
    }
}

fn zir_int_closed_i128(m: &zed_zir::ZirModule, vid: zed_zir::ValueId) -> Option<(i128, i128)> {
    let f = m.edge_fact(vid)?;
    if f.ty != zed_zir::ZirType::Int || f.purity != zed_zir::Purity::Pure {
        return None;
    }
    let dom = f.domain.as_ref()?;
    if let Some(iv) = dom.interval.as_ref()
        && let (Some(lo), Some(hi)) = (iv.lo.as_ref()?.to_i64(), iv.hi.as_ref()?.to_i64())
    {
        return Some((i128::from(lo), i128::from(hi)));
    }
    if let Some(fs) = dom.finite_set.as_ref()
        && let (Some(lo), Some(hi)) = (
            fs.first().and_then(zed_num::Int::to_i64),
            fs.last().and_then(zed_num::Int::to_i64),
        )
    {
        return Some((i128::from(lo), i128::from(hi)));
    }
    None
}

/// Tightens pure `Int` `EdgeFact` domains on `ArrayLen`, `Add`, and `Sub`
/// at ZIR emission time so index offsets like `i + 1` and `xs.len - 1` carry
/// finite `i64`-fitting intervals (zero BigInt RC + `ValRepr::UnboxedI64`).
#[must_use]
pub(crate) fn tighten_prim_int_fact(
    m: &zed_zir::ZirModule,
    op: zed_zir::PrimOp,
    args: &[zed_zir::ValueId],
    fact: zed_zir::EdgeFact,
) -> zed_zir::EdgeFact {
    if fact.ty != zed_zir::ZirType::Int || fact.purity != zed_zir::Purity::Pure {
        return fact;
    }
    let has_closed_i64 = fact
        .domain
        .as_ref()
        .and_then(|d| d.interval.as_ref())
        .is_some_and(|iv| {
            iv.lo.as_ref().and_then(zed_num::Int::to_i64).is_some()
                && iv.hi.as_ref().and_then(zed_num::Int::to_i64).is_some()
        });
    if has_closed_i64 {
        return fact;
    }
    let bounds = match (op, args) {
        (zed_zir::PrimOp::ArrayLen, _) => Some((0i128, i128::from(MAX_RUNTIME_COLL_LEN))),
        (zed_zir::PrimOp::Add, [a, b]) => {
            if let (Some((alo, ahi)), Some((blo, bhi))) =
                (zir_int_closed_i128(m, *a), zir_int_closed_i128(m, *b))
            {
                alo.checked_add(blo).zip(ahi.checked_add(bhi))
            } else {
                None
            }
        }
        (zed_zir::PrimOp::Sub, [a, b]) => {
            if let (Some((alo, ahi)), Some((blo, bhi))) =
                (zir_int_closed_i128(m, *a), zir_int_closed_i128(m, *b))
            {
                alo.checked_sub(bhi).zip(ahi.checked_sub(blo))
            } else {
                None
            }
        }
        _ => None,
    };
    let Some((mut lo, mut hi)) = bounds else {
        return fact;
    };
    if let Some(iv) = fact.domain.as_ref().and_then(|d| d.interval.as_ref()) {
        if let Some(el) = iv.lo.as_ref().and_then(zed_num::Int::to_i64) {
            lo = lo.max(i128::from(el));
        }
        if let Some(eh) = iv.hi.as_ref().and_then(zed_num::Int::to_i64) {
            hi = hi.min(i128::from(eh));
        }
    }
    if lo <= hi
        && let (Ok(lo64), Ok(hi64)) = (i64::try_from(lo), i64::try_from(hi))
    {
        fact.with_domain(zed_zir::DomainSummary::from_interval(
            zed_zir::IntInterval::closed(zed_num::Int::from(lo64), zed_num::Int::from(hi64)),
        ))
    } else {
        fact
    }
}

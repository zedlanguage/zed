//! Exact finite-domain cardinality checking and canonical enumeration from
//! [`EdgeFact`] (`ZirType` + `DomainSummary`) without overflow or OOM.

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_zir::{ConstVal, DomainSummary, EdgeFact, ZirType};

use crate::bta::trick::TrickRefusalReason;

/// Extracts the exact canonical finite domain `{v_1, ..., v_k}` from `ef`
/// whenever `1 <= |D| <= max_card`. Rejects unbounded, empty, or oversized
/// domains before allocating enumeration buffers.
pub(crate) fn extract_finite_domain(
    ef: &EdgeFact,
    interner: &Interner,
    max_card: usize,
) -> Result<Vec<ConstVal>, TrickRefusalReason> {
    if max_card == 0 {
        return Err(TrickRefusalReason::CardinalityExceeded {
            cardinality: 1,
            max_cardinality: 0,
        });
    }
    if ef.domain.as_ref().is_some_and(|d| d.is_bottom) {
        return Err(TrickRefusalReason::EmptyDomain);
    }
    match &ef.ty {
        ZirType::Unit => Ok(vec![ConstVal::Unit]),
        ZirType::Bool => {
            if max_card < 2 {
                Err(TrickRefusalReason::CardinalityExceeded {
                    cardinality: 2,
                    max_cardinality: max_card,
                })
            } else {
                Ok(vec![ConstVal::Bool(false), ConstVal::Bool(true)])
            }
        }
        ZirType::Atom(Some(sym)) => Ok(vec![ConstVal::Atom(*sym)]),
        ZirType::Union(arms) => extract_union_finite_domain(arms, interner, max_card),
        ZirType::Int => {
            let Some(dom) = ef.domain.as_ref() else {
                return Err(TrickRefusalReason::NonFiniteDomain);
            };
            extract_int_finite_domain(dom, max_card)
        }
        _ => Err(TrickRefusalReason::NonFiniteDomain),
    }
}

fn extract_union_finite_domain(
    arms: &[ZirType],
    interner: &Interner,
    max_card: usize,
) -> Result<Vec<ConstVal>, TrickRefusalReason> {
    let mut stack: Vec<&ZirType> = arms.iter().rev().collect();
    let mut has_unit = false;
    let mut has_bool = false;
    let mut atoms: Vec<(&str, SymId)> = Vec::new();
    while let Some(ty) = stack.pop() {
        match ty {
            ZirType::Unit => has_unit = true,
            ZirType::Bool => has_bool = true,
            ZirType::Atom(Some(sym)) => atoms.push((interner.resolve(*sym).unwrap_or(""), *sym)),
            ZirType::Union(inner) => stack.extend(inner.iter().rev()),
            _ => return Err(TrickRefusalReason::NonFiniteDomain),
        }
    }
    atoms.sort_unstable_by(|a, b| a.0.cmp(b.0).then_with(|| a.1.cmp(&b.1)));
    atoms.dedup_by(|a, b| (!a.0.is_empty() && a.0 == b.0) || a.1 == b.1);
    let total = usize::from(has_unit) + (usize::from(has_bool) * 2) + atoms.len();
    if total == 0 {
        return Err(TrickRefusalReason::EmptyDomain);
    }
    if total > max_card {
        return Err(TrickRefusalReason::CardinalityExceeded {
            cardinality: u64::try_from(total).unwrap_or(u64::MAX),
            max_cardinality: max_card,
        });
    }
    let mut out = Vec::with_capacity(total);
    if has_unit {
        out.push(ConstVal::Unit);
    }
    if has_bool {
        out.push(ConstVal::Bool(false));
        out.push(ConstVal::Bool(true));
    }
    for (_, sym) in atoms {
        out.push(ConstVal::Atom(sym));
    }
    Ok(out)
}

fn extract_int_finite_domain(
    dom: &DomainSummary,
    max_card: usize,
) -> Result<Vec<ConstVal>, TrickRefusalReason> {
    if let Some(vals) = &dom.finite_set {
        let mut sorted: Vec<Int> = vals
            .iter()
            .filter(|v| int_matches_constraints(v, dom))
            .cloned()
            .collect();
        sorted.sort();
        sorted.dedup();
        if sorted.is_empty() {
            return Err(TrickRefusalReason::EmptyDomain);
        }
        if sorted.len() > max_card {
            return Err(TrickRefusalReason::CardinalityExceeded {
                cardinality: u64::try_from(sorted.len()).unwrap_or(u64::MAX),
                max_cardinality: max_card,
            });
        }
        return Ok(sorted.into_iter().map(ConstVal::Int).collect());
    }
    if let Some(cong) = &dom.congruence
        && cong.modulus.is_zero()
    {
        return if int_matches_constraints(&cong.rem, dom) {
            Ok(vec![ConstVal::Int(cong.rem.clone())])
        } else {
            Err(TrickRefusalReason::EmptyDomain)
        };
    }
    extract_int_interval_domain(dom, max_card)
}

fn extract_int_interval_domain(
    dom: &DomainSummary,
    max_card: usize,
) -> Result<Vec<ConstVal>, TrickRefusalReason> {
    let Some(interval) = &dom.interval else {
        return Err(TrickRefusalReason::NonFiniteDomain);
    };
    let (Some(lo), Some(hi)) = (&interval.lo, &interval.hi) else {
        return Err(TrickRefusalReason::NonFiniteDomain);
    };
    if lo > hi {
        return Err(TrickRefusalReason::EmptyDomain);
    }
    let (first, step) = match &dom.congruence {
        Some(cong) if cong.modulus.is_positive() && cong.is_valid() => {
            let Ok(lo_rem) = lo.mod_floor(&cong.modulus) else {
                return Err(TrickRefusalReason::NonFiniteDomain);
            };
            let delta = if cong.rem >= lo_rem {
                cong.rem.sub(&lo_rem)
            } else {
                cong.modulus.add(&cong.rem).sub(&lo_rem)
            };
            (lo.add(&delta), cong.modulus.clone())
        }
        _ => (lo.clone(), Int::from(1)),
    };
    if first > *hi {
        return Err(TrickRefusalReason::EmptyDomain);
    }
    let span = hi.sub(&first);
    let Ok(steps) = span.div_floor(&step) else {
        return Err(TrickRefusalReason::NonFiniteDomain);
    };
    let card_int = steps.add(&Int::from(1));
    if card_int > Int::from(u64::try_from(max_card).unwrap_or(u64::MAX)) {
        let cap_u64 = card_int
            .to_i64()
            .and_then(|v| u64::try_from(v).ok())
            .unwrap_or(u64::MAX);
        return Err(TrickRefusalReason::CardinalityExceeded {
            cardinality: cap_u64,
            max_cardinality: max_card,
        });
    }
    let count = card_int
        .to_i64()
        .and_then(|v| usize::try_from(v).ok())
        .unwrap_or(0);
    let mut out = Vec::with_capacity(count);
    let mut cur = first;
    for _ in 0..count {
        out.push(ConstVal::Int(cur.clone()));
        cur = cur.add(&step);
    }
    Ok(out)
}

fn int_matches_constraints(v: &Int, dom: &DomainSummary) -> bool {
    if let Some(iv) = &dom.interval
        && (iv.lo.as_ref().is_some_and(|lo| v < lo) || iv.hi.as_ref().is_some_and(|hi| v > hi))
    {
        return false;
    }
    if let Some(cong) = &dom.congruence {
        if cong.modulus.is_zero() {
            return *v == cong.rem;
        }
        if cong.modulus.is_positive() {
            return v.mod_floor(&cong.modulus).ok().as_ref() == Some(&cong.rem);
        }
    }
    true
}

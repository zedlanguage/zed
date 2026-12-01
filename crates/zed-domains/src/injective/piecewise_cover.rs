//! Source-domain coverage verification and linear overlap witness helpers for
//! [`crate::injective::piecewise`].

use zed_num::{Int, ceil_div, egcd};

use crate::bound::Bound;
use crate::injective::eval::pick_int_in_domain;
use crate::injective::piecewise::LinearPiece;
use crate::interval::Interval;
use crate::product::IntDomain;

/// Verifies that pairwise-disjoint sorted `pieces` (each already intersected
/// with `base_dom`) cover every integer in `base_dom` with zero gaps.
pub(super) fn covers_source_domain(base_dom: &IntDomain, pieces: &[LinearPiece]) -> bool {
    if let Some(base_set) = base_dom.finite_set() {
        let covered: usize = pieces
            .iter()
            .filter_map(|p| p.dom.finite_set().map(crate::finite_set::FiniteSet::len))
            .sum();
        return covered == base_set.len();
    }
    let first = &pieces[0];
    let last = &pieces[pieces.len() - 1];
    if first.dom.interval().lo() != base_dom.interval().lo()
        || last.dom.interval().hi() != base_dom.interval().hi()
    {
        return false;
    }
    let step = &base_dom.congruence().modulus;
    for win in pieces.windows(2) {
        if let (Some(Bound::Finite(h0)), Some(Bound::Finite(l1))) =
            (win[0].dom.interval().hi(), win[1].dom.interval().lo())
            && h0.add(step) < *l1
        {
            return false;
        }
    }
    true
}

pub(super) fn find_linear_overlap_witness(
    p1: &LinearPiece,
    p2: &LinearPiece,
) -> Option<(Int, Int)> {
    if p1.a.is_zero() && p2.a.is_zero() {
        let x1 = pick_int_in_domain(&p1.dom);
        let x2 = pick_int_in_domain(&p2.dom);
        return (p1.b == p2.b && x1 != x2).then_some((x1, x2));
    }
    if p1.a.is_zero() {
        return solve_const_vs_linear(p1, p2);
    }
    if p2.a.is_zero() {
        return solve_const_vs_linear(p2, p1).map(|(x2, x1)| (x1, x2));
    }
    let rhs = p2.b.sub(&p1.b);
    let (g, s, t) = egcd(&p1.a, &p2.a.neg());
    if !rhs.mod_floor(&g).unwrap_or(Int::one()).is_zero() {
        return None;
    }
    let scale = rhs.div_floor(&g).unwrap_or(Int::zero());
    let x1_0 = s.mul(&scale);
    let x2_0 = t.mul(&scale);
    let step1 = p2.a.div_floor(&g).unwrap_or(Int::one());
    let step2 = p1.a.div_floor(&g).unwrap_or(Int::one());

    let k_iv = param_interval_for_linear(&x1_0, &step1, p1.dom.interval())
        .meet(&param_interval_for_linear(&x2_0, &step2, p2.dom.interval()));
    let k_val = pick_int_in_interval(&k_iv)?;
    let x1 = x1_0.add(&k_val.mul(&step1));
    let x2 = x2_0.add(&k_val.mul(&step2));
    (x1 != x2 && p1.dom.contains(&x1) && p2.dom.contains(&x2)).then_some((x1, x2))
}

fn solve_const_vs_linear(const_p: &LinearPiece, lin_p: &LinearPiece) -> Option<(Int, Int)> {
    let x1 = pick_int_in_domain(&const_p.dom);
    let diff = const_p.b.sub(&lin_p.b);
    let abs_a = lin_p.a.abs();
    if !diff.rem_positive(&abs_a).unwrap_or(Int::one()).is_zero() {
        return None;
    }
    let x2 = diff.div_floor(&lin_p.a).ok()?;
    (x1 != x2 && lin_p.dom.contains(&x2)).then_some((x1, x2))
}

fn param_interval_for_linear(x0: &Int, step: &Int, dom: &Interval) -> Interval {
    let shifted = dom.sub(&Interval::singleton(x0.clone()));
    let lo = shifted.lo().cloned().unwrap_or(Bound::NegInf);
    let hi = shifted.hi().cloned().unwrap_or(Bound::PosInf);
    let (new_lo, new_hi) = if step.is_positive() {
        (div_bound_ceil(lo, step), div_bound_floor(hi, step))
    } else {
        let neg_s = step.neg();
        (
            div_bound_ceil(neg_bound(hi), &neg_s),
            div_bound_floor(neg_bound(lo), &neg_s),
        )
    };
    Interval::closed(new_lo, new_hi)
}

fn neg_bound(b: Bound) -> Bound {
    match b {
        Bound::NegInf => Bound::PosInf,
        Bound::PosInf => Bound::NegInf,
        Bound::Finite(v) => Bound::Finite(v.neg()),
    }
}

fn div_bound_ceil(b: Bound, d: &Int) -> Bound {
    match b {
        Bound::Finite(v) => Bound::Finite(ceil_div(&v, d).unwrap_or(v)),
        other => other,
    }
}

fn div_bound_floor(b: Bound, d: &Int) -> Bound {
    match b {
        Bound::Finite(v) => Bound::Finite(v.div_floor(d).unwrap_or(v)),
        other => other,
    }
}

fn pick_int_in_interval(iv: &Interval) -> Option<Int> {
    if iv.is_empty() {
        return None;
    }
    Some(match (iv.lo(), iv.hi()) {
        (Some(Bound::Finite(lo)), _) => lo.clone(),
        (_, Some(Bound::Finite(hi))) => hi.clone(),
        _ => Int::zero(),
    })
}

pub(super) fn pick_two_ints_in_int_domain(id: &IntDomain) -> Option<(Int, Int)> {
    if let Some(set) = id.finite_set() {
        let mut it = set.iter();
        if let (Some(a), Some(b)) = (it.next(), it.next()) {
            return Some((a.clone(), b.clone()));
        }
        return None;
    }
    let m = &id.congruence().modulus;
    let a = pick_int_in_domain(id);
    let b = a.add(m);
    if id.contains(&b) {
        return Some((a, b));
    }
    let c = a.sub(m);
    id.contains(&c).then_some((c, a))
}

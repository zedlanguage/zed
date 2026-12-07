//! Internal reduced-product arithmetic and finite-subset helpers for [`crate::product`].

use zed_num::{Int, gcd};

use crate::bound::Bound;
use crate::congruence::Congruence;
use crate::finite_set::FiniteSet;
use crate::interval::Interval;
use crate::product::IntDomain;

/// Exact `O(|s2|)` subset check for a reduced `(interval, congruence)` pair
/// (whose `finite` is `None`, so `modulus >= 1`) against a finite set `s2`.
pub(crate) fn lattice_subset_of_finite(
    interval: &Interval,
    congruence: &Congruence,
    s2: &FiniteSet<Int>,
) -> bool {
    let (Some(Bound::Finite(lo)), Some(Bound::Finite(hi))) = (interval.lo(), interval.hi()) else {
        return false;
    };
    let m = &congruence.modulus;
    let Ok(steps) = zed_num::floor_div(&hi.sub(lo), m) else {
        return s2.contains(lo);
    };
    if steps >= Int::from(s2.len() as u64) {
        return false;
    }
    let slice = s2.as_slice();
    let mut pos = 0usize;
    let mut cur = lo.clone();
    while cur <= *hi {
        while pos < slice.len() && slice[pos] < cur {
            pos += 1;
        }
        if pos >= slice.len() || slice[pos] != cur {
            return false;
        }
        pos += 1;
        cur = cur.add(m);
    }
    true
}

/// Sound congruence for `x rem_euclid d` preserving `gcd(m_x, m_d)` when every
/// divisor in `other` is a multiple of `m_d`.
pub(crate) fn rem_euclid_congruence(lhs: &Congruence, rhs: &Congruence) -> Congruence {
    let div_step = if rhs.modulus.is_zero() {
        rhs.residue.abs()
    } else if rhs.residue.is_zero() {
        rhs.modulus.clone()
    } else {
        return Congruence::top();
    };
    if div_step.is_zero() {
        return Congruence::top();
    }
    let g = if lhs.modulus.is_zero() {
        div_step
    } else {
        gcd(&lhs.modulus, &div_step)
    };
    Congruence::new(g, lhs.residue.clone())
}

/// Returns `true` iff two congruences have empty intersection, without computing `lcm`.
pub(crate) fn congruences_disjoint(a: &Congruence, b: &Congruence) -> bool {
    if a.modulus.is_zero() {
        return !b.contains(&a.residue);
    }
    if b.modulus.is_zero() {
        return !a.contains(&b.residue);
    }
    let g = gcd(&a.modulus, &b.modulus);
    !a.residue
        .sub(&b.residue)
        .rem_positive(&g)
        .unwrap_or_default()
        .is_zero()
}

impl IntDomain {
    /// Sound forward integer power `self^exp` preserving both interval and
    /// modular congruence precision via reduced-product reduction.
    #[must_use]
    pub fn pow(&self, exp: u32) -> Self {
        let interval = self.interval().pow(exp);
        let congruence = self.congruence().pow(exp);
        Self::reduce(interval, congruence, None).unwrap_or_else(Self::top)
    }
}

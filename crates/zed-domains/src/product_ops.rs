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

/// Sound congruence for `x rem_euclid d` preserving `gcd(m_x, s)`, where
/// `s = gcd(m_d, r_d)` divides every divisor `d ≡ r_d (mod m_d)`.
///
/// `x rem_euclid d = x - q * d` with `s | d`, so the remainder stays congruent to
/// `x` modulo `gcd(m_x, s)` (`cong_divisor_step_dvd` / `cong_rem_euclid_sound` in
/// `verify/lean/ZedVerify.lean`). The step generalizes singleton divisors
/// (`gcd(0, r) = |r|`) and zero-residue divisors (`gcd(m, 0) = m`) to every
/// residue class, e.g. `d ≡ 2 (mod 4)` keeps step `2`.
pub(crate) fn rem_euclid_congruence(lhs: &Congruence, rhs: &Congruence) -> Congruence {
    let div_step = gcd(&rhs.modulus, &rhs.residue);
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

/// Sound congruence for `x div_euclid d` with a singleton nonzero divisor `d`.
///
/// When `x ≡ r (mod m)` and `d | m`, writing `x = r + d * (m / d) * k` gives
/// `x div_euclid d = r div_euclid d + (m / d) * k`, so the quotient satisfies
/// `q ≡ r div_euclid d (mod |m / d|)` (`cong_div_euclid_sound` in
/// `verify/lean/ZedVerify.lean`). Every other shape conservatively yields `ℤ`.
pub(crate) fn div_euclid_congruence(lhs: &Congruence, rhs: &Congruence) -> Congruence {
    if !rhs.is_singleton() || rhs.residue.is_zero() {
        return Congruence::top();
    }
    // `d != 0` below, so the exact `Int` divisions cannot fail.
    let d = &rhs.residue;
    let quot = lhs.residue.div_euclid(d).unwrap_or_default();
    if lhs.is_singleton() {
        return Congruence::singleton(quot);
    }
    match lhs.modulus.rem_euclid(d) {
        Ok(rem) if rem.is_zero() => {
            Congruence::new(lhs.modulus.div_euclid(d).unwrap_or_default(), quot)
        }
        _ => Congruence::top(),
    }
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

    /// Sound forward Euclidean division `self div_euclid other` over nonzero divisors,
    /// refining the quotient congruence via `div_euclid_congruence`.
    ///
    /// Returns `None` when `other` contains only `0`.
    #[must_use]
    pub fn div_euclid(&self, other: &Self) -> Option<Self> {
        let interval = self.interval().div_euclid(other.interval());
        if interval.is_empty() {
            return None;
        }
        let congruence = div_euclid_congruence(self.congruence(), other.congruence());
        Self::reduce(interval, congruence, None)
    }

    /// Sound forward Euclidean remainder `self rem_euclid other` (`0 <= r < |d|`),
    /// preserving modular congruence via `rem_euclid_congruence`.
    ///
    /// Returns `None` when `other` contains only `0`.
    #[must_use]
    pub fn rem_euclid(&self, other: &Self) -> Option<Self> {
        let interval = self.interval().rem_euclid(other.interval());
        if interval.is_empty() {
            return None;
        }
        let congruence = rem_euclid_congruence(self.congruence(), other.congruence());
        Self::reduce(interval, congruence, None)
    }
}

/// Filters `set` against `(interval, congruence)` in `O(log |set| + |window|)`
/// and computes its exact `(interval, congruence)` hull with early-exit GCD.
pub(crate) fn reduce_finite_hull(
    interval: &Interval,
    congruence: &Congruence,
    set: FiniteSet<Int>,
) -> Option<(Interval, Congruence, FiniteSet<Int>)> {
    let filtered = if interval.is_top() && congruence.is_top() {
        set
    } else {
        let slice = set.as_slice();
        let start = match interval.lo() {
            Some(Bound::Finite(a)) => slice.partition_point(|x| x < a),
            _ => 0,
        };
        let end = match interval.hi() {
            Some(Bound::Finite(b)) => slice.partition_point(|x| x <= b),
            _ => slice.len(),
        };
        let windowed = &slice[start..end.max(start)];
        if congruence.is_top() {
            FiniteSet::from_sorted_unique_vec(windowed.to_vec())
        } else {
            FiniteSet::from_sorted_unique_vec(
                windowed
                    .iter()
                    .filter(|x| congruence.contains(x))
                    .cloned()
                    .collect(),
            )
        }
    };
    let (Some(min), Some(max)) = (filtered.min(), filtered.max()) else {
        return None;
    };
    let tight_iv = Interval::closed(Bound::Finite(min.clone()), Bound::Finite(max.clone()));
    let mut g = Int::zero();
    for elem in filtered.iter().skip(1) {
        g = zed_num::gcd(&g, &elem.sub(min));
        if g == Int::one() {
            break;
        }
    }
    let tight_cong = if g.is_zero() {
        Congruence::singleton(min.clone())
    } else if g == Int::one() {
        Congruence::top()
    } else {
        Congruence::new(g, min.clone())
    };
    Some((tight_iv, tight_cong, filtered))
}

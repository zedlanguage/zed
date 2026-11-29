//! Exact unbounded integer refinement domains: intervals, congruences, and reduced products.
//!
//! All interval bounds and congruence moduli use arbitrary-precision [`Int`]
//! with zero `i64` truncation caps or result-changing iteration limits.

use std::cmp::Ordering;

use zed_num::Int;

/// Lower or upper bound of an integer [`Interval`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Bound {
    /// Negative infinity (`-∞`).
    NegInf,
    /// Exact inclusive integer endpoint.
    Finite(Int),
    /// Positive infinity (`+∞`).
    PosInf,
}

impl Ord for Bound {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::NegInf, Self::NegInf) | (Self::PosInf, Self::PosInf) => Ordering::Equal,
            (Self::NegInf, _) | (_, Self::PosInf) => Ordering::Less,
            (Self::PosInf, _) | (_, Self::NegInf) => Ordering::Greater,
            (Self::Finite(a), Self::Finite(b)) => a.cmp(b),
        }
    }
}

impl PartialOrd for Bound {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Closed exact integer interval `[lo, hi]` or the empty set.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Interval {
    /// Bottom element (`∅`).
    Empty,
    /// Non-empty closed interval `[lo, hi]` with invariant `lo <= hi`.
    Range {
        /// Inclusive lower bound.
        lo: Bound,
        /// Inclusive upper bound.
        hi: Bound,
    },
}

impl Interval {
    /// Top interval `(-∞, +∞)`.
    #[must_use]
    pub const fn top() -> Self {
        Self::Range {
            lo: Bound::NegInf,
            hi: Bound::PosInf,
        }
    }

    /// Singleton interval `[n, n]`.
    #[must_use]
    pub fn singleton(n: Int) -> Self {
        Self::Range {
            lo: Bound::Finite(n.clone()),
            hi: Bound::Finite(n),
        }
    }

    /// Builds `[lo, hi]`, returning [`Self::Empty`] if `lo > hi`.
    #[must_use]
    pub fn closed(lo: Bound, hi: Bound) -> Self {
        if lo > hi {
            Self::Empty
        } else {
            Self::Range { lo, hi }
        }
    }

    /// Returns `true` when this interval contains no integers.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        matches!(self, Self::Empty)
    }

    /// Returns `true` if `value` lies inside `self`.
    #[must_use]
    pub fn contains(&self, value: &Int) -> bool {
        match self {
            Self::Empty => false,
            Self::Range { lo, hi } => {
                let b = Bound::Finite(value.clone());
                *lo <= b && b <= *hi
            }
        }
    }

    /// Returns `true` if `self ⊆ other`.
    #[must_use]
    pub fn is_subset_of(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Empty, _) => true,
            (_, Self::Empty) => false,
            (Self::Range { lo: l1, hi: h1 }, Self::Range { lo: l2, hi: h2 }) => {
                l2 <= l1 && h1 <= h2
            }
        }
    }

    /// Least upper bound (convex hull) `self ⊔ other`.
    #[must_use]
    pub fn join(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Empty, x) | (x, Self::Empty) => x.clone(),
            (Self::Range { lo: l1, hi: h1 }, Self::Range { lo: l2, hi: h2 }) => Self::Range {
                lo: l1.min(l2).clone(),
                hi: h1.max(h2).clone(),
            },
        }
    }

    /// Greatest lower bound (exact intersection) `self ⊓ other`.
    #[must_use]
    pub fn meet(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Empty, _) | (_, Self::Empty) => Self::Empty,
            (Self::Range { lo: l1, hi: h1 }, Self::Range { lo: l2, hi: h2 }) => {
                Self::closed(l1.max(l2).clone(), h1.min(h2).clone())
            }
        }
    }

    /// Exact forward interval addition `self + other`.
    #[must_use]
    pub fn add(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Empty, _) | (_, Self::Empty) => Self::Empty,
            (Self::Range { lo: l1, hi: h1 }, Self::Range { lo: l2, hi: h2 }) => Self::Range {
                lo: add_lower(l1, l2),
                hi: add_upper(h1, h2),
            },
        }
    }
}

fn add_lower(a: &Bound, b: &Bound) -> Bound {
    match (a, b) {
        (Bound::Finite(x), Bound::Finite(y)) => Bound::Finite(x.add(y)),
        _ => Bound::NegInf,
    }
}

fn add_upper(a: &Bound, b: &Bound) -> Bound {
    match (a, b) {
        (Bound::Finite(x), Bound::Finite(y)) => Bound::Finite(x.add(y)),
        _ => Bound::PosInf,
    }
}

/// Linear congruence `x ≡ residue (mod modulus)` with `modulus >= 0`.
///
/// `modulus == 0` represents the singleton `{residue}`; `modulus == 1` represents
/// all integers `ℤ`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Congruence {
    /// Non-negative modulus.
    pub modulus: Int,
    /// Canonical residue (`0 <= residue < modulus` when `modulus > 0`).
    pub residue: Int,
}

impl Congruence {
    /// Top congruence `ℤ` (`modulus = 1, residue = 0`).
    #[must_use]
    pub fn top() -> Self {
        Self {
            modulus: Int::one(),
            residue: Int::zero(),
        }
    }

    /// Constructs a canonical congruence `x ≡ residue (mod |modulus|)`.
    #[must_use]
    pub fn new(modulus: Int, residue: Int) -> Self {
        let m = modulus.abs();
        if m.is_zero() {
            Self {
                modulus: m,
                residue,
            }
        } else {
            let r = residue.rem_positive(&m).unwrap_or_else(|_| Int::zero());
            Self {
                modulus: m,
                residue: r,
            }
        }
    }

    /// Returns `true` if `value` satisfies this congruence.
    #[must_use]
    pub fn contains(&self, value: &Int) -> bool {
        if self.modulus.is_zero() {
            *value == self.residue
        } else {
            value
                .rem_positive(&self.modulus)
                .is_ok_and(|r| r == self.residue)
        }
    }
}

/// Reduced product of an exact [`Interval`] and [`Congruence`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct DomainProduct {
    /// Interval component.
    pub interval: Interval,
    /// Congruence component.
    pub congruence: Congruence,
}

impl DomainProduct {
    /// Tightens finite interval endpoints to the nearest integers satisfying `congruence`.
    #[must_use]
    pub fn reduce(interval: Interval, congruence: Congruence) -> Self {
        let Interval::Range { lo, hi } = interval else {
            return Self {
                interval: Interval::Empty,
                congruence,
            };
        };
        if congruence.modulus.is_zero() {
            let single = Interval::singleton(congruence.residue.clone());
            let tight = Interval::Range { lo, hi }.meet(&single);
            return Self {
                interval: tight,
                congruence,
            };
        }
        let m = &congruence.modulus;
        let r = &congruence.residue;
        let new_lo = match lo {
            Bound::Finite(a) => {
                let rem = a.sub(r).rem_positive(m).unwrap_or_else(|_| Int::zero());
                if rem.is_zero() {
                    Bound::Finite(a)
                } else {
                    Bound::Finite(a.add(&m.sub(&rem)))
                }
            }
            other => other,
        };
        let new_hi = match hi {
            Bound::Finite(b) => {
                let rem = b.sub(r).rem_positive(m).unwrap_or_else(|_| Int::zero());
                Bound::Finite(b.sub(&rem))
            }
            other => other,
        };
        Self {
            interval: Interval::closed(new_lo, new_hi),
            congruence,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bound_and_interval_lattice_operations_cover_all_cases() {
        assert!(Bound::NegInf < Bound::Finite(Int::from(0)));
        assert!(Bound::Finite(Int::from(0)) < Bound::PosInf);
        assert_eq!(Bound::NegInf.cmp(&Bound::NegInf), Ordering::Equal);
        assert_eq!(Bound::PosInf.cmp(&Bound::PosInf), Ordering::Equal);
        assert_eq!(
            Bound::PosInf.partial_cmp(&Bound::NegInf),
            Some(Ordering::Greater)
        );

        let top = Interval::top();
        assert!(!top.is_empty());
        assert!(top.contains(&Int::from(123)));
        assert!(!Interval::Empty.contains(&Int::from(0)));
        assert!(Interval::Empty.is_subset_of(&top));
        assert!(!top.is_subset_of(&Interval::Empty));

        let a = Interval::closed(Bound::Finite(Int::from(1)), Bound::Finite(Int::from(5)));
        let b = Interval::closed(Bound::Finite(Int::from(4)), Bound::Finite(Int::from(9)));
        let bad = Interval::closed(Bound::Finite(Int::from(5)), Bound::Finite(Int::from(1)));
        assert!(bad.is_empty());
        assert_eq!(a.join(&Interval::Empty), a);
        assert_eq!(Interval::Empty.join(&b), b);
        assert_eq!(
            a.join(&b),
            Interval::closed(Bound::Finite(Int::from(1)), Bound::Finite(Int::from(9)))
        );
        assert_eq!(a.meet(&Interval::Empty), Interval::Empty);
        assert_eq!(
            a.meet(&b),
            Interval::closed(Bound::Finite(Int::from(4)), Bound::Finite(Int::from(5)))
        );
        assert_eq!(a.add(&Interval::Empty), Interval::Empty);
        assert_eq!(
            a.add(&b),
            Interval::closed(Bound::Finite(Int::from(5)), Bound::Finite(Int::from(14)))
        );
        assert_eq!(a.add(&top), top);
    }

    #[test]
    fn congruence_and_reduced_product_cover_all_cases() {
        let c_top = Congruence::top();
        assert!(c_top.contains(&Int::from(-7)));

        let exact = Congruence::new(Int::zero(), Int::from(5));
        assert!(exact.contains(&Int::from(5)));
        assert!(!exact.contains(&Int::from(6)));

        let even = Congruence::new(Int::from(-2), Int::zero());
        assert!(even.contains(&Int::from(4)));
        assert!(!even.contains(&Int::from(3)));

        let a = Interval::closed(Bound::Finite(Int::from(1)), Bound::Finite(Int::from(5)));
        let prod = DomainProduct::reduce(a, even.clone());
        assert_eq!(
            prod.interval,
            Interval::closed(Bound::Finite(Int::from(2)), Bound::Finite(Int::from(4)))
        );
        let exact_lo = DomainProduct::reduce(
            Interval::closed(Bound::Finite(Int::from(2)), Bound::PosInf),
            even.clone(),
        );
        assert_eq!(
            exact_lo.interval,
            Interval::closed(Bound::Finite(Int::from(2)), Bound::PosInf)
        );
        let inf_both = DomainProduct::reduce(Interval::top(), even);
        assert_eq!(inf_both.interval, Interval::top());

        let empty_in = DomainProduct::reduce(Interval::Empty, c_top);
        assert!(empty_in.interval.is_empty());

        let singleton_match = DomainProduct::reduce(
            Interval::closed(Bound::Finite(Int::from(1)), Bound::Finite(Int::from(10))),
            exact,
        );
        assert_eq!(singleton_match.interval, Interval::singleton(Int::from(5)));

        let empty_prod = DomainProduct::reduce(
            Interval::singleton(Int::from(3)),
            Congruence::new(Int::from(2), Int::zero()),
        );
        assert!(empty_prod.interval.is_empty());
    }
}

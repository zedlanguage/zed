//! Exact unbounded integer interval domain (`[lo, hi]` or empty).
//!
//! All endpoints use arbitrary-precision [`Int`] via [`Bound`] with sound
//! forward transfer functions (`+`, `-`, `*`, `div_floor`, `div_euclid`,
//! `rem_euclid`, `pow`, `min`, `max`, `abs`, `neg`) and Cousot–Cousot widening/narrowing.

use std::fmt;

use zed_num::Int;

use crate::bound::Bound;
use crate::interval_ops::{div_same_sign, pow_interval};

/// Alias for [`Interval`] emphasizing exact unbounded integer semantics.
pub type IntInterval = Interval;

/// Closed exact integer interval `[lo, hi]` or the empty set.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub enum Interval {
    /// Bottom element (`∅`).
    #[default]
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
    /// Empty (bottom) interval `∅`.
    #[must_use]
    pub const fn empty() -> Self {
        Self::Empty
    }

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

    /// Builds `[lo, hi]`, returning [`Self::Empty`] if `lo > hi` or if either
    /// endpoint excludes every finite integer (`lo == +∞` or `hi == -∞`).
    #[must_use]
    pub fn closed(lo: Bound, hi: Bound) -> Self {
        if lo > hi || matches!(lo, Bound::PosInf) || matches!(hi, Bound::NegInf) {
            Self::Empty
        } else {
            Self::Range { lo, hi }
        }
    }

    /// Convenience constructor for finite `[lo, hi]` from `i64` bounds.
    #[must_use]
    pub fn from_i64(lo: i64, hi: i64) -> Self {
        Self::closed(Bound::Finite(Int::from(lo)), Bound::Finite(Int::from(hi)))
    }

    /// Half-bounded interval `[lo, +∞)`.
    #[must_use]
    pub const fn at_least(lo: Int) -> Self {
        Self::Range {
            lo: Bound::Finite(lo),
            hi: Bound::PosInf,
        }
    }

    /// Half-bounded interval `(-∞, hi]`.
    #[must_use]
    pub const fn at_most(hi: Int) -> Self {
        Self::Range {
            lo: Bound::NegInf,
            hi: Bound::Finite(hi),
        }
    }

    /// Returns `true` when this interval contains no integers.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        matches!(self, Self::Empty)
    }

    /// Returns `true` when this interval is `(-∞, +∞)`.
    #[must_use]
    pub const fn is_top(&self) -> bool {
        matches!(
            self,
            Self::Range {
                lo: Bound::NegInf,
                hi: Bound::PosInf
            }
        )
    }

    /// Returns the lower bound, or `None` if empty.
    #[must_use]
    pub const fn lo(&self) -> Option<&Bound> {
        match self {
            Self::Empty => None,
            Self::Range { lo, .. } => Some(lo),
        }
    }

    /// Returns the upper bound, or `None` if empty.
    #[must_use]
    pub const fn hi(&self) -> Option<&Bound> {
        match self {
            Self::Empty => None,
            Self::Range { hi, .. } => Some(hi),
        }
    }

    /// Returns the sole integer contained in this interval if it is a singleton.
    #[must_use]
    pub fn as_singleton(&self) -> Option<&Int> {
        match self {
            Self::Range {
                lo: Bound::Finite(a),
                hi: Bound::Finite(b),
            } if a == b => Some(a),
            _ => None,
        }
    }

    /// Returns the exact cardinality (`0` if empty, `hi - lo + 1` if finite, `None` if unbounded).
    #[must_use]
    pub fn width(&self) -> Option<Int> {
        match self {
            Self::Empty => Some(Int::zero()),
            Self::Range {
                lo: Bound::Finite(a),
                hi: Bound::Finite(b),
            } => Some(b.sub(a).add(&Int::one())),
            Self::Range { .. } => None,
        }
    }

    /// Returns `true` if `value` lies inside `self`.
    #[must_use]
    pub fn contains(&self, value: &Int) -> bool {
        match self {
            Self::Empty => false,
            Self::Range { lo, hi } => {
                let ge_lo = match lo {
                    Bound::NegInf => true,
                    Bound::Finite(a) => value >= a,
                    Bound::PosInf => false,
                };
                let le_hi = match hi {
                    Bound::PosInf => true,
                    Bound::Finite(b) => value <= b,
                    Bound::NegInf => false,
                };
                ge_lo && le_hi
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

    /// Cousot–Cousot widening `self ∇ next` ensuring convergence in at most 2 steps.
    #[must_use]
    pub fn widen(&self, next: &Self) -> Self {
        self.widen_with(next, &[])
    }

    /// Landmark-guided widening `self ∇_L next` in `O(log |landmarks|)` per call.
    ///
    /// Precondition: `landmarks` is sorted ascending. When the upper bound grows
    /// (`next.hi > self.hi`), it advances to the smallest landmark `>= next.hi`
    /// (or `+∞` if none exists). Symmetrically, when the lower bound decreases
    /// (`next.lo < self.lo`), it retreats to the largest landmark `<= next.lo`
    /// (or `-∞` if none exists).
    #[must_use]
    pub fn widen_with(&self, next: &Self, landmarks: &[Int]) -> Self {
        match (self, next) {
            (Self::Empty, x) | (x, Self::Empty) => x.clone(),
            (Self::Range { lo: l1, hi: h1 }, Self::Range { lo: l2, hi: h2 }) => {
                let lo = if l2 < l1 {
                    match l2 {
                        Bound::Finite(v) => {
                            let idx = landmarks.partition_point(|lm| lm <= v);
                            if idx > 0 {
                                Bound::Finite(landmarks[idx - 1].clone())
                            } else {
                                Bound::NegInf
                            }
                        }
                        Bound::NegInf | Bound::PosInf => Bound::NegInf,
                    }
                } else {
                    l1.clone()
                };
                let hi = if h2 > h1 {
                    match h2 {
                        Bound::Finite(v) => {
                            let idx = landmarks.partition_point(|lm| lm < v);
                            if idx < landmarks.len() {
                                Bound::Finite(landmarks[idx].clone())
                            } else {
                                Bound::PosInf
                            }
                        }
                        Bound::PosInf | Bound::NegInf => Bound::PosInf,
                    }
                } else {
                    h1.clone()
                };
                Self::Range { lo, hi }
            }
        }
    }

    /// Cousot–Cousot narrowing `self Δ next` recovering finite endpoints from `±∞`.
    #[must_use]
    pub fn narrow(&self, next: &Self) -> Self {
        match (self, next) {
            (Self::Empty, _) | (_, Self::Empty) => Self::Empty,
            (Self::Range { lo: l1, hi: h1 }, Self::Range { lo: l2, hi: h2 }) => {
                let lo = if matches!(l1, Bound::NegInf) {
                    l2.clone()
                } else {
                    l1.clone()
                };
                let hi = if matches!(h1, Bound::PosInf) {
                    h2.clone()
                } else {
                    h1.clone()
                };
                Self::closed(lo, hi)
            }
        }
    }

    /// Exact forward negation `-self`.
    #[must_use]
    pub fn neg(&self) -> Self {
        match self {
            Self::Empty => Self::Empty,
            Self::Range { lo, hi } => Self::Range {
                lo: hi.neg(),
                hi: lo.neg(),
            },
        }
    }

    /// Exact forward absolute value `|self|`.
    #[must_use]
    pub fn abs(&self) -> Self {
        match self {
            Self::Empty => Self::Empty,
            Self::Range { lo, hi } => {
                let zero = Bound::Finite(Int::zero());
                if *lo >= zero {
                    self.clone()
                } else if *hi <= zero {
                    self.neg()
                } else {
                    Self::Range {
                        lo: zero,
                        hi: lo.neg().max(hi.clone()),
                    }
                }
            }
        }
    }

    /// Exact forward interval addition `self + other`.
    #[must_use]
    pub fn add(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Empty, _) | (_, Self::Empty) => Self::Empty,
            (Self::Range { lo: l1, hi: h1 }, Self::Range { lo: l2, hi: h2 }) => Self::Range {
                lo: l1.add_lower(l2),
                hi: h1.add_upper(h2),
            },
        }
    }

    /// Exact forward interval subtraction `self - other`.
    #[must_use]
    pub fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    /// Exact forward interval multiplication `self * other`.
    #[must_use]
    pub fn mul(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Empty, _) | (_, Self::Empty) => Self::Empty,
            (Self::Range { lo: l1, hi: h1 }, Self::Range { lo: l2, hi: h2 }) => {
                let c0 = l1.mul_endpoint(l2);
                let c1 = l1.mul_endpoint(h2);
                let c2 = h1.mul_endpoint(l2);
                let c3 = h1.mul_endpoint(h2);
                let lo = c0.clone().min(c1.clone()).min(c2.clone()).min(c3.clone());
                let hi = c0.max(c1).max(c2).max(c3);
                Self::Range { lo, hi }
            }
        }
    }

    /// Sound forward floor division `floor(self / other)` over nonzero divisors.
    ///
    /// Returns [`Self::Empty`] when either operand is empty or `other == [0, 0]`.
    #[must_use]
    pub fn div_floor(&self, other: &Self) -> Self {
        let Self::Range { lo: l1, hi: h1 } = self else {
            return Self::Empty;
        };
        if other.is_empty() {
            return Self::Empty;
        }
        let pos_part = other.meet(&Self::at_least(Int::one()));
        let neg_part = other.meet(&Self::at_most(Int::from(-1)));
        let res_pos = match pos_part {
            Self::Empty => Self::Empty,
            Self::Range { lo: c, hi: d } => div_same_sign(l1, h1, &c, &d, true),
        };
        let res_neg = match neg_part {
            Self::Empty => Self::Empty,
            Self::Range { lo: c, hi: d } => div_same_sign(l1, h1, &c, &d, false),
        };
        res_pos.join(&res_neg)
    }

    /// Sound forward Euclidean division `self.div_euclid(other)` over nonzero divisors,
    /// matching [`Int::div_euclid`] (`a = q * b + r` with `0 <= r < |b|`).
    ///
    /// For `b > 0`, `a.div_euclid(b) == a.div_floor(b)`.
    /// For `b < 0`, `a.div_euclid(b) == -(a.div_floor(-b))`.
    /// Returns [`Self::Empty`] when either operand is empty or `other == [0, 0]`.
    #[must_use]
    pub fn div_euclid(&self, other: &Self) -> Self {
        let Self::Range { lo: l1, hi: h1 } = self else {
            return Self::Empty;
        };
        if other.is_empty() {
            return Self::Empty;
        }
        let pos_part = other.meet(&Self::at_least(Int::one()));
        let neg_part = other.meet(&Self::at_most(Int::from(-1)));
        let res_pos = match pos_part {
            Self::Empty => Self::Empty,
            Self::Range { lo: c, hi: d } => div_same_sign(l1, h1, &c, &d, true),
        };
        let res_neg = match neg_part.neg() {
            Self::Empty => Self::Empty,
            Self::Range { lo: c, hi: d } => div_same_sign(l1, h1, &c, &d, true).neg(),
        };
        res_pos.join(&res_neg)
    }

    /// Sound forward Euclidean remainder `self rem_euclid other` (`0 <= r < |d|`).
    #[must_use]
    pub fn rem_euclid(&self, other: &Self) -> Self {
        let Self::Range { lo: l1, hi: h1 } = self else {
            return Self::Empty;
        };
        if other.is_empty() || other.as_singleton().is_some_and(Int::is_zero) {
            return Self::Empty;
        }
        if let (Some(a), Some(b)) = (self.as_singleton(), other.as_singleton()) {
            return a.rem_euclid(b).map_or(Self::Empty, Self::singleton);
        }
        if let Some(m) = other.as_singleton() {
            let m_abs = m.abs();
            if let (Bound::Finite(a), Bound::Finite(b)) = (l1, h1)
                && a.div_floor(&m_abs) == b.div_floor(&m_abs)
            {
                let ra = a.rem_euclid(&m_abs).unwrap_or_default();
                let rb = b.rem_euclid(&m_abs).unwrap_or_default();
                return Self::closed(Bound::Finite(ra), Bound::Finite(rb));
            }
            return Self::closed(
                Bound::Finite(Int::zero()),
                Bound::Finite(m_abs.sub(&Int::one())),
            );
        }
        let max_d = other.abs();
        let hi_from_d = match max_d.hi() {
            Some(Bound::Finite(d)) => Bound::Finite(d.sub(&Int::one())),
            _ => Bound::PosInf,
        };
        let hi = if *l1 >= Bound::Finite(Int::zero()) {
            hi_from_d.min(h1.clone())
        } else {
            hi_from_d
        };
        Self::closed(Bound::Finite(Int::zero()), hi)
    }

    /// Sound forward integer exponentiation `self ^ exp` (`0^0 == 1`).
    ///
    /// Exact whenever endpoint powers fit within [`zed_num::DEFAULT_POW_MAX_BITS`],
    /// and conservatively sound (widening overflowing outer endpoints to `±∞`) otherwise.
    #[must_use]
    pub fn pow(&self, exp: u32) -> Self {
        pow_interval(self, exp)
    }

    /// Exact forward `min(self, other)`.
    #[must_use]
    pub fn min(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Empty, _) | (_, Self::Empty) => Self::Empty,
            (Self::Range { lo: l1, hi: h1 }, Self::Range { lo: l2, hi: h2 }) => Self::Range {
                lo: l1.min(l2).clone(),
                hi: h1.min(h2).clone(),
            },
        }
    }

    /// Exact forward `max(self, other)`.
    #[must_use]
    pub fn max(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Empty, _) | (_, Self::Empty) => Self::Empty,
            (Self::Range { lo: l1, hi: h1 }, Self::Range { lo: l2, hi: h2 }) => Self::Range {
                lo: l1.max(l2).clone(),
                hi: h1.max(h2).clone(),
            },
        }
    }
}

impl fmt::Display for Interval {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Empty => write!(f, "empty"),
            Self::Range { lo, hi } => write!(f, "[{lo}, {hi}]"),
        }
    }
}

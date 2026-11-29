//! Exact IEEE 754 `totalOrder` floating-point interval domain over
//! [`CanonF64`], [`CanonF32`], [`CanonF16`], and [`CanonBf16`].
//!
//! Explicitly tracks `-0.0`, `+0.0`, `-Inf`, `+Inf`, and `NaN` with sound
//! outward-rounded forward arithmetic (`+`, `-`, `*`, `neg`, `abs`, `min`, `max`).

use std::fmt;

use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64};

mod carrier;
pub use carrier::CanonFloat;

/// Exact canonical float interval over IEEE 754 binary64 (`f64`).
pub type FloatInterval64 = FloatInterval<CanonF64>;
/// Exact canonical float interval over IEEE 754 binary32 (`f32`).
pub type FloatInterval32 = FloatInterval<CanonF32>;
/// Exact canonical float interval over IEEE 754 binary16 (`f16`).
pub type FloatInterval16 = FloatInterval<CanonF16>;
/// Exact canonical float interval over IEEE bfloat16 (`bf16`).
pub type FloatIntervalBf16 = FloatInterval<CanonBf16>;

/// Exact IEEE 754 `totalOrder` floating-point interval plus explicit `NaN` flag.
///
/// Invariant: whenever `bounds` is `Some((lo, hi))`, neither `lo` nor `hi` is
/// `NaN` and `lo <= hi` in IEEE 754 `totalOrder` (`-Inf < -0.0 < +0.0 < +Inf`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FloatInterval<F: CanonFloat> {
    bounds: Option<(F, F)>,
    may_nan: bool,
}

impl<F: CanonFloat> Default for FloatInterval<F> {
    fn default() -> Self {
        Self::empty()
    }
}

impl<F: CanonFloat> FloatInterval<F> {
    /// Empty (bottom) float interval `∅`.
    #[must_use]
    pub const fn empty() -> Self {
        Self {
            bounds: None,
            may_nan: false,
        }
    }

    /// Top float interval `[-Inf, +Inf] ∪ {NaN}`.
    #[must_use]
    pub fn top() -> Self {
        Self {
            bounds: Some((F::neg_inf(), F::pos_inf())),
            may_nan: true,
        }
    }

    /// Interval containing only canonical `NaN`.
    #[must_use]
    pub const fn nan_only() -> Self {
        Self {
            bounds: None,
            may_nan: true,
        }
    }

    /// Singleton float interval `{v}` (handles `-0.0`, `+0.0`, `±Inf`, and `NaN`).
    #[must_use]
    pub fn singleton(v: F) -> Self {
        if v.is_nan() {
            Self::nan_only()
        } else {
            Self {
                bounds: Some((v, v)),
                may_nan: false,
            }
        }
    }

    /// Closed `totalOrder` interval `[lo, hi]` with optional `NaN` inclusion.
    #[must_use]
    pub fn closed(lo: F, hi: F, may_nan: bool) -> Self {
        if lo.is_nan() || hi.is_nan() || lo > hi {
            Self {
                bounds: None,
                may_nan,
            }
        } else {
            Self {
                bounds: Some((lo, hi)),
                may_nan,
            }
        }
    }

    /// Returns `true` when this interval contains no float values (not even `NaN`).
    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.bounds.is_none() && !self.may_nan
    }

    /// Returns the non-NaN `totalOrder` bounds `(lo, hi)`, if any.
    #[must_use]
    pub const fn bounds(self) -> Option<(F, F)> {
        self.bounds
    }

    /// Returns `true` when `NaN` may belong to this interval.
    #[must_use]
    pub const fn may_nan(self) -> bool {
        self.may_nan
    }

    /// Returns `true` when `-0.0` belongs to this interval.
    #[must_use]
    pub fn may_neg_zero(self) -> bool {
        self.contains(F::neg_zero())
    }

    /// Returns `true` when `+0.0` belongs to this interval.
    #[must_use]
    pub fn may_pos_zero(self) -> bool {
        self.contains(F::pos_zero())
    }

    /// Returns `true` when `-Inf` belongs to this interval.
    #[must_use]
    pub fn may_neg_inf(self) -> bool {
        self.contains(F::neg_inf())
    }

    /// Returns `true` when `+Inf` belongs to this interval.
    #[must_use]
    pub fn may_pos_inf(self) -> bool {
        self.contains(F::pos_inf())
    }

    /// Returns `true` when every member of this interval is finite (no `NaN`, no `±Inf`).
    #[must_use]
    pub fn is_finite_only(self) -> bool {
        !self.may_nan && !self.may_neg_inf() && !self.may_pos_inf()
    }

    /// Returns `true` when `value` lies inside this interval.
    #[must_use]
    pub fn contains(self, value: F) -> bool {
        if value.is_nan() {
            self.may_nan
        } else {
            self.bounds
                .is_some_and(|(lo, hi)| lo <= value && value <= hi)
        }
    }

    /// Returns `true` when `self ⊆ other`.
    #[must_use]
    pub fn is_subset_of(self, other: Self) -> bool {
        if self.may_nan && !other.may_nan {
            return false;
        }
        match (self.bounds, other.bounds) {
            (None, _) => true,
            (Some(_), None) => false,
            (Some((l1, h1)), Some((l2, h2))) => l2 <= l1 && h1 <= h2,
        }
    }

    /// Least upper bound `self ⊔ other`.
    #[must_use]
    pub fn join(self, other: Self) -> Self {
        let bounds = match (self.bounds, other.bounds) {
            (None, b) | (b, None) => b,
            (Some((l1, h1)), Some((l2, h2))) => Some((l1.min(l2), h1.max(h2))),
        };
        Self {
            bounds,
            may_nan: self.may_nan || other.may_nan,
        }
    }

    /// Greatest lower bound `self ⊓ other`.
    #[must_use]
    pub fn meet(self, other: Self) -> Self {
        let bounds = match (self.bounds, other.bounds) {
            (Some((l1, h1)), Some((l2, h2))) => {
                let lo = l1.max(l2);
                let hi = h1.min(h2);
                (lo <= hi).then_some((lo, hi))
            }
            _ => None,
        };
        Self {
            bounds,
            may_nan: self.may_nan && other.may_nan,
        }
    }

    /// Widening `self ∇ next` expanding growing bounds directly to `±Inf`.
    #[must_use]
    pub fn widen(self, next: Self) -> Self {
        let bounds = match (self.bounds, next.bounds) {
            (None, b) => b,
            (b, None) => b,
            (Some((l1, h1)), Some((l2, h2))) => Some((
                if l2 < l1 { F::neg_inf() } else { l1 },
                if h2 > h1 { F::pos_inf() } else { h1 },
            )),
        };
        Self {
            bounds,
            may_nan: self.may_nan || next.may_nan,
        }
    }

    /// Exact forward negation `-self`.
    #[must_use]
    pub fn neg(&self) -> Self {
        Self {
            bounds: self.bounds.map(|(lo, hi)| (hi.neg(), lo.neg())),
            may_nan: self.may_nan,
        }
    }

    /// Exact forward absolute value `|self|`.
    #[must_use]
    pub fn abs(self) -> Self {
        let bounds = self.bounds.map(|(lo, hi)| {
            if lo >= F::pos_zero() {
                (lo, hi)
            } else if hi <= F::neg_zero() {
                (hi.abs(), lo.abs())
            } else {
                (F::pos_zero(), lo.abs().max(hi.abs()))
            }
        });
        Self {
            bounds,
            may_nan: self.may_nan,
        }
    }

    /// Sound outward-rounded forward addition `self + other`.
    #[must_use]
    pub fn add(&self, other: &Self) -> Self {
        if self.is_empty() || other.is_empty() {
            return Self::empty();
        }
        let mut may_nan = self.may_nan || other.may_nan;
        let (Some((l1, h1)), Some((l2, h2))) = (self.bounds, other.bounds) else {
            return Self {
                bounds: None,
                may_nan,
            };
        };
        if (l1 == F::pos_inf() && h2 == F::neg_inf()) || (h1 == F::neg_inf() && l2 == F::pos_inf())
        {
            return Self {
                bounds: None,
                may_nan: true,
            };
        }
        if (l1 == F::neg_inf() && h2 == F::pos_inf()) || (h1 == F::pos_inf() && l2 == F::neg_inf())
        {
            may_nan = true;
        }
        let lo = add_endpoint_down(l1, l2);
        let hi = add_endpoint_up(h1, h2);
        Self {
            bounds: Some((lo, hi)),
            may_nan,
        }
    }

    /// Sound outward-rounded forward subtraction `self - other`.
    #[must_use]
    pub fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    /// Sound outward-rounded forward multiplication `self * other`.
    #[must_use]
    pub fn mul(&self, other: &Self) -> Self {
        if self.is_empty() || other.is_empty() {
            return Self::empty();
        }
        let mut may_nan = self.may_nan || other.may_nan;
        let (Some((l1, h1)), Some((l2, h2))) = (self.bounds, other.bounds) else {
            return Self {
                bounds: None,
                may_nan,
            };
        };
        let a_zero = self.may_neg_zero() || self.may_pos_zero();
        let b_zero = other.may_neg_zero() || other.may_pos_zero();
        let a_inf = self.may_neg_inf() || self.may_pos_inf();
        let b_inf = other.may_neg_inf() || other.may_pos_inf();
        if (a_zero && b_inf) || (b_zero && a_inf) {
            may_nan = true;
        }
        let pairs = [(l1, l2), (l1, h2), (h1, l2), (h1, h2)];
        let mut lo = F::pos_inf();
        let mut hi = F::neg_inf();
        for (a, b) in pairs {
            if let Some((d, u)) = mul_endpoint_bounds(a, b) {
                lo = lo.min(d);
                hi = hi.max(u);
            }
        }
        include_zero_products(*self, *other, &mut lo, &mut hi);
        include_zero_products(*other, *self, &mut lo, &mut hi);
        Self {
            bounds: (lo <= hi).then_some((lo, hi)),
            may_nan: may_nan || lo > hi,
        }
    }

    /// Exact forward IEEE 754-2019 NaN-propagating `minimum` (ordering `-0.0 < +0.0`),
    /// distinct from `totalOrder` `Ord::min`.
    #[must_use]
    pub fn min(self, other: Self) -> Self {
        if self.is_empty() || other.is_empty() {
            return Self::empty();
        }
        let bounds = match (self.bounds, other.bounds) {
            (Some((l1, h1)), Some((l2, h2))) => Some((l1.min(l2), h1.min(h2))),
            _ => None,
        };
        Self {
            bounds,
            may_nan: self.may_nan || other.may_nan,
        }
    }

    /// Exact forward IEEE 754-2019 NaN-propagating `maximum` (ordering `-0.0 < +0.0`),
    /// distinct from `totalOrder` `Ord::max`.
    #[must_use]
    pub fn max(self, other: Self) -> Self {
        if self.is_empty() || other.is_empty() {
            return Self::empty();
        }
        let bounds = match (self.bounds, other.bounds) {
            (Some((l1, h1)), Some((l2, h2))) => Some((l1.max(l2), h1.max(h2))),
            _ => None,
        };
        Self {
            bounds,
            may_nan: self.may_nan || other.may_nan,
        }
    }
}

fn include_zero_products<F: CanonFloat>(
    zero_side: FloatInterval<F>,
    other: FloatInterval<F>,
    lo: &mut F,
    hi: &mut F,
) {
    let Some((ol, oh)) = other.bounds else {
        return;
    };
    let has_fin_neg = ol <= F::neg_zero() && oh > F::neg_inf();
    let has_fin_pos = oh >= F::pos_zero() && ol < F::pos_inf();
    let prod_neg_zero =
        (zero_side.may_pos_zero() && has_fin_neg) || (zero_side.may_neg_zero() && has_fin_pos);
    let prod_pos_zero =
        (zero_side.may_pos_zero() && has_fin_pos) || (zero_side.may_neg_zero() && has_fin_neg);
    if prod_neg_zero {
        *lo = (*lo).min(F::neg_zero());
        *hi = (*hi).max(F::neg_zero());
    }
    if prod_pos_zero {
        *lo = (*lo).min(F::pos_zero());
        *hi = (*hi).max(F::pos_zero());
    }
}

fn add_endpoint_down<F: CanonFloat>(a: F, b: F) -> F {
    let af = a.to_f64();
    let bf = b.to_f64();
    if af == f64::NEG_INFINITY || bf == f64::NEG_INFINITY {
        return F::neg_inf();
    }
    if af == f64::INFINITY || bf == f64::INFINITY {
        return F::pos_inf();
    }
    let s = af + bf;
    if !s.is_finite() {
        return F::from_f64_down(s);
    }
    let v = s - af;
    let err = (af - (s - v)) + (bf - v);
    let exact_down = if err < 0.0 { s.next_down() } else { s };
    F::from_f64_down(exact_down)
}

fn add_endpoint_up<F: CanonFloat>(a: F, b: F) -> F {
    let af = a.to_f64();
    let bf = b.to_f64();
    if af == f64::INFINITY || bf == f64::INFINITY {
        return F::pos_inf();
    }
    if af == f64::NEG_INFINITY || bf == f64::NEG_INFINITY {
        return F::neg_inf();
    }
    let s = af + bf;
    if !s.is_finite() {
        return F::from_f64_up(s);
    }
    let v = s - af;
    let err = (af - (s - v)) + (bf - v);
    let exact_up = if err > 0.0 { s.next_up() } else { s };
    F::from_f64_up(exact_up)
}

fn mul_endpoint_bounds<F: CanonFloat>(a: F, b: F) -> Option<(F, F)> {
    let af = a.to_f64();
    let bf = b.to_f64();
    let p = af * bf;
    if p.is_nan() {
        return None;
    }
    if !p.is_finite() {
        let inf = if p.is_sign_negative() {
            F::neg_inf()
        } else {
            F::pos_inf()
        };
        return Some((inf, inf));
    }
    if p == 0.0 && af != 0.0 && bf != 0.0 {
        let (down, up) = if (af < 0.0) ^ (bf < 0.0) {
            ((-0.0_f64).next_down(), -0.0_f64)
        } else {
            (0.0_f64, 0.0_f64.next_up())
        };
        return Some((F::from_f64_down(down), F::from_f64_up(up)));
    }
    let err = af.mul_add(bf, -p);
    let down = if err < 0.0 { p.next_down() } else { p };
    let up = if err > 0.0 { p.next_up() } else { p };
    Some((F::from_f64_down(down), F::from_f64_up(up)))
}

impl<F: CanonFloat> fmt::Display for FloatInterval<F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match (self.bounds, self.may_nan) {
            (None, false) => write!(f, "empty"),
            (None, true) => write!(f, "{{NaN}}"),
            (Some((lo, hi)), false) => write!(f, "[{lo}, {hi}]"),
            (Some((lo, hi)), true) => write!(f, "[{lo}, {hi}] | NaN"),
        }
    }
}

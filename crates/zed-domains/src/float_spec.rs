//! Unified IEEE 754 / OCP MX v1.0 `totalOrder` interval domain across all 15
//! [`FloatFormat`]s (`f128`..`f4e2m1` + `e8m0`), exact `FPTaylor` error-model
//! metadata, and `IntWidth` <-> [`IntDomain`] zero-impedance bridges.

#![forbid(unsafe_code)]

use zed_num::{
    CANON_F8E4M3_NAN_BITS, CANON_F8E5M2_NAN_BITS, CANON_TF32_NAN_BITS, CanonF8E4M3, CanonF8E5M2,
    CanonF128, CanonTf32, FloatFormat, IntWidth, OverflowMode, Rat,
};

use crate::bound::Bound;
use crate::congruence::Congruence;
use crate::float_interval::{CanonFloat, FloatInterval};
use crate::interval::Interval;
use crate::product::IntDomain;

/// Exact canonical float interval over IEEE 754 binary128 (`f128`).
pub type FloatInterval128 = FloatInterval<CanonF128>;
/// Exact canonical float interval over TensorFloat-32 (`tf32`).
pub type FloatIntervalTf32 = FloatInterval<CanonTf32>;
/// Exact canonical float interval over IEEE binary8 E4M3 (`f8e4m3`).
pub type FloatIntervalF8E4M3 = FloatInterval<CanonF8E4M3>;
/// Exact canonical float interval over IEEE / OCP MX E5M2 (`f8e5m2` / `bf8`).
pub type FloatIntervalF8E5M2 = FloatInterval<CanonF8E5M2>;

impl CanonFloat for CanonF128 {
    fn neg_inf() -> Self {
        Self::NEG_INF
    }
    fn pos_inf() -> Self {
        Self::POS_INF
    }
    fn neg_zero() -> Self {
        Self::NEG_ZERO
    }
    fn pos_zero() -> Self {
        Self::POS_ZERO
    }
    fn canon_nan() -> Self {
        Self::NAN
    }
    fn is_nan(self) -> bool {
        Self::is_nan(self)
    }
    fn is_infinite(self) -> bool {
        Self::is_infinite(self)
    }
    fn to_f64(self) -> f64 {
        Self::to_f64(self)
    }
    fn from_f64_down(value: f64) -> Self {
        Self::from_f64(value)
    }
    fn from_f64_up(value: f64) -> Self {
        Self::from_f64(value)
    }
    fn neg(self) -> Self {
        Self::neg(self)
    }
    fn abs(self) -> Self {
        Self::abs(self)
    }
    fn add_down(self, rhs: Self) -> Self {
        crate::float_spec_f128::f128_add_down(self, rhs)
    }
    fn add_up(self, rhs: Self) -> Self {
        crate::float_spec_f128::f128_add_up(self, rhs)
    }
    fn mul_bounds(self, rhs: Self) -> Option<(Self, Self)> {
        crate::float_spec_f128::f128_mul_bounds(self, rhs)
    }
    fn div_bounds(self, rhs: Self) -> Option<(Self, Self)> {
        crate::float_spec_f128::f128_div_bounds(self, rhs)
    }
}

impl CanonFloat for CanonTf32 {
    fn neg_inf() -> Self {
        Self::from_bits(0x7_fc00)
    }
    fn pos_inf() -> Self {
        Self::from_bits(0x3_fc00)
    }
    fn neg_zero() -> Self {
        Self::from_bits(0x4_0000)
    }
    fn pos_zero() -> Self {
        Self::from_bits(0)
    }
    fn canon_nan() -> Self {
        Self::from_bits(CANON_TF32_NAN_BITS)
    }
    fn is_nan(self) -> bool {
        Self::is_nan(self)
    }
    fn is_infinite(self) -> bool {
        Self::is_infinite(self)
    }
    fn to_f64(self) -> f64 {
        Self::to_f64(self)
    }
    fn from_f64_down(value: f64) -> Self {
        if value.is_nan() {
            return Self::canon_nan();
        }
        let r = Self::from_f64(value);
        if value.is_finite() && r.to_f64() > value {
            r.next_down()
        } else {
            r
        }
    }
    fn from_f64_up(value: f64) -> Self {
        if value.is_nan() {
            return Self::canon_nan();
        }
        let r = Self::from_f64(value);
        if value.is_finite() && r.to_f64() < value {
            r.next_up()
        } else {
            r
        }
    }
    fn neg(self) -> Self {
        Self::neg(self)
    }
    fn abs(self) -> Self {
        Self::abs(self)
    }
}

impl CanonFloat for CanonF8E4M3 {
    fn neg_inf() -> Self {
        Self::from_bits(0xf8)
    }
    fn pos_inf() -> Self {
        Self::from_bits(0x78)
    }
    fn neg_zero() -> Self {
        Self::from_bits(0x80)
    }
    fn pos_zero() -> Self {
        Self::from_bits(0x00)
    }
    fn canon_nan() -> Self {
        Self::from_bits(CANON_F8E4M3_NAN_BITS)
    }
    fn is_nan(self) -> bool {
        Self::is_nan(self)
    }
    fn is_infinite(self) -> bool {
        Self::is_infinite(self)
    }
    fn to_f64(self) -> f64 {
        Self::to_f64(self)
    }
    fn from_f64_down(value: f64) -> Self {
        if value.is_nan() {
            return Self::canon_nan();
        }
        let r = Self::from_f64(value);
        if value.is_finite() && r.to_f64() > value {
            r.next_down()
        } else {
            r
        }
    }
    fn from_f64_up(value: f64) -> Self {
        if value.is_nan() {
            return Self::canon_nan();
        }
        let r = Self::from_f64(value);
        if value.is_finite() && r.to_f64() < value {
            r.next_up()
        } else {
            r
        }
    }
    fn neg(self) -> Self {
        Self::neg(self)
    }
    fn abs(self) -> Self {
        Self::abs(self)
    }
}

impl CanonFloat for CanonF8E5M2 {
    fn neg_inf() -> Self {
        Self::from_bits(0xfc)
    }
    fn pos_inf() -> Self {
        Self::from_bits(0x7c)
    }
    fn neg_zero() -> Self {
        Self::from_bits(0x80)
    }
    fn pos_zero() -> Self {
        Self::from_bits(0x00)
    }
    fn canon_nan() -> Self {
        Self::from_bits(CANON_F8E5M2_NAN_BITS)
    }
    fn is_nan(self) -> bool {
        Self::is_nan(self)
    }
    fn is_infinite(self) -> bool {
        Self::is_infinite(self)
    }
    fn to_f64(self) -> f64 {
        Self::to_f64(self)
    }
    fn from_f64_down(value: f64) -> Self {
        if value.is_nan() {
            return Self::canon_nan();
        }
        let r = Self::from_f64(value);
        if value.is_finite() && r.to_f64() > value {
            r.next_down()
        } else {
            r
        }
    }
    fn from_f64_up(value: f64) -> Self {
        if value.is_nan() {
            return Self::canon_nan();
        }
        let r = Self::from_f64(value);
        if value.is_finite() && r.to_f64() < value {
            r.next_up()
        } else {
            r
        }
    }
    fn neg(self) -> Self {
        Self::neg(self)
    }
    fn abs(self) -> Self {
        Self::abs(self)
    }
}

/// Exact per-format rounding-error model wired into `FPTaylor` and `@approx`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FloatErrorModel {
    /// Target floating-point format.
    pub format: FloatFormat,
    /// Exact rational unit roundoff `u = 2^-p`.
    pub unit_roundoff: Rat,
    /// Exact rational machine epsilon `eps = 2^-(p-1)`.
    pub machine_epsilon: Rat,
    /// Exact rational subnormal underflow half-ULP floor `eta`.
    pub abs_floor: Rat,
    /// Exact rational maximum finite value.
    pub max_finite: Rat,
    /// Unbiased exponent range `(emin, emax)`.
    pub exp_range: (i32, i32),
    /// Significand precision `p = mant_bits + 1`.
    pub precision: u16,
}

/// Returns the authoritative [`FloatErrorModel`] for any of the 15 [`FloatFormat`]s.
#[must_use]
pub fn float_error_model(format: FloatFormat) -> FloatErrorModel {
    let spec = format.spec();
    FloatErrorModel {
        format,
        unit_roundoff: format.unit_roundoff_rat(),
        machine_epsilon: format.machine_epsilon_rat(),
        abs_floor: format.abs_floor_rat(),
        max_finite: format.max_finite_rat(),
        exp_range: (spec.emin, spec.emax),
        precision: spec.precision,
    }
}

/// Unified exact `totalOrder` key-space interval over any of the 15 [`FloatFormat`]s
/// (including finite-only OCP MX formats `f8e4m3fn`, `f8e4m3fnuz`, `f8e5m2fnuz`,
/// `f6e2m3`, `f6e3m2`, `f4e2m1`, and scale-only `e8m0`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FormatFloatInterval {
    /// Floating-point format tag.
    pub format: FloatFormat,
    /// Inclusive monotonic `totalOrder` non-NaN key bounds `(lo_key, hi_key)`.
    pub key_bounds: Option<(u128, u128)>,
    /// `true` when canonical `NaN` may belong to this interval (always `false` if `!has_nan`).
    pub may_nan: bool,
}

impl FormatFloatInterval {
    /// Empty (bottom) interval for `format`.
    #[must_use]
    pub const fn empty(format: FloatFormat) -> Self {
        Self {
            format,
            key_bounds: None,
            may_nan: false,
        }
    }

    /// Universal (top) interval for `format` (`[min_non_nan, max_non_nan]` plus `NaN` if supported).
    #[must_use]
    pub fn top(format: FloatFormat) -> Self {
        let (lo, hi) = format.non_nan_key_bounds();
        Self {
            format,
            key_bounds: Some((lo, hi)),
            may_nan: format.spec().has_nan,
        }
    }

    /// Singleton interval for a raw bit pattern in `format`.
    #[must_use]
    pub fn singleton_bits(format: FloatFormat, bits: u128) -> Self {
        if format.classify_bits(bits) == zed_num::FloatClass::Nan {
            return Self {
                format,
                key_bounds: None,
                may_nan: format.spec().has_nan,
            };
        }
        let k = format.total_order_key(bits);
        Self {
            format,
            key_bounds: Some((k, k)),
            may_nan: false,
        }
    }

    /// Outward-rounded closed interval `[lo, hi]` encoded into `format`.
    #[must_use]
    pub fn from_f64_closed(
        format: FloatFormat,
        lo: f64,
        hi: f64,
        overflow: OverflowMode,
        may_nan: bool,
    ) -> Self {
        let allow_nan = may_nan && format.spec().has_nan;
        if lo.is_nan() || hi.is_nan() || lo.total_cmp(&hi).is_gt() {
            return Self {
                format,
                key_bounds: None,
                may_nan: allow_nan,
            };
        }
        let lo_bits = format.encode_f64_bits(lo, overflow);
        let hi_bits = format.encode_f64_bits(hi, overflow);
        let lo_nan = format.classify_bits(lo_bits) == zed_num::FloatClass::Nan;
        let hi_nan = format.classify_bits(hi_bits) == zed_num::FloatClass::Nan;
        let (min_k, max_k) = format.non_nan_key_bounds();
        let out_may_nan = allow_nan || ((lo_nan || hi_nan) && format.spec().has_nan);
        let key_bounds = if lo_nan && hi_nan {
            let same = lo > 0.0 || (hi < 0.0 || (format == FloatFormat::E8M0 && hi == 0.0));
            (!same).then_some((min_k, max_k))
        } else {
            let mut lo_k = if lo_nan {
                min_k
            } else {
                format.total_order_key(lo_bits)
            };
            let mut hi_k = if hi_nan {
                max_k
            } else {
                format.total_order_key(hi_bits)
            };
            if !lo_nan && lo.is_finite() && format.decode_bits_to_f64(lo_bits) > lo && lo_k > min_k
            {
                lo_k -= 1;
            }
            if !hi_nan && hi.is_finite() && format.decode_bits_to_f64(hi_bits) < hi && hi_k < max_k
            {
                hi_k += 1;
            }
            (lo_k <= hi_k).then_some((lo_k, hi_k))
        };
        Self {
            format,
            key_bounds,
            may_nan: out_may_nan,
        }
    }

    /// Returns `true` when this interval contains no values (not even `NaN`).
    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.key_bounds.is_none() && !self.may_nan
    }

    /// Returns `true` iff `bits` lies inside `self`.
    #[must_use]
    pub fn contains_bits(self, bits: u128) -> bool {
        if self.format.classify_bits(bits) == zed_num::FloatClass::Nan {
            return self.may_nan;
        }
        let k = self.format.total_order_key(bits);
        self.key_bounds.is_some_and(|(lo, hi)| lo <= k && k <= hi)
    }

    /// Exact subset predicate `self ⊆ other` (requires identical format).
    #[must_use]
    pub const fn is_subset_of(self, other: Self) -> bool {
        if (self.format as u8) != (other.format as u8) {
            return false;
        }
        if self.may_nan && !other.may_nan {
            return false;
        }
        match (self.key_bounds, other.key_bounds) {
            (None, _) => true,
            (Some(_), None) => false,
            (Some((l1, h1)), Some((l2, h2))) => l2 <= l1 && h1 <= h2,
        }
    }

    /// Least upper bound `self ⊔ other` for same-format intervals (`None` if formats differ).
    #[must_use]
    pub fn join(self, other: Self) -> Option<Self> {
        if self.format != other.format {
            return None;
        }
        let key_bounds = match (self.key_bounds, other.key_bounds) {
            (None, b) | (b, None) => b,
            (Some((l1, h1)), Some((l2, h2))) => Some((l1.min(l2), h1.max(h2))),
        };
        Some(Self {
            format: self.format,
            key_bounds,
            may_nan: self.may_nan || other.may_nan,
        })
    }

    /// Greatest lower bound `self ⊓ other` for same-format intervals (`None` if formats differ).
    #[must_use]
    pub fn meet(self, other: Self) -> Option<Self> {
        if self.format != other.format {
            return None;
        }
        let key_bounds = match (self.key_bounds, other.key_bounds) {
            (Some((l1, h1)), Some((l2, h2))) => {
                let lo = l1.max(l2);
                let hi = h1.min(h2);
                (lo <= hi).then_some((lo, hi))
            }
            _ => None,
        };
        Some(Self {
            format: self.format,
            key_bounds,
            may_nan: self.may_nan && other.may_nan,
        })
    }

    /// Widening `self ∇ next` expanding growing bounds directly to format extremes.
    #[must_use]
    pub fn widen(self, next: Self) -> Option<Self> {
        if self.format != next.format {
            return None;
        }
        let (min_k, max_k) = self.format.non_nan_key_bounds();
        let key_bounds = match (self.key_bounds, next.key_bounds) {
            (None, b) | (b, None) => b,
            (Some((l1, h1)), Some((l2, h2))) => Some((
                if l2 < l1 { min_k } else { l1 },
                if h2 > h1 { max_k } else { h1 },
            )),
        };
        Some(Self {
            format: self.format,
            key_bounds,
            may_nan: self.may_nan || next.may_nan,
        })
    }
}

/// Converts any [`IntWidth`] (`i1`..`i128`, `u1`..`u128`, `t1_58`) into its exact
/// zero-impedance [`IntDomain`] (`int[lo..=hi]`).
#[must_use]
pub fn int_width_domain(width: IntWidth) -> IntDomain {
    let (lo, hi) = width.bounds();
    IntDomain::reduce(
        Interval::closed(Bound::Finite(lo), Bound::Finite(hi)),
        Congruence::top(),
        None,
    )
    .unwrap_or_else(IntDomain::top)
}

/// Infers the narrowest packed [`IntWidth`] enclosing `dom`, if `dom` is finitely
/// bounded within 128 bits.
#[must_use]
pub fn infer_int_width(dom: &IntDomain) -> Option<IntWidth> {
    let iv = dom.interval();
    let (Some(Bound::Finite(lo)), Some(Bound::Finite(hi))) = (iv.lo(), iv.hi()) else {
        return None;
    };
    IntWidth::tightest_for_bounds(lo, hi)
}

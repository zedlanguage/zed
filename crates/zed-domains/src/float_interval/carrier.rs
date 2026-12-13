//! Canonical IEEE 754 float carrier trait and implementations for
//! [`CanonF64`], [`CanonF32`], [`CanonF16`], and [`CanonBf16`].

use std::fmt;
use std::hash::Hash;

use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64};

/// Canonical IEEE 754 float carrier supporting exact `totalOrder` intervals and
/// directed outward rounding.
pub trait CanonFloat: Copy + Ord + Eq + Hash + fmt::Debug + fmt::Display {
    /// Negative infinity (`-Inf`).
    fn neg_inf() -> Self;
    /// Positive infinity (`+Inf`).
    fn pos_inf() -> Self;
    /// Negative zero (`-0.0`).
    fn neg_zero() -> Self;
    /// Positive zero (`+0.0`).
    fn pos_zero() -> Self;
    /// Canonical quiet NaN.
    fn canon_nan() -> Self;
    /// Returns `true` when `self` is NaN.
    fn is_nan(self) -> bool;
    /// Returns `true` when `self` is `+Inf` or `-Inf`.
    fn is_infinite(self) -> bool;
    /// Exact widening conversion to `f64`.
    fn to_f64(self) -> f64;
    /// Converts `value` to `Self`, rounding toward `-Inf` (outward lower bound).
    fn from_f64_down(value: f64) -> Self;
    /// Converts `value` to `Self`, rounding toward `+Inf` (outward upper bound).
    fn from_f64_up(value: f64) -> Self;
    /// Exact negation preserving signed zeros and infinities.
    fn neg(self) -> Self;
    /// Exact absolute value (`|-0.0| = +0.0`).
    fn abs(self) -> Self;
    /// Outward-rounded lower bound for `self + rhs` (defaults to exact `f64` bridge).
    fn add_down(self, rhs: Self) -> Self {
        Self::from_f64_down(super::ops::add_f64_down(self.to_f64(), rhs.to_f64()))
    }
    /// Outward-rounded upper bound for `self + rhs` (defaults to exact `f64` bridge).
    fn add_up(self, rhs: Self) -> Self {
        Self::from_f64_up(super::ops::add_f64_up(self.to_f64(), rhs.to_f64()))
    }
    /// Outward-rounded `(lo, hi)` bounds for `self * rhs`, or `None` if `NaN`.
    fn mul_bounds(self, rhs: Self) -> Option<(Self, Self)> {
        super::ops::mul_f64_bounds(self.to_f64(), rhs.to_f64())
            .map(|(d, u)| (Self::from_f64_down(d), Self::from_f64_up(u)))
    }
    /// Outward-rounded `(lo, hi)` bounds for `self / rhs`, or `None` if `NaN`.
    fn div_bounds(self, rhs: Self) -> Option<(Self, Self)> {
        super::ops::div_f64_bounds(self.to_f64(), rhs.to_f64())
            .map(|(d, u)| (Self::from_f64_down(d), Self::from_f64_up(u)))
    }
}

impl CanonFloat for CanonF64 {
    fn neg_inf() -> Self {
        Self::new(f64::NEG_INFINITY)
    }
    fn pos_inf() -> Self {
        Self::new(f64::INFINITY)
    }
    fn neg_zero() -> Self {
        Self::new(-0.0)
    }
    fn pos_zero() -> Self {
        Self::new(0.0)
    }
    fn canon_nan() -> Self {
        Self::new(f64::NAN)
    }
    fn is_nan(self) -> bool {
        Self::is_nan(self)
    }
    fn is_infinite(self) -> bool {
        Self::is_infinite(self)
    }
    fn to_f64(self) -> f64 {
        self.get()
    }
    fn from_f64_down(value: f64) -> Self {
        Self::new(value)
    }
    fn from_f64_up(value: f64) -> Self {
        Self::new(value)
    }
    fn neg(self) -> Self {
        Self::new(-self.get())
    }
    fn abs(self) -> Self {
        Self::new(self.get().abs())
    }
}

impl CanonFloat for CanonF32 {
    fn neg_inf() -> Self {
        Self::new(f32::NEG_INFINITY)
    }
    fn pos_inf() -> Self {
        Self::new(f32::INFINITY)
    }
    fn neg_zero() -> Self {
        Self::new(-0.0)
    }
    fn pos_zero() -> Self {
        Self::new(0.0)
    }
    fn canon_nan() -> Self {
        Self::new(f32::NAN)
    }
    fn is_nan(self) -> bool {
        Self::is_nan(self)
    }
    fn is_infinite(self) -> bool {
        Self::is_infinite(self)
    }
    fn to_f64(self) -> f64 {
        f64::from(self.get())
    }
    fn from_f64_down(value: f64) -> Self {
        if value.is_nan() {
            return Self::canon_nan();
        }
        let r = Self::new(value as f32);
        if value.is_finite() && f64::from(r.get()) > value {
            r.next_down()
        } else {
            r
        }
    }
    fn from_f64_up(value: f64) -> Self {
        if value.is_nan() {
            return Self::canon_nan();
        }
        let r = Self::new(value as f32);
        if value.is_finite() && f64::from(r.get()) < value {
            r.next_up()
        } else {
            r
        }
    }
    fn neg(self) -> Self {
        Self::new(-self.get())
    }
    fn abs(self) -> Self {
        Self::new(self.get().abs())
    }
}

impl CanonFloat for CanonF16 {
    fn neg_inf() -> Self {
        Self::from_bits(0xfc00)
    }
    fn pos_inf() -> Self {
        Self::from_bits(0x7c00)
    }
    fn neg_zero() -> Self {
        Self::from_bits(0x8000)
    }
    fn pos_zero() -> Self {
        Self::from_bits(0x0000)
    }
    fn canon_nan() -> Self {
        Self::from_bits(zed_num::CANON_F16_NAN_BITS)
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
        if self.is_nan() {
            self
        } else {
            Self::from_bits(self.to_bits() ^ 0x8000)
        }
    }
    fn abs(self) -> Self {
        if self.is_nan() {
            self
        } else {
            Self::from_bits(self.to_bits() & 0x7fff)
        }
    }
}

impl CanonFloat for CanonBf16 {
    fn neg_inf() -> Self {
        Self::from_bits(0xff80)
    }
    fn pos_inf() -> Self {
        Self::from_bits(0x7f80)
    }
    fn neg_zero() -> Self {
        Self::from_bits(0x8000)
    }
    fn pos_zero() -> Self {
        Self::from_bits(0x0000)
    }
    fn canon_nan() -> Self {
        Self::from_bits(zed_num::CANON_BF16_NAN_BITS)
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
        if self.is_nan() {
            self
        } else {
            Self::from_bits(self.to_bits() ^ 0x8000)
        }
    }
    fn abs(self) -> Self {
        if self.is_nan() {
            self
        } else {
            Self::from_bits(self.to_bits() & 0x7fff)
        }
    }
}

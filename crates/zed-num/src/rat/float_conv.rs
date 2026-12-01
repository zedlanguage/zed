//! Exact IEEE 754 float-to-[`Rat`] conversions and exact `Rat` vs float comparisons.

use std::cmp::Ordering;

use num_bigint::BigInt;

use crate::NumError;
use crate::float::{CanonF32, CanonF64};
use crate::float16::{CanonBf16, CanonF16};
use crate::int::Int;
use crate::rat::Rat;

impl Rat {
    /// Converts any finite IEEE 754 `f64` to its exact rational value.
    ///
    /// Returns [`NumError::InvalidFloat`] for `NaN` or `±Inf`.
    pub fn from_f64(value: f64) -> Result<Self, NumError> {
        if !value.is_finite() {
            return Err(NumError::InvalidFloat);
        }
        if value == 0.0 {
            return Ok(Self::zero());
        }
        Ok(Self::from_finite_nonzero_f64(value))
    }

    pub(super) fn from_finite_nonzero_f64(value: f64) -> Self {
        let bits = value.to_bits();
        let neg = (bits >> 63) != 0;
        let exp_bits = ((bits >> 52) & 0x7ff) as i32;
        let frac = bits & ((1u64 << 52) - 1);
        let (mant, raw_exp) = if exp_bits == 0 {
            (frac, 1 - 1023 - 52)
        } else {
            (frac | (1u64 << 52), exp_bits - 1023 - 52)
        };
        let tz = mant.trailing_zeros() as i32;
        let odd_mant = mant >> tz;
        let exp = raw_exp + tz;

        let signed_mant = if neg {
            Int::from(odd_mant).neg()
        } else {
            Int::from(odd_mant)
        };
        if exp >= 0 {
            let shift = exp as u32;
            let num = if shift < 11 {
                signed_mant.mul(&Int::from(1u64 << shift))
            } else {
                Int::from_bigint(signed_mant.to_bigint() << (shift as usize))
            };
            Self {
                num,
                den: Int::one(),
            }
        } else {
            let shift = (-exp) as u32;
            let den = if shift < 63 {
                Int::from(1i64 << shift)
            } else {
                Int::from_bigint(BigInt::from(1u8) << (shift as usize))
            };
            // `signed_mant` is odd and `den` is a power of 2, so gcd == 1.
            Self {
                num: signed_mant,
                den,
            }
        }
    }

    /// Converts any finite IEEE 754 `f32` to its exact rational value.
    pub fn from_f32(value: f32) -> Result<Self, NumError> {
        Self::from_f64(f64::from(value))
    }

    /// Exact mathematical comparison against an IEEE 754 `f64`.
    ///
    /// Returns `None` iff `rhs.is_nan()`. Handles `±Inf`, subnormals, and
    /// extreme exponents without any precision loss.
    #[must_use]
    pub fn cmp_f64(&self, rhs: f64) -> Option<Ordering> {
        if rhs.is_nan() {
            return None;
        }
        if rhs == f64::INFINITY {
            return Some(Ordering::Less);
        }
        if rhs == f64::NEG_INFINITY {
            return Some(Ordering::Greater);
        }
        if rhs == 0.0 {
            return Some(self.num.signum().cmp(&0));
        }
        let rhs_sign: i8 = if rhs < 0.0 { -1 } else { 1 };
        let sign_ord = self.num.signum().cmp(&rhs_sign);
        if sign_ord != Ordering::Equal {
            return Some(sign_ord);
        }
        Some(self.cmp(&Self::from_finite_nonzero_f64(rhs)))
    }

    /// Exact mathematical comparison against an IEEE 754 `f32`.
    #[must_use]
    pub fn cmp_f32(&self, rhs: f32) -> Option<Ordering> {
        self.cmp_f64(f64::from(rhs))
    }

    /// Exact mathematical comparison against a [`CanonF64`].
    #[must_use]
    pub fn cmp_canon_f64(&self, rhs: CanonF64) -> Option<Ordering> {
        self.cmp_f64(rhs.get())
    }

    /// Exact mathematical comparison against a [`CanonF32`].
    #[must_use]
    pub fn cmp_canon_f32(&self, rhs: CanonF32) -> Option<Ordering> {
        self.cmp_f32(rhs.get())
    }

    /// Exact mathematical comparison against a [`CanonF16`].
    #[must_use]
    pub fn cmp_canon_f16(&self, rhs: CanonF16) -> Option<Ordering> {
        self.cmp_f32(rhs.to_f32())
    }

    /// Exact mathematical comparison against a [`CanonBf16`].
    #[must_use]
    pub fn cmp_canon_bf16(&self, rhs: CanonBf16) -> Option<Ordering> {
        self.cmp_f32(rhs.to_f32())
    }
}

//! Pure-Rust IEEE 754 binary128 (`f128`) canonical floating-point type with
//! single-step round-to-nearest-ties-to-even conversions, `totalOrder`, and
//! zero-allocation software arithmetic (`+`, `-`, `*`, `/`).

#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::fmt;

use crate::float::{CANON_F32_NAN_BITS, CANON_F64_NAN_BITS, FloatClass};

mod arith;

/// Canonical quiet NaN bit pattern for IEEE 754 binary128 (`f128`).
pub const CANON_F128_NAN_BITS: u128 = 0x7fff_8000_0000_0000_0000_0000_0000_0000;

const SIGN_BIT: u128 = 1u128 << 127;
const ABS_MASK: u128 = SIGN_BIT - 1;
const EXP_MASK: u128 = 0x7fff_u128 << 112;
const FRAC_MASK: u128 = (1u128 << 112) - 1;
const IMPLICIT_BIT: u128 = 1u128 << 112;
const POS_INF_BITS: u128 = EXP_MASK;
const NEG_INF_BITS: u128 = SIGN_BIT | EXP_MASK;
const EXP_BIAS: i32 = 16_383;
const EMIN: i32 = -16_382;
const EMAX: i32 = 16_383;

/// IEEE 754 binary128 (`f128`) with every NaN canonicalized to
/// [`CANON_F128_NAN_BITS`] and total `Ord`/`Eq`/`Hash` matching IEEE 754
/// `totalOrder`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CanonF128(u128);

impl CanonF128 {
    /// Positive zero (`+0.0`).
    pub const POS_ZERO: Self = Self(0);
    /// Negative zero (`-0.0`).
    pub const NEG_ZERO: Self = Self(SIGN_BIT);
    /// Positive infinity (`+Inf`).
    pub const POS_INF: Self = Self(POS_INF_BITS);
    /// Negative infinity (`-Inf`).
    pub const NEG_INF: Self = Self(NEG_INF_BITS);
    /// Canonical quiet NaN.
    pub const NAN: Self = Self(CANON_F128_NAN_BITS);
    /// Maximum finite binary128 value (`(2 - 2^-112) * 2^16383`).
    pub const MAX: Self = Self((0x7ffe_u128 << 112) | FRAC_MASK);
    /// Minimum finite binary128 value (`-(2 - 2^-112) * 2^16383`).
    pub const MIN: Self = Self(SIGN_BIT | (0x7ffe_u128 << 112) | FRAC_MASK);

    /// Constructs from raw binary128 bits, canonicalizing any NaN payload.
    #[must_use]
    pub const fn from_bits(bits: u128) -> Self {
        if (bits & ABS_MASK) > POS_INF_BITS {
            Self(CANON_F128_NAN_BITS)
        } else {
            Self(bits)
        }
    }

    /// Returns the canonical IEEE 754 binary128 bit pattern.
    #[must_use]
    pub const fn to_bits(self) -> u128 {
        self.0
    }

    /// Exact lossless widening conversion from IEEE 754 `f64`.
    #[must_use]
    pub fn from_f64(value: f64) -> Self {
        let bits = value.to_bits();
        let sign = u128::from(bits >> 63) << 127;
        let exp = (bits >> 52) & 0x7ff;
        let frac = bits & ((1u64 << 52) - 1);
        if exp == 0x7ff {
            return if frac != 0 {
                Self::NAN
            } else {
                Self(sign | POS_INF_BITS)
            };
        }
        if exp == 0 {
            if frac == 0 {
                return Self(sign);
            }
            let shift = frac.leading_zeros() - 11;
            let norm_frac = u128::from((frac << shift) & ((1u64 << 52) - 1)) << 60;
            let q_exp = u128::from(16_383u32 - 1022 - shift);
            return Self(sign | (q_exp << 112) | norm_frac);
        }
        let q_exp = u128::from(exp) + (16_383 - 1023);
        Self(sign | (q_exp << 112) | (u128::from(frac) << 60))
    }

    /// Exact lossless widening conversion from IEEE 754 `f32`.
    #[must_use]
    pub fn from_f32(value: f32) -> Self {
        Self::from_f64(f64::from(value))
    }

    /// Exact lossless conversion from signed `i64`.
    #[must_use]
    pub const fn from_i64(value: i64) -> Self {
        if value == 0 {
            return Self::POS_ZERO;
        }
        let sign = if value < 0 { SIGN_BIT } else { 0 };
        let mag = value.unsigned_abs();
        let msb = 63 - mag.leading_zeros();
        let q_exp = (EXP_BIAS as u128) + (msb as u128);
        let frac = ((mag as u128) << (112 - msb)) & FRAC_MASK;
        Self(sign | (q_exp << 112) | frac)
    }

    /// Single-step round-to-nearest-ties-to-even narrowing conversion to `f64`.
    #[must_use]
    pub fn to_f64(self) -> f64 {
        let sign = ((self.0 >> 127) as u64) << 63;
        let exp_raw = ((self.0 >> 112) & 0x7fff) as i32;
        let frac = self.0 & FRAC_MASK;
        if exp_raw == 0x7fff {
            return if frac != 0 {
                f64::from_bits(CANON_F64_NAN_BITS)
            } else {
                f64::from_bits(sign | 0x7ff0_0000_0000_0000)
            };
        }
        if exp_raw == 0 {
            return f64::from_bits(sign);
        }
        let unbiased = exp_raw - EXP_BIAS;
        if unbiased > 1023 {
            return f64::from_bits(sign | 0x7ff0_0000_0000_0000);
        }
        if unbiased >= -1022 {
            let mut q = (frac >> 60) as u64;
            let rem = frac & ((1u128 << 60) - 1);
            let half = 1u128 << 59;
            if rem > half || (rem == half && (q & 1) != 0) {
                q += 1;
            }
            let combined = (((unbiased + 1023) as u64) << 52) + q;
            return f64::from_bits(sign | combined);
        }
        if unbiased < -1075 {
            return f64::from_bits(sign);
        }
        let sig = IMPLICIT_BIT | frac;
        let shift = (-962 - unbiased) as u32;
        let mut q = (sig >> shift) as u64;
        let rem = sig & ((1u128 << shift) - 1);
        let half = 1u128 << (shift - 1);
        if rem > half || (rem == half && (q & 1) != 0) {
            q += 1;
        }
        f64::from_bits(sign | q)
    }

    /// Single-step round-to-nearest-ties-to-even narrowing conversion to `f32`
    /// (zero double rounding through `f64`).
    #[must_use]
    pub fn to_f32(self) -> f32 {
        let sign = ((self.0 >> 127) as u32) << 31;
        let exp_raw = ((self.0 >> 112) & 0x7fff) as i32;
        let frac = self.0 & FRAC_MASK;
        if exp_raw == 0x7fff {
            return if frac != 0 {
                f32::from_bits(CANON_F32_NAN_BITS)
            } else {
                f32::from_bits(sign | 0x7f80_0000)
            };
        }
        if exp_raw == 0 {
            return f32::from_bits(sign);
        }
        let unbiased = exp_raw - EXP_BIAS;
        if unbiased > 127 {
            return f32::from_bits(sign | 0x7f80_0000);
        }
        if unbiased >= -126 {
            let mut q = (frac >> 89) as u32;
            let rem = frac & ((1u128 << 89) - 1);
            let half = 1u128 << 88;
            if rem > half || (rem == half && (q & 1) != 0) {
                q += 1;
            }
            let combined = (((unbiased + 127) as u32) << 23) + q;
            return f32::from_bits(sign | combined);
        }
        if unbiased < -150 {
            return f32::from_bits(sign);
        }
        let sig = IMPLICIT_BIT | frac;
        let shift = (-37 - unbiased) as u32;
        let mut q = (sig >> shift) as u32;
        let rem = sig & ((1u128 << shift) - 1);
        let half = 1u128 << (shift - 1);
        if rem > half || (rem == half && (q & 1) != 0) {
            q += 1;
        }
        f32::from_bits(sign | q)
    }

    /// Returns the IEEE 754 classification of this value.
    #[must_use]
    pub const fn classify(self) -> FloatClass {
        let exp = (self.0 >> 112) & 0x7fff;
        let frac = self.0 & FRAC_MASK;
        let neg = (self.0 >> 127) != 0;
        if exp == 0x7fff {
            if frac != 0 {
                FloatClass::Nan
            } else if neg {
                FloatClass::NegInf
            } else {
                FloatClass::PosInf
            }
        } else if exp == 0 {
            if frac == 0 {
                if neg {
                    FloatClass::NegZero
                } else {
                    FloatClass::PosZero
                }
            } else {
                FloatClass::Subnormal
            }
        } else {
            FloatClass::Normal
        }
    }

    /// Returns `true` when this value is canonical NaN.
    #[must_use]
    pub const fn is_nan(self) -> bool {
        (self.0 & ABS_MASK) > POS_INF_BITS
    }

    /// Returns `true` when this value is `+Inf` or `-Inf`.
    #[must_use]
    pub const fn is_infinite(self) -> bool {
        (self.0 & ABS_MASK) == POS_INF_BITS
    }

    /// Returns `true` when this value is finite.
    #[must_use]
    pub const fn is_finite(self) -> bool {
        (self.0 & EXP_MASK) != EXP_MASK
    }

    /// Returns `true` when this value is `-0.0`.
    #[must_use]
    pub const fn is_neg_zero(self) -> bool {
        self.0 == SIGN_BIT
    }

    /// Returns `true` when this value is a nonzero subnormal `f128`.
    #[must_use]
    pub const fn is_subnormal(self) -> bool {
        (self.0 & EXP_MASK) == 0 && (self.0 & FRAC_MASK) != 0
    }

    /// Exact negation preserving signed zeros and infinities.
    #[must_use]
    pub const fn neg(self) -> Self {
        if self.is_nan() {
            self
        } else {
            Self(self.0 ^ SIGN_BIT)
        }
    }

    /// Exact absolute value (`|-0.0| = +0.0`).
    #[must_use]
    pub const fn abs(self) -> Self {
        if self.is_nan() {
            self
        } else {
            Self(self.0 & ABS_MASK)
        }
    }

    /// Returns the least `CanonF128` strictly greater than `self` (IEEE `nextUp`).
    #[must_use]
    pub const fn next_up(self) -> Self {
        if self.is_nan() || self.0 == POS_INF_BITS {
            return self;
        }
        if (self.0 & ABS_MASK) == 0 {
            return Self(1);
        }
        if (self.0 & SIGN_BIT) == 0 {
            Self(self.0 + 1)
        } else {
            Self(self.0 - 1)
        }
    }

    /// Returns the greatest `CanonF128` strictly less than `self` (IEEE `nextDown`).
    #[must_use]
    pub const fn next_down(self) -> Self {
        if self.is_nan() || self.0 == NEG_INF_BITS {
            return self;
        }
        if (self.0 & ABS_MASK) == 0 {
            return Self(SIGN_BIT | 1);
        }
        if (self.0 & SIGN_BIT) == 0 {
            Self(self.0 - 1)
        } else {
            Self(self.0 + 1)
        }
    }

    /// Monotonic `u128` key whose unsigned order matches IEEE 754 `totalOrder`.
    #[must_use]
    pub const fn total_order_key(self) -> u128 {
        let sign_mask = ((self.0 as i128) >> 127) as u128;
        self.0 ^ (sign_mask | SIGN_BIT)
    }

    /// Inverse of [`Self::total_order_key`].
    #[must_use]
    pub const fn from_total_order_key(key: u128) -> Self {
        let bits = if (key & SIGN_BIT) != 0 {
            key ^ SIGN_BIT
        } else {
            !key
        };
        Self::from_bits(bits)
    }

    /// Exact IEEE 754 binary128 addition (round-to-nearest-ties-to-even).
    #[must_use]
    pub fn add_rne(self, rhs: Self) -> Self {
        arith::add_f128(self, rhs)
    }

    /// Exact IEEE 754 binary128 subtraction (`self + (-rhs)`).
    #[must_use]
    pub fn sub_rne(self, rhs: Self) -> Self {
        arith::add_f128(self, rhs.neg())
    }

    /// Exact IEEE 754 binary128 multiplication (round-to-nearest-ties-to-even).
    #[must_use]
    pub fn mul_rne(self, rhs: Self) -> Self {
        arith::mul_f128(self, rhs)
    }

    /// Exact IEEE 754 binary128 division (round-to-nearest-ties-to-even).
    #[must_use]
    pub fn div_rne(self, rhs: Self) -> Self {
        arith::div_f128(self, rhs)
    }
}

impl std::ops::Add for CanonF128 {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        self.add_rne(rhs)
    }
}

impl std::ops::Sub for CanonF128 {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        self.sub_rne(rhs)
    }
}

impl std::ops::Mul for CanonF128 {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        self.mul_rne(rhs)
    }
}

impl std::ops::Div for CanonF128 {
    type Output = Self;
    fn div(self, rhs: Self) -> Self {
        self.div_rne(rhs)
    }
}

impl Ord for CanonF128 {
    fn cmp(&self, other: &Self) -> Ordering {
        self.total_order_key().cmp(&other.total_order_key())
    }
}

impl PartialOrd for CanonF128 {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for CanonF128 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.to_f64())
    }
}

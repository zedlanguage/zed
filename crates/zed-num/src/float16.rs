//! Pure-Rust IEEE 754 binary16 (`f16`) and bfloat16 (`bf16`) canonical types
//! with single-step round-to-nearest-ties-to-even conversions and `totalOrder`.

use std::cmp::Ordering;
use std::fmt;

use crate::float::{CANON_F32_NAN_BITS, FloatClass};

/// Canonical quiet NaN bit pattern for IEEE 754 binary16 (`f16`).
pub const CANON_F16_NAN_BITS: u16 = 0x7e00;

/// Canonical quiet NaN bit pattern for bfloat16 (`bf16`).
pub const CANON_BF16_NAN_BITS: u16 = 0x7fc0;

/// Maps signed-magnitude IEEE 16-bit encoding to a monotonic unsigned total-order key.
const fn total_order_key_u16(bits: u16) -> u16 {
    let sign_mask = ((bits as i16) >> 15) as u16;
    bits ^ (sign_mask | 0x8000)
}

/// IEEE 754 binary16 (`f16`) with every NaN canonicalized to [`CANON_F16_NAN_BITS`]
/// and total `Ord`/`Eq`/`Hash` matching IEEE 754 `totalOrder`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CanonF16(u16);

impl CanonF16 {
    /// Constructs from raw binary16 bits, canonicalizing any NaN payload.
    #[must_use]
    pub const fn from_bits(bits: u16) -> Self {
        if (bits & 0x7fff) > 0x7c00 {
            Self(CANON_F16_NAN_BITS)
        } else {
            Self(bits)
        }
    }

    /// Returns the canonical binary16 bit pattern.
    #[must_use]
    pub const fn to_bits(self) -> u16 {
        self.0
    }

    /// Converts an `f32` to `CanonF16` using IEEE 754 round-to-nearest-ties-to-even.
    #[must_use]
    pub fn from_f32(value: f32) -> Self {
        let bits = value.to_bits();
        let sign = ((bits >> 16) & 0x8000) as u16;
        let abs_bits = bits & 0x7fff_ffff;
        if abs_bits > 0x7f80_0000 {
            return Self(CANON_F16_NAN_BITS);
        }
        if abs_bits == 0x7f80_0000 {
            return Self(sign | 0x7c00);
        }
        let exp = (abs_bits >> 23) as i32 - 127;
        let frac = abs_bits & 0x007f_ffff;
        if exp > 15 {
            return Self(sign | 0x7c00);
        }
        if exp >= -14 {
            let mut h_frac = frac >> 13;
            let rem = frac & 0x1fff;
            if rem > 0x1000 || (rem == 0x1000 && (h_frac & 1) != 0) {
                h_frac += 1;
            }
            let combined = (((exp + 15) as u32) << 10) + h_frac;
            return Self(sign | (combined as u16));
        }
        if exp < -25 {
            return Self(sign);
        }
        let sig = frac | 0x0080_0000;
        let shift = (-1 - exp) as u32;
        let half = 1u32 << (shift - 1);
        let rem = sig & ((1u32 << shift) - 1);
        let mut q = sig >> shift;
        if rem > half || (rem == half && (q & 1) != 0) {
            q += 1;
        }
        Self(sign | (q as u16))
    }

    /// Converts an `f64` directly to `CanonF16` in a single round-to-nearest-ties-to-even
    /// step (avoiding double rounding through `f32`).
    #[must_use]
    pub fn from_f64(value: f64) -> Self {
        let bits = value.to_bits();
        let sign = ((bits >> 48) & 0x8000) as u16;
        let abs_bits = bits & 0x7fff_ffff_ffff_ffff;
        if abs_bits > 0x7ff0_0000_0000_0000 {
            return Self(CANON_F16_NAN_BITS);
        }
        if abs_bits == 0x7ff0_0000_0000_0000 {
            return Self(sign | 0x7c00);
        }
        let exp = ((abs_bits >> 52) as i32) - 1023;
        let frac = abs_bits & ((1u64 << 52) - 1);
        if exp > 15 {
            return Self(sign | 0x7c00);
        }
        if exp >= -14 {
            let mut h_frac = (frac >> 42) as u32;
            let rem = frac & ((1u64 << 42) - 1);
            let half = 1u64 << 41;
            if rem > half || (rem == half && (h_frac & 1) != 0) {
                h_frac += 1;
            }
            let combined = (((exp + 15) as u32) << 10) + h_frac;
            return Self(sign | (combined as u16));
        }
        if exp < -25 {
            return Self(sign);
        }
        let sig = frac | (1u64 << 52);
        let shift = (28 - exp) as u32;
        let half = 1u64 << (shift - 1);
        let rem = sig & ((1u64 << shift) - 1);
        let mut q = (sig >> shift) as u16;
        if rem > half || (rem == half && (q & 1) != 0) {
            q += 1;
        }
        Self(sign | q)
    }

    /// Exact widening conversion to `f32`.
    #[must_use]
    pub fn to_f32(self) -> f32 {
        let sign = u32::from(self.0 >> 15) << 31;
        let exp = u32::from((self.0 >> 10) & 0x1f);
        let frac = u32::from(self.0 & 0x03ff);
        if exp == 0 {
            if frac == 0 {
                return f32::from_bits(sign);
            }
            let shift = frac.leading_zeros() - 21;
            let norm_frac = (frac << shift) & 0x03ff;
            let f32_exp = (127 - 14 - shift) << 23;
            return f32::from_bits(sign | f32_exp | (norm_frac << 13));
        }
        if exp == 31 {
            if frac == 0 {
                return f32::from_bits(sign | 0x7f80_0000);
            }
            return f32::from_bits(CANON_F32_NAN_BITS);
        }
        f32::from_bits(sign | ((exp + (127 - 15)) << 23) | (frac << 13))
    }

    /// Exact widening conversion to `f64`.
    #[must_use]
    pub fn to_f64(self) -> f64 {
        f64::from(self.to_f32())
    }

    /// Returns the IEEE 754 classification of this value.
    #[must_use]
    pub const fn classify(self) -> FloatClass {
        let exp = (self.0 >> 10) & 0x1f;
        let frac = self.0 & 0x03ff;
        let neg = (self.0 >> 15) != 0;
        if exp == 31 {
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
        (self.0 & 0x7fff) > 0x7c00
    }

    /// Returns `true` when this value is `+Inf` or `-Inf`.
    #[must_use]
    pub const fn is_infinite(self) -> bool {
        (self.0 & 0x7fff) == 0x7c00
    }

    /// Returns `true` when this value is finite.
    #[must_use]
    pub const fn is_finite(self) -> bool {
        (self.0 & 0x7c00) != 0x7c00
    }

    /// Returns `true` when this value is `-0.0`.
    #[must_use]
    pub const fn is_neg_zero(self) -> bool {
        self.0 == 0x8000
    }

    /// Returns `true` when this value is a nonzero subnormal `f16`.
    #[must_use]
    pub const fn is_subnormal(self) -> bool {
        (self.0 & 0x7c00) == 0 && (self.0 & 0x03ff) != 0
    }

    /// Returns the least `CanonF16` strictly greater than `self` (IEEE `nextUp`).
    #[must_use]
    pub const fn next_up(self) -> Self {
        if self.is_nan() || self.0 == 0x7c00 {
            return self;
        }
        if (self.0 & 0x7fff) == 0 {
            return Self(0x0001);
        }
        if (self.0 & 0x8000) == 0 {
            Self(self.0 + 1)
        } else {
            Self(self.0 - 1)
        }
    }

    /// Returns the greatest `CanonF16` strictly less than `self` (IEEE `nextDown`).
    #[must_use]
    pub const fn next_down(self) -> Self {
        if self.is_nan() || self.0 == 0xfc00 {
            return self;
        }
        if (self.0 & 0x7fff) == 0 {
            return Self(0x8001);
        }
        if (self.0 & 0x8000) == 0 {
            Self(self.0 - 1)
        } else {
            Self(self.0 + 1)
        }
    }
}

impl Ord for CanonF16 {
    fn cmp(&self, other: &Self) -> Ordering {
        total_order_key_u16(self.0).cmp(&total_order_key_u16(other.0))
    }
}

impl PartialOrd for CanonF16 {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for CanonF16 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.to_f32())
    }
}

/// IEEE bfloat16 (`bf16`) with every NaN canonicalized to [`CANON_BF16_NAN_BITS`]
/// and total `Ord`/`Eq`/`Hash` matching IEEE 754 `totalOrder`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CanonBf16(u16);

impl CanonBf16 {
    /// Constructs from raw bfloat16 bits, canonicalizing any NaN payload.
    #[must_use]
    pub const fn from_bits(bits: u16) -> Self {
        if (bits & 0x7fff) > 0x7f80 {
            Self(CANON_BF16_NAN_BITS)
        } else {
            Self(bits)
        }
    }

    /// Returns the canonical bfloat16 bit pattern.
    #[must_use]
    pub const fn to_bits(self) -> u16 {
        self.0
    }

    /// Converts an `f32` to `CanonBf16` using IEEE 754 round-to-nearest-ties-to-even.
    #[must_use]
    pub fn from_f32(value: f32) -> Self {
        if value.is_nan() {
            return Self(CANON_BF16_NAN_BITS);
        }
        let bits = value.to_bits();
        if (bits & 0x7fff_ffff) == 0x7f80_0000 {
            return Self((bits >> 16) as u16);
        }
        let lsb = (bits >> 16) & 1;
        let rounded = bits.wrapping_add(0x7fff + lsb);
        Self((rounded >> 16) as u16)
    }

    /// Converts an `f64` directly to `CanonBf16` in a single round-to-nearest-ties-to-even
    /// step (avoiding double rounding through `f32`).
    #[must_use]
    pub fn from_f64(value: f64) -> Self {
        let bits = value.to_bits();
        let sign = ((bits >> 48) & 0x8000) as u16;
        let abs_bits = bits & 0x7fff_ffff_ffff_ffff;
        if abs_bits > 0x7ff0_0000_0000_0000 {
            return Self(CANON_BF16_NAN_BITS);
        }
        if abs_bits == 0x7ff0_0000_0000_0000 {
            return Self(sign | 0x7f80);
        }
        let exp = ((abs_bits >> 52) as i32) - 1023;
        let frac = abs_bits & ((1u64 << 52) - 1);
        if exp > 127 {
            return Self(sign | 0x7f80);
        }
        if exp >= -126 {
            let mut bf_frac = (frac >> 45) as u32;
            let rem = frac & ((1u64 << 45) - 1);
            let half = 1u64 << 44;
            if rem > half || (rem == half && (bf_frac & 1) != 0) {
                bf_frac += 1;
            }
            let combined = (((exp + 127) as u32) << 7) + bf_frac;
            return Self(sign | (combined as u16));
        }
        if exp < -134 {
            return Self(sign);
        }
        let sig = frac | (1u64 << 52);
        let shift = (-81 - exp) as u32;
        let half = 1u64 << (shift - 1);
        let rem = sig & ((1u64 << shift) - 1);
        let mut q = (sig >> shift) as u16;
        if rem > half || (rem == half && (q & 1) != 0) {
            q += 1;
        }
        Self(sign | q)
    }

    /// Exact widening conversion to `f32`.
    #[must_use]
    pub fn to_f32(self) -> f32 {
        f32::from_bits(u32::from(self.0) << 16)
    }

    /// Exact widening conversion to `f64`.
    #[must_use]
    pub fn to_f64(self) -> f64 {
        f64::from(self.to_f32())
    }

    /// Returns the IEEE 754 classification of this value.
    #[must_use]
    pub const fn classify(self) -> FloatClass {
        let exp = (self.0 >> 7) & 0xff;
        let frac = self.0 & 0x007f;
        let neg = (self.0 >> 15) != 0;
        if exp == 0xff {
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
        (self.0 & 0x7fff) > 0x7f80
    }

    /// Returns `true` when this value is `+Inf` or `-Inf`.
    #[must_use]
    pub const fn is_infinite(self) -> bool {
        (self.0 & 0x7fff) == 0x7f80
    }

    /// Returns `true` when this value is finite.
    #[must_use]
    pub const fn is_finite(self) -> bool {
        (self.0 & 0x7f80) != 0x7f80
    }

    /// Returns `true` when this value is `-0.0`.
    #[must_use]
    pub const fn is_neg_zero(self) -> bool {
        self.0 == 0x8000
    }

    /// Returns `true` when this value is a nonzero subnormal `bf16`.
    #[must_use]
    pub const fn is_subnormal(self) -> bool {
        (self.0 & 0x7f80) == 0 && (self.0 & 0x007f) != 0
    }

    /// Returns the least `CanonBf16` strictly greater than `self` (IEEE `nextUp`).
    #[must_use]
    pub const fn next_up(self) -> Self {
        if self.is_nan() || self.0 == 0x7f80 {
            return self;
        }
        if (self.0 & 0x7fff) == 0 {
            return Self(0x0001);
        }
        if (self.0 & 0x8000) == 0 {
            Self(self.0 + 1)
        } else {
            Self(self.0 - 1)
        }
    }

    /// Returns the greatest `CanonBf16` strictly less than `self` (IEEE `nextDown`).
    #[must_use]
    pub const fn next_down(self) -> Self {
        if self.is_nan() || self.0 == 0xff80 {
            return self;
        }
        if (self.0 & 0x7fff) == 0 {
            return Self(0x8001);
        }
        if (self.0 & 0x8000) == 0 {
            Self(self.0 - 1)
        } else {
            Self(self.0 + 1)
        }
    }
}

impl Ord for CanonBf16 {
    fn cmp(&self, other: &Self) -> Ordering {
        total_order_key_u16(self.0).cmp(&total_order_key_u16(other.0))
    }
}

impl PartialOrd for CanonBf16 {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for CanonBf16 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.to_f32())
    }
}

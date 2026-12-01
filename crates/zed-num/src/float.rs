//! Canonical IEEE 754 `f64` and `f32` wrappers with total ordering and
//! faithfully rounded (`< 1 ulp`) `f64 ^ Int` integer exponentiation.

use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};

use crate::int::Int;

mod pow;
pub use pow::float_pow_int;

/// Canonical quiet NaN bit pattern for `f64` (IEEE 754-2019 single canonical NaN).
pub const CANON_F64_NAN_BITS: u64 = 0x7ff8_0000_0000_0000;

/// Canonical quiet NaN bit pattern for `f32` (IEEE 754-2019 single canonical NaN).
pub const CANON_F32_NAN_BITS: u32 = 0x7fc0_0000;

/// Fine-grained IEEE 754 floating-point classification distinguishing `-0.0`,
/// `+0.0`, `-Inf`, `+Inf`, `NaN`, subnormals, and normal values.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FloatClass {
    /// Canonical quiet NaN.
    Nan,
    /// Negative infinity (`-Inf`).
    NegInf,
    /// Positive infinity (`+Inf`).
    PosInf,
    /// Negative zero (`-0.0`).
    NegZero,
    /// Positive zero (`+0.0`).
    PosZero,
    /// Finite nonzero subnormal number.
    Subnormal,
    /// Finite nonzero normal number.
    Normal,
}

/// IEEE 754 `f64` with every NaN canonicalized to [`CANON_F64_NAN_BITS`] and
/// total `Ord`/`Eq`/`Hash` matching IEEE 754 `totalOrder`.
#[derive(Clone, Copy, Debug)]
pub struct CanonF64(f64);

impl CanonF64 {
    /// Wraps `value`, canonicalizing any NaN payload to [`CANON_F64_NAN_BITS`].
    #[must_use]
    pub fn new(value: f64) -> Self {
        if value.is_nan() {
            Self(f64::from_bits(CANON_F64_NAN_BITS))
        } else {
            Self(value)
        }
    }

    /// Constructs from raw IEEE 754 bits, canonicalizing any NaN payload.
    #[must_use]
    pub fn from_bits(bits: u64) -> Self {
        Self::new(f64::from_bits(bits))
    }

    /// Returns the underlying `f64`.
    #[must_use]
    pub const fn get(self) -> f64 {
        self.0
    }

    /// Returns the canonical IEEE 754 bit pattern.
    #[must_use]
    pub const fn to_bits(self) -> u64 {
        self.0.to_bits()
    }

    /// Returns the IEEE 754 classification of this value.
    #[must_use]
    pub fn classify(self) -> FloatClass {
        let bits = self.to_bits();
        let exp = (bits >> 52) & 0x7ff;
        let frac = bits & ((1u64 << 52) - 1);
        let neg = (bits >> 63) != 0;
        if exp == 0x7ff {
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
    pub fn is_nan(self) -> bool {
        self.0.is_nan()
    }

    /// Returns `true` when this value is `+Inf` or `-Inf`.
    #[must_use]
    pub fn is_infinite(self) -> bool {
        self.0.is_infinite()
    }

    /// Returns `true` when this value is neither NaN nor infinite.
    #[must_use]
    pub fn is_finite(self) -> bool {
        self.0.is_finite()
    }

    /// Returns `true` when this value is `-0.0`.
    #[must_use]
    pub const fn is_neg_zero(self) -> bool {
        self.to_bits() == 0x8000_0000_0000_0000
    }

    /// Returns `true` when this value is a nonzero subnormal float.
    #[must_use]
    pub fn is_subnormal(self) -> bool {
        self.classify() == FloatClass::Subnormal
    }

    /// Returns the least `CanonF64` strictly greater than `self` (IEEE `nextUp`).
    #[must_use]
    pub fn next_up(self) -> Self {
        Self::new(self.0.next_up())
    }

    /// Returns the greatest `CanonF64` strictly less than `self` (IEEE `nextDown`).
    #[must_use]
    pub fn next_down(self) -> Self {
        Self::new(self.0.next_down())
    }

    /// Raises `self` to an exact arbitrary-precision integer exponent `exp`.
    #[must_use]
    pub fn pow_int(self, exp: &Int) -> Self {
        Self::new(float_pow_int(self.0, exp))
    }

    /// Returns a monotonic `u64` key whose unsigned order matches IEEE 754 `totalOrder`.
    #[must_use]
    pub const fn total_order_key(self) -> u64 {
        let bits = self.to_bits();
        let sign_mask = ((bits as i64) >> 63) as u64;
        bits ^ (sign_mask | (1u64 << 63))
    }

    /// Sorts a slice of [`CanonF64`] in ascending `totalOrder` in `O(n)` time
    /// using an 8-pass LSD radix sort for slices of length `>= 128` (and
    /// `sort_unstable` for small slices).
    pub fn sort_slice(slice: &mut [Self]) {
        // Rule 4 equal-output crossover (`C1-13`): `CanonF64` canonicalizes every NaN to
        // `CANON_F64_NAN_BITS` so `Eq` is bitwise identity (`total_order_key` is a bijection
        // onto `u64`), making unstable tie order unobservable: `sort_unstable(x) == radix(x)`.
        if slice.len() < 128 {
            slice.sort_unstable();
            return;
        }
        let n = slice.len();
        let mut scratch = vec![Self(0.0); n];
        let mut src_is_slice = true;
        for shift in (0..64u32).step_by(8) {
            let mut counts = [0usize; 256];
            let (src, dst) = if src_is_slice {
                (&slice[..], &mut scratch[..])
            } else {
                (&scratch[..], &mut slice[..])
            };
            for &val in src {
                let bucket = ((val.total_order_key() >> shift) & 0xff) as usize;
                counts[bucket] += 1;
            }
            if counts.contains(&n) {
                continue;
            }
            let mut sum = 0usize;
            for count in &mut counts {
                let c = *count;
                *count = sum;
                sum += c;
            }
            for &val in src {
                let bucket = ((val.total_order_key() >> shift) & 0xff) as usize;
                let pos = counts[bucket];
                dst[pos] = val;
                counts[bucket] = pos + 1;
            }
            src_is_slice = !src_is_slice;
        }
        if !src_is_slice {
            slice.copy_from_slice(&scratch);
        }
    }
}

impl PartialEq for CanonF64 {
    fn eq(&self, other: &Self) -> bool {
        self.to_bits() == other.to_bits()
    }
}

impl Eq for CanonF64 {}

impl Hash for CanonF64 {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.to_bits().hash(state);
    }
}

impl Ord for CanonF64 {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.total_cmp(&other.0)
    }
}

impl PartialOrd for CanonF64 {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for CanonF64 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

/// IEEE 754 `f32` with every NaN canonicalized to [`CANON_F32_NAN_BITS`] and
/// total `Ord`/`Eq`/`Hash` matching IEEE 754 `totalOrder`.
#[derive(Clone, Copy, Debug)]
pub struct CanonF32(f32);

impl CanonF32 {
    /// Wraps `value`, canonicalizing any NaN payload to [`CANON_F32_NAN_BITS`].
    #[must_use]
    pub fn new(value: f32) -> Self {
        if value.is_nan() {
            Self(f32::from_bits(CANON_F32_NAN_BITS))
        } else {
            Self(value)
        }
    }

    /// Constructs from raw IEEE 754 bits, canonicalizing any NaN payload.
    #[must_use]
    pub fn from_bits(bits: u32) -> Self {
        Self::new(f32::from_bits(bits))
    }

    /// Returns the underlying `f32`.
    #[must_use]
    pub const fn get(self) -> f32 {
        self.0
    }

    /// Returns the canonical IEEE 754 bit pattern.
    #[must_use]
    pub const fn to_bits(self) -> u32 {
        self.0.to_bits()
    }

    /// Returns the IEEE 754 classification of this value.
    #[must_use]
    pub fn classify(self) -> FloatClass {
        let bits = self.to_bits();
        let exp = (bits >> 23) & 0xff;
        let frac = bits & 0x007f_ffff;
        let neg = (bits >> 31) != 0;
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
    pub fn is_nan(self) -> bool {
        self.0.is_nan()
    }

    /// Returns `true` when this value is `+Inf` or `-Inf`.
    #[must_use]
    pub fn is_infinite(self) -> bool {
        self.0.is_infinite()
    }

    /// Returns `true` when this value is neither NaN nor infinite.
    #[must_use]
    pub fn is_finite(self) -> bool {
        self.0.is_finite()
    }

    /// Returns `true` when this value is `-0.0`.
    #[must_use]
    pub const fn is_neg_zero(self) -> bool {
        self.to_bits() == 0x8000_0000
    }

    /// Returns `true` when this value is a nonzero subnormal float.
    #[must_use]
    pub fn is_subnormal(self) -> bool {
        self.classify() == FloatClass::Subnormal
    }

    /// Returns the least `CanonF32` strictly greater than `self` (IEEE `nextUp`).
    #[must_use]
    pub fn next_up(self) -> Self {
        Self::new(self.0.next_up())
    }

    /// Returns the greatest `CanonF32` strictly less than `self` (IEEE `nextDown`).
    #[must_use]
    pub fn next_down(self) -> Self {
        Self::new(self.0.next_down())
    }
}

impl PartialEq for CanonF32 {
    fn eq(&self, other: &Self) -> bool {
        self.to_bits() == other.to_bits()
    }
}

impl Eq for CanonF32 {}

impl Hash for CanonF32 {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.to_bits().hash(state);
    }
}

impl Ord for CanonF32 {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.total_cmp(&other.0)
    }
}

impl PartialOrd for CanonF32 {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for CanonF32 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

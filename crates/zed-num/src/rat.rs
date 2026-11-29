//! Exact canonical rational numbers (`rat` in Zed).
//!
//! Invariant: `den > 0` and `gcd(|num|, den) == 1` (with zero stored as `0/1`).
//! Two rationals are equal iff their canonical `(num, den)` pairs are identical,
//! and `Ord` is always 100% exact mathematical order.

use std::cmp::Ordering;
use std::fmt;

use num_bigint::BigInt;

use crate::NumError;
use crate::float::{CanonF32, CanonF64};
use crate::float16::{CanonBf16, CanonF16};
use crate::int::Int;

mod sort;

/// Exact canonical rational number (`rat` in Zed).
///
/// Invariant: `den > 0` and `gcd(|num|, den) == 1`. Equality, ordering, and
/// hashing are strictly mathematical with zero approximate fallbacks.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Rat {
    num: Int,
    den: Int,
}

impl Default for Rat {
    fn default() -> Self {
        Self::zero()
    }
}

impl Rat {
    /// Returns zero (`0/1`).
    #[must_use]
    pub const fn zero() -> Self {
        Self {
            num: Int::zero(),
            den: Int::one(),
        }
    }

    /// Returns one (`1/1`).
    #[must_use]
    pub const fn one() -> Self {
        Self {
            num: Int::one(),
            den: Int::one(),
        }
    }

    /// Constructs a canonical rational `num / den`.
    pub fn new(num: Int, den: Int) -> Result<Self, NumError> {
        if den.is_zero() {
            return Err(NumError::DivisionByZero);
        }
        if num.is_zero() {
            return Ok(Self::zero());
        }
        let (n, d) = if den.is_negative() {
            (num.neg(), den.neg())
        } else {
            (num, den)
        };
        let g = n.gcd(&d);
        if g == Int::one() {
            Ok(Self { num: n, den: d })
        } else {
            Ok(Self {
                num: n.div_floor_nonzero(&g),
                den: d.div_floor_nonzero(&g),
            })
        }
    }

    /// Constructs a rational equal to integer `n`.
    #[must_use]
    pub const fn from_int(n: Int) -> Self {
        Self {
            num: n,
            den: Int::one(),
        }
    }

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

    fn from_finite_nonzero_f64(value: f64) -> Self {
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

    /// Returns the canonical numerator.
    #[must_use]
    pub fn num(&self) -> Int {
        self.num.clone()
    }

    /// Returns the strictly positive canonical denominator.
    #[must_use]
    pub fn den(&self) -> Int {
        self.den.clone()
    }

    /// Borrows the canonical numerator without cloning.
    #[must_use]
    pub const fn num_ref(&self) -> &Int {
        &self.num
    }

    /// Borrows the canonical denominator without cloning.
    #[must_use]
    pub const fn den_ref(&self) -> &Int {
        &self.den
    }

    /// Returns `true` when this rational is zero.
    #[must_use]
    pub const fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    /// Returns `true` when this rational is strictly negative.
    #[must_use]
    pub fn is_negative(&self) -> bool {
        self.num.is_negative()
    }

    /// Returns `true` when this rational is strictly positive.
    #[must_use]
    pub fn is_positive(&self) -> bool {
        self.num.is_positive()
    }

    /// Returns `true` when `den == 1` (this rational is an exact integer).
    #[must_use]
    pub fn is_integer(&self) -> bool {
        self.den == Int::one()
    }

    /// Exact negation `-self`.
    #[must_use]
    pub fn neg(&self) -> Self {
        Self {
            num: self.num.neg(),
            den: self.den.clone(),
        }
    }

    /// Exact absolute value `|self|`.
    #[must_use]
    pub fn abs(&self) -> Self {
        Self {
            num: self.num.abs(),
            den: self.den.clone(),
        }
    }

    /// Exact sum `self + rhs`.
    #[must_use]
    pub fn add(&self, rhs: &Self) -> Self {
        if self.is_zero() {
            return rhs.clone();
        }
        if rhs.is_zero() {
            return self.clone();
        }
        let g = self.den.gcd(&rhs.den);
        let (a_den, b_den) = if g == Int::one() {
            (self.den.clone(), rhs.den.clone())
        } else {
            (
                self.den.div_floor_nonzero(&g),
                rhs.den.div_floor_nonzero(&g),
            )
        };
        let num = self.num.mul(&b_den).add(&rhs.num.mul(&a_den));
        if num.is_zero() {
            return Self::zero();
        }
        let den = a_den.mul(&rhs.den);
        let g2 = num.gcd(&g);
        if g2 == Int::one() {
            Self { num, den }
        } else {
            Self {
                num: num.div_floor_nonzero(&g2),
                den: den.div_floor_nonzero(&g2),
            }
        }
    }

    /// Exact difference `self - rhs`.
    #[must_use]
    pub fn sub(&self, rhs: &Self) -> Self {
        self.add(&rhs.neg())
    }

    /// Exact product `self * rhs`.
    #[must_use]
    pub fn mul(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::zero();
        }
        let g1 = self.num.gcd(&rhs.den);
        let g2 = rhs.num.gcd(&self.den);
        let a = if g1 == Int::one() {
            self.num.clone()
        } else {
            self.num.div_floor_nonzero(&g1)
        };
        let d = if g1 == Int::one() {
            rhs.den.clone()
        } else {
            rhs.den.div_floor_nonzero(&g1)
        };
        let c = if g2 == Int::one() {
            rhs.num.clone()
        } else {
            rhs.num.div_floor_nonzero(&g2)
        };
        let b = if g2 == Int::one() {
            self.den.clone()
        } else {
            self.den.div_floor_nonzero(&g2)
        };
        Self {
            num: a.mul(&c),
            den: b.mul(&d),
        }
    }

    /// Exact multiplicative inverse `1 / self`.
    pub fn recip(&self) -> Result<Self, NumError> {
        if self.is_zero() {
            return Err(NumError::DivisionByZero);
        }
        if self.num.is_negative() {
            Ok(Self {
                num: self.den.neg(),
                den: self.num.neg(),
            })
        } else {
            Ok(Self {
                num: self.den.clone(),
                den: self.num.clone(),
            })
        }
    }

    /// Exact quotient `self / rhs`.
    pub fn div(&self, rhs: &Self) -> Result<Self, NumError> {
        let inv = rhs.recip()?;
        Ok(self.mul(&inv))
    }

    /// Exact integer power `self ^ exp` (supports negative exponents when `self != 0`).
    pub fn pow(&self, exp: i32) -> Result<Self, NumError> {
        if exp == 0 {
            return Ok(Self::one());
        }
        let abs_exp = exp.unsigned_abs();
        let base = if exp < 0 { self.recip()? } else { self.clone() };
        Ok(Self {
            num: base.num.pow(abs_exp),
            den: base.den.pow(abs_exp),
        })
    }

    /// Largest integer `<= self`.
    #[must_use]
    pub fn floor(&self) -> Int {
        self.num.div_floor_nonzero(&self.den)
    }

    /// Smallest integer `>= self`.
    #[must_use]
    pub fn ceil(&self) -> Int {
        self.num.neg().div_floor_nonzero(&self.den).neg()
    }

    /// Integer part of `self`, rounding toward zero.
    #[must_use]
    pub fn trunc(&self) -> Int {
        if self.num.is_negative() {
            self.ceil()
        } else {
            self.floor()
        }
    }

    /// Exact comparison between this rational and an [`Int`].
    #[must_use]
    pub fn cmp_int(&self, rhs: &Int) -> Ordering {
        if let (Some(an), Some(ad), Some(b)) =
            (self.num.as_small(), self.den.as_small(), rhs.as_small())
        {
            return i128::from(an).cmp(&(i128::from(b) * i128::from(ad)));
        }
        self.num.cmp(&rhs.mul(&self.den))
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

impl Ord for Rat {
    fn cmp(&self, other: &Self) -> Ordering {
        if let (Some(an), Some(ad), Some(bn), Some(bd)) = (
            self.num.as_small(),
            self.den.as_small(),
            other.num.as_small(),
            other.den.as_small(),
        ) {
            return (i128::from(an) * i128::from(bd)).cmp(&(i128::from(bn) * i128::from(ad)));
        }
        let sign_ord = self.num.signum().cmp(&other.num.signum());
        if sign_ord != Ordering::Equal {
            return sign_ord;
        }
        if self.den == other.den {
            return self.num.cmp(&other.num);
        }
        self.num.mul(&other.den).cmp(&other.num.mul(&self.den))
    }
}

impl PartialOrd for Rat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Rat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_integer() {
            write!(f, "{}r", self.num)
        } else {
            write!(f, "{}/{}r", self.num, self.den)
        }
    }
}

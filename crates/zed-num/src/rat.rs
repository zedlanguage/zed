//! Exact canonical rational numbers (`rat` in Zed).
//!
//! Invariant: `den > 0` and `gcd(|num|, den) == 1` (with zero stored as `0/1`).
//! Two rationals are equal iff their canonical `(num, den)` pairs are identical,
//! and `Ord` is always 100% exact mathematical order.

use std::cmp::Ordering;
use std::fmt;

use crate::NumError;
use crate::int::Int;

mod fast;
pub(crate) mod float_conv;
mod sort;

pub use float_conv::RoundMode;
pub(crate) use float_conv::pack_ieee_from_ratio;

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
    #[inline]
    pub fn new(num: Int, den: Int) -> Result<Self, NumError> {
        if den.is_zero() {
            return Err(NumError::DivisionByZero);
        }
        if num.is_zero() {
            return Ok(Self::zero());
        }
        if let (Some(n), Some(d)) = (num.as_small(), den.as_small()) {
            return Ok(fast::new_small(n, d));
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
    #[inline]
    pub fn add(&self, rhs: &Self) -> Self {
        if self.is_zero() {
            return rhs.clone();
        }
        if rhs.is_zero() {
            return self.clone();
        }
        if let (Some(an), Some(ad), Some(bn), Some(bd)) = (
            self.num.as_small(),
            self.den.as_small(),
            rhs.num.as_small(),
            rhs.den.as_small(),
        ) && let Some(fast) = fast::add_small_signed(an, ad, i128::from(bn), bd)
        {
            return fast;
        }
        let g = self.den.gcd(&rhs.den);
        if g == Int::one() {
            // Coprime denominators: gcd(a*d + c*b, b*d) == 1 automatically (`A1-31`).
            let num = self.num.mul(&rhs.den).add(&rhs.num.mul(&self.den));
            if num.is_zero() {
                return Self::zero();
            }
            return Self {
                num,
                den: self.den.mul(&rhs.den),
            };
        }
        let a_den = self.den.div_floor_nonzero(&g);
        let b_den = rhs.den.div_floor_nonzero(&g);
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
    #[inline]
    pub fn sub(&self, rhs: &Self) -> Self {
        if rhs.is_zero() {
            return self.clone();
        }
        if self.is_zero() {
            return rhs.neg();
        }
        if let (Some(an), Some(ad), Some(bn), Some(bd)) = (
            self.num.as_small(),
            self.den.as_small(),
            rhs.num.as_small(),
            rhs.den.as_small(),
        ) && let Some(fast) = fast::add_small_signed(an, ad, -i128::from(bn), bd)
        {
            return fast;
        }
        self.add(&rhs.neg())
    }

    /// Exact product `self * rhs`.
    #[must_use]
    #[inline]
    pub fn mul(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::zero();
        }
        if let (Some(an), Some(ad), Some(bn), Some(bd)) = (
            self.num.as_small(),
            self.den.as_small(),
            rhs.num.as_small(),
            rhs.den.as_small(),
        ) {
            return fast::mul_small_signed(an, ad, i128::from(bn), bd as u64);
        }
        if self.num == Int::one() && self.den == Int::one() {
            return rhs.clone();
        }
        if rhs.num == Int::one() && rhs.den == Int::one() {
            return self.clone();
        }
        let g1 = self.num.gcd(&rhs.den);
        let g2 = rhs.num.gcd(&self.den);
        let (a_owned, d_owned) = if g1 == Int::one() {
            (None, None)
        } else {
            (
                Some(self.num.div_floor_nonzero(&g1)),
                Some(rhs.den.div_floor_nonzero(&g1)),
            )
        };
        let (c_owned, b_owned) = if g2 == Int::one() {
            (None, None)
        } else {
            (
                Some(rhs.num.div_floor_nonzero(&g2)),
                Some(self.den.div_floor_nonzero(&g2)),
            )
        };
        let a = a_owned.as_ref().unwrap_or(&self.num);
        let d = d_owned.as_ref().unwrap_or(&rhs.den);
        let c = c_owned.as_ref().unwrap_or(&rhs.num);
        let b = b_owned.as_ref().unwrap_or(&self.den);
        Self {
            num: a.mul(c),
            den: b.mul(d),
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
    #[inline]
    pub fn div(&self, rhs: &Self) -> Result<Self, NumError> {
        if let (Some(an), Some(ad), Some(bn), Some(bd)) = (
            self.num.as_small(),
            self.den.as_small(),
            rhs.num.as_small(),
            rhs.den.as_small(),
        ) {
            if bn == 0 {
                return Err(NumError::DivisionByZero);
            }
            if an == 0 {
                return Ok(Self::zero());
            }
            let (inv_n, inv_d_u) = if bn < 0 {
                (-i128::from(bd), bn.unsigned_abs())
            } else {
                (i128::from(bd), bn as u64)
            };
            return Ok(fast::mul_small_signed(an, ad, inv_n, inv_d_u));
        }
        let inv = rhs.recip()?;
        Ok(self.mul(&inv))
    }

    /// Exact integer power `self ^ exp` (supports negative exponents when `self != 0`).
    ///
    /// Restricted to crate-internal tests (`S1-19`); external callers MUST use
    /// [`Rat::pow_checked`] with an explicit bit-width cap.
    #[cfg(test)]
    pub(crate) fn pow(&self, exp: i32) -> Result<Self, NumError> {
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

    /// Exact integer power `self ^ exp` with an explicit bit-width cap
    /// (`Err(NumError::ExponentOverflow)` if either the resulting numerator or
    /// denominator would exceed `max_bits` bits).
    ///
    /// Supports arbitrary [`Int`] exponents including negative exponents when
    /// `self != 0` (`0^0 == 1`, `0^(-k)` returns `Err(NumError::DivisionByZero)`).
    ///
    /// Unbounded `Rat::pow` is intentionally not part of the public API (`S1-19`):
    ///
    /// ```compile_fail
    /// use zed_num::{Int, Rat};
    /// let r = Rat::from_int(Int::from(2));
    /// let _ = r.pow(10);
    /// ```
    pub fn pow_checked(&self, exp: &Int, max_bits: u64) -> Result<Self, NumError> {
        if exp.is_zero() {
            return if max_bits == 0 {
                Err(NumError::ExponentOverflow { max_bits })
            } else {
                Ok(Self::one())
            };
        }
        let (base_num, base_den, abs_exp) = if exp.is_negative() {
            let inv = self.recip()?;
            (inv.num, inv.den, exp.neg())
        } else {
            (self.num.clone(), self.den.clone(), exp.clone())
        };
        if base_num.is_zero() {
            return if max_bits == 0 {
                Err(NumError::ExponentOverflow { max_bits })
            } else {
                Ok(Self::zero())
            };
        }
        let num = base_num.pow_checked(&abs_exp, max_bits)?;
        let den = base_den.pow_checked(&abs_exp, max_bits)?;
        Ok(Self { num, den })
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

    #[inline]
    pub(super) const fn from_raw_parts(num: Int, den: Int) -> Self {
        Self { num, den }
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
        let sign = self.num.signum();
        let sign_ord = sign.cmp(&other.num.signum());
        if sign_ord != Ordering::Equal {
            return sign_ord;
        }
        if self.den == other.den {
            return self.num.cmp(&other.num);
        }
        // O(1) bit-length pre-check: 2^(L-2) <= |a|*d < 2^L and 2^(R-2) <= |c|*b < 2^R,
        // so |L - R| >= 2 strictly decides |a|*d vs |c|*b with zero multiplication.
        let lhs_bits = u128::from(self.num.bit_len()) + u128::from(other.den.bit_len());
        let rhs_bits = u128::from(other.num.bit_len()) + u128::from(self.den.bit_len());
        if lhs_bits >= rhs_bits + 2 {
            return if sign < 0 {
                Ordering::Less
            } else {
                Ordering::Greater
            };
        }
        if rhs_bits >= lhs_bits + 2 {
            return if sign < 0 {
                Ordering::Greater
            } else {
                Ordering::Less
            };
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rat_internal_pow_matches_pow_checked() {
        let a = Rat::new(Int::from(-1), Int::from(2)).unwrap_or_else(|_| Rat::zero());
        assert_eq!(a.pow(0), Ok(Rat::one()));
        assert_eq!(a.pow(3), a.pow_checked(&Int::from(3), 64));
        assert_eq!(a.pow(-3), a.pow_checked(&Int::from(-3), 64));
        assert_eq!(Rat::zero().pow(-1), Err(NumError::DivisionByZero));
    }
}

//! Exact unbounded integers (`int` in Zed) with an inline `i64` small-value
//! representation that promotes seamlessly to `num_bigint::BigInt` on overflow.

use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{Signed, ToPrimitive, Zero};

use crate::NumError;

mod convert;

/// Default maximum result bit width accepted by [`Int::pow_checked`].
pub const DEFAULT_POW_MAX_BITS: u64 = 1 << 20;

/// Internal canonical storage for [`Int`].
///
/// Invariant: any value in `i64::MIN..=i64::MAX` is ALWAYS stored as `Small`.
/// `Big` is used strictly for values outside `i64`.
#[derive(Clone, Debug)]
enum IntRepr {
    Small(i64),
    Big(Box<BigInt>),
}

/// Exact arbitrary-precision integer (`int` in Zed).
///
/// Values fitting in `i64` incur zero heap allocations while promoting
/// transparently to `BigInt` on overflow. `Eq`, `Ord`, and `Hash` depend
/// purely on the mathematical integer value and are identical across small
/// and wide representations.
#[derive(Clone, Debug)]
pub struct Int(IntRepr);

impl Default for Int {
    fn default() -> Self {
        Self::zero()
    }
}

impl Int {
    /// Returns zero.
    #[must_use]
    pub const fn zero() -> Self {
        Self(IntRepr::Small(0))
    }

    /// Returns one.
    #[must_use]
    pub const fn one() -> Self {
        Self(IntRepr::Small(1))
    }

    /// Wraps a `BigInt`, normalizing values in `i64` range to inline storage.
    #[must_use]
    pub fn from_bigint(value: BigInt) -> Self {
        match value.to_i64() {
            Some(v) => Self(IntRepr::Small(v)),
            None => Self(IntRepr::Big(Box::new(value))),
        }
    }

    /// Returns the inline `i64` value if this integer fits in `i64`.
    #[must_use]
    pub const fn as_small(&self) -> Option<i64> {
        match self.0 {
            IntRepr::Small(v) => Some(v),
            IntRepr::Big(_) => None,
        }
    }

    /// Converts this integer into an owned `BigInt`.
    #[must_use]
    pub fn as_bigint(&self) -> BigInt {
        self.to_bigint()
    }

    /// Converts this integer into an owned `BigInt`.
    #[must_use]
    pub fn to_bigint(&self) -> BigInt {
        match &self.0 {
            IntRepr::Small(v) => BigInt::from(*v),
            IntRepr::Big(b) => (**b).clone(),
        }
    }

    pub(crate) fn with_bigint<R>(&self, f: impl FnOnce(&BigInt) -> R) -> R {
        match &self.0 {
            IntRepr::Small(v) => f(&BigInt::from(*v)),
            IntRepr::Big(b) => f(b),
        }
    }

    /// Returns `true` when this integer is zero.
    #[must_use]
    pub const fn is_zero(&self) -> bool {
        matches!(self.0, IntRepr::Small(0))
    }

    /// Returns `true` when this integer is strictly negative.
    #[must_use]
    pub fn is_negative(&self) -> bool {
        match &self.0 {
            IntRepr::Small(v) => *v < 0,
            IntRepr::Big(b) => b.is_negative(),
        }
    }

    /// Returns `true` when this integer is strictly positive.
    #[must_use]
    pub fn is_positive(&self) -> bool {
        match &self.0 {
            IntRepr::Small(v) => *v > 0,
            IntRepr::Big(b) => b.is_positive(),
        }
    }

    /// Returns `true` when this integer is odd.
    #[must_use]
    pub fn is_odd(&self) -> bool {
        match &self.0 {
            IntRepr::Small(v) => (v & 1) != 0,
            IntRepr::Big(b) => b.is_odd(),
        }
    }

    /// Returns `-1`, `0`, or `1` according to the sign of `self`.
    #[must_use]
    pub fn signum(&self) -> i8 {
        match &self.0 {
            IntRepr::Small(v) => match v.cmp(&0) {
                Ordering::Less => -1,
                Ordering::Equal => 0,
                Ordering::Greater => 1,
            },
            IntRepr::Big(b) => {
                if b.is_negative() {
                    -1
                } else {
                    1
                }
            }
        }
    }

    /// Returns the minimum number of bits needed to represent `|self|` (`0` for `0`).
    #[must_use]
    pub fn bit_len(&self) -> u64 {
        match &self.0 {
            IntRepr::Small(0) => 0,
            IntRepr::Small(v) => u64::from(64 - v.unsigned_abs().leading_zeros()),
            IntRepr::Big(b) => b.bits(),
        }
    }

    /// Exact sum `self + rhs`.
    #[must_use]
    pub fn add(&self, rhs: &Self) -> Self {
        match (&self.0, &rhs.0) {
            (IntRepr::Small(a), IntRepr::Small(b)) => match a.checked_add(*b) {
                Some(s) => Self(IntRepr::Small(s)),
                None => Self::from(i128::from(*a) + i128::from(*b)),
            },
            (IntRepr::Small(a), IntRepr::Big(b)) => Self::from_bigint(&**b + *a),
            (IntRepr::Big(a), IntRepr::Small(b)) => Self::from_bigint(&**a + *b),
            (IntRepr::Big(a), IntRepr::Big(b)) => Self::from_bigint(&**a + &**b),
        }
    }

    /// Exact difference `self - rhs`.
    #[must_use]
    pub fn sub(&self, rhs: &Self) -> Self {
        match (&self.0, &rhs.0) {
            (IntRepr::Small(a), IntRepr::Small(b)) => match a.checked_sub(*b) {
                Some(d) => Self(IntRepr::Small(d)),
                None => Self::from(i128::from(*a) - i128::from(*b)),
            },
            (IntRepr::Small(a), IntRepr::Big(b)) => Self::from_bigint(BigInt::from(*a) - &**b),
            (IntRepr::Big(a), IntRepr::Small(b)) => Self::from_bigint(&**a - *b),
            (IntRepr::Big(a), IntRepr::Big(b)) => Self::from_bigint(&**a - &**b),
        }
    }

    /// Exact product `self * rhs`.
    #[must_use]
    pub fn mul(&self, rhs: &Self) -> Self {
        match (&self.0, &rhs.0) {
            (IntRepr::Small(a), IntRepr::Small(b)) => match a.checked_mul(*b) {
                Some(p) => Self(IntRepr::Small(p)),
                None => Self::from(i128::from(*a) * i128::from(*b)),
            },
            (IntRepr::Small(a), IntRepr::Big(b)) => Self::from_bigint(&**b * *a),
            (IntRepr::Big(a), IntRepr::Small(b)) => Self::from_bigint(&**a * *b),
            (IntRepr::Big(a), IntRepr::Big(b)) => Self::from_bigint(&**a * &**b),
        }
    }

    /// Exact negation `-self`.
    #[must_use]
    pub fn neg(&self) -> Self {
        match &self.0 {
            IntRepr::Small(v) => match v.checked_neg() {
                Some(n) => Self(IntRepr::Small(n)),
                None => Self::from(-i128::from(*v)),
            },
            IntRepr::Big(b) => Self::from_bigint(-&**b),
        }
    }

    /// Exact absolute value `|self|`.
    #[must_use]
    pub fn abs(&self) -> Self {
        match &self.0 {
            IntRepr::Small(v) => match v.checked_abs() {
                Some(a) => Self(IntRepr::Small(a)),
                None => Self::from(i128::from(*v).abs()),
            },
            IntRepr::Big(b) => Self::from_bigint(b.abs()),
        }
    }

    /// Floor integer division `floor(self / rhs)` (rounds toward `-inf`).
    pub fn div_floor(&self, rhs: &Self) -> Result<Self, NumError> {
        if rhs.is_zero() {
            return Err(NumError::DivisionByZero);
        }
        Ok(self.div_floor_nonzero(rhs))
    }

    pub(crate) fn div_floor_nonzero(&self, rhs: &Self) -> Self {
        match (&self.0, &rhs.0) {
            (IntRepr::Small(a), IntRepr::Small(b)) => {
                let (a, b) = (i128::from(*a), i128::from(*b));
                let (q, r) = (a / b, a % b);
                let q = if r != 0 && (r < 0) != (b < 0) {
                    q - 1
                } else {
                    q
                };
                Self::from(q)
            }
            _ => self.with_bigint(|a| rhs.with_bigint(|b| Self::from_bigint(a.div_floor(b)))),
        }
    }

    /// Floor remainder `self - floor(self / rhs) * rhs` (shares the sign of `rhs`).
    pub fn mod_floor(&self, rhs: &Self) -> Result<Self, NumError> {
        if rhs.is_zero() {
            return Err(NumError::DivisionByZero);
        }
        Ok(self.mod_floor_nonzero(rhs))
    }

    pub(crate) fn mod_floor_nonzero(&self, rhs: &Self) -> Self {
        match (&self.0, &rhs.0) {
            (IntRepr::Small(a), IntRepr::Small(b)) => {
                let (a, b) = (i128::from(*a), i128::from(*b));
                let r = a % b;
                let r = if r != 0 && (r < 0) != (b < 0) {
                    r + b
                } else {
                    r
                };
                Self::from(r)
            }
            _ => self.with_bigint(|a| rhs.with_bigint(|b| Self::from_bigint(a.mod_floor(b)))),
        }
    }

    /// Euclidean division quotient `q` satisfying `self = q * rhs + r` with `0 <= r < |rhs|`.
    pub fn div_euclid(&self, rhs: &Self) -> Result<Self, NumError> {
        if rhs.is_zero() {
            return Err(NumError::DivisionByZero);
        }
        match (&self.0, &rhs.0) {
            (IntRepr::Small(a), IntRepr::Small(b)) => {
                Ok(Self::from(i128::from(*a).div_euclid(i128::from(*b))))
            }
            _ => self.with_bigint(|a| {
                rhs.with_bigint(|b| {
                    let (q, r) = a.div_rem(b);
                    let q = if r.is_negative() {
                        if b.is_positive() { q - 1 } else { q + 1 }
                    } else {
                        q
                    };
                    Ok(Self::from_bigint(q))
                })
            }),
        }
    }

    /// Euclidean remainder `r` satisfying `self = q * rhs + r` with `0 <= r < |rhs|`.
    pub fn rem_euclid(&self, rhs: &Self) -> Result<Self, NumError> {
        if rhs.is_zero() {
            return Err(NumError::DivisionByZero);
        }
        match (&self.0, &rhs.0) {
            (IntRepr::Small(a), IntRepr::Small(b)) => {
                Ok(Self::from(i128::from(*a).rem_euclid(i128::from(*b))))
            }
            _ => self.with_bigint(|a| {
                rhs.with_bigint(|b| {
                    let r = a % b;
                    let r = if r.is_negative() {
                        if b.is_positive() { r + b } else { r - b }
                    } else {
                        r
                    };
                    Ok(Self::from_bigint(r))
                })
            }),
        }
    }

    /// Euclidean remainder `self mod modulus` for strictly positive `modulus >= 1`.
    pub fn rem_positive(&self, modulus: &Self) -> Result<Self, NumError> {
        if !modulus.is_positive() {
            return Err(NumError::NonPositiveModulus);
        }
        self.mod_floor(modulus)
    }

    /// Exact non-negative integer power `self ^ exp` (`0^0 == 1`).
    #[must_use]
    pub fn pow(&self, exp: u32) -> Self {
        if exp == 0 {
            return Self::one();
        }
        match &self.0 {
            IntRepr::Small(0) => Self::zero(),
            IntRepr::Small(1) => Self::one(),
            IntRepr::Small(-1) => Self(IntRepr::Small(if (exp & 1) == 0 { 1 } else { -1 })),
            IntRepr::Small(v) => match v.checked_pow(exp) {
                Some(p) => Self(IntRepr::Small(p)),
                None => Self::from_bigint(BigInt::from(*v).pow(exp)),
            },
            IntRepr::Big(b) => Self::from_bigint(b.pow(exp)),
        }
    }

    /// Exact integer power `self ^ exp` with explicit negative-exponent and bit-width checks.
    pub fn pow_checked(&self, exp: &Self, max_bits: u64) -> Result<Self, NumError> {
        if exp.is_negative() {
            return Err(NumError::NegativeExponent);
        }
        if exp.is_zero() {
            return Ok(Self::one());
        }
        match self.0 {
            IntRepr::Small(0) => return Ok(Self::zero()),
            IntRepr::Small(1) => return Ok(Self::one()),
            IntRepr::Small(-1) => {
                return Ok(Self(IntRepr::Small(if exp.is_odd() { -1 } else { 1 })));
            }
            _ => {}
        }
        let Some(e) = exp.to_u32() else {
            return Err(NumError::ExponentOverflow { max_bits });
        };
        let min_bits_per_step = self.bit_len().saturating_sub(1).max(1);
        if min_bits_per_step.saturating_mul(u64::from(e)) > max_bits {
            return Err(NumError::ExponentOverflow { max_bits });
        }
        let result = self.pow(e);
        if result.bit_len() > max_bits {
            return Err(NumError::ExponentOverflow { max_bits });
        }
        Ok(result)
    }

    /// Non-negative greatest common divisor (`gcd(0, 0) == 0`).
    #[must_use]
    pub fn gcd(&self, rhs: &Self) -> Self {
        match (&self.0, &rhs.0) {
            (IntRepr::Small(a), IntRepr::Small(b)) => {
                let g = gcd_u64(a.unsigned_abs(), b.unsigned_abs());
                Self::from(g)
            }
            _ => self.with_bigint(|a| rhs.with_bigint(|b| Self::from_bigint(a.gcd(b)))),
        }
    }

    /// Non-negative least common multiple (`0` if either operand is `0`).
    #[must_use]
    pub fn lcm(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::zero();
        }
        match (&self.0, &rhs.0) {
            (IntRepr::Small(a), IntRepr::Small(b)) => {
                let ua = a.unsigned_abs();
                let ub = b.unsigned_abs();
                let g = gcd_u64(ua, ub);
                let prod = u128::from(ua / g) * u128::from(ub);
                Self::from(prod)
            }
            _ => self.with_bigint(|a| rhs.with_bigint(|b| Self::from_bigint(a.lcm(b)))),
        }
    }
}

pub(crate) fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

impl PartialEq for Int {
    fn eq(&self, other: &Self) -> bool {
        match (&self.0, &other.0) {
            (IntRepr::Small(a), IntRepr::Small(b)) => a == b,
            (IntRepr::Big(a), IntRepr::Big(b)) => a == b,
            _ => false,
        }
    }
}

impl Eq for Int {}

impl Ord for Int {
    fn cmp(&self, other: &Self) -> Ordering {
        match (&self.0, &other.0) {
            (IntRepr::Small(a), IntRepr::Small(b)) => a.cmp(b),
            (IntRepr::Big(a), IntRepr::Big(b)) => a.cmp(b),
            (IntRepr::Small(_), IntRepr::Big(b)) => {
                if b.is_positive() {
                    Ordering::Less
                } else {
                    Ordering::Greater
                }
            }
            (IntRepr::Big(a), IntRepr::Small(_)) => {
                if a.is_positive() {
                    Ordering::Greater
                } else {
                    Ordering::Less
                }
            }
        }
    }
}

impl PartialOrd for Int {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

pub(super) fn hash_bigint_canonical<H: Hasher>(value: &BigInt, state: &mut H) {
    if value.is_zero() {
        0u8.hash(state);
        return;
    }
    let sign_tag: u8 = if value.is_negative() { 1 } else { 2 };
    sign_tag.hash(state);
    let digits = value.iter_u64_digits();
    digits.len().hash(state);
    for word in digits {
        word.hash(state);
    }
}

impl Hash for Int {
    fn hash<H: Hasher>(&self, state: &mut H) {
        match &self.0 {
            IntRepr::Small(0) => 0u8.hash(state),
            IntRepr::Small(v) => {
                let sign_tag: u8 = if *v < 0 { 1 } else { 2 };
                sign_tag.hash(state);
                1usize.hash(state);
                v.unsigned_abs().hash(state);
            }
            IntRepr::Big(b) => hash_bigint_canonical(b, state),
        }
    }
}

impl fmt::Display for Int {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.0 {
            IntRepr::Small(v) => write!(f, "{v}"),
            IntRepr::Big(b) => write!(f, "{b}"),
        }
    }
}

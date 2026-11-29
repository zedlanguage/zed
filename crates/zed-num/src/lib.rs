//! Exact unbounded integers, canonical exact rationals, and canonical-NaN floats.
//!
//! Every numeric carrier has a single canonical mathematical representation,
//! total `Ord`/`Eq`/`Hash`, and explicit `Result` errors for partial operations
//! (zero silent fallbacks or approximate ordering).

use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{Signed, ToPrimitive, Zero};
use thiserror::Error;

/// Errors raised by partial exact arithmetic operations.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum NumError {
    /// Division or modulus by zero (`#divByZero`).
    #[error("division by zero")]
    DivisionByZero,
    /// Modulus must be strictly positive (`m >= 1`).
    #[error("modulus must be positive")]
    NonPositiveModulus,
    /// Negative integer exponent where a non-negative integer is required.
    #[error("negative exponent")]
    NegativeExponent,
}

/// Exact arbitrary-precision integer (`int` in Zed).
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Int(BigInt);

impl Int {
    /// Returns zero.
    #[must_use]
    pub fn zero() -> Self {
        Self(BigInt::zero())
    }

    /// Returns one.
    #[must_use]
    pub fn one() -> Self {
        Self(BigInt::from(1u8))
    }

    /// Wraps a `BigInt`.
    #[must_use]
    pub const fn from_bigint(value: BigInt) -> Self {
        Self(value)
    }

    /// Borrows the underlying `BigInt`.
    #[must_use]
    pub const fn as_bigint(&self) -> &BigInt {
        &self.0
    }

    /// Returns `true` when this integer is zero.
    #[must_use]
    pub fn is_zero(&self) -> bool {
        self.0.is_zero()
    }

    /// Returns `true` when this integer is strictly negative.
    #[must_use]
    pub fn is_negative(&self) -> bool {
        self.0.is_negative()
    }

    /// Returns `true` when this integer is strictly positive.
    #[must_use]
    pub fn is_positive(&self) -> bool {
        self.0.is_positive()
    }

    /// Exact conversion to `i64` if in `[i64::MIN, i64::MAX]`.
    #[must_use]
    pub fn to_i64(&self) -> Option<i64> {
        self.0.to_i64()
    }

    /// Exact sum `self + rhs`.
    #[must_use]
    pub fn add(&self, rhs: &Self) -> Self {
        Self(&self.0 + &rhs.0)
    }

    /// Exact difference `self - rhs`.
    #[must_use]
    pub fn sub(&self, rhs: &Self) -> Self {
        Self(&self.0 - &rhs.0)
    }

    /// Exact product `self * rhs`.
    #[must_use]
    pub fn mul(&self, rhs: &Self) -> Self {
        Self(&self.0 * &rhs.0)
    }

    /// Exact negation `-self`.
    #[must_use]
    pub fn neg(&self) -> Self {
        Self(-&self.0)
    }

    /// Exact absolute value `|self|`.
    #[must_use]
    pub fn abs(&self) -> Self {
        Self(self.0.abs())
    }

    /// Floor integer division `floor(self / rhs)`.
    pub fn div_floor(&self, rhs: &Self) -> Result<Self, NumError> {
        if rhs.is_zero() {
            return Err(NumError::DivisionByZero);
        }
        Ok(Self(self.0.div_floor(&rhs.0)))
    }

    /// Euclidean remainder `self mod rhs` for strictly positive `rhs >= 1`.
    pub fn rem_positive(&self, modulus: &Self) -> Result<Self, NumError> {
        if !modulus.is_positive() {
            return Err(NumError::NonPositiveModulus);
        }
        Ok(Self(self.0.mod_floor(&modulus.0)))
    }

    /// Non-negative greatest common divisor.
    #[must_use]
    pub fn gcd(&self, rhs: &Self) -> Self {
        Self(self.0.gcd(&rhs.0))
    }

    /// Non-negative least common multiple (0 if either operand is 0).
    #[must_use]
    pub fn lcm(&self, rhs: &Self) -> Self {
        Self(self.0.lcm(&rhs.0))
    }
}

impl From<i32> for Int {
    fn from(value: i32) -> Self {
        Self(BigInt::from(value))
    }
}

impl From<i64> for Int {
    fn from(value: i64) -> Self {
        Self(BigInt::from(value))
    }
}

impl From<i128> for Int {
    fn from(value: i128) -> Self {
        Self(BigInt::from(value))
    }
}

impl fmt::Display for Int {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

/// Exact canonical rational number (`rat` in Zed).
///
/// Invariant: `den > 0` and `gcd(|num|, den) == 1`. Two rationals are equal
/// iff their canonical `(num, den)` pairs are identical, and `Ord` is exact
/// mathematical order via cross-multiplication.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Rat {
    num: BigInt,
    den: BigInt,
}

impl Rat {
    /// Constructs a canonical rational `num / den`.
    pub fn new(num: Int, den: Int) -> Result<Self, NumError> {
        if den.is_zero() {
            return Err(NumError::DivisionByZero);
        }
        let (n, d) = if den.is_negative() {
            (-num.0, -den.0)
        } else {
            (num.0, den.0)
        };
        let g = n.gcd(&d);
        Ok(Self {
            num: n / &g,
            den: d / g,
        })
    }

    /// Constructs a rational equal to integer `n`.
    #[must_use]
    pub fn from_int(n: Int) -> Self {
        Self {
            num: n.0,
            den: BigInt::from(1u8),
        }
    }

    /// Returns the numerator.
    #[must_use]
    pub fn num(&self) -> Int {
        Int(self.num.clone())
    }

    /// Returns the strictly positive denominator.
    #[must_use]
    pub fn den(&self) -> Int {
        Int(self.den.clone())
    }

    /// Exact sum `self + rhs`.
    #[must_use]
    pub fn add(&self, rhs: &Self) -> Self {
        let num = &self.num * &rhs.den + &rhs.num * &self.den;
        let den = &self.den * &rhs.den;
        let g = num.gcd(&den);
        Self {
            num: num / &g,
            den: den / g,
        }
    }

    /// Exact product `self * rhs`.
    #[must_use]
    pub fn mul(&self, rhs: &Self) -> Self {
        let num = &self.num * &rhs.num;
        let den = &self.den * &rhs.den;
        let g = num.gcd(&den);
        Self {
            num: num / &g,
            den: den / g,
        }
    }
}

impl Ord for Rat {
    fn cmp(&self, other: &Self) -> Ordering {
        (&self.num * &other.den).cmp(&(&other.num * &self.den))
    }
}

impl PartialOrd for Rat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Rat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == BigInt::from(1u8) {
            write!(f, "{}r", self.num)
        } else {
            write!(f, "{}/{}r", self.num, self.den)
        }
    }
}

/// Canonical quiet NaN bit pattern for `f64` (IEEE 754-2019 single canonical NaN).
pub const CANON_F64_NAN_BITS: u64 = 0x7ff8_0000_0000_0000;

/// IEEE-754 `f64` with every NaN canonicalized to [`CANON_F64_NAN_BITS`].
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

    /// Returns the underlying `f64`.
    #[must_use]
    pub const fn get(self) -> f64 {
        self.0
    }

    /// Returns the canonical IEEE-754 bit pattern.
    #[must_use]
    pub const fn to_bits(self) -> u64 {
        self.0.to_bits()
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn int_floor_div_and_positive_mod() {
        let a = Int::from(-7);
        let b = Int::from(3);
        assert_eq!(a.div_floor(&b), Ok(Int::from(-3)));
        assert_eq!(a.rem_positive(&b), Ok(Int::from(2)));
        assert_eq!(
            a.rem_positive(&Int::zero()),
            Err(NumError::NonPositiveModulus)
        );
        assert_eq!(a.div_floor(&Int::zero()), Err(NumError::DivisionByZero));
    }

    #[test]
    fn rat_canonicalization_and_total_order() {
        let a = Rat::new(Int::from(2), Int::from(-4)).unwrap();
        let b = Rat::new(Int::from(-1), Int::from(2)).unwrap();
        let c = Rat::new(Int::from(1), Int::from(3)).unwrap();
        assert_eq!(a, b);
        assert!(a < c);
        assert_eq!(a.partial_cmp(&c), Some(Ordering::Less));
        assert_eq!(a.add(&c), Rat::new(Int::from(-1), Int::from(6)).unwrap());
        assert_eq!(a.mul(&c), Rat::new(Int::from(-1), Int::from(6)).unwrap());
        assert_eq!(a.num(), Int::from(-1));
        assert_eq!(a.den(), Int::from(2));
        assert_eq!(a.to_string(), "-1/2r");
        assert_eq!(Rat::from_int(Int::from(5i64)).to_string(), "5r");
        assert_eq!(
            Rat::new(Int::one(), Int::zero()),
            Err(NumError::DivisionByZero)
        );
    }

    #[test]
    fn int_helpers_and_canon_f64_cover_all_methods() {
        let big = Int::from_bigint(BigInt::from(12i64));
        assert_eq!(big.as_bigint(), &BigInt::from(12i64));
        assert_eq!(big.to_i64(), Some(12));
        assert_eq!(big.to_string(), "12");
        assert!(big.is_positive());
        assert!(big.neg().is_negative());
        assert_eq!(big.neg().abs(), big);
        assert_eq!(big.add(&Int::from(3i128)), Int::from(15));
        assert_eq!(big.sub(&Int::from(5)), Int::from(7));
        assert_eq!(big.mul(&Int::from(2)), Int::from(24));
        assert_eq!(big.gcd(&Int::from(18)), Int::from(6));
        assert_eq!(big.lcm(&Int::from(18)), Int::from(36));

        let n1 = CanonF64::new(f64::NAN);
        let n2 = CanonF64::new(f64::from_bits(0xfff8_0000_0000_0042));
        assert_eq!(n1, n2);
        assert_eq!(n1.to_bits(), CANON_F64_NAN_BITS);
        assert!(n1.get().is_nan());
        assert_ne!(CanonF64::new(-0.0), CanonF64::new(0.0));
        assert!(CanonF64::new(-0.0) < CanonF64::new(0.0));
        let mut set = std::collections::HashSet::new();
        set.insert(n1);
        assert!(set.contains(&n2));
    }
}

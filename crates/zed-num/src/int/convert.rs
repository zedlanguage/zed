//! Checked narrowing conversions and lossless `From` implementations for [`Int`].

use num_bigint::BigInt;
use num_traits::ToPrimitive;

use super::{Int, IntRepr};
use crate::NumError;

/// Exact lower bound `1 + (base_bits - 1) * exp` on `bit_len(|base|^exp)` for
/// `|base| >= 2` (`base_bits >= 2`) and `exp >= 1` (`A1-08`).
///
/// Returns `None` if the lower bound overflows `u64`.
pub(crate) fn pow_min_result_bits(base_bits: u64, exp: u64) -> Option<u64> {
    let step = base_bits.saturating_sub(1).max(1);
    step.checked_mul(exp)?.checked_add(1)
}

/// Bounded binary exponentiation by squaring for any `u64` exponent (`A1-08`).
pub(crate) fn pow_squaring_checked(
    base: &Int,
    mut exp: u64,
    max_bits: u64,
) -> Result<Int, NumError> {
    let mut acc = Int::one();
    let mut cur = base.clone();
    while exp > 0 {
        if (exp & 1) != 0 {
            acc = acc.mul(&cur);
            if acc.bit_len() > max_bits {
                return Err(NumError::ExponentOverflow { max_bits });
            }
        }
        exp >>= 1;
        if exp > 0 {
            cur = cur.mul(&cur);
            if cur.bit_len() > max_bits {
                return Err(NumError::ExponentOverflow { max_bits });
            }
        }
    }
    Ok(acc)
}

pub(crate) fn int_pow_checked(base: &Int, exp: &Int, max_bits: u64) -> Result<Int, NumError> {
    if exp.is_negative() {
        return Err(NumError::NegativeExponent);
    }
    if exp.is_zero() {
        return if max_bits == 0 {
            Err(NumError::ExponentOverflow { max_bits })
        } else {
            Ok(Int::one())
        };
    }
    match base.0 {
        IntRepr::Small(0) => return Ok(Int::zero()),
        IntRepr::Small(1) => {
            return if max_bits == 0 {
                Err(NumError::ExponentOverflow { max_bits })
            } else {
                Ok(Int::one())
            };
        }
        IntRepr::Small(-1) => {
            return if max_bits == 0 {
                Err(NumError::ExponentOverflow { max_bits })
            } else {
                Ok(Int(IntRepr::Small(if exp.is_odd() { -1 } else { 1 })))
            };
        }
        _ => {}
    }
    let Some(e) = exp.to_u64() else {
        return Err(NumError::ExponentOverflow { max_bits });
    };
    if pow_min_result_bits(base.bit_len(), e).is_none_or(|min_b| min_b > max_bits) {
        return Err(NumError::ExponentOverflow { max_bits });
    }
    pow_squaring_checked(base, e, max_bits)
}

impl Int {
    /// Exact conversion to `i8` if in range.
    #[must_use]
    pub fn to_i8(&self) -> Option<i8> {
        self.as_small().and_then(|v| i8::try_from(v).ok())
    }

    /// Exact conversion to `i16` if in range.
    #[must_use]
    pub fn to_i16(&self) -> Option<i16> {
        self.as_small().and_then(|v| i16::try_from(v).ok())
    }

    /// Exact conversion to `i32` if in range.
    #[must_use]
    pub fn to_i32(&self) -> Option<i32> {
        self.as_small().and_then(|v| i32::try_from(v).ok())
    }

    /// Exact conversion to `i64` if in `[i64::MIN, i64::MAX]`.
    #[must_use]
    pub const fn to_i64(&self) -> Option<i64> {
        self.as_small()
    }

    /// Exact conversion to `i128` if in range.
    #[must_use]
    pub fn to_i128(&self) -> Option<i128> {
        match &self.0 {
            IntRepr::Small(v) => Some(i128::from(*v)),
            IntRepr::Big(b) => b.to_i128(),
        }
    }

    /// Exact conversion to `u8` if in range.
    #[must_use]
    pub fn to_u8(&self) -> Option<u8> {
        self.as_small().and_then(|v| u8::try_from(v).ok())
    }

    /// Exact conversion to `u16` if in range.
    #[must_use]
    pub fn to_u16(&self) -> Option<u16> {
        self.as_small().and_then(|v| u16::try_from(v).ok())
    }

    /// Exact conversion to `u32` if in range.
    #[must_use]
    pub fn to_u32(&self) -> Option<u32> {
        self.as_small().and_then(|v| u32::try_from(v).ok())
    }

    /// Exact conversion to `u64` if in range.
    #[must_use]
    pub fn to_u64(&self) -> Option<u64> {
        match &self.0 {
            IntRepr::Small(v) => u64::try_from(*v).ok(),
            IntRepr::Big(b) => b.to_u64(),
        }
    }

    /// Exact conversion to `u128` if in range.
    #[must_use]
    pub fn to_u128(&self) -> Option<u128> {
        match &self.0 {
            IntRepr::Small(v) => u128::try_from(*v).ok(),
            IntRepr::Big(b) => b.to_u128(),
        }
    }
}

impl From<i8> for Int {
    fn from(value: i8) -> Self {
        Self(IntRepr::Small(i64::from(value)))
    }
}

impl From<i16> for Int {
    fn from(value: i16) -> Self {
        Self(IntRepr::Small(i64::from(value)))
    }
}

impl From<i32> for Int {
    fn from(value: i32) -> Self {
        Self(IntRepr::Small(i64::from(value)))
    }
}

impl From<i64> for Int {
    fn from(value: i64) -> Self {
        Self(IntRepr::Small(value))
    }
}

impl From<i128> for Int {
    fn from(value: i128) -> Self {
        match i64::try_from(value) {
            Ok(v) => Self(IntRepr::Small(v)),
            Err(_) => Self(IntRepr::Big(Box::new(BigInt::from(value)))),
        }
    }
}

impl From<u8> for Int {
    fn from(value: u8) -> Self {
        Self(IntRepr::Small(i64::from(value)))
    }
}

impl From<u16> for Int {
    fn from(value: u16) -> Self {
        Self(IntRepr::Small(i64::from(value)))
    }
}

impl From<u32> for Int {
    fn from(value: u32) -> Self {
        Self(IntRepr::Small(i64::from(value)))
    }
}

impl From<u64> for Int {
    fn from(value: u64) -> Self {
        match i64::try_from(value) {
            Ok(v) => Self(IntRepr::Small(v)),
            Err(_) => Self(IntRepr::Big(Box::new(BigInt::from(value)))),
        }
    }
}

impl From<u128> for Int {
    fn from(value: u128) -> Self {
        match i64::try_from(value) {
            Ok(v) => Self(IntRepr::Small(v)),
            Err(_) => Self(IntRepr::Big(Box::new(BigInt::from(value)))),
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::hash_map::DefaultHasher;
    use std::hash::{Hash, Hasher};

    use num_bigint::BigInt;

    use super::super::{Int, IntRepr, hash_bigint_canonical};

    fn hash_of<T: Hash>(value: &T) -> u64 {
        let mut h = DefaultHasher::new();
        value.hash(&mut h);
        h.finish()
    }

    #[test]
    fn small_and_bigint_hash_canonical_parity() {
        for v in [0i64, 1, -1, 42, -42, i64::MAX, i64::MIN] {
            let small = Int::from(v);
            assert!(matches!(small.0, IntRepr::Small(_)));
            let mut h_big = DefaultHasher::new();
            hash_bigint_canonical(&BigInt::from(v), &mut h_big);
            assert_eq!(hash_of(&small), h_big.finish());
        }
        // `A1-08`: large-exponent admission arithmetic without allocating 512 MB.
        assert_eq!(
            super::pow_min_result_bits(2, 1u64 << 32),
            Some((1u64 << 32) + 1)
        );
        assert_eq!(super::pow_min_result_bits(64, u64::MAX), None);
        // Exercise intermediate squaring overflow inside `pow_squaring_checked`.
        assert_eq!(
            super::pow_squaring_checked(&Int::from(3), 4, 4),
            Err(crate::NumError::ExponentOverflow { max_bits: 4 })
        );
    }
}

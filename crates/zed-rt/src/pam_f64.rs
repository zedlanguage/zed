//! Exact associative IEEE-754 `f64` superaccumulator (`ExactF64Acc` / [`ExactF64Sum`]).
//!
//! Represents every finite sum as an exact signed two's-complement integer
//! multiple of `2^-1074` across 34 `u64` limbs (2176 bits, covering all finite
//! `f64` exponents `-1074..=1023` with 78 bits of carry headroom) and tracks
//! IEEE `-0.0` vs `+0.0`, `±inf`, and canonical quiet `NaN` associatively.

use crate::pam_monoid::{AsF64, AugMonoid, NumericWordError, TryAsF64};
use crate::word::CANON_NAN_BITS;

const ACC_LIMBS: usize = 34;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AccKind {
    Empty,
    Finite,
    PosInf,
    NegInf,
    Nan,
}

/// Exact associative & commutative IEEE-754 `f64` superaccumulator.
///
/// Guarantees rotation-invariant `O(log n)` `range_summary` and `prefix_summary`
/// queries with exact nearest-even IEEE-754 rounding and `-0.0` empty identity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExactF64Acc {
    limbs: [u64; ACC_LIMBS],
    kind: AccKind,
    has_pos_zero: bool,
}

impl ExactF64Acc {
    /// Exact IEEE additive identity (`-0.0`).
    #[must_use]
    pub const fn identity() -> Self {
        Self {
            limbs: [0; ACC_LIMBS],
            kind: AccKind::Empty,
            has_pos_zero: false,
        }
    }

    /// Constructs an exact accumulator containing a single `f64` value.
    #[must_use]
    pub fn from_f64(value: f64) -> Self {
        let mut acc = Self {
            limbs: [0; ACC_LIMBS],
            kind: AccKind::Finite,
            has_pos_zero: false,
        };
        if value.is_nan() {
            acc.kind = AccKind::Nan;
            return acc;
        }
        if value.is_infinite() {
            acc.kind = if value.is_sign_positive() {
                AccKind::PosInf
            } else {
                AccKind::NegInf
            };
            return acc;
        }
        let bits = value.to_bits();
        let neg = (bits >> 63) != 0;
        let exp_bits = ((bits >> 52) & 0x7ff) as usize;
        let frac = bits & ((1u64 << 52) - 1);
        if exp_bits == 0 && frac == 0 {
            acc.has_pos_zero = !neg;
            return acc;
        }
        acc.has_pos_zero = true;
        let (mant, shift) = if exp_bits == 0 {
            (frac, 0usize)
        } else {
            ((1u64 << 52) | frac, exp_bits - 1)
        };
        add_shifted_mantissa(&mut acc.limbs, mant, shift, neg);
        acc
    }

    /// Associatively and commutatively sums two exact accumulators.
    #[must_use]
    pub fn combine(&self, other: &Self) -> Self {
        match (self.kind, other.kind) {
            (AccKind::Empty, _) => *other,
            (_, AccKind::Empty) => *self,
            (AccKind::Nan, _)
            | (_, AccKind::Nan)
            | (AccKind::PosInf, AccKind::NegInf)
            | (AccKind::NegInf, AccKind::PosInf) => Self {
                limbs: [0; ACC_LIMBS],
                kind: AccKind::Nan,
                has_pos_zero: false,
            },
            (AccKind::PosInf, _) | (_, AccKind::PosInf) => Self {
                limbs: [0; ACC_LIMBS],
                kind: AccKind::PosInf,
                has_pos_zero: false,
            },
            (AccKind::NegInf, _) | (_, AccKind::NegInf) => Self {
                limbs: [0; ACC_LIMBS],
                kind: AccKind::NegInf,
                has_pos_zero: false,
            },
            (AccKind::Finite, AccKind::Finite) => {
                let mut out = [0u64; ACC_LIMBS];
                let mut carry = 0u128;
                for (i, slot) in out.iter_mut().enumerate() {
                    let sum = u128::from(self.limbs[i]) + u128::from(other.limbs[i]) + carry;
                    *slot = sum as u64;
                    carry = sum >> 64;
                }
                Self {
                    limbs: out,
                    kind: AccKind::Finite,
                    has_pos_zero: self.has_pos_zero || other.has_pos_zero,
                }
            }
        }
    }

    /// Rounds the exact accumulated sum to the nearest-even IEEE-754 `f64`.
    #[must_use]
    pub fn to_f64(&self) -> f64 {
        match self.kind {
            AccKind::Empty => -0.0,
            AccKind::PosInf => f64::INFINITY,
            AccKind::NegInf => f64::NEG_INFINITY,
            AccKind::Nan => f64::from_bits(CANON_NAN_BITS),
            AccKind::Finite => round_limbs_to_f64(&self.limbs, self.has_pos_zero),
        }
    }
}

fn add_shifted_mantissa(limbs: &mut [u64; ACC_LIMBS], mant: u64, shift: usize, neg: bool) {
    let word = shift / 64;
    let bit = shift % 64;
    let lo = mant << bit;
    let hi = if bit == 0 { 0 } else { mant >> (64 - bit) };
    if !neg {
        let mut carry = u128::from(lo);
        for (idx, slot) in limbs.iter_mut().enumerate().skip(word) {
            let addend = if idx == word + 1 { u128::from(hi) } else { 0 };
            let sum = u128::from(*slot) + carry + addend;
            *slot = sum as u64;
            carry = sum >> 64;
            if carry == 0 && idx > word {
                break;
            }
        }
    } else {
        let mut borrow = u128::from(lo);
        for (idx, slot) in limbs.iter_mut().enumerate().skip(word) {
            let sub = borrow + if idx == word + 1 { u128::from(hi) } else { 0 };
            let cur = u128::from(*slot);
            if cur >= sub {
                *slot = (cur - sub) as u64;
                borrow = 0;
            } else {
                let diff = (1u128 << 64) + cur - sub;
                *slot = diff as u64;
                borrow = 1;
            }
            if borrow == 0 && idx > word {
                break;
            }
        }
    }
}

fn round_limbs_to_f64(limbs: &[u64; ACC_LIMBS], has_pos_zero: bool) -> f64 {
    let is_neg = (limbs[ACC_LIMBS - 1] >> 63) != 0;
    let mut mag = *limbs;
    if is_neg {
        let mut carry = 1u128;
        for slot in &mut mag {
            let sum = u128::from(!*slot) + carry;
            *slot = sum as u64;
            carry = sum >> 64;
        }
    }
    let Some(top) = mag.iter().rposition(|&w| w != 0) else {
        return if has_pos_zero { 0.0 } else { -0.0 };
    };
    let sign_bit = u64::from(is_neg) << 63;
    let msb = top * 64 + (63 - mag[top].leading_zeros() as usize);
    if msb < 52 {
        return f64::from_bits(sign_bit | mag[0]);
    }
    let lsb = msb - 52;
    let w = lsb / 64;
    let b = lsb % 64;
    let mut sig = if b == 0 {
        mag[w]
    } else {
        let next = if w + 1 < ACC_LIMBS { mag[w + 1] } else { 0 };
        (mag[w] >> b) | (next << (64 - b))
    };
    let mut biased_exp = lsb + 1;
    if lsb > 0 {
        let r_idx = lsb - 1;
        let round_bit = ((mag[r_idx / 64] >> (r_idx % 64)) & 1) != 0;
        let sticky = any_bit_below(&mag, r_idx);
        if round_bit && (sticky || (sig & 1) != 0) {
            sig += 1;
            if sig == (1u64 << 53) {
                sig >>= 1;
                biased_exp += 1;
            }
        }
    }
    if biased_exp >= 2047 {
        return if is_neg {
            f64::NEG_INFINITY
        } else {
            f64::INFINITY
        };
    }
    f64::from_bits(sign_bit | ((biased_exp as u64) << 52) | (sig & ((1u64 << 52) - 1)))
}

fn any_bit_below(mag: &[u64; ACC_LIMBS], bit_idx: usize) -> bool {
    let w = bit_idx / 64;
    let b = bit_idx % 64;
    if b > 0 && (mag[w] & ((1u64 << b) - 1)) != 0 {
        return true;
    }
    mag[..w].iter().any(|&limb| limb != 0)
}

/// Strictly associative exact IEEE-754 `f64` summation [`AugMonoid`].
///
/// Guarantees rotation-invariant `O(log n)` `range_summary` and `prefix_summary`
/// queries with exact nearest-even rounding and `-0.0` empty identity.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ExactF64Sum;

impl<K, V: AsF64> AugMonoid<K, V> for ExactF64Sum {
    type Summary = ExactF64Acc;

    #[inline]
    fn identity() -> ExactF64Acc {
        ExactF64Acc::identity()
    }

    #[inline]
    fn from_entry(_key: &K, val: &V) -> ExactF64Acc {
        ExactF64Acc::from_f64(val.as_f64_val())
    }

    #[inline]
    fn combine(left: &ExactF64Acc, right: &ExactF64Acc) -> ExactF64Acc {
        left.combine(right)
    }
}

/// Checked associative exact IEEE-754 `f64` summation monoid
/// (`Summary = Result<ExactF64Acc, NumericWordError>`).
///
/// Propagates the leftmost [`NumericWordError`] associatively instead of silently
/// coercing non-float [`crate::Word`] values to `-0.0`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CheckedExactF64Sum;

impl<K, V: TryAsF64> AugMonoid<K, V> for CheckedExactF64Sum {
    type Summary = Result<ExactF64Acc, NumericWordError>;

    #[inline]
    fn identity() -> Self::Summary {
        Ok(ExactF64Acc::identity())
    }

    #[inline]
    fn from_entry(_key: &K, val: &V) -> Self::Summary {
        val.try_as_f64().map(ExactF64Acc::from_f64)
    }

    #[inline]
    fn combine(left: &Self::Summary, right: &Self::Summary) -> Self::Summary {
        match (left, right) {
            (Ok(l), Ok(r)) => Ok(l.combine(r)),
            (Err(e), _) | (Ok(_), Err(e)) => Err(*e),
        }
    }
}

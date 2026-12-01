//! Exact associative IEEE 754 `f64` superaccumulator ([`ExactF64Accumulator`]).
//!
//! Every finite `f64` is an integer multiple of `2^-1074`; the accumulator keeps
//! the running sum as an exact two's-complement integer over 34 64-bit limbs
//! (2176 bits: all finite exponents plus 78 bits of carry headroom), so any
//! association or order yields the same exact sum. A single nearest-even
//! rounding produces the result. IEEE `-0.0` versus `+0.0`, `±inf`, and the
//! canonical quiet NaN are tracked associatively, matching the runtime
//! superaccumulator bit for bit.

use zed_num::CANON_F64_NAN_BITS;

const LIMBS: usize = 34;
const FRAC_BITS: u32 = 52;
const FRAC_MASK: u64 = (1u64 << FRAC_BITS) - 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Class {
    Empty,
    Finite,
    PosInf,
    NegInf,
    Nan,
}

/// Exact associative and commutative `f64` summation state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExactF64Accumulator {
    limbs: [u64; LIMBS],
    class: Class,
    saw_pos_zero_or_nonzero: bool,
}

impl Default for ExactF64Accumulator {
    fn default() -> Self {
        Self::identity()
    }
}

impl ExactF64Accumulator {
    /// Additive identity (rounds to `-0.0`).
    #[must_use]
    pub const fn identity() -> Self {
        Self::special(Class::Empty)
    }

    const fn special(class: Class) -> Self {
        Self {
            limbs: [0; LIMBS],
            class,
            saw_pos_zero_or_nonzero: false,
        }
    }

    /// Accumulator holding exactly `value`.
    #[must_use]
    pub fn from_f64(value: f64) -> Self {
        if value.is_nan() {
            return Self::special(Class::Nan);
        }
        if value.is_infinite() {
            return Self::special(if value > 0.0 {
                Class::PosInf
            } else {
                Class::NegInf
            });
        }
        let bits = value.to_bits();
        let neg = bits >> 63 != 0;
        let exp = ((bits >> FRAC_BITS) & 0x7ff) as usize;
        let frac = bits & FRAC_MASK;
        let mut acc = Self::special(Class::Finite);
        if exp == 0 && frac == 0 {
            acc.saw_pos_zero_or_nonzero = !neg;
            return acc;
        }
        acc.saw_pos_zero_or_nonzero = true;
        let (mant, shift) = if exp == 0 {
            (frac, 0)
        } else {
            ((1u64 << FRAC_BITS) | frac, exp - 1)
        };
        add_shifted(&mut acc.limbs, mant, shift, neg);
        acc
    }

    /// Accumulates `value` in place, yielding the exact same state as
    /// `*self = self.combine(&Self::from_f64(value))` without copying limbs.
    pub fn push(&mut self, value: f64) {
        if self.class == Class::Empty {
            *self = Self::from_f64(value);
            return;
        }
        if self.class == Class::Finite && value.is_finite() {
            let bits = value.to_bits();
            let neg = bits >> 63 != 0;
            let exp = ((bits >> FRAC_BITS) & 0x7ff) as usize;
            let frac = bits & FRAC_MASK;
            if exp == 0 && frac == 0 {
                if !neg {
                    self.saw_pos_zero_or_nonzero = true;
                }
                return;
            }
            self.saw_pos_zero_or_nonzero = true;
            let (mant, shift) = if exp == 0 {
                (frac, 0)
            } else {
                ((1u64 << FRAC_BITS) | frac, exp - 1)
            };
            add_shifted(&mut self.limbs, mant, shift, neg);
            return;
        }
        *self = self.combine(&Self::from_f64(value));
    }

    /// Exact sum of two accumulators (associative and commutative).
    #[must_use]
    pub fn combine(&self, other: &Self) -> Self {
        match (self.class, other.class) {
            (Class::Empty, _) => *other,
            (_, Class::Empty) => *self,
            (Class::Nan, _)
            | (_, Class::Nan)
            | (Class::PosInf, Class::NegInf)
            | (Class::NegInf, Class::PosInf) => Self::special(Class::Nan),
            (Class::PosInf, _) | (_, Class::PosInf) => Self::special(Class::PosInf),
            (Class::NegInf, _) | (_, Class::NegInf) => Self::special(Class::NegInf),
            (Class::Finite, Class::Finite) => {
                let mut limbs = [0u64; LIMBS];
                let mut carry = 0u128;
                for (i, slot) in limbs.iter_mut().enumerate() {
                    let sum = u128::from(self.limbs[i]) + u128::from(other.limbs[i]) + carry;
                    *slot = sum as u64;
                    carry = sum >> 64;
                }
                Self {
                    limbs,
                    class: Class::Finite,
                    saw_pos_zero_or_nonzero: self.saw_pos_zero_or_nonzero
                        || other.saw_pos_zero_or_nonzero,
                }
            }
        }
    }

    /// Rounds the exact sum once to the nearest-even `f64`.
    #[must_use]
    pub fn to_f64(&self) -> f64 {
        match self.class {
            Class::Empty => -0.0,
            Class::PosInf => f64::INFINITY,
            Class::NegInf => f64::NEG_INFINITY,
            Class::Nan => f64::from_bits(CANON_F64_NAN_BITS),
            Class::Finite => round_to_f64(&self.limbs, self.saw_pos_zero_or_nonzero),
        }
    }
}

fn add_shifted(limbs: &mut [u64; LIMBS], mant: u64, shift: usize, neg: bool) {
    let word = shift / 64;
    let bit = shift % 64;
    let lo = mant << bit;
    let hi = if bit == 0 { 0 } else { mant >> (64 - bit) };
    let mut pending = u128::from(lo);
    for (idx, slot) in limbs.iter_mut().enumerate().skip(word) {
        let part = pending + if idx == word + 1 { u128::from(hi) } else { 0 };
        let cur = u128::from(*slot);
        if neg {
            if cur >= part {
                *slot = (cur - part) as u64;
                pending = 0;
            } else {
                *slot = ((1u128 << 64) + cur - part) as u64;
                pending = 1;
            }
        } else {
            let sum = cur + part;
            *slot = sum as u64;
            pending = sum >> 64;
        }
        if pending == 0 && idx > word {
            break;
        }
    }
}

fn negate(limbs: &mut [u64; LIMBS]) {
    let mut carry = 1u128;
    for slot in limbs.iter_mut() {
        let sum = u128::from(!*slot) + carry;
        *slot = sum as u64;
        carry = sum >> 64;
    }
}

fn bit_at(mag: &[u64; LIMBS], idx: usize) -> bool {
    (mag[idx / 64] >> (idx % 64)) & 1 != 0
}

fn any_below(mag: &[u64; LIMBS], idx: usize) -> bool {
    let w = idx / 64;
    let b = idx % 64;
    (b > 0 && mag[w] & ((1u64 << b) - 1) != 0) || mag[..w].iter().any(|&l| l != 0)
}

fn round_to_f64(limbs: &[u64; LIMBS], pos_zero: bool) -> f64 {
    let neg = limbs[LIMBS - 1] >> 63 != 0;
    let mut mag = *limbs;
    if neg {
        negate(&mut mag);
    }
    let Some(top) = mag.iter().rposition(|&w| w != 0) else {
        return if pos_zero { 0.0 } else { -0.0 };
    };
    let sign = u64::from(neg) << 63;
    let msb = top * 64 + (63 - mag[top].leading_zeros() as usize);
    if msb < FRAC_BITS as usize {
        // Subnormal: the integer value is exactly the fraction field.
        return f64::from_bits(sign | mag[0]);
    }
    let lsb = msb - FRAC_BITS as usize;
    let (w, b) = (lsb / 64, lsb % 64);
    let mut sig = if b == 0 {
        mag[w]
    } else {
        let next = if w + 1 < LIMBS { mag[w + 1] } else { 0 };
        (mag[w] >> b) | (next << (64 - b))
    };
    sig &= (1u64 << (FRAC_BITS + 1)) - 1;
    let mut biased_exp = lsb + 1;
    if lsb > 0 && bit_at(&mag, lsb - 1) && (any_below(&mag, lsb - 1) || sig & 1 != 0) {
        sig += 1;
        if sig == 1u64 << (FRAC_BITS + 1) {
            sig >>= 1;
            biased_exp += 1;
        }
    }
    if biased_exp >= 2047 {
        return if neg {
            f64::NEG_INFINITY
        } else {
            f64::INFINITY
        };
    }
    f64::from_bits(sign | ((biased_exp as u64) << FRAC_BITS) | (sig & FRAC_MASK))
}

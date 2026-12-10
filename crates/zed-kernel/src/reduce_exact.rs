//! Exact 34-limb IEEE-754 `f64` superaccumulator for [`crate::FoldPolicy::Exact`].
//!
//! Matches `zed-rt::ExactF64Acc` bit-for-bit: every finite value is added as an
//! exact signed two's-complement multiple of `2^-1074` across 34 `u64` limbs
//! (2176 bits, 78 bits of carry headroom) and rounded once to nearest-even
//! IEEE-754 `f64` with `-0.0` empty identity and canonical quiet `NaN`.

#![forbid(unsafe_code)]

use zed_num::CanonF64;

const ACC_LIMBS: usize = 34;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ExactKind {
    Empty,
    Finite,
    PosInf,
    NegInf,
    Nan,
}

/// Exact order-invariant `f64` superaccumulator.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExactSum {
    limbs: [u64; ACC_LIMBS],
    kind: ExactKind,
    has_pos_zero: bool,
}

impl Default for ExactSum {
    fn default() -> Self {
        Self::new()
    }
}

impl ExactSum {
    /// Creates an empty exact superaccumulator (identity `-0.0`).
    #[must_use]
    pub const fn new() -> Self {
        Self {
            limbs: [0; ACC_LIMBS],
            kind: ExactKind::Empty,
            has_pos_zero: false,
        }
    }

    /// Accumulates one `f64` value with zero intermediate rounding.
    pub fn push(&mut self, value: f64) {
        if self.kind == ExactKind::Nan || value.is_nan() {
            self.kind = ExactKind::Nan;
            return;
        }
        if value.is_infinite() {
            let incoming = if value.is_sign_positive() {
                ExactKind::PosInf
            } else {
                ExactKind::NegInf
            };
            self.kind = match (self.kind, incoming) {
                (ExactKind::Empty | ExactKind::Finite, k) => k,
                (a, b) if a == b => a,
                _ => ExactKind::Nan,
            };
            return;
        }
        if matches!(self.kind, ExactKind::PosInf | ExactKind::NegInf) {
            return;
        }
        self.kind = ExactKind::Finite;
        let bits = value.to_bits();
        let neg = (bits >> 63) != 0;
        let exp_bits = ((bits >> 52) & 0x7ff) as usize;
        let frac = bits & ((1u64 << 52) - 1);
        if exp_bits == 0 && frac == 0 {
            self.has_pos_zero |= !neg;
            return;
        }
        self.has_pos_zero = true;
        let (mant, shift) = if exp_bits == 0 {
            (frac, 0usize)
        } else {
            ((1u64 << 52) | frac, exp_bits - 1)
        };
        add_shifted_mantissa(&mut self.limbs, mant, shift, neg);
    }

    /// Rounds the exact accumulated sum once to nearest-even IEEE-754 `f64`.
    #[must_use]
    pub fn finish(&self) -> CanonF64 {
        let raw = match self.kind {
            ExactKind::Empty => -0.0,
            ExactKind::PosInf => f64::INFINITY,
            ExactKind::NegInf => f64::NEG_INFINITY,
            ExactKind::Nan => f64::NAN,
            ExactKind::Finite => round_limbs_to_f64(&self.limbs, self.has_pos_zero),
        };
        CanonF64::new(raw)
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

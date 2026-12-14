//! High-precision (~160-bit) binary floating-point arithmetic over `zed_num::Int`
//! for single-rounded evaluation of irrational symbolic conversion factors (`§4.9`, `§4.12`).

use std::cmp::Ordering;

use zed_num::{Int, Rat, iroot};

use crate::units::BaseExpansion;
use crate::units_affine::float_exact::{mul_pow2, rat_to_f32_exact, rat_to_f64_exact};

pub(crate) const PREC: u32 = 160;
const EXP_SAT_POS: i64 = i64::MAX / 4;
const EXP_SAT_NEG: i64 = i64::MIN / 4;
const MAX_DIRECT_ROOT_DEN: i64 = 32;
const MAX_DIRECT_POW_NUM: i64 = 1024;

/// High-precision (~160-bit) binary floating-point number `(-1)^neg * mant * 2^exp`.
#[derive(Clone, Debug)]
pub(crate) struct BigFloat {
    pub(crate) neg: bool,
    pub(crate) mant: Int,
    pub(crate) exp: i64,
}

impl BigFloat {
    pub(crate) fn zero() -> Self {
        Self {
            neg: false,
            mant: Int::zero(),
            exp: 0,
        }
    }

    pub(crate) fn one() -> Self {
        Self::from_positive_int(Int::one())
    }

    fn from_parts(neg: bool, mant: Int, exp: i64) -> Self {
        let mut s = Self { neg, mant, exp };
        s.normalize();
        s
    }

    fn from_hex_const(hex: &str) -> Self {
        Self::from_parts(false, parse_hex_int(hex), -160)
    }

    pub(crate) fn from_positive_int(n: Int) -> Self {
        Self::from_parts(false, n, 0)
    }

    fn from_i64(v: i64) -> Self {
        Self::from_parts(v < 0, Int::from(v.unsigned_abs()), 0)
    }

    pub(crate) fn from_rat(r: &Rat) -> Self {
        if r.is_zero() {
            return Self::zero();
        }
        let num = r.num_ref().abs();
        let den = r.den_ref();
        let shift =
            (den.bit_len() as i64 - num.bit_len() as i64).saturating_add(i64::from(PREC) + 2);
        let q = if shift >= 0 {
            mul_pow2(&num, shift as u32)
                .div_euclid(den)
                .unwrap_or(Int::zero())
        } else {
            let scaled_d = mul_pow2(den, (-shift) as u32);
            num.div_euclid(&scaled_d).unwrap_or(Int::zero())
        };
        Self::from_parts(r.is_negative(), q, clamp_exp(shift.saturating_neg()))
    }

    /// Exact 160-bit fractional `pi` (`round(pi * 2^160) * 2^-160`).
    pub(crate) fn pi() -> Self {
        Self::from_hex_const("3243f6a8885a308d313198a2e03707344a4093822")
    }

    /// Exact 160-bit fractional `ln(2)` (`round(ln(2) * 2^160) * 2^-160`).
    pub(crate) fn ln2() -> Self {
        Self::from_hex_const("b17217f7d1cf79abc9e3b39803f2f6af40f34326")
    }

    /// Exact 160-bit fractional `ln(10)` (`round(ln(10) * 2^160) * 2^-160`).
    pub(crate) fn ln10() -> Self {
        Self::from_hex_const("24d763776aaa2b05ba95b58ae0b4c28a38a3fb3e7")
    }

    pub(crate) fn mul(&self, rhs: &Self) -> Self {
        if self.mant.is_zero() || rhs.mant.is_zero() {
            return Self::zero();
        }
        Self::from_parts(
            self.neg ^ rhs.neg,
            self.mant.mul(&rhs.mant),
            clamp_exp(self.exp.saturating_add(rhs.exp)),
        )
    }

    pub(crate) fn div(&self, rhs: &Self) -> Self {
        if self.mant.is_zero() || rhs.mant.is_zero() {
            return Self::zero();
        }
        let shift =
            ((rhs.mant.bit_len() as i64 - self.mant.bit_len() as i64) + i64::from(PREC) + 4).max(0);
        let q = mul_pow2(&self.mant, shift as u32)
            .div_euclid(&rhs.mant)
            .unwrap_or(Int::zero());
        Self::from_parts(
            self.neg ^ rhs.neg,
            q,
            clamp_exp(self.exp.saturating_sub(rhs.exp).saturating_sub(shift)),
        )
    }

    pub(crate) fn add(&self, rhs: &Self) -> Self {
        if self.mant.is_zero() {
            return rhs.clone();
        }
        if rhs.mant.is_zero() {
            return self.clone();
        }
        let (hi, lo) = if self.top_exp() >= rhs.top_exp() {
            (self, rhs)
        } else {
            (rhs, self)
        };
        if hi.top_exp().saturating_sub(lo.top_exp()) > i64::from(PREC) + 16 {
            return hi.clone();
        }
        let (a, b) = if self.exp >= rhs.exp {
            (self, rhs)
        } else {
            (rhs, self)
        };
        let diff = a.exp.saturating_sub(b.exp) as u32;
        let sa = mul_pow2(&a.mant, diff);
        let signed_a = if a.neg { sa.neg() } else { sa };
        let signed_b = if b.neg { b.mant.neg() } else { b.mant.clone() };
        let sum = signed_a.add(&signed_b);
        if sum.is_zero() {
            return Self::zero();
        }
        Self::from_parts(sum.is_negative(), sum.abs(), b.exp)
    }

    pub(crate) fn pow_i64(&self, exp: i64) -> Self {
        if exp == 0 {
            return Self::one();
        }
        let mut acc = Self::one();
        let mut base = self.clone();
        let mut e = exp.unsigned_abs();
        while e > 0 {
            if (e & 1) == 1 {
                acc = acc.mul(&base);
            }
            e >>= 1;
            if e > 0 {
                base = base.mul(&base);
            }
        }
        if exp < 0 { Self::one().div(&acc) } else { acc }
    }

    fn pow_small_rat(&self, p: i64, d: u32) -> Self {
        let root = if d <= 1 {
            self.clone()
        } else {
            self.nth_root(d)
        };
        root.pow_i64(p)
    }

    fn nth_root(&self, d: u32) -> Self {
        let d64 = i64::from(d);
        let need_bits = (d64.saturating_mul(i64::from(PREC)) - self.mant.bit_len() as i64).max(0);
        let target_exp = self.exp.saturating_sub(need_bits).div_euclid(d64);
        let shift = self
            .exp
            .saturating_sub(target_exp.saturating_mul(d64))
            .max(0) as u32;
        let scaled = mul_pow2(&self.mant, shift);
        let root = iroot(&scaled, d).unwrap_or(Int::one());
        let mut out = Self {
            neg: false,
            mant: root,
            exp: clamp_exp(target_exp),
        };
        out.normalize();
        out
    }

    /// Natural logarithm of a strictly positive [`BigFloat`] at ~160-bit precision.
    pub(crate) fn ln(&self) -> Self {
        let bits = self.mant.bit_len() as i64;
        let mut k = self.exp.saturating_add(bits).saturating_sub(1);
        let mut m = Self {
            neg: false,
            mant: self.mant.clone(),
            exp: 1 - bits,
        };
        let threshold = Self::from_rat(&Rat::new(Int::from(3), Int::from(2)).unwrap_or(Rat::one()));
        if m.cmp_positive(&threshold) == Ordering::Greater {
            m.exp -= 1;
            k = k.saturating_add(1);
        }
        let one = Self::one();
        let neg_one = Self {
            neg: true,
            ..one.clone()
        };
        let t = m.add(&neg_one).div(&m.add(&one));
        let t2 = t.mul(&t);
        let mut term = t.clone();
        let mut sum = t;
        for step in 1u32..=42 {
            term = term.mul(&t2);
            let denom = Self::from_positive_int(Int::from(i64::from(2 * step + 1)));
            sum = sum.add(&term.div(&denom));
        }
        if !sum.mant.is_zero() {
            sum.exp = clamp_exp(sum.exp.saturating_add(1));
        }
        if k == 0 {
            return sum;
        }
        sum.add(&Self::from_i64(k).mul(&Self::ln2()))
    }

    /// Antisymmetric `ln(r)` for positive rational `r`, satisfying `ln_rat(1/r) == -ln_rat(r)`.
    pub(crate) fn ln_rat(r: &Rat) -> Self {
        if *r == Rat::one() || !r.is_positive() {
            return Self::zero();
        }
        if *r.num_ref() < *r.den_ref() {
            let inv = Rat::new(r.den(), r.num()).unwrap_or(Rat::one());
            let mut v = Self::from_rat(&inv).ln();
            v.neg = !v.neg;
            return v;
        }
        Self::from_rat(r).ln()
    }

    /// Exponential `e^self` at ~160-bit precision with overflow/underflow clamping.
    pub(crate) fn exp(&self) -> Self {
        if self.mant.is_zero() {
            return Self::one();
        }
        if self.top_exp() >= 20 {
            let exp = if self.neg { EXP_SAT_NEG } else { EXP_SAT_POS };
            return Self::from_parts(false, Int::one(), exp);
        }
        let k = self.div(&Self::ln2()).round_to_i64();
        let r = if k == 0 {
            self.clone()
        } else {
            let mut kl = Self::from_i64(k).mul(&Self::ln2());
            kl.neg = !kl.neg;
            self.add(&kl)
        };
        let mut sum = Self::one();
        let mut term = Self::one();
        let min_term_exp = -i64::from(PREC) - 16;
        for n in 1u32..=40 {
            term = term
                .mul(&r)
                .div(&Self::from_positive_int(Int::from(i64::from(n))));
            if term.mant.is_zero() || term.top_exp() < min_term_exp {
                break;
            }
            sum = sum.add(&term);
        }
        sum.exp = clamp_exp(sum.exp.saturating_add(k));
        sum
    }

    pub(crate) fn to_f64(&self) -> f64 {
        if self.mant.is_zero() {
            return 0.0;
        }
        let top = self.top_exp();
        if top > 1023 {
            return if self.neg {
                f64::NEG_INFINITY
            } else {
                f64::INFINITY
            };
        }
        if top < -1075 {
            return if self.neg { -0.0 } else { 0.0 };
        }
        rat_to_f64_exact(&self.to_exact_rat())
    }

    pub(crate) fn to_f32(&self) -> f32 {
        if self.mant.is_zero() {
            return 0.0;
        }
        let top = self.top_exp();
        if top > 127 {
            return if self.neg {
                f32::NEG_INFINITY
            } else {
                f32::INFINITY
            };
        }
        if top < -150 {
            return if self.neg { -0.0 } else { 0.0 };
        }
        rat_to_f32_exact(&self.to_exact_rat())
    }

    fn top_exp(&self) -> i64 {
        self.exp
            .saturating_add(self.mant.bit_len() as i64)
            .saturating_sub(1)
    }

    fn round_to_i64(&self) -> i64 {
        if self.mant.is_zero() || self.top_exp() < -1 {
            return 0;
        }
        if self.top_exp() >= 63 {
            return if self.neg { i64::MIN } else { i64::MAX };
        }
        let mag = if self.exp >= 0 {
            mul_pow2(&self.mant, self.exp as u32)
        } else {
            let s = (-self.exp) as u32;
            let half = mul_pow2(&Int::one(), s - 1);
            let div = mul_pow2(&Int::one(), s);
            self.mant.add(&half).div_euclid(&div).unwrap_or(Int::zero())
        };
        match mag.as_small() {
            Some(v) => {
                if self.neg {
                    -v
                } else {
                    v
                }
            }
            None => {
                if self.neg {
                    i64::MIN
                } else {
                    i64::MAX
                }
            }
        }
    }

    fn to_exact_rat(&self) -> Rat {
        let signed = if self.neg {
            self.mant.neg()
        } else {
            self.mant.clone()
        };
        if self.exp >= 0 {
            Rat::from_int(mul_pow2(&signed, self.exp as u32))
        } else {
            let den = mul_pow2(&Int::one(), (-self.exp) as u32);
            Rat::new(signed, den).unwrap_or(Rat::zero())
        }
    }

    fn cmp_positive(&self, rhs: &Self) -> Ordering {
        let l_top = self.top_exp();
        let r_top = rhs.top_exp();
        if l_top != r_top {
            return l_top.cmp(&r_top);
        }
        let diff = self.exp.saturating_sub(rhs.exp);
        if diff >= 0 {
            mul_pow2(&self.mant, diff as u32).cmp(&rhs.mant)
        } else {
            self.mant.cmp(&mul_pow2(&rhs.mant, (-diff) as u32))
        }
    }

    fn normalize(&mut self) {
        if self.mant.is_zero() {
            self.neg = false;
            self.exp = 0;
            return;
        }
        let bits = self.mant.bit_len();
        if bits > u64::from(PREC) {
            let drop = (bits - u64::from(PREC)) as u32;
            let div = mul_pow2(&Int::one(), drop);
            self.mant = self.mant.div_euclid(&div).unwrap_or(Int::zero());
            self.exp = clamp_exp(self.exp.saturating_add(i64::from(drop)));
        } else {
            self.exp = clamp_exp(self.exp);
        }
    }
}

fn clamp_exp(e: i64) -> i64 {
    e.clamp(EXP_SAT_NEG, EXP_SAT_POS)
}

fn as_small_exp(q: &Rat) -> Option<(i64, u32)> {
    let p = q.num_ref().as_small()?;
    let d = q.den_ref().as_small()?;
    if (1..=MAX_DIRECT_ROOT_DEN).contains(&d) && p.saturating_abs() <= MAX_DIRECT_POW_NUM {
        Some((p, d as u32))
    } else {
        None
    }
}

/// Evaluates `ln(r * pi^k * prod(b_i ^ q_i))` directly in log-space without
/// materializing intermediate exponentials (`§4.12.6`).
pub(crate) fn eval_expansion_ln(ratio_exp: &BaseExpansion) -> BigFloat {
    let mut sum = BigFloat::ln_rat(&ratio_exp.rational_factor);
    if !ratio_exp.pi_power.is_zero() {
        let term = BigFloat::from_rat(&ratio_exp.pi_power).mul(&BigFloat::pi().ln());
        sum = sum.add(&term);
    }
    for (base, exp) in &ratio_exp.fractional_factors {
        let term = BigFloat::from_rat(exp).mul(&BigFloat::ln_rat(base));
        sum = sum.add(&term);
    }
    sum
}

pub(crate) fn eval_expansion_bigfloat(ratio_exp: &BaseExpansion) -> BigFloat {
    let pi_small = as_small_exp(&ratio_exp.pi_power);
    let all_small = pi_small.is_some()
        && ratio_exp
            .fractional_factors
            .iter()
            .all(|(_, exp)| as_small_exp(exp).is_some());
    if !all_small {
        return eval_expansion_ln(ratio_exp).exp();
    }
    let mut acc = BigFloat::from_rat(&ratio_exp.rational_factor);
    if let Some((p, d)) = pi_small
        && p != 0
    {
        acc = acc.mul(&BigFloat::pi().pow_small_rat(p, d));
    }
    for (base, exp) in &ratio_exp.fractional_factors {
        if let Some((p, d)) = as_small_exp(exp) {
            let b_bf = BigFloat::from_rat(base);
            acc = acc.mul(&b_bf.pow_small_rat(p, d));
        }
    }
    acc
}

fn parse_hex_int(hex: &str) -> Int {
    let mut acc = Int::zero();
    let sixteen = Int::from(16);
    for b in hex.bytes() {
        let d = if b.is_ascii_digit() {
            i64::from(b - b'0')
        } else {
            i64::from(b - b'a' + 10)
        };
        acc = acc.mul(&sixteen).add(&Int::from(d));
    }
    acc
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bigfloat_round_to_i64_handles_non_negative_and_overflow_exponents() {
        let bf = |neg, mant, exp| BigFloat { neg, mant, exp };
        assert_eq!(bf(false, Int::from(5), 0).round_to_i64(), 5);
        assert_eq!(bf(true, Int::from(3), 2).round_to_i64(), -12);
        assert_eq!(bf(true, Int::from(7), -1).round_to_i64(), -4);
        assert_eq!(bf(false, Int::one(), 1000).round_to_i64(), i64::MAX);
        assert_eq!(bf(true, Int::one(), 63).round_to_i64(), i64::MIN);
        assert_eq!(BigFloat::zero().round_to_i64(), 0);
        let edge_m = Int::from(u128::from(u64::MAX));
        assert_eq!(bf(false, edge_m.clone(), -1).round_to_i64(), i64::MAX);
        assert_eq!(bf(true, edge_m, -1).round_to_i64(), i64::MIN);
        let bf_min = BigFloat::from_i64(i64::MIN);
        assert!(bf_min.neg && bf_min.mant == Int::from(1u128 << 63) && bf_min.exp == 0);
    }
}

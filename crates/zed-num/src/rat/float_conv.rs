//! Exact IEEE 754 float-to-[`Rat`] conversions and exact `Rat` vs float comparisons.

use std::cmp::Ordering;

use num_bigint::BigInt;
use num_traits::ToPrimitive;

use crate::NumError;
use crate::float::{CanonF32, CanonF64};
use crate::float16::{CanonBf16, CanonF16};
use crate::int::{DEFAULT_POW_MAX_BITS, Int};
use crate::rat::Rat;

impl Rat {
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

    pub(super) fn from_finite_nonzero_f64(value: f64) -> Self {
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

    /// Rounds `self` once to IEEE 754 `f64` (nearest, ties to even).
    #[must_use]
    pub fn to_f64_rne(&self) -> f64 {
        f64::from_bits(rat_bits(self, 53, -1022, 1023, 1023, 63))
    }

    /// Rounds `self` once to IEEE 754 `f32` (nearest, ties to even).
    #[must_use]
    pub fn to_f32_rne(&self) -> f32 {
        f32::from_bits(rat_bits(self, 24, -126, 127, 127, 31) as u32)
    }
}

impl CanonF16 {
    /// Rounds exact rational `r` directly once to IEEE 754 binary16 (nearest, ties to even).
    #[must_use]
    pub fn from_rat(r: &Rat) -> Self {
        Self::from_bits(rat_bits(r, 11, -14, 15, 15, 15) as u16)
    }
}

impl CanonBf16 {
    /// Rounds exact rational `r` directly once to bfloat16 (nearest, ties to even).
    #[must_use]
    pub fn from_rat(r: &Rat) -> Self {
        Self::from_bits(rat_bits(r, 8, -126, 127, 127, 15) as u16)
    }
}

fn rat_bits(r: &Rat, prec: i32, e_min: i32, e_max: i32, bias: i32, sign_bit: u32) -> u64 {
    if r.is_zero() {
        return 0;
    }
    let sign = if r.is_negative() { 1u64 << sign_bit } else { 0 };
    let mag_num = r.num_ref().abs();
    sign | pack_ieee_from_ratio(&mag_num, r.den_ref(), prec, e_min, e_max, bias)
}

pub(crate) fn pack_ieee_from_ratio(
    num: &Int,
    den: &Int,
    prec: i32,
    e_min: i32,
    e_max: i32,
    bias: i32,
) -> u64 {
    let inf_bits = ((e_max + bias + 1) as u64) << (prec - 1);
    let diff = num.bit_len() as i64 - den.bit_len() as i64;
    if diff > i64::from(e_max) + 1 {
        return inf_bits;
    }
    if diff < i64::from(e_min - prec) {
        return 0;
    }
    let mut e = diff as i32;
    if cmp_shifted(num, den, e) == Ordering::Less {
        e -= 1;
    }
    if e > e_max {
        return inf_bits;
    }
    if e < e_min - prec {
        return 0;
    }
    let subnormal = e < e_min;
    let shift = if subnormal {
        e_min - (prec - 1)
    } else {
        e - (prec - 1)
    };
    let (q, rem, denom) = div_rem_shifted(num, den, shift);
    let two_rem = rem.add(&rem);
    let round_up = match two_rem.cmp(&denom) {
        Ordering::Greater => true,
        Ordering::Equal => (q & 1) == 1,
        Ordering::Less => false,
    };
    let mut sig = q;
    debug_assert!(sig < (1u64 << prec));
    if round_up {
        sig += 1;
    }
    let limit = 1u64 << prec;
    if subnormal {
        return if sig >= (limit >> 1) {
            1u64 << (prec - 1)
        } else {
            sig
        };
    }
    let mut exp = e;
    if sig >= limit {
        sig >>= 1;
        exp += 1;
        if exp > e_max {
            return inf_bits;
        }
    }
    let biased = (exp + bias) as u64;
    let mant_mask = (1u64 << (prec - 1)) - 1;
    (biased << (prec - 1)) | (sig & mant_mask)
}

pub(crate) fn cmp_shifted(num: &Int, den: &Int, e: i32) -> Ordering {
    if e >= 0 {
        num.cmp(&mul_pow2(den, e as u32))
    } else {
        mul_pow2(num, (-e) as u32).cmp(den)
    }
}

/// Computes `(q, rem, denom)` for `0 <= q < 2^54` in strictly `O(bit_len)` time
/// using a top-128-bit quotient estimate + at most one exact correction step,
/// avoiding `num-bigint`'s superlinear Burnikel-Ziegler division on large equal-width limbs.
pub(crate) fn div_rem_shifted(num: &Int, den: &Int, shift: i32) -> (u64, Int, Int) {
    let (n, d) = if shift >= 0 {
        (num.clone(), mul_pow2(den, shift as u32))
    } else {
        (mul_pow2(num, (-shift) as u32), den.clone())
    };
    let s = d.bit_len().saturating_sub(63) as usize;
    let d_hi = shr_u128(&d, s).max(1);
    let n_hi = shr_u128(&n, s);
    let mut q = (n_hi / d_hi) as u64;
    let mut prod = d.mul(&Int::from(q));
    if prod > n {
        q -= 1;
        prod = prod.sub(&d);
    }
    let rem = n.sub(&prod);
    debug_assert!(!rem.is_negative() && rem < d);
    (q, rem, d)
}

fn shr_u128(x: &Int, shift: usize) -> u128 {
    x.with_bigint(|b| (b >> shift).to_u128().unwrap_or(0))
}

fn mul_pow2(x: &Int, shift: u32) -> Int {
    if shift == 0 {
        return x.clone();
    }
    x.with_bigint(|b| Int::from_bigint(b << (shift as usize)))
}

/// Deterministic rounding mode for exact rational-to-integer and decimal rounding.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RoundMode {
    /// Round toward negative infinity (`floor`).
    Floor,
    /// Round toward positive infinity (`ceil`).
    Ceil,
    /// Round toward zero (`trunc`).
    Trunc,
    /// Round away from zero.
    AwayFromZero,
    /// Round to nearest, ties to even (IEEE 754 banker's rounding).
    TiesEven,
    /// Round to nearest, ties away from zero (commercial rounding).
    TiesAway,
}

impl Rat {
    /// Rounds `self` to an exact integer under `mode`.
    #[must_use]
    pub fn round_int(&self, mode: RoundMode) -> Int {
        let q = self.floor();
        let frac = self.sub(&Self::from_int(q.clone()));
        if frac.is_zero() {
            return q;
        }
        let up = q.add(&Int::one());
        let neg = self.is_negative();
        let half = frac.num_ref().add(frac.num_ref()).cmp(frac.den_ref());
        match (mode, half) {
            (RoundMode::Floor, _) => q,
            (RoundMode::Ceil, _) => up,
            (RoundMode::Trunc, _) => {
                if neg {
                    up
                } else {
                    q
                }
            }
            (RoundMode::AwayFromZero, _) => {
                if neg {
                    q
                } else {
                    up
                }
            }
            (_, Ordering::Less) => q,
            (_, Ordering::Greater) => up,
            (RoundMode::TiesEven, Ordering::Equal) => {
                if q.is_odd() {
                    up
                } else {
                    q
                }
            }
            (RoundMode::TiesAway, Ordering::Equal) => {
                if neg {
                    q
                } else {
                    up
                }
            }
        }
    }

    /// Rounds `self` to the nearest integer, ties to even.
    #[must_use]
    pub fn round_ties_even(&self) -> Int {
        self.round_int(RoundMode::TiesEven)
    }

    /// Rounds `self` to the nearest integer, ties away from zero.
    #[must_use]
    pub fn round_ties_away(&self) -> Int {
        self.round_int(RoundMode::TiesAway)
    }

    /// Rounds `self` away from zero to the nearest integer.
    #[must_use]
    pub fn away_from_zero(&self) -> Int {
        self.round_int(RoundMode::AwayFromZero)
    }

    /// Rounds `self` to the nearest multiple of `10^-k` under `mode`.
    ///
    /// Fails closed with [`NumError::ExponentOverflow`] when `10^|k|` exceeds
    /// [`DEFAULT_POW_MAX_BITS`].
    pub fn round_places(&self, k: i64, mode: RoundMode) -> Result<Self, NumError> {
        let scale = decimal_scale(k)?;
        Self::from_int(self.mul(&scale).round_int(mode)).div(&scale)
    }

    /// Largest-remainder allocation of `self` across `weights` in multiples of `10^-k`.
    ///
    /// Returns `Ok(None)` when `weights` is empty, any weight is negative, all weights
    /// sum to zero, or `self * 10^k` is not an exact integer.
    pub fn allocate(&self, weights: &[Int], k: i64) -> Result<Option<Vec<Self>>, NumError> {
        if weights.is_empty() {
            return Ok(None);
        }
        let mut w_sum = Int::zero();
        for w in weights {
            if w.is_negative() {
                return Ok(None);
            }
            w_sum = w_sum.add(w);
        }
        if w_sum.is_zero() {
            return Ok(None);
        }
        let scale = decimal_scale(k)?;
        let scaled = self.mul(&scale);
        if !scaled.is_integer() {
            return Ok(None);
        }
        let total = scaled.num_ref();
        let neg = total.is_negative();
        let mag = if neg { total.neg() } else { total.clone() };
        let units = allocate_units(&mag, weights, &w_sum);
        let mut out = Vec::with_capacity(units.len());
        for u in units {
            let signed = if neg { u.neg() } else { u };
            out.push(Self::from_int(signed).div(&scale)?);
        }
        Ok(Some(out))
    }
}

fn decimal_scale(k: i64) -> Result<Rat, NumError> {
    let mag = Int::from(i128::from(k).unsigned_abs());
    let pow = Int::from(10).pow_checked(&mag, DEFAULT_POW_MAX_BITS)?;
    if k >= 0 {
        Ok(Rat::from_int(pow))
    } else {
        Rat::new(Int::one(), pow)
    }
}

fn allocate_units(total: &Int, weights: &[Int], w_sum: &Int) -> Vec<Int> {
    let mut shares = Vec::with_capacity(weights.len());
    let mut rems: Vec<(Int, usize)> = Vec::with_capacity(weights.len());
    let mut base_sum = Int::zero();
    for (idx, w) in weights.iter().enumerate() {
        let prod = total.mul(w);
        let q = prod.div_floor_nonzero(w_sum);
        let r = prod.mod_floor_nonzero(w_sum);
        base_sum = base_sum.add(&q);
        shares.push(q);
        rems.push((r, idx));
    }
    let leftover = total
        .sub(&base_sum)
        .as_small()
        .and_then(|v| usize::try_from(v).ok())
        .unwrap_or(0)
        .min(weights.len());
    rems.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
    for &(_, idx) in rems.iter().take(leftover) {
        shares[idx] = shares[idx].add(&Int::one());
    }
    shares
}

//! Exact outward-rounded binary dyadic arithmetic `mant * 2^exp`
//! (`mant: i64`, `exp: i32`) for `O(1)`-per-node symbolic Taylor passes.
//!
//! Every finite [`Dyadic`] represents `mant * 2^exp` with `|mant| <= 2^53` and
//! `|exp| <= MAX_SAFE_EXP`. Exponent overflow (`exp > MAX_SAFE_EXP`) and
//! zero division propagate a sticky [`Dyadic::OVERFLOW`] sentinel so callers
//! fail closed instead of silently clamping or returning zero.

#![forbid(unsafe_code)]

use std::cmp::Ordering;

use zed_num::{Int, Rat};

use super::rat_inv_pow2;

/// Target mantissa bit width (`|mant| < 2^54`, so `mant * mant` fits in `i128`).
const MANT_BITS: u32 = 53;
/// Maximum safe binary exponent (`<= 16384 < u16::MAX`, never clamps on `Rat` export).
pub(crate) const MAX_SAFE_EXP: i32 = 16_384;
/// Negative exponent export cap for tiny positive/negative outward `Rat` rounding.
const MAX_RAT_NEG_EXP: i32 = 2048;

/// Exact stack-allocated dyadic rational `mant * 2^exp` or sticky [`Self::OVERFLOW`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Dyadic {
    pub(crate) mant: i64,
    pub(crate) exp: i32,
}

impl Dyadic {
    pub(crate) const ZERO: Self = Self { mant: 0, exp: 0 };
    pub(crate) const ONE: Self = Self { mant: 1, exp: 0 };
    /// Sticky fail-closed sentinel for exponent overflow or division by zero.
    pub(crate) const OVERFLOW: Self = Self {
        mant: 0,
        exp: i32::MAX,
    };

    #[must_use]
    pub(crate) const fn pow2(exp: i32) -> Self {
        Self { mant: 1, exp }
    }

    #[must_use]
    pub(crate) const fn is_overflow(self) -> bool {
        self.exp > MAX_SAFE_EXP
    }

    #[must_use]
    pub(crate) const fn is_zero(self) -> bool {
        !self.is_overflow() && self.mant == 0
    }

    #[must_use]
    pub(crate) const fn is_positive(self) -> bool {
        !self.is_overflow() && self.mant > 0
    }

    #[must_use]
    pub(crate) const fn is_negative(self) -> bool {
        !self.is_overflow() && self.mant < 0
    }

    #[must_use]
    pub(crate) const fn neg(self) -> Self {
        if self.is_overflow() {
            Self::OVERFLOW
        } else {
            Self {
                mant: self.mant.wrapping_neg(),
                exp: self.exp,
            }
        }
    }

    #[must_use]
    pub(crate) const fn abs(self) -> Self {
        if self.is_overflow() {
            Self::OVERFLOW
        } else if self.mant < 0 {
            self.neg()
        } else {
            self
        }
    }

    #[must_use]
    pub(crate) fn norm_lo(p: i128, exp: i64) -> Self {
        if p == 0 {
            return Self::ZERO;
        }
        let bits = 128 - p.unsigned_abs().leading_zeros();
        let (q, e) = if bits > MANT_BITS {
            let sh = bits - MANT_BITS;
            (p >> sh, exp + i64::from(sh))
        } else {
            (p, exp)
        };
        let q64 = q as i64;
        let tz = q64.trailing_zeros();
        let mant = q64 >> tz;
        let final_e = e + i64::from(tz);
        let msb = final_e + i64::from(64 - mant.unsigned_abs().leading_zeros());
        if msb > i64::from(MAX_SAFE_EXP) {
            return Self::OVERFLOW;
        }
        if final_e < -i64::from(MAX_SAFE_EXP) {
            if msb < -i64::from(MAX_SAFE_EXP) {
                return if mant < 0 {
                    Self {
                        mant: -1,
                        exp: -MAX_SAFE_EXP,
                    }
                } else {
                    Self::ZERO
                };
            }
            let sh = (-i64::from(MAX_SAFE_EXP) - final_e) as u32;
            let shifted = mant >> sh;
            if shifted == 0 {
                return Self::ZERO;
            }
            return Self {
                mant: shifted,
                exp: -MAX_SAFE_EXP,
            };
        }
        Self {
            mant,
            exp: final_e as i32,
        }
    }

    #[must_use]
    pub(crate) fn norm_hi(p: i128, exp: i64) -> Self {
        Self::norm_lo(-p, exp).neg()
    }

    #[must_use]
    pub(crate) fn add_lo(self, rhs: Self) -> Self {
        if self.is_overflow() || rhs.is_overflow() {
            return Self::OVERFLOW;
        }
        if self.is_zero() {
            return rhs;
        }
        if rhs.is_zero() {
            return self;
        }
        let (a, b) = if self.exp >= rhs.exp {
            (self, rhs)
        } else {
            (rhs, self)
        };
        let shift = i64::from(a.exp) - i64::from(b.exp);
        if shift <= 64 {
            let sum = (i128::from(a.mant) << (shift as u32)) + i128::from(b.mant);
            Self::norm_lo(sum, i64::from(b.exp))
        } else if b.mant > 0 {
            a
        } else {
            Self::norm_lo((i128::from(a.mant) << 1) - 1, i64::from(a.exp) - 1)
        }
    }

    #[must_use]
    pub(crate) fn add_hi(self, rhs: Self) -> Self {
        self.neg().add_lo(rhs.neg()).neg()
    }

    #[must_use]
    pub(crate) fn sub_lo(self, rhs: Self) -> Self {
        self.add_lo(rhs.neg())
    }

    #[must_use]
    pub(crate) fn sub_hi(self, rhs: Self) -> Self {
        self.add_hi(rhs.neg())
    }

    #[must_use]
    pub(crate) fn mul_lo(self, rhs: Self) -> Self {
        if self.is_overflow() || rhs.is_overflow() {
            return Self::OVERFLOW;
        }
        if self.is_zero() || rhs.is_zero() {
            return Self::ZERO;
        }
        Self::norm_lo(
            i128::from(self.mant) * i128::from(rhs.mant),
            i64::from(self.exp) + i64::from(rhs.exp),
        )
    }

    #[must_use]
    pub(crate) fn mul_hi(self, rhs: Self) -> Self {
        if self.is_overflow() || rhs.is_overflow() {
            return Self::OVERFLOW;
        }
        if self.is_zero() || rhs.is_zero() {
            return Self::ZERO;
        }
        Self::norm_hi(
            i128::from(self.mant) * i128::from(rhs.mant),
            i64::from(self.exp) + i64::from(rhs.exp),
        )
    }

    #[must_use]
    pub(crate) fn div_lo(self, rhs: Self) -> Self {
        if self.is_overflow() || rhs.is_overflow() || rhs.is_zero() {
            return Self::OVERFLOW;
        }
        if self.is_zero() {
            return Self::ZERO;
        }
        let (a, b) = if rhs.mant < 0 {
            (self.neg(), rhs.neg())
        } else {
            (self, rhs)
        };
        let abits = 64 - a.mant.unsigned_abs().leading_zeros();
        let sh = 110u32.saturating_sub(abits);
        let num = i128::from(a.mant) << sh;
        let den = i128::from(b.mant);
        let q = num.div_euclid(den);
        Self::norm_lo(q, i64::from(a.exp) - i64::from(b.exp) - i64::from(sh))
    }

    #[must_use]
    pub(crate) fn div_hi(self, rhs: Self) -> Self {
        self.neg().div_lo(rhs).neg()
    }

    #[must_use]
    pub(crate) fn from_rat_lo(r: &Rat) -> Self {
        if r.is_zero() {
            return Self::ZERO;
        }
        let nb = r.num_ref().bit_len() as i64;
        let db = r.den_ref().bit_len() as i64;
        let mag_exp = nb - db;
        if mag_exp > i64::from(MAX_SAFE_EXP) {
            return Self::OVERFLOW;
        }
        let exp = mag_exp - i64::from(MANT_BITS);
        let (q, e) = if exp >= 0 {
            let sh = exp as u16;
            let scaled_den = r.den_ref().mul(&Int::pow2(sh));
            (
                r.num_ref().div_floor(&scaled_den).unwrap_or_default(),
                i64::from(sh),
            )
        } else {
            if mag_exp < -i64::from(MAX_SAFE_EXP) {
                return if r.is_negative() {
                    Self {
                        mant: -1,
                        exp: -MAX_SAFE_EXP,
                    }
                } else {
                    Self::ZERO
                };
            }
            let sh = exp.saturating_neg().min(i64::from(MAX_SAFE_EXP)) as u16;
            let q = r
                .num_ref()
                .mul(&Int::pow2(sh))
                .div_floor(r.den_ref())
                .unwrap_or_default();
            (q, -i64::from(sh))
        };
        let Some(qi) = q.to_i128() else {
            return Self::OVERFLOW;
        };
        Self::norm_lo(qi, e)
    }

    #[must_use]
    pub(crate) fn from_rat_hi(r: &Rat) -> Self {
        Self::from_rat_lo(&r.neg()).neg()
    }

    #[must_use]
    pub(crate) fn to_rat_lo(self) -> Rat {
        if self.is_zero() {
            return Rat::zero();
        }
        if self.exp >= 0 {
            let sh = (self.exp.min(MAX_SAFE_EXP)) as u16;
            Rat::from_int(Int::from(self.mant).mul(&Int::pow2(sh)))
        } else {
            let ne = i64::from(self.exp).saturating_neg();
            if ne <= i64::from(MAX_RAT_NEG_EXP) {
                return Rat::new(Int::from(self.mant), Int::pow2(ne as u16)).unwrap_or_default();
            }
            let sh = (ne - i64::from(MAX_RAT_NEG_EXP)) as u64;
            if sh >= 64 {
                return if self.mant < 0 {
                    rat_inv_pow2(MAX_RAT_NEG_EXP as u16).neg()
                } else {
                    Rat::zero()
                };
            }
            let q = self.mant >> (sh as u32);
            Rat::new(Int::from(q), Int::pow2(MAX_RAT_NEG_EXP as u16)).unwrap_or_default()
        }
    }

    #[must_use]
    pub(crate) fn to_rat_hi(self) -> Rat {
        self.neg().to_rat_lo().neg()
    }
}

impl Ord for Dyadic {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.is_overflow(), other.is_overflow()) {
            (true, true) => return Ordering::Equal,
            (true, false) => return Ordering::Greater,
            (false, true) => return Ordering::Less,
            (false, false) => {}
        }
        let sa = self.mant.signum();
        let sb = other.mant.signum();
        if sa != sb {
            return sa.cmp(&sb);
        }
        if sa == 0 {
            return Ordering::Equal;
        }
        let ma = i64::from(self.exp) + i64::from(64 - self.mant.unsigned_abs().leading_zeros());
        let mb = i64::from(other.exp) + i64::from(64 - other.mant.unsigned_abs().leading_zeros());
        if ma != mb {
            return if sa > 0 { ma.cmp(&mb) } else { mb.cmp(&ma) };
        }
        if self.exp >= other.exp {
            let sh = (self.exp - other.exp) as u32;
            (i128::from(self.mant) << sh).cmp(&i128::from(other.mant))
        } else {
            let sh = (other.exp - self.exp) as u32;
            i128::from(self.mant).cmp(&(i128::from(other.mant) << sh))
        }
    }
}

impl PartialOrd for Dyadic {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

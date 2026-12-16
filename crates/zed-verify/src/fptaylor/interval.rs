//! Exact outward-rounded rational interval arithmetic over [`zed_num::Rat`]
//! for `zed-verify::fptaylor`.
//!
//! Every operation preserves the exact mathematical enclosure `lo <= x <= hi`
//! over the real numbers. Outward dyadic tightening keeps numerator/denominator
//! bit-lengths strictly bounded (`O(1)` words per interval) so long chains and
//! `25,000`-deep DAGs execute in strict `O(N)` time and memory with zero
//! soundness loss.

#![forbid(unsafe_code)]

use zed_num::{Int, Rat};

use super::elem::{exp_point, log_point, rat_sqrt_hi, rat_sqrt_lo, trig_interval};
use super::{FpTaylorError, rat_inv_pow2};

/// Maximum exact numerator bit-length before outward dyadic tightening fires.
const MAX_RAT_BITS: u64 = 64;
/// Mantissa precision bits preserved during outward dyadic tightening.
const TIGHTEN_PREC_BITS: u32 = 56;
/// Shift cap for subnormal/tiny dyadic denominators.
const MAX_DYADIC_SHIFT: u16 = 256;
/// Maximum `|x|` admitted by `exp(x)` interval enclosure to prevent huge powers.
const MAX_EXP_ARG: i64 = 200;

/// Closed real interval `[lo, hi]` with exact rational endpoints (`lo <= hi`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct RatInterval {
    /// Lower bound (`lo <= hi`).
    pub lo: Rat,
    /// Upper bound (`hi >= lo`).
    pub hi: Rat,
}

impl RatInterval {
    /// Constructs a validated interval `[lo, hi]`, returning `None` if `lo > hi`.
    #[must_use]
    pub fn new(lo: Rat, hi: Rat) -> Option<Self> {
        (lo <= hi).then_some(Self { lo, hi })
    }

    /// Exact point interval `[v, v]`.
    #[must_use]
    pub fn point(v: Rat) -> Self {
        Self {
            lo: v.clone(),
            hi: v,
        }
    }

    /// Point interval `[n, n]` from an `i64`.
    #[must_use]
    pub fn from_i64(n: i64) -> Self {
        Self::point(Rat::from_int(Int::from(n)))
    }

    /// Closed interval `[lo, hi]` from `i64` endpoints (`None` if `lo > hi`).
    #[must_use]
    pub fn from_i64_range(lo: i64, hi: i64) -> Option<Self> {
        Self::new(Rat::from_int(Int::from(lo)), Rat::from_int(Int::from(hi)))
    }

    /// Returns `true` iff `0 ∈ [lo, hi]`.
    #[must_use]
    pub fn contains_zero(&self) -> bool {
        !self.lo.is_positive() && !self.hi.is_negative()
    }

    /// Maximum absolute magnitude `max(|lo|, |hi|)`.
    #[must_use]
    pub fn max_abs(&self) -> Rat {
        let a = self.lo.abs();
        let b = self.hi.abs();
        if a >= b { a } else { b }
    }

    /// Minimum absolute magnitude `min_{x in [lo, hi]} |x|` (`0` when `0 ∈ self`).
    #[must_use]
    pub fn min_abs(&self) -> Rat {
        if self.contains_zero() {
            Rat::zero()
        } else if self.lo.is_positive() {
            self.lo.clone()
        } else {
            self.hi.neg()
        }
    }

    /// Exact midpoint `(lo + hi) / 2`.
    #[must_use]
    pub fn midpoint(&self) -> Rat {
        self.lo.add(&self.hi).mul(&rat_inv_pow2(1))
    }

    /// Widens `[lo, hi]` outward by `|rad|` (`[lo - |rad|, hi + |rad|]`),
    /// preserving `lo <= hi` even if a caller passes a negative radius.
    #[must_use]
    pub fn inflate(&self, rad: &Rat) -> Self {
        let r = rad.abs();
        Self {
            lo: round_down_if_wide(&self.lo.sub(&r)),
            hi: round_up_if_wide(&self.hi.add(&r)),
        }
    }

    /// Outward-tightened interval negation `[-hi, -lo]`.
    #[must_use]
    pub fn neg(&self) -> Self {
        Self {
            lo: self.hi.neg(),
            hi: self.lo.neg(),
        }
    }

    /// Exact absolute-value image `{ |x| : x in self }`.
    #[must_use]
    pub fn abs(&self) -> Self {
        if !self.lo.is_negative() {
            self.clone()
        } else if !self.hi.is_positive() {
            self.neg()
        } else {
            Self {
                lo: Rat::zero(),
                hi: self.max_abs(),
            }
        }
    }

    /// Sound interval addition `self + rhs`.
    #[must_use]
    pub fn add(&self, rhs: &Self) -> Self {
        Self {
            lo: round_down_if_wide(&self.lo.add(&rhs.lo)),
            hi: round_up_if_wide(&self.hi.add(&rhs.hi)),
        }
    }

    /// Sound interval subtraction `self - rhs`.
    #[must_use]
    pub fn sub(&self, rhs: &Self) -> Self {
        Self {
            lo: round_down_if_wide(&self.lo.sub(&rhs.hi)),
            hi: round_up_if_wide(&self.hi.sub(&rhs.lo)),
        }
    }

    /// Sound interval multiplication `self * rhs`.
    #[must_use]
    pub fn mul(&self, rhs: &Self) -> Self {
        let p0 = self.lo.mul(&rhs.lo);
        let p1 = self.lo.mul(&rhs.hi);
        let p2 = self.hi.mul(&rhs.lo);
        let p3 = self.hi.mul(&rhs.hi);
        let mut lo = p0.clone();
        let mut hi = p0;
        for p in [p1, p2, p3] {
            if p < lo {
                lo = p.clone();
            }
            if p > hi {
                hi = p;
            }
        }
        Self {
            lo: round_down_if_wide(&lo),
            hi: round_up_if_wide(&hi),
        }
    }

    /// Sound reciprocal `1 / self`, failing closed if `0 ∈ self`.
    pub fn recip(&self, node: u32) -> Result<Self, FpTaylorError> {
        if self.contains_zero() {
            return Err(FpTaylorError::DivisionByZero {
                node,
                interval: self.clone(),
            });
        }
        let lo = self.hi.recip().unwrap_or_default();
        let hi = self.lo.recip().unwrap_or_default();
        Ok(Self {
            lo: round_down_if_wide(&lo),
            hi: round_up_if_wide(&hi),
        })
    }

    /// Sound interval division `self / rhs`, failing closed if `0 ∈ rhs`.
    pub fn div(&self, rhs: &Self, node: u32) -> Result<Self, FpTaylorError> {
        let inv = rhs.recip(node)?;
        Ok(self.mul(&inv))
    }

    /// Sound fused multiply-add enclosure `self * b + c`.
    #[must_use]
    pub fn fma(&self, b: &Self, c: &Self) -> Self {
        self.mul(b).add(c)
    }

    /// Sound interval square root `sqrt(self)`, failing closed when `lo < 0`.
    pub fn sqrt(&self, node: u32) -> Result<Self, FpTaylorError> {
        if self.lo.is_negative() {
            return Err(FpTaylorError::DomainViolation {
                op: "sqrt",
                node,
                interval: self.clone(),
            });
        }
        let lo = rat_sqrt_lo(&self.lo, node, self)?;
        let hi = rat_sqrt_hi(&self.hi, node, self)?;
        Ok(Self { lo, hi })
    }

    /// Sound interval exponential `exp(self)`.
    pub fn exp(&self, node: u32) -> Result<Self, FpTaylorError> {
        let cap = Rat::from_int(Int::from(MAX_EXP_ARG));
        if self.hi > cap || self.lo < cap.neg() {
            return Err(FpTaylorError::DomainViolation {
                op: "exp",
                node,
                interval: self.clone(),
            });
        }
        let lo_iv = exp_point(&self.lo);
        let hi_iv = exp_point(&self.hi);
        Ok(Self {
            lo: lo_iv.lo,
            hi: hi_iv.hi,
        })
    }

    /// Sound interval natural logarithm `log(self)`, failing closed when `lo <= 0`.
    pub fn log(&self, node: u32) -> Result<Self, FpTaylorError> {
        if !self.lo.is_positive() {
            return Err(FpTaylorError::DomainViolation {
                op: "log",
                node,
                interval: self.clone(),
            });
        }
        let lo_iv = log_point(&self.lo, node, self)?;
        let hi_iv = log_point(&self.hi, node, self)?;
        Ok(Self {
            lo: lo_iv.lo,
            hi: hi_iv.hi,
        })
    }

    /// Sound interval sine `sin(self)` clamped within `[-1, 1]`.
    #[must_use]
    pub fn sin(&self) -> Self {
        trig_interval(self, true)
    }

    /// Sound interval cosine `cos(self)` clamped within `[-1, 1]`.
    #[must_use]
    pub fn cos(&self) -> Self {
        trig_interval(self, false)
    }

    /// Intersects `self` with `[-1, 1]`.
    #[must_use]
    pub(super) fn clamp_unit(&self) -> Self {
        let neg_one = Rat::from_int(Int::from(-1));
        let one = Rat::one();
        let lo = if self.lo < neg_one {
            neg_one
        } else {
            self.lo.clone()
        };
        let hi = if self.hi > one { one } else { self.hi.clone() };
        Self { lo, hi }
    }
}

/// Outward-rounds `r` toward `-inf` to a bounded-precision dyadic rational iff wide.
#[must_use]
pub fn round_down_if_wide(r: &Rat) -> Rat {
    let nb = r.num_ref().bit_len();
    let db = r.den_ref().bit_len();
    if nb <= MAX_RAT_BITS && db <= u64::from(MAX_DYADIC_SHIFT) + MAX_RAT_BITS {
        return r.clone();
    }
    round_down_dyadic(r)
}

/// Outward-rounds `r` toward `+inf` to a bounded-precision dyadic rational iff wide.
#[must_use]
pub fn round_up_if_wide(r: &Rat) -> Rat {
    let nb = r.num_ref().bit_len();
    let db = r.den_ref().bit_len();
    if nb <= MAX_RAT_BITS && db <= u64::from(MAX_DYADIC_SHIFT) + MAX_RAT_BITS {
        return r.clone();
    }
    round_down_dyadic(&r.neg()).neg()
}

fn round_down_dyadic(r: &Rat) -> Rat {
    let nb = r.num_ref().bit_len() as i64;
    let db = r.den_ref().bit_len() as i64;
    let mag_exp = nb - db;
    // Target exponent `e` so |r| * 2^-e ~ 2^(PREC - 1).
    let exp = mag_exp - i64::from(TIGHTEN_PREC_BITS);
    if exp >= 0 {
        let shift = u16::try_from(exp).unwrap_or(u16::MAX);
        let scale = Int::pow2(shift);
        let scaled_den = r.den_ref().mul(&scale);
        let q = r.num_ref().div_floor(&scaled_den).unwrap_or_default();
        Rat::from_int(q.mul(&scale))
    } else {
        if mag_exp < -i64::from(MAX_DYADIC_SHIFT) {
            return if r.is_negative() {
                rat_inv_pow2(MAX_DYADIC_SHIFT).neg()
            } else {
                Rat::zero()
            };
        }
        let shift = exp.saturating_neg().min(i64::from(MAX_DYADIC_SHIFT)) as u16;
        let scale = Int::pow2(shift);
        let q = r
            .num_ref()
            .mul(&scale)
            .div_floor(r.den_ref())
            .unwrap_or_default();
        Rat::new(q, scale).unwrap_or_default()
    }
}

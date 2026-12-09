//! Outward-rounded stack-allocated [`DyadicInterval`] operations with sticky
//! overflow propagation for `zed-verify::fptaylor`.

#![forbid(unsafe_code)]

use super::FpTaylorError;
use super::dyadic::Dyadic;
use super::interval::RatInterval;

/// Outward-rounded dyadic interval `[lo, hi]` with `lo <= hi`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct DyadicInterval {
    pub(crate) lo: Dyadic,
    pub(crate) hi: Dyadic,
}

impl DyadicInterval {
    pub(crate) const ZERO: Self = Self {
        lo: Dyadic::ZERO,
        hi: Dyadic::ZERO,
    };
    pub(crate) const ONE: Self = Self {
        lo: Dyadic::ONE,
        hi: Dyadic::ONE,
    };
    pub(crate) const NEG_ONE: Self = Self {
        lo: Dyadic { mant: -1, exp: 0 },
        hi: Dyadic { mant: -1, exp: 0 },
    };
    pub(crate) const UNIT: Self = Self {
        lo: Dyadic { mant: -1, exp: 0 },
        hi: Dyadic::ONE,
    };
    pub(crate) const OVERFLOW: Self = Self {
        lo: Dyadic::OVERFLOW,
        hi: Dyadic::OVERFLOW,
    };

    #[must_use]
    pub(crate) const fn is_overflow(self) -> bool {
        self.lo.is_overflow() || self.hi.is_overflow()
    }

    #[must_use]
    pub(crate) fn from_rat_interval(iv: &RatInterval) -> Self {
        Self {
            lo: Dyadic::from_rat_lo(&iv.lo),
            hi: Dyadic::from_rat_hi(&iv.hi),
        }
    }

    #[must_use]
    pub(crate) fn to_rat_interval(self) -> RatInterval {
        RatInterval {
            lo: self.lo.to_rat_lo(),
            hi: self.hi.to_rat_hi(),
        }
    }

    #[must_use]
    pub(crate) const fn contains_zero(self) -> bool {
        !self.lo.is_positive() && !self.hi.is_negative()
    }

    #[must_use]
    pub(crate) fn max_abs(self) -> Dyadic {
        if self.is_overflow() {
            return Dyadic::OVERFLOW;
        }
        let a = self.lo.abs();
        let b = self.hi.abs();
        if a >= b { a } else { b }
    }

    #[must_use]
    pub(crate) fn min_abs(self) -> Dyadic {
        if self.contains_zero() {
            Dyadic::ZERO
        } else if self.lo.is_positive() {
            self.lo
        } else {
            self.hi.neg()
        }
    }

    #[must_use]
    pub(crate) fn inflate(self, rad: Dyadic) -> Self {
        Self {
            lo: self.lo.sub_lo(rad),
            hi: self.hi.add_hi(rad),
        }
    }

    #[must_use]
    pub(crate) const fn neg(self) -> Self {
        Self {
            lo: self.hi.neg(),
            hi: self.lo.neg(),
        }
    }

    #[must_use]
    pub(crate) fn abs(self) -> Self {
        if !self.lo.is_negative() {
            self
        } else if !self.hi.is_positive() {
            self.neg()
        } else {
            Self {
                lo: Dyadic::ZERO,
                hi: self.max_abs(),
            }
        }
    }

    #[must_use]
    pub(crate) fn add(self, rhs: Self) -> Self {
        Self {
            lo: self.lo.add_lo(rhs.lo),
            hi: self.hi.add_hi(rhs.hi),
        }
    }

    #[must_use]
    pub(crate) fn sub(self, rhs: Self) -> Self {
        Self {
            lo: self.lo.sub_lo(rhs.hi),
            hi: self.hi.sub_hi(rhs.lo),
        }
    }

    #[must_use]
    pub(crate) fn mul(self, rhs: Self) -> Self {
        if self.is_overflow() || rhs.is_overflow() {
            return Self::OVERFLOW;
        }
        let ls = [
            self.lo.mul_lo(rhs.lo),
            self.lo.mul_lo(rhs.hi),
            self.hi.mul_lo(rhs.lo),
            self.hi.mul_lo(rhs.hi),
        ];
        let hs = [
            self.lo.mul_hi(rhs.lo),
            self.lo.mul_hi(rhs.hi),
            self.hi.mul_hi(rhs.lo),
            self.hi.mul_hi(rhs.hi),
        ];
        for k in 0..4 {
            if ls[k].is_overflow() || hs[k].is_overflow() {
                return Self::OVERFLOW;
            }
        }
        let mut lo = ls[0];
        let mut hi = hs[0];
        for k in 1..4 {
            if ls[k] < lo {
                lo = ls[k];
            }
            if hs[k] > hi {
                hi = hs[k];
            }
        }
        Self { lo, hi }
    }

    pub(crate) fn recip(self, node: u32) -> Result<Self, FpTaylorError> {
        if self.is_overflow() {
            return Err(ov_err(node));
        }
        if self.contains_zero() {
            return Err(FpTaylorError::DivisionByZero {
                node,
                interval: self.to_rat_interval(),
            });
        }
        Ok(Self {
            lo: Dyadic::ONE.div_lo(self.hi),
            hi: Dyadic::ONE.div_hi(self.lo),
        })
    }

    pub(crate) fn div(self, rhs: Self, node: u32) -> Result<Self, FpTaylorError> {
        Ok(self.mul(rhs.recip(node)?))
    }

    #[must_use]
    pub(crate) fn fma(self, b: Self, c: Self) -> Self {
        self.mul(b).add(c)
    }

    pub(crate) fn sqrt(self, node: u32) -> Result<Self, FpTaylorError> {
        if self.is_overflow() {
            return Err(ov_err(node));
        }
        let r = self.to_rat_interval().sqrt(node)?;
        Ok(Self::from_rat_interval(&r))
    }

    pub(crate) fn exp(self, node: u32) -> Result<Self, FpTaylorError> {
        if self.is_overflow() {
            return Err(ov_err(node));
        }
        let r = self.to_rat_interval().exp(node)?;
        Ok(Self::from_rat_interval(&r))
    }

    pub(crate) fn log(self, node: u32) -> Result<Self, FpTaylorError> {
        if self.is_overflow() {
            return Err(ov_err(node));
        }
        let r = self.to_rat_interval().log(node)?;
        Ok(Self::from_rat_interval(&r))
    }

    #[must_use]
    pub(crate) fn sin(self) -> Self {
        if self.is_overflow() {
            return Self::OVERFLOW;
        }
        Self::from_rat_interval(&self.to_rat_interval().sin())
    }

    #[must_use]
    pub(crate) fn cos(self) -> Self {
        if self.is_overflow() {
            return Self::OVERFLOW;
        }
        Self::from_rat_interval(&self.to_rat_interval().cos())
    }
}

fn ov_err(node: u32) -> FpTaylorError {
    FpTaylorError::DomainViolation {
        op: "overflow",
        node,
        interval: RatInterval::from_i64(0),
    }
}

#[cfg(test)]
mod tests {
    use std::cmp::Ordering;

    use zed_num::{Int, Rat};

    use super::*;
    use crate::fptaylor::dyadic::MAX_SAFE_EXP;
    use crate::fptaylor::elem::log_point;

    #[test]
    fn dyadic_overflow_guards_and_ordering_fail_closed() {
        assert_eq!(Dyadic::OVERFLOW.cmp(&Dyadic::OVERFLOW), Ordering::Equal);
        assert_eq!(Dyadic::OVERFLOW.cmp(&Dyadic::ONE), Ordering::Greater);
        assert_eq!(Dyadic::ZERO.cmp(&Dyadic::OVERFLOW), Ordering::Less);
        assert_eq!(
            Dyadic::norm_lo(1, -i64::from(MAX_SAFE_EXP) - 1),
            Dyadic::ZERO
        );

        assert!(matches!(
            DyadicInterval::OVERFLOW.sqrt(1),
            Err(FpTaylorError::DomainViolation {
                op: "overflow",
                node: 1,
                ..
            })
        ));
        assert!(matches!(
            DyadicInterval::OVERFLOW.log(2),
            Err(FpTaylorError::DomainViolation {
                op: "overflow",
                node: 2,
                ..
            })
        ));
        assert!(DyadicInterval::OVERFLOW.sin().is_overflow());
        assert!(DyadicInterval::OVERFLOW.cos().is_overflow());

        let z = Rat::zero();
        let neg = Rat::from_int(Int::from(-3));
        let iv = RatInterval::from_i64(0);
        assert!(matches!(
            log_point(&z, 3, &iv),
            Err(FpTaylorError::DomainViolation {
                op: "log",
                node: 3,
                ..
            })
        ));
        assert!(matches!(
            log_point(&neg, 4, &iv),
            Err(FpTaylorError::DomainViolation {
                op: "log",
                node: 4,
                ..
            })
        ));
    }
}

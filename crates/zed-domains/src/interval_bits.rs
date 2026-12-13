//! Sound forward bitwise transfer functions (`!`, `<<`, `>>`, `&`, `|`, `^`) for
//! exact unbounded [`Interval`]s under infinite-precision two's-complement
//! (sign-extension) semantics.
//!
//! Every rule is a closed-form endpoint computation (`O(1)` big-integer
//! operations, no enumeration):
//! - `!x = -x - 1` and `x << k = x * 2^k` are exact affine maps;
//! - `x >> k = floor(x / 2^k)` is monotone, so endpoints map to endpoints;
//! - `&`, `|`, `^` bound results by sign class and by the smallest `n` with
//!   `x ∈ [-2^n, 2^n - 1]` (all bits at positions `>= n` equal the sign bit).
//!
//! Soundness is machine-checked in `verify/lean/ZedVerify.lean`
//! (`ival_bit_not_sound`, `ival_shl_sound`, `ival_shr_sound`,
//! `ival_and_nonneg_sound`, `ival_or_nonneg_sound`, `ival_xor_nonneg_sound`) and
//! exhaustively differential-tested against hardware `i64` bit operations.

use zed_num::Int;

use crate::bound::Bound;
use crate::interval::Interval;

/// Sign class of a non-empty interval, selecting the tightest bitwise bound shape.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SignClass {
    /// Every element is `>= 0`.
    NonNeg,
    /// Every element is `< 0`.
    Neg,
    /// The interval straddles `0`.
    Mixed,
}

fn sign_class(lo: &Bound, hi: &Bound) -> SignClass {
    let zero = Bound::Finite(Int::zero());
    if *lo >= zero {
        SignClass::NonNeg
    } else if *hi < zero {
        SignClass::Neg
    } else {
        SignClass::Mixed
    }
}

/// Smallest `n` with `lo >= -2^n` (`Some(0)` for nonnegative `lo`, `None` for `-∞`).
fn neg_width(lo: &Bound) -> Option<u64> {
    match lo {
        Bound::NegInf => None,
        Bound::Finite(v) if v.is_negative() => Some(v.neg().sub(&Int::one()).bit_len()),
        Bound::Finite(_) | Bound::PosInf => Some(0),
    }
}

/// Smallest `n` with `hi <= 2^n - 1` (`Some(0)` for negative `hi`, `None` for `+∞`).
fn pos_width(hi: &Bound) -> Option<u64> {
    match hi {
        Bound::PosInf => None,
        Bound::Finite(v) if !v.is_negative() => Some(v.bit_len()),
        Bound::Finite(_) | Bound::NegInf => Some(0),
    }
}

/// Maximum of optional widths, propagating `None` (unbounded) as absorbing.
fn max_width(widths: &[Option<u64>]) -> Option<u64> {
    widths.iter().try_fold(0u64, |acc, w| w.map(|v| acc.max(v)))
}

/// `-2^n` as a lower bound (`-∞` when `n` is unbounded or exceeds `u16::MAX`).
fn neg_pow2(n: Option<u64>) -> Bound {
    n.and_then(|v| u16::try_from(v).ok())
        .map_or(Bound::NegInf, |v| Bound::Finite(Int::pow2(v).neg()))
}

/// `2^n - 1` as an upper bound (`+∞` when `n` is unbounded or exceeds `u16::MAX`).
fn pow2_minus_one(n: Option<u64>) -> Bound {
    n.and_then(|v| u16::try_from(v).ok())
        .map_or(Bound::PosInf, |v| {
            Bound::Finite(Int::pow2(v).sub(&Int::one()))
        })
}

/// Exact endpoint image of `!x = -x - 1` (`±∞` swap).
fn bound_not(b: &Bound) -> Bound {
    match b {
        Bound::NegInf => Bound::PosInf,
        Bound::Finite(v) => Bound::Finite(v.neg().sub(&Int::one())),
        Bound::PosInf => Bound::NegInf,
    }
}

impl Interval {
    /// Exact forward bitwise complement `!self = -self - 1`.
    #[must_use]
    pub fn bit_not(&self) -> Self {
        match self {
            Self::Empty => Self::Empty,
            Self::Range { lo, hi } => Self::Range {
                lo: bound_not(hi),
                hi: bound_not(lo),
            },
        }
    }

    /// Exact forward left shift `self << k = self * 2^k`.
    #[must_use]
    pub fn shl(&self, k: u16) -> Self {
        let scale = Bound::Finite(Int::pow2(k));
        match self {
            Self::Empty => Self::Empty,
            Self::Range { lo, hi } => Self::Range {
                lo: lo.mul_endpoint(&scale),
                hi: hi.mul_endpoint(&scale),
            },
        }
    }

    /// Exact forward arithmetic right shift `self >> k = floor(self / 2^k)`.
    #[must_use]
    pub fn shr(&self, k: u16) -> Self {
        let div = Int::pow2(k);
        match self {
            Self::Empty => Self::Empty,
            Self::Range { lo, hi } => Self::Range {
                lo: lo.div_floor_by_nonzero(&div),
                hi: hi.div_floor_by_nonzero(&div),
            },
        }
    }

    /// Sound forward bitwise conjunction `self & other`.
    ///
    /// A nonnegative operand `y` bounds the result to `[0, y]`; two negative
    /// operands bound it to `[-2^n, min(hi)]`; otherwise `x & y <= max(hi)`.
    #[must_use]
    pub fn bit_and(&self, other: &Self) -> Self {
        let (Self::Range { lo: l1, hi: h1 }, Self::Range { lo: l2, hi: h2 }) = (self, other) else {
            return Self::Empty;
        };
        let (s1, s2) = (sign_class(l1, h1), sign_class(l2, h2));
        let lo = if s1 == SignClass::NonNeg || s2 == SignClass::NonNeg {
            Bound::Finite(Int::zero())
        } else {
            neg_pow2(max_width(&[neg_width(l1), neg_width(l2)]))
        };
        let hi = match (s1, s2) {
            (SignClass::NonNeg, SignClass::NonNeg) | (SignClass::Neg, SignClass::Neg) => {
                h1.min(h2).clone()
            }
            (SignClass::NonNeg, _) => h1.clone(),
            (_, SignClass::NonNeg) => h2.clone(),
            (SignClass::Neg | SignClass::Mixed, SignClass::Neg | SignClass::Mixed) => {
                h1.max(h2).clone()
            }
        };
        Self::closed(lo, hi)
    }

    /// Sound forward bitwise disjunction `self | other`.
    ///
    /// Same-sign operands satisfy `x | y >= max(x, y)`, mixed signs `x | y >= min(x, y)`;
    /// a negative operand forces `x | y <= -1`, otherwise `x | y <= 2^n - 1`.
    #[must_use]
    pub fn bit_or(&self, other: &Self) -> Self {
        let (Self::Range { lo: l1, hi: h1 }, Self::Range { lo: l2, hi: h2 }) = (self, other) else {
            return Self::Empty;
        };
        let (s1, s2) = (sign_class(l1, h1), sign_class(l2, h2));
        let lo = match (s1, s2) {
            (SignClass::NonNeg, SignClass::NonNeg) | (SignClass::Neg, SignClass::Neg) => {
                l1.max(l2).clone()
            }
            _ => l1.min(l2).clone(),
        };
        let hi = if s1 == SignClass::Neg || s2 == SignClass::Neg {
            Bound::Finite(Int::from(-1))
        } else {
            pow2_minus_one(max_width(&[pos_width(h1), pos_width(h2)]))
        };
        Self::closed(lo, hi)
    }

    /// Sound forward bitwise exclusive-or `self ^ other`.
    ///
    /// Equal sign classes yield `[0, 2^n - 1]`, opposite classes `[-2^n, -1]`, and
    /// any straddling operand `[-2^n, 2^n - 1]`.
    #[must_use]
    pub fn bit_xor(&self, other: &Self) -> Self {
        let (Self::Range { lo: l1, hi: h1 }, Self::Range { lo: l2, hi: h2 }) = (self, other) else {
            return Self::Empty;
        };
        let n = max_width(&[neg_width(l1), neg_width(l2), pos_width(h1), pos_width(h2)]);
        match (sign_class(l1, h1), sign_class(l2, h2)) {
            (SignClass::NonNeg, SignClass::NonNeg) | (SignClass::Neg, SignClass::Neg) => {
                Self::closed(Bound::Finite(Int::zero()), pow2_minus_one(n))
            }
            (SignClass::NonNeg, SignClass::Neg) | (SignClass::Neg, SignClass::NonNeg) => {
                Self::closed(neg_pow2(n), Bound::Finite(Int::from(-1)))
            }
            (SignClass::Mixed, _) | (_, SignClass::Mixed) => {
                Self::closed(neg_pow2(n), pow2_minus_one(n))
            }
        }
    }
}

//! Deterministic reference-oracle verdicts for `@approx` results
//! (`design/04-05 §4.1` rule 2): exact rational comparison
//! `|v - y| <= absErr + relErr * |y|`, strict IEEE agreement at NaN, infinities,
//! and signed zeros, IEEE 754 `totalOrder` keys, and `zed-kernel` canonical
//! value-token decoding.

#![forbid(unsafe_code)]

use zed_num::{Int, Rat};

use super::ApproxAnnotSpec;

/// Exact classification of a numeric value for oracle comparison.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OracleValue {
    /// Finite non-zero exact rational value.
    Finite(Rat),
    /// Signed zero.
    Zero {
        /// `true` for `-0.0`.
        negative: bool,
    },
    /// Signed infinity.
    Infinity {
        /// `true` for `-inf`.
        negative: bool,
    },
    /// Not-a-number (any payload).
    NaN,
}

impl OracleValue {
    /// Classifies an `f64` exactly.
    #[must_use]
    pub fn from_f64(v: f64) -> Self {
        if v.is_nan() {
            Self::NaN
        } else if v.is_infinite() {
            Self::Infinity {
                negative: v.is_sign_negative(),
            }
        } else if v == 0.0 {
            Self::Zero {
                negative: v.is_sign_negative(),
            }
        } else {
            Rat::from_f64(v).map_or(Self::NaN, Self::Finite)
        }
    }

    /// Classifies an `f32` exactly.
    #[must_use]
    pub fn from_f32(v: f32) -> Self {
        Self::from_f64(f64::from(v))
    }

    /// Wraps an exact rational reference (`0` becomes `+0.0`).
    #[must_use]
    pub fn from_rat(r: Rat) -> Self {
        if r.is_zero() {
            Self::Zero { negative: false }
        } else {
            Self::Finite(r)
        }
    }

    fn finite_value(&self) -> Option<Rat> {
        match self {
            Self::Finite(r) => Some(r.clone()),
            Self::Zero { .. } => Some(Rat::zero()),
            Self::Infinity { .. } | Self::NaN => None,
        }
    }
}

/// Oracle failure category.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OracleFailure {
    /// `|v - y|` exceeds `absErr + relErr * |y|`.
    BudgetBreach,
    /// Exact result is NaN but the approximation is not (or vice versa).
    NanMismatch,
    /// Exact result is infinite but the approximation differs.
    InfinityMismatch,
    /// Exact result is a signed zero but the approximation is not that zero.
    SignedZeroMismatch,
    /// Exact result is finite but the approximation is NaN or infinite.
    NonFiniteResult,
}

/// Verdict of comparing one approximate result against its exact reference.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ApproxOracleVerdict {
    /// Within budget (or exact agreement on special values).
    Pass {
        /// Observed absolute error `|v - y|`.
        error: Rat,
        /// Allowed error `absErr + relErr * |y|`.
        allowed: Rat,
    },
    /// Fail-closed budget or special-value breach.
    Fail {
        /// Failure category.
        failure: OracleFailure,
        /// Observed absolute error when both values are finite.
        error: Option<Rat>,
        /// Allowed error at the reference point.
        allowed: Rat,
    },
}

impl ApproxOracleVerdict {
    /// `true` iff the verdict is [`ApproxOracleVerdict::Pass`].
    #[must_use]
    pub const fn is_pass(&self) -> bool {
        matches!(self, Self::Pass { .. })
    }
}

fn fail(failure: OracleFailure, error: Option<Rat>, allowed: Rat) -> ApproxOracleVerdict {
    ApproxOracleVerdict::Fail {
        failure,
        error,
        allowed,
    }
}

fn pass_exact() -> ApproxOracleVerdict {
    ApproxOracleVerdict::Pass {
        error: Rat::zero(),
        allowed: Rat::zero(),
    }
}

/// Decides `|approx - exact| <= absErr + relErr * |exact|` exactly, requiring
/// strict IEEE agreement at NaN, infinities, and signed zeros (fail-closed).
#[must_use]
pub fn check_approx_oracle(
    approx: &OracleValue,
    exact: &OracleValue,
    spec: &ApproxAnnotSpec,
) -> ApproxOracleVerdict {
    match exact {
        OracleValue::NaN => {
            if *approx == OracleValue::NaN {
                pass_exact()
            } else {
                fail(OracleFailure::NanMismatch, None, Rat::zero())
            }
        }
        OracleValue::Infinity { negative } => match approx {
            OracleValue::Infinity { negative: n } if n == negative => pass_exact(),
            _ => fail(OracleFailure::InfinityMismatch, None, Rat::zero()),
        },
        OracleValue::Zero { negative } => match approx {
            OracleValue::Zero { negative: n } if n == negative => pass_exact(),
            _ => fail(
                OracleFailure::SignedZeroMismatch,
                approx.finite_value().map(|v| v.abs()),
                Rat::zero(),
            ),
        },
        OracleValue::Finite(y) => {
            let allowed = spec.allowed_error(y);
            let Some(v) = approx.finite_value() else {
                return fail(OracleFailure::NonFiniteResult, None, allowed);
            };
            let error = v.sub(y).abs();
            if error <= allowed {
                ApproxOracleVerdict::Pass { error, allowed }
            } else {
                fail(OracleFailure::BudgetBreach, Some(error), allowed)
            }
        }
    }
}

/// IEEE 754 `totalOrder` key for `f64` bit patterns (`-NaN < -inf < ... < -0 < +0 < ... < +NaN`).
#[must_use]
pub fn total_order_key_f64(bits: u64) -> i64 {
    let signed = i64::from_ne_bytes(bits.to_ne_bytes());
    if signed < 0 {
        signed ^ i64::MAX
    } else {
        signed
    }
}

/// IEEE 754 `totalOrder` key for `f32` bit patterns.
#[must_use]
pub fn total_order_key_f32(bits: u32) -> i64 {
    let signed = i32::from_ne_bytes(bits.to_ne_bytes());
    i64::from(if signed < 0 {
        signed ^ i32::MAX
    } else {
        signed
    })
}

/// Decodes a `zed-kernel` canonical scalar token (`f64:0x…`, `f32:0x…`, `int:…`).
#[must_use]
pub fn parse_canonical_float_token(token: &str) -> Option<OracleValue> {
    let token = token.trim();
    if let Some(hex) = token.strip_prefix("f64:0x") {
        return u64::from_str_radix(hex, 16)
            .ok()
            .map(|b| OracleValue::from_f64(f64::from_bits(b)));
    }
    if let Some(hex) = token.strip_prefix("f32:0x") {
        return u32::from_str_radix(hex, 16)
            .ok()
            .map(|b| OracleValue::from_f32(f32::from_bits(b)));
    }
    let raw = token.strip_prefix("int:")?;
    let (neg, digits) = match raw.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, raw),
    };
    if digits.is_empty() {
        return None;
    }
    let mut acc = Int::zero();
    let ten = Int::from(10);
    for c in digits.chars() {
        let d = c.to_digit(10)?;
        acc = acc.mul(&ten).add(&Int::from(d));
    }
    let r = Rat::from_int(if neg { acc.neg() } else { acc });
    Some(OracleValue::from_rat(r))
}

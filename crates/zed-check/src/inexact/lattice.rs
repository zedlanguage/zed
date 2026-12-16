//! Lattice algebra for `#exact < #ieee < #approx(relErr, absErr) < #quantized`,
//! `inexact(b)` view, `without` rejection, and `zed-domains` exactness proofs
//! (`design/04-05 §3.1`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::{Bound, CanonFloat, FloatInterval, Interval};
use zed_num::{Int, Rat};
use zed_span::Span;
use zed_types::{FacetArg, FacetRegistry, FacetSet, FloatDomain, FloatKind};

use crate::error_bounds::{NumericCarrier, is_exact_const_in_carrier};
use crate::facet::apply_without_checked;
use crate::lit::parse_int_lexeme;

use super::diag::diag_precision_non_removable;
use super::{ApproxBounds, PrecisionLevel};

/// Binary arithmetic operations eligible for exact-integer-range proof (`§3.1.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ExactIntBinOp {
    /// Addition `a + b`.
    Add,
    /// Subtraction `a - b`.
    Sub,
    /// Multiplication `a * b`.
    Mul,
}

impl ApproxBounds {
    /// Partial order `self <= other` (`Some(x) <= Some(y)` iff `x <= y`; `Some(_) <= None`).
    #[must_use]
    pub fn le(&self, other: &Self) -> bool {
        opt_rat_le(self.rel_err.as_ref(), other.rel_err.as_ref())
            && opt_rat_le(self.abs_err.as_ref(), other.abs_err.as_ref())
    }

    /// Componentwise least upper bound (`join`).
    #[must_use]
    pub fn join(&self, other: &Self) -> Self {
        Self {
            rel_err: opt_rat_max(self.rel_err.as_ref(), other.rel_err.as_ref()),
            abs_err: opt_rat_max(self.abs_err.as_ref(), other.abs_err.as_ref()),
        }
    }

    /// Componentwise greatest lower bound (`meet`).
    #[must_use]
    pub fn meet(&self, other: &Self) -> Self {
        Self {
            rel_err: opt_rat_min(self.rel_err.as_ref(), other.rel_err.as_ref()),
            abs_err: opt_rat_min(self.abs_err.as_ref(), other.abs_err.as_ref()),
        }
    }
}

impl PrecisionLevel {
    /// Lattice ordering `self <= other` across `#exact < #ieee < #approx(...) < #quantized`.
    #[must_use]
    pub fn le(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Exact, _) | (_, Self::Quantized) => true,
            (Self::Ieee, Self::Ieee | Self::Approx(_)) => true,
            (Self::Approx(a), Self::Approx(b)) => a.le(b),
            _ => false,
        }
    }

    /// Lattice supremum (`join`), combining `#approx` error bounds componentwise.
    #[must_use]
    pub fn join(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Quantized, _) | (_, Self::Quantized) => Self::Quantized,
            (Self::Approx(a), Self::Approx(b)) => Self::Approx(a.join(b)),
            (Self::Approx(a), _) | (_, Self::Approx(a)) => Self::Approx(a.clone()),
            (Self::Ieee, _) | (_, Self::Ieee) => Self::Ieee,
            (Self::Exact, Self::Exact) => Self::Exact,
        }
    }

    /// Lattice infimum (`meet`).
    #[must_use]
    pub fn meet(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Exact, _) | (_, Self::Exact) => Self::Exact,
            (Self::Ieee, _) | (_, Self::Ieee) => Self::Ieee,
            (Self::Approx(a), Self::Approx(b)) => Self::Approx(a.meet(b)),
            (Self::Approx(a), Self::Quantized) | (Self::Quantized, Self::Approx(a)) => {
                Self::Approx(a.clone())
            }
            (Self::Quantized, Self::Quantized) => Self::Quantized,
        }
    }

    /// Boolean `inexact(b)` view (`§3`): `false` iff `#exact`, `true` iff `>= #ieee`.
    #[must_use]
    pub const fn is_inexact(&self) -> bool {
        !matches!(self, Self::Exact)
    }

    /// Maps `inexact(b)` (`false -> #exact`, `true -> #ieee`).
    #[must_use]
    pub const fn from_inexact_flag(inexact: bool) -> Self {
        if inexact { Self::Ieee } else { Self::Exact }
    }

    /// Returns `true` iff `self` satisfies a parameter/return upper-bound requirement `required`.
    #[must_use]
    pub fn satisfies(&self, required: &Self) -> bool {
        self.le(required)
    }

    /// Numeric tier rank (`0 = Exact`, `1 = Ieee`, `2 = Approx`, `3 = Quantized`).
    #[must_use]
    pub const fn tier_rank(&self) -> u8 {
        match self {
            Self::Exact => 0,
            Self::Ieee => 1,
            Self::Approx(_) => 2,
            Self::Quantized => 3,
        }
    }
}

/// Rejects `without inexact(...)` and `without precision(...)` unconditionally, cross-verifying
/// `removable == false` against `FacetRegistry` (`design/04-05 §3.1.3`, `design/04-04 §2.3.5`).
#[must_use]
pub fn check_without_precision_rejected(
    reg: &FacetRegistry,
    facet_name: &str,
    arg: &FacetArg,
    span: Span,
) -> DiagDoc {
    if let Some(def) = reg.get_by_name(facet_name) {
        let mut set = FacetSet::new();
        let _ = apply_without_checked(reg, &mut set, def.id, arg, false, span);
    }
    diag_precision_non_removable(span, facet_name)
}

/// Exact integer significand limit `2^p` for `f64` (`2^53`), `f32` (`2^24`),
/// `f16` (`2^11`), and `bf16` (`2^8`) (`design/04-05 §3.1.2`).
#[must_use]
pub fn exact_int_limit(kind: FloatKind) -> Int {
    match kind {
        FloatKind::F64 => Int::pow2(53),
        FloatKind::F32 => Int::pow2(24),
        FloatKind::F16 => Int::pow2(11),
        FloatKind::Bf16 => Int::pow2(8),
    }
}

/// Proves whether `+`, `-`, or `*` of two integer-valued intervals fits within
/// `[-2^p, +2^p]` for `kind` (`design/04-05 §3.1.2` rule 1).
#[must_use]
pub fn is_int_op_proved_exact(
    op: ExactIntBinOp,
    lhs: &Interval,
    rhs: &Interval,
    kind: FloatKind,
) -> bool {
    let result = match op {
        ExactIntBinOp::Add => lhs.add(rhs),
        ExactIntBinOp::Sub => lhs.sub(rhs),
        ExactIntBinOp::Mul => lhs.mul(rhs),
    };
    is_int_cast_proved_exact(&result, kind)
}

/// Proves whether converting an integer interval `iv` to float `kind` is exact
/// (`iv ⊆ [-2^p, +2^p]`, `design/04-05 §3.1.2` rule 6).
#[must_use]
pub fn is_int_cast_proved_exact(iv: &Interval, kind: FloatKind) -> bool {
    let (Some(Bound::Finite(lo)), Some(Bound::Finite(hi))) = (iv.lo(), iv.hi()) else {
        return false;
    };
    let lim = exact_int_limit(kind);
    *lo >= lim.neg() && *hi <= lim
}

/// Proves whether converting exact rational `r` to float `kind` is exact (`§3.1.2` rule 6).
#[must_use]
pub fn is_rat_cast_proved_exact(r: &Rat, kind: FloatKind) -> bool {
    is_exact_const_in_carrier(r, float_kind_to_carrier(kind))
}

/// Recognizes an exact power of two `±2^k`, returning `Some(k)`.
#[must_use]
pub fn is_exact_pow2_rat(r: &Rat) -> Option<i32> {
    if r.is_zero() {
        return None;
    }
    let abs_num = r.num_ref().abs();
    let den = r.den_ref();
    if *den == Int::one() {
        let bits = abs_num.bit_len();
        if bits == 0 || bits > 2048 {
            return None;
        }
        let k = (bits - 1) as u16;
        if abs_num == Int::pow2(k) {
            return Some(i32::from(k));
        }
        return None;
    }
    if abs_num == Int::one() {
        let bits = den.bit_len();
        if bits == 0 || bits > 2048 {
            return None;
        }
        let k = (bits - 1) as u16;
        if *den == Int::pow2(k) {
            return Some(-i32::from(k));
        }
    }
    None
}

/// Proves whether multiplying or dividing a finite non-NaN interval `[lhs_lo, lhs_hi]`
/// by `±2^scale_exp` stays normal (or identically zero) without subnormal rounding or
/// overflow (`design/04-05 §3.1.2` rule 2).
#[must_use]
pub fn is_pow2_scale_proved_exact(
    lhs_lo: &Rat,
    lhs_hi: &Rat,
    scale_exp: i32,
    is_div: bool,
    kind: FloatKind,
) -> bool {
    if lhs_lo > lhs_hi {
        return false;
    }
    if lhs_lo.is_zero() && lhs_hi.is_zero() {
        return true;
    }
    // Interval straddling zero may contain arbitrarily tiny non-zero inputs that underflow.
    if !lhs_lo.is_positive() && !lhs_hi.is_negative() {
        return false;
    }
    let eff_exp = if is_div {
        scale_exp.saturating_neg()
    } else {
        scale_exp
    };
    if eff_exp.unsigned_abs() > 2048 {
        return false;
    }
    let factor = if eff_exp >= 0 {
        Rat::from_int(Int::pow2(eff_exp as u16))
    } else {
        Rat::new(Int::one(), Int::pow2(eff_exp.unsigned_abs() as u16)).unwrap_or_default()
    };
    let abs_a = lhs_lo.abs();
    let abs_b = lhs_hi.abs();
    let (min_abs, max_abs) = if abs_a <= abs_b {
        (abs_a, abs_b)
    } else {
        (abs_b, abs_a)
    };
    let scaled_min = min_abs.mul(&factor);
    let scaled_max = max_abs.mul(&factor);
    let (min_normal, max_finite) = carrier_normal_bounds(kind);
    scaled_min >= min_normal && scaled_max <= max_finite
}

/// Proves Sterbenz's lemma (`b/2 <= a <= 2b`, or symmetric negative `2b <= a <= b/2`)
/// across the entire Cartesian product `[a_lo, a_hi] × [b_lo, b_hi]` (`§3.1.2` rule 3).
#[must_use]
pub fn is_sterbenz_exact(a_lo: &Rat, a_hi: &Rat, b_lo: &Rat, b_hi: &Rat) -> bool {
    if a_lo > a_hi || b_lo > b_hi {
        return false;
    }
    let two = Rat::from_int(Int::from(2));
    if a_lo.is_positive() && b_lo.is_positive() {
        return *b_hi <= a_lo.mul(&two) && *a_hi <= b_lo.mul(&two);
    }
    if a_hi.is_negative() && b_hi.is_negative() {
        let abs_a_lo = a_hi.neg();
        let abs_a_hi = a_lo.neg();
        let abs_b_lo = b_hi.neg();
        let abs_b_hi = b_lo.neg();
        return abs_b_hi <= abs_a_lo.mul(&two) && abs_a_hi <= abs_b_lo.mul(&two);
    }
    false
}

/// Returns `true` iff `name` is an exact sign/magnitude/min/max operation (`§3.1.2` rule 4).
#[must_use]
pub fn is_unary_or_minmax_exact(name: &str) -> bool {
    matches!(
        name,
        "abs" | "copySign" | "min" | "max" | "minNum" | "maxNum"
    )
}

/// Returns `true` iff float conversion `from -> to` is an exact widening or identity cast
/// (`f16/bf16 -> f32/f64`, `f32 -> f64`, or `T -> T`; `f16 <-> bf16` is `false`, `§3.1.2` rule 5).
#[must_use]
pub const fn is_widening_float_cast(from: FloatKind, to: FloatKind) -> bool {
    matches!(
        (from, to),
        (
            FloatKind::F16,
            FloatKind::F16 | FloatKind::F32 | FloatKind::F64
        ) | (
            FloatKind::Bf16,
            FloatKind::Bf16 | FloatKind::F32 | FloatKind::F64
        ) | (FloatKind::F32, FloatKind::F32 | FloatKind::F64)
            | (FloatKind::F64, FloatKind::F64)
    )
}

/// Returns `true` iff `name` is one of the exact rounding-to-integer functions (`§3.1.3`, `§3.2`).
#[must_use]
pub fn is_rounding_fn_name(name: &str) -> bool {
    matches!(name, "round" | "floor" | "ceil" | "trunc" | "awayFromZero")
}

pub(super) const fn float_kind_to_carrier(kind: FloatKind) -> NumericCarrier {
    match kind {
        FloatKind::F16 => NumericCarrier::F16,
        FloatKind::Bf16 => NumericCarrier::Bf16,
        FloatKind::F32 => NumericCarrier::F32,
        FloatKind::F64 => NumericCarrier::F64,
    }
}

fn carrier_normal_bounds(kind: FloatKind) -> (Rat, Rat) {
    match kind {
        FloatKind::F16 => (
            Rat::new(Int::one(), Int::pow2(14)).unwrap_or_default(),
            Rat::from_int(Int::from(65_504)),
        ),
        FloatKind::Bf16 => (
            Rat::new(Int::one(), Int::pow2(126)).unwrap_or_default(),
            Rat::from_int(Int::from(255).mul(&Int::pow2(120))),
        ),
        FloatKind::F32 => (
            Rat::new(Int::one(), Int::pow2(126)).unwrap_or_default(),
            Rat::from_int(Int::pow2(24).sub(&Int::one()).mul(&Int::pow2(104))),
        ),
        FloatKind::F64 => (
            Rat::new(Int::one(), Int::pow2(1022)).unwrap_or_default(),
            Rat::from_int(Int::pow2(53).sub(&Int::one()).mul(&Int::pow2(971))),
        ),
    }
}

fn opt_rat_le(a: Option<&Rat>, b: Option<&Rat>) -> bool {
    match (a, b) {
        (_, None) => true,
        (None, Some(_)) => false,
        (Some(x), Some(y)) => x <= y,
    }
}

fn opt_rat_max(a: Option<&Rat>, b: Option<&Rat>) -> Option<Rat> {
    match (a, b) {
        (Some(x), Some(y)) => Some(if x >= y { x.clone() } else { y.clone() }),
        _ => None,
    }
}

fn opt_rat_min(a: Option<&Rat>, b: Option<&Rat>) -> Option<Rat> {
    match (a, b) {
        (Some(x), Some(y)) => Some(if x <= y { x.clone() } else { y.clone() }),
        (Some(x), None) | (None, Some(x)) => Some(x.clone()),
        (None, None) => None,
    }
}

/// Parses a surface decimal/scientific float literal into an exact [`Rat`].
pub(crate) fn parse_decimal_rat_exact(raw: &str) -> Option<Rat> {
    let body = raw
        .strip_suffix("bf16")
        .or_else(|| raw.strip_suffix("f16"))
        .or_else(|| raw.strip_suffix("f32"))
        .or_else(|| raw.strip_suffix("f64"))
        .unwrap_or(raw)
        .replace('_', "");
    let (mant_str, exp10) = match body.find(['e', 'E']) {
        Some(idx) => {
            let e: i32 = body[idx + 1..].parse().ok()?;
            if e.unsigned_abs() > 4096 {
                return None;
            }
            (&body[..idx], e)
        }
        None => (body.as_str(), 0i32),
    };
    let (neg, unsigned) = match mant_str.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, mant_str.strip_prefix('+').unwrap_or(mant_str)),
    };
    let (digits, frac_len) = match unsigned.split_once('.') {
        Some((w, f)) => (format!("{w}{f}"), i32::try_from(f.len()).ok()?),
        None => (unsigned.to_owned(), 0i32),
    };
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let mant = parse_int_lexeme(&digits, neg)?;
    let total_exp = exp10.checked_sub(frac_len)?;
    if total_exp.unsigned_abs() > 4096 {
        return None;
    }
    let scale = pow10_int(total_exp.unsigned_abs());
    if total_exp >= 0 {
        Some(Rat::from_int(mant.mul(&scale)))
    } else {
        Rat::new(mant, scale).ok()
    }
}

pub(super) fn float_domain_rat_bounds(fd: FloatDomain) -> Option<(Rat, Rat)> {
    match fd {
        FloatDomain::F16(iv) => float_iv_rat_bounds(iv),
        FloatDomain::Bf16(iv) => float_iv_rat_bounds(iv),
        FloatDomain::F32(iv) => float_iv_rat_bounds(iv),
        FloatDomain::F64(iv) => float_iv_rat_bounds(iv),
    }
}

fn float_iv_rat_bounds<F: CanonFloat>(iv: FloatInterval<F>) -> Option<(Rat, Rat)> {
    let (lo_f, hi_f) = iv.bounds()?;
    if iv.may_nan() || lo_f.is_infinite() || hi_f.is_infinite() {
        return None;
    }
    let lo = Rat::from_f64(lo_f.to_f64()).ok()?;
    let hi = Rat::from_f64(hi_f.to_f64()).ok()?;
    (lo <= hi).then_some((lo, hi))
}

fn pow10_int(mut exp: u32) -> Int {
    let mut base = Int::from(10);
    let mut acc = Int::one();
    while exp > 0 {
        if exp & 1 == 1 {
            acc = acc.mul(&base);
        }
        exp >>= 1;
        if exp > 0 {
            base = base.mul(&base);
        }
    }
    acc
}

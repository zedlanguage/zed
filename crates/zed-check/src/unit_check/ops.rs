//! Unary, ternary, range, and length-refinement physical-unit operator checking
//! (`§2.5.1`, `§4.1`, `§4.6`, `§4.8`, `§4.10`, `§4.12`).

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, RepairOption, RepairSafety};
use zed_domains::units::{GradedUnit, LogBase, Unit, UnitOp, check_unit_op};
use zed_domains::units_affine::{
    AffinePointOp, ConstNumericVal, LogUnitOp, NumericKind, check_log_op, check_point_op,
};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::Span;

use super::convert::affine_error_to_diag;
use super::model::{AssumedFlagOp, QuantityType, UnitOrigin, propagate_assumed_flag};
use super::ops_bin::check_binary_op;
use super::{E_UNIT_MISMATCH, UnitCheckEnv};

/// Unary operations checked by [`check_unary_op`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UnaryUnitOp {
    /// Unary negation `-x` (preserves `assumed` bit, rejects point units).
    Neg,
    /// Absolute value `abs(x)` (preserves `assumed` bit, rejects point & log units).
    Abs,
    /// Rounding (`floor`, `ceil`, `round`, `trunc`, `awayFromZero`; drops `assumed`).
    Round,
    /// Numeric cast `T(x)` (preserves unit, kind, and point/log reading; drops `assumed`; `§2.5.1`).
    NumericCast(NumericKind),
    /// Square root `sqrt(x)` (`u^(1/2)`, drops kind & `assumed`).
    Sqrt,
    /// Forward trigonometric function `sin`/`cos`/`tan` (`1` or `rad` with no kind -> `1`).
    Trig,
    /// Inverse trigonometric function `asin`/`acos`/`atan` (`1` no kind -> `rad`).
    InvTrig,
    /// Natural exponential `exp(x)` (`1 -> 1`, `log(u) -> u`).
    Exp,
    /// Hyperbolic / transcendental `sinh`/`cosh`/`tanh`/`log1p`/`expm1` (`1` no kind -> `1`).
    Hyperbolic,
    /// Logarithm `log`, `log2`, or `log10` (linear no-kind `u -> log_b(u)`).
    Log(LogBase),
    /// Additive reduction `>< (+)` over elements of uniform linear unit `u`.
    SumReduce,
    /// Multiplicative reduction `>< (*)` with optional compile-time constant length `k`.
    ProdReduce {
        /// Compile-time constant level length, if known.
        const_len: Option<Int>,
    },
    /// Bitwise unary operation (`popcount`, bit-not): requires `1` with no kind.
    Bitwise,
}

/// Binary operations checked by [`check_binary_op`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinaryUnitOp {
    /// Addition `a + b`.
    Add,
    /// Subtraction `a - b`.
    Sub,
    /// Multiplication `a * b`.
    Mul,
    /// Exact or float division `a / b`.
    Div,
    /// Integer division `a div b`.
    IntDiv,
    /// Exponentiation `a ^ b` (including `2.0^log2(u) -> u` and `10.0^log10(u) -> u`).
    Pow,
    /// `min(a, b)` or `max(a, b)`.
    MinMax,
    /// `mod`, `floatMod`, `gcd`, `hypot` (strict identical linear units; drops `assumed`).
    ModGcdHypot,
    /// Bit shift `shl(x, k)` / `shr(x, k)` (`k` in `1`, result keeps `x` unit, drops `assumed`).
    Shift,
    /// Bitwise binary op (`bitAnd`, `bitOr`, `bitXor`): all operands in `1`.
    Bitwise,
    /// Two-argument arctangent `atan2(y, x)` -> `rad`.
    Atan2,
}

/// Ternary operations checked by [`check_ternary_op`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TernaryUnitOp {
    /// Fused multiply-add `fma(a, b, c)` (same rule as `a * b + c`; drops `assumed`).
    Fma,
    /// Clamping `clamp(x, lo, hi)` (adopts unitless bounds for `assumedUnits` and preserves `assumed`).
    Clamp,
}

/// Checks one unary physical-unit operator (`§2.5.1`, `§4.1`, `§4.6`, `§4.8`, `§4.10`, `§4.12`).
pub fn check_unary_op(
    env: &UnitCheckEnv,
    op: &UnaryUnitOp,
    arg: &QuantityType,
    interner: &Interner,
    span: Span,
) -> Result<QuantityType, Box<DiagDoc>> {
    if let UnaryUnitOp::NumericCast(dst_num) = op {
        let mut out = arg.clone().drop_assumed();
        out.numeric = *dst_num;
        out.const_val = None;
        out.int_bounds = None;
        return Ok(out);
    }
    if arg.is_unitless() {
        return check_unitless_unary(env, op, arg, span);
    }
    let u = arg.effective_unit();
    if u.is_point() {
        let pt_op = match op {
            UnaryUnitOp::Abs => AffinePointOp::Abs,
            UnaryUnitOp::Sqrt => AffinePointOp::Sqrt,
            _ => AffinePointOp::Neg,
        };
        if let Err(err) = check_point_op(env.registry(), interner, pt_op, &u, None) {
            return Err(Box::new(affine_error_to_diag(
                E_UNIT_MISMATCH,
                env,
                err,
                interner,
                span,
            )));
        }
    }
    if u.is_log() {
        return check_log_unary(env, op, arg, &u, interner, span);
    }
    check_linear_unary(env, op, arg, &u, interner, span)
}

fn check_unitless_unary(
    env: &UnitCheckEnv,
    op: &UnaryUnitOp,
    arg: &QuantityType,
    span: Span,
) -> Result<QuantityType, Box<DiagDoc>> {
    let numeric = arg.numeric;
    if matches!(op, UnaryUnitOp::Neg)
        && let Some(cval) = &arg.const_val
    {
        let neg = match cval {
            ConstNumericVal::Int(n) => ConstNumericVal::Int(n.neg()),
            ConstNumericVal::Rat(r) => ConstNumericVal::Rat(r.neg()),
            ConstNumericVal::F64(f) => ConstNumericVal::from_f64(-f.get()),
            ConstNumericVal::F32(f) => ConstNumericVal::from_f32(-f.get()),
        };
        return Ok(QuantityType::unitless_const(neg));
    }
    if matches!(op, UnaryUnitOp::InvTrig) {
        let rad = Unit::axis(env.prelude_ids().radian, None);
        return Ok(QuantityType::strict(numeric, rad, UnitOrigin::Derived));
    }
    if let UnaryUnitOp::ProdReduce { const_len } = op {
        let _ = check_unit_op(
            &UnitOp::ProdReduce {
                const_len: const_len.clone(),
            },
            &[&Unit::one()],
            env.registry().op_context(),
        )
        .map_err(|e| Box::new(DiagDoc::error(E_UNIT_MISMATCH, span, e.to_string())))?;
    }
    Ok(QuantityType::unitless(numeric))
}

fn check_log_unary(
    env: &UnitCheckEnv,
    op: &UnaryUnitOp,
    arg: &QuantityType,
    u: &Unit,
    interner: &Interner,
    span: Span,
) -> Result<QuantityType, Box<DiagDoc>> {
    let lop = match op {
        UnaryUnitOp::Neg => LogUnitOp::Neg,
        UnaryUnitOp::Abs => LogUnitOp::Abs,
        UnaryUnitOp::Round => LogUnitOp::RoundOrCast,
        UnaryUnitOp::Sqrt => LogUnitOp::Sqrt,
        UnaryUnitOp::Exp => LogUnitOp::InverseExp(LogBase::Natural),
        UnaryUnitOp::Log(_) => LogUnitOp::NestedLog,
        _ => LogUnitOp::Pow,
    };
    let res = check_log_op(&lop, u, None).map_err(|e| {
        Box::new(affine_error_to_diag(
            E_UNIT_MISMATCH,
            env,
            e,
            interner,
            span,
        ))
    })?;
    let assumed = if matches!(op, UnaryUnitOp::Neg) {
        propagate_assumed_flag(
            AssumedFlagOp::NegOrAbs,
            arg.unit.as_ref().map(|g| g.assumed),
            None,
        )
    } else {
        false
    };
    Ok(make_derived_qty(arg.numeric, res, assumed))
}

fn check_linear_unary(
    env: &UnitCheckEnv,
    op: &UnaryUnitOp,
    arg: &QuantityType,
    u: &Unit,
    interner: &Interner,
    span: Span,
) -> Result<QuantityType, Box<DiagDoc>> {
    let uop = match op {
        UnaryUnitOp::Neg | UnaryUnitOp::Abs => UnitOp::Neg,
        UnaryUnitOp::Round | UnaryUnitOp::NumericCast(_) => UnitOp::RoundOrCast,
        UnaryUnitOp::Sqrt => UnitOp::Sqrt,
        UnaryUnitOp::Trig => UnitOp::Trig,
        UnaryUnitOp::InvTrig => UnitOp::InvTrig,
        UnaryUnitOp::Exp => UnitOp::Exp,
        UnaryUnitOp::Hyperbolic => UnitOp::Hyperbolic,
        UnaryUnitOp::Log(b) => UnitOp::Log(*b),
        UnaryUnitOp::SumReduce => UnitOp::SumReduce,
        UnaryUnitOp::ProdReduce { const_len } => UnitOp::ProdReduce {
            const_len: const_len.clone(),
        },
        UnaryUnitOp::Bitwise => UnitOp::Bitwise,
    };
    let out = check_unit_op(&uop, &[u], env.registry().op_context()).map_err(|err| {
        Box::new(enrich_unary_linear_err(
            env,
            op,
            u,
            err.to_string(),
            interner,
            span,
        ))
    })?;
    let flag_op = match op {
        UnaryUnitOp::Neg | UnaryUnitOp::Abs => AssumedFlagOp::NegOrAbs,
        _ => AssumedFlagOp::Other,
    };
    let assumed = propagate_assumed_flag(flag_op, arg.unit.as_ref().map(|g| g.assumed), None);
    Ok(make_derived_qty(arg.numeric, out, assumed))
}

fn enrich_unary_linear_err(
    env: &UnitCheckEnv,
    op: &UnaryUnitOp,
    u: &Unit,
    reason: String,
    interner: &Interner,
    span: Span,
) -> DiagDoc {
    let u_diag = env.format_unit_diag(u, interner);
    let mut doc = DiagDoc::error(
        E_UNIT_MISMATCH,
        span,
        format!("{reason} (operand: `{u_diag}`)"),
    );
    if matches!(op, UnaryUnitOp::Trig) && u.kind.is_none() {
        let base_exp = env.registry().expand_vec_to_base(&u.vec);
        if let Some(rad_ax) = env.registry().op_context().rad_axis
            && base_exp.base_vec.as_single_axis() == Some((rad_ax, &Rat::one()))
        {
            doc = doc.with_repair(
                RepairOption::single(
                    span,
                    "x.to(\"rad\")",
                    "convert angle to `rad` via `.to(\"rad\")`",
                )
                .with_safety(RepairSafety::BehaviorPreserving),
            );
        }
    }
    if u.kind.is_some()
        && matches!(
            op,
            UnaryUnitOp::Trig | UnaryUnitOp::Exp | UnaryUnitOp::Hyperbolic | UnaryUnitOp::Log(_)
        )
    {
        doc = doc.with_repair(
            RepairOption::single(span, "x.to(\"1\")", "drop unit kind via `.to(\"1\")`")
                .with_safety(RepairSafety::BehaviorPreserving),
        );
    }
    doc
}

/// Checks a ternary physical-unit operator (`fma(a, b, c)` or `clamp(x, lo, hi)`).
pub fn check_ternary_op(
    env: &UnitCheckEnv,
    op: TernaryUnitOp,
    a: &QuantityType,
    b: &QuantityType,
    c: &QuantityType,
    interner: &Interner,
    span: Span,
) -> Result<QuantityType, Box<DiagDoc>> {
    match op {
        TernaryUnitOp::Fma => {
            let prod =
                check_binary_op(env, BinaryUnitOp::Mul, a, b, interner, span)?.drop_assumed();
            Ok(check_binary_op(env, BinaryUnitOp::Add, &prod, c, interner, span)?.drop_assumed())
        }
        TernaryUnitOp::Clamp => {
            let ab = check_binary_op(env, BinaryUnitOp::MinMax, a, b, interner, span)?;
            check_binary_op(env, BinaryUnitOp::MinMax, &ab, c, interner, span)
        }
    }
}

/// Checks range bounds (`low..<high` / `low..=high`, e.g. `0..<s::u8::len`),
/// adopting a unitless bound when the other carries `assumedUnits(u)` and
/// preserving the 1-bit `assumed` flag (`§4.6`).
pub fn check_range_bounds(
    env: &UnitCheckEnv,
    low: &QuantityType,
    high: &QuantityType,
    interner: &Interner,
    span: Span,
) -> Result<QuantityType, Box<DiagDoc>> {
    check_binary_op(env, BinaryUnitOp::MinMax, low, high, interner, span)
}

/// Checks a `len` domain refinement bound (`Utf8String[len 1..=80]`, `§4.6`):
/// adopts a unitless bound into `len_qty`'s assumed unit (`codepoint`/`B`/`char16`)
/// and enforces strict unit equality when the bound explicitly carries a unit.
pub fn check_len_refinement(
    env: &UnitCheckEnv,
    len_qty: &QuantityType,
    bound_qty: &QuantityType,
    interner: &Interner,
    span: Span,
) -> Result<QuantityType, Box<DiagDoc>> {
    check_binary_op(
        env,
        BinaryUnitOp::MinMax,
        len_qty,
        bound_qty,
        interner,
        span,
    )
}

pub(crate) fn const_val_as_rat(val: Option<&ConstNumericVal>) -> Option<Rat> {
    match val? {
        ConstNumericVal::Int(n) => Some(Rat::from_int(n.clone())),
        ConstNumericVal::Rat(r) => Some(r.clone()),
        ConstNumericVal::F64(f) => f64_to_exact_decimal_rat(f.get()),
        ConstNumericVal::F32(f) => f64_to_exact_decimal_rat(f64::from(f.get())),
    }
}

fn f64_to_exact_decimal_rat(v: f64) -> Option<Rat> {
    if !v.is_finite() {
        return None;
    }
    let s = format!("{v}");
    if let Some((whole, frac)) = s.split_once('.') {
        let digits = format!("{whole}{frac}");
        let num: i64 = digits.parse().ok()?;
        let den: i64 = 10_i64.checked_pow(frac.len() as u32)?;
        Rat::new(Int::from(num), Int::from(den)).ok()
    } else {
        let num: i64 = s.parse().ok()?;
        Some(Rat::from_int(Int::from(num)))
    }
}

pub(crate) fn make_derived_qty(numeric: NumericKind, unit: Unit, assumed: bool) -> QuantityType {
    QuantityType {
        numeric,
        unit: Some(GradedUnit { unit, assumed }),
        origin: UnitOrigin::Derived,
        written: None,
        const_val: None,
        int_bounds: None,
    }
}

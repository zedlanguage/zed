//! Normative per-operator physical unit transfer rules (`§4.1`, `§4.8`, `§4.10`–`§4.12`).

use zed_intern::SymId;
use zed_num::{Int, Rat};

use crate::units::{LogBase, Unit, UnitAxisId, UnitError, UnitForm, UnitRegistry};

/// Operations governed by the `§4.1` & `§4.8` linear unit transfer table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UnitOp {
    /// Binary multiplication `a * b`.
    Mul,
    /// Binary exact/float division `a / b`.
    Div,
    /// Binary integer division `a div b`.
    IntDiv,
    /// Exponentiation `x ^ e` (carrying `Some(e)` when `e` is a compile-time `int`/`rat`/decimal literal).
    Pow {
        /// Compile-time constant exponent when statically known.
        const_exp: Option<Rat>,
    },
    /// Square root `sqrt(x)`.
    Sqrt,
    /// Addition `a + b`.
    Add,
    /// Subtraction `a - b`.
    Sub,
    /// `min(a, b)`, `max(a, b)`, `mod`, `floatMod`, `gcd`, `hypot`, `clamp`.
    MinMax,
    /// Fused multiply-add `fma(a, b, c)` (same rule as `a * b + c`).
    Fma,
    /// Equality and ordering comparisons (`==`, `!=`, `<`, `<=`, `>`, `>=`) -> unitless `bool`.
    Cmp,
    /// Unary negation `-x` or absolute value `abs(x)`.
    Neg,
    /// Rounding (`floor`, `ceil`, `round`, `trunc`, `awayFromZero`) or numeric cast `T(x)`.
    RoundOrCast,
    /// Bit shift `shl(x, k)` / `shr(x, k)`.
    Shift,
    /// Bitwise operators (`bitAnd`, `bitOr`, `bitXor`, `popcount`, ...).
    Bitwise,
    /// Forward trigonometric functions `sin`, `cos`, `tan`.
    Trig,
    /// Inverse trigonometric functions `asin`, `acos`, `atan`.
    InvTrig,
    /// Two-argument arctangent `atan2(y, x)`.
    Atan2,
    /// Exponential `exp(x)` (maps `1 -> 1` and `log(u) -> u`).
    Exp,
    /// Hyperbolic / transcendental functions `sinh`, `cosh`, `tanh`, `log1p`, `expm1`.
    Hyperbolic,
    /// Logarithms `log`, `log2`, `log10`.
    Log(LogBase),
    /// Additive reduction `>< (+)` over elements of uniform unit `u`.
    SumReduce,
    /// Multiplicative reduction `>< (*)` with optional compile-time constant length `k`.
    ProdReduce {
        /// Compile-time constant length `k` if statically known.
        const_len: Option<Int>,
    },
}

/// Ambient axis and kind identifiers needed by `§4.1` and `§4.8` transfer rules.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UnitOpContext {
    /// Coordinate axis of `rad` (`#base`), if declared.
    pub rad_axis: Option<UnitAxisId>,
    /// Interned symbol of `#ratio`, if declared.
    pub ratio_kind: Option<SymId>,
}

impl UnitOpContext {
    /// Empty context (no `rad` axis or `#ratio` kind).
    #[must_use]
    pub const fn empty() -> Self {
        Self {
            rad_axis: None,
            ratio_kind: None,
        }
    }
}

/// Checks one `§4.1` / `§4.8` operator application on resolved operand units
/// and returns the resulting [`Unit`] (dimensionless `1` for `Cmp` / `bool`).
///
/// For cross-unit exact comparisons (`§4.11`, e.g. `km == m` or `bit < B`),
/// prefer [`check_unit_cmp`] which inspects full base expansions in [`UnitRegistry`].
pub fn check_unit_op(op: &UnitOp, args: &[&Unit], ctx: UnitOpContext) -> Result<Unit, UnitError> {
    match op {
        UnitOp::Mul => check_mul_div("mul", args, false, ctx),
        UnitOp::Div => check_mul_div("div", args, true, ctx),
        UnitOp::IntDiv => check_mul_div("intDiv", args, true, ctx),
        UnitOp::Pow { const_exp } => check_pow(args, const_exp.as_ref()),
        UnitOp::Sqrt => check_sqrt(args),
        UnitOp::Add => check_same_linear("add", args),
        UnitOp::Sub => check_same_linear("sub", args),
        UnitOp::MinMax => check_same_linear("minMax", args),
        UnitOp::Fma => check_fma(args, ctx),
        UnitOp::Cmp => {
            let _ = check_same_linear("cmp", args)?;
            Ok(Unit::one())
        }
        UnitOp::Neg => check_unary_linear("neg", args),
        UnitOp::RoundOrCast => check_round_or_cast(args),
        UnitOp::Shift => check_shift(args),
        UnitOp::Bitwise => check_bitwise(args),
        UnitOp::Trig => check_trig(args, ctx),
        UnitOp::InvTrig => check_inv_trig(args, ctx),
        UnitOp::Atan2 => check_atan2(args, ctx),
        UnitOp::Exp => check_exp(args),
        UnitOp::Hyperbolic => check_hyperbolic(args),
        UnitOp::Log(base) => check_log(*base, args),
        UnitOp::SumReduce => check_unary_linear("sumReduce", args),
        UnitOp::ProdReduce { const_len } => check_prod_reduce(args, const_len.as_ref(), ctx),
    }
}

/// Checks `==`, `!=`, `<`, `<=`, `>`, `>=` across two operands (`§4.1`, `§4.11`),
/// allowing exact rational cross-unit comparisons (`km == m`, `bit < B`) while
/// rejecting irrational ratios (`deg` vs `rad`, `pc` vs `m`), mismatched kinds
/// (`J` vs `N m #torque`, `Gy` vs `Sv`), and point-vs-non-point comparisons (`°C` vs `K`).
pub fn check_unit_cmp(lhs: &Unit, rhs: &Unit, registry: &UnitRegistry) -> Result<Unit, UnitError> {
    if lhs.kind != rhs.kind {
        return Err(op_err("cmp", "cannot compare units with differing kinds"));
    }
    match (&lhs.form, &rhs.form) {
        (UnitForm::Linear, UnitForm::Linear) => {
            let l_exp = registry.expand_vec_to_base(&lhs.vec);
            let r_exp = registry.expand_vec_to_base(&rhs.vec);
            if l_exp.base_vec != r_exp.base_vec {
                return Err(op_err("cmp", "incompatible physical dimensions"));
            }
            if !l_exp.has_rational_ratio_to(&r_exp) {
                return Err(op_err(
                    "cmp",
                    "cross-unit comparison requires an exact rational ratio (use explicit `.to(...)`)",
                ));
            }
            Ok(Unit::one())
        }
        (UnitForm::Point { axis: la, .. }, UnitForm::Point { axis: ra, .. }) => {
            let l_def = registry.resolved_by_axis(*la);
            let r_def = registry.resolved_by_axis(*ra);
            match (l_def, r_def) {
                (Some(ld), Some(rd))
                    if ld.base_expansion.base_vec == rd.base_expansion.base_vec
                        && ld.base_expansion.has_rational_ratio_to(&rd.base_expansion) =>
                {
                    Ok(Unit::one())
                }
                _ => Err(op_err(
                    "cmp",
                    "point units must share a rationally related underlying linear unit",
                )),
            }
        }
        (UnitForm::Log { base: lb }, UnitForm::Log { base: rb }) => {
            if lb == rb && lhs.vec == rhs.vec {
                Ok(Unit::one())
            } else {
                Err(op_err(
                    "cmp",
                    "logarithmic comparisons require identical log base and inner unit",
                ))
            }
        }
        _ => Err(op_err(
            "cmp",
            "cannot compare point, logarithmic, and linear units directly",
        )),
    }
}

fn op_err(op: &'static str, reason: impl Into<String>) -> UnitError {
    UnitError::InvalidOp {
        op,
        reason: reason.into(),
    }
}

fn require_arity<'a>(
    op: &'static str,
    args: &'a [&'a Unit],
    expected: usize,
) -> Result<&'a [&'a Unit], UnitError> {
    if args.len() != expected {
        return Err(op_err(
            op,
            format!("expected {expected} operand(s), got {}", args.len()),
        ));
    }
    Ok(args)
}

fn require_linear<'a>(op: &'static str, u: &'a Unit) -> Result<&'a Unit, UnitError> {
    if !u.is_linear() {
        return Err(op_err(op, "requires linear (non-point, non-log) units"));
    }
    Ok(u)
}

fn is_dimensionless_ratio(u: &Unit, ctx: UnitOpContext) -> bool {
    u.is_linear() && u.vec.is_one() && ctx.ratio_kind.is_some() && u.kind == ctx.ratio_kind
}

fn combine_mul_div_kind(a: &Unit, b: &Unit, ctx: UnitOpContext) -> Option<SymId> {
    if a.is_dimensionless_unkinded() {
        b.kind
    } else if b.is_dimensionless_unkinded() {
        a.kind
    } else if is_dimensionless_ratio(a, ctx) {
        b.kind
    } else if is_dimensionless_ratio(b, ctx) {
        a.kind
    } else {
        None
    }
}

fn check_mul_div(
    op: &'static str,
    args: &[&Unit],
    is_div: bool,
    ctx: UnitOpContext,
) -> Result<Unit, UnitError> {
    let args = require_arity(op, args, 2)?;
    let a = require_linear(op, args[0])?;
    let b = require_linear(op, args[1])?;
    let vec = if is_div {
        a.vec.div(&b.vec)
    } else {
        a.vec.mul(&b.vec)
    };
    let kind = combine_mul_div_kind(a, b, ctx);
    Ok(Unit::linear(vec, kind))
}

fn check_pow(args: &[&Unit], const_exp: Option<&Rat>) -> Result<Unit, UnitError> {
    let args = require_arity("pow", args, 2)?;
    let base = require_linear("pow", args[0])?;
    let exp_u = require_linear("pow", args[1])?;
    if !exp_u.is_dimensionless_unkinded() {
        return Err(op_err(
            "pow",
            "exponent must be dimensionless `1` (no kind)",
        ));
    }
    match const_exp {
        Some(e) => Ok(Unit::linear(base.vec.pow(e), None)),
        None => {
            if !base.is_dimensionless_unkinded() {
                return Err(op_err(
                    "pow",
                    "runtime exponent requires base operand in `1` (no kind)",
                ));
            }
            Ok(Unit::one())
        }
    }
}

fn check_sqrt(args: &[&Unit]) -> Result<Unit, UnitError> {
    let args = require_arity("sqrt", args, 1)?;
    let u = require_linear("sqrt", args[0])?;
    Ok(Unit::linear(u.vec.sqrt(), None))
}

fn check_same_linear(op: &'static str, args: &[&Unit]) -> Result<Unit, UnitError> {
    if args.is_empty() {
        return Err(op_err(op, "expected at least 1 operand"));
    }
    let first = require_linear(op, args[0])?;
    for &u in &args[1..] {
        let cur = require_linear(op, u)?;
        if cur.vec != first.vec || cur.kind != first.kind {
            return Err(op_err(
                op,
                "operands must share identical unit vectors and kinds",
            ));
        }
    }
    Ok(first.clone())
}

fn check_fma(args: &[&Unit], ctx: UnitOpContext) -> Result<Unit, UnitError> {
    let args = require_arity("fma", args, 3)?;
    let prod = check_mul_div("fma", &[args[0], args[1]], false, ctx)?;
    check_same_linear("fma", &[&prod, args[2]])
}

fn check_unary_linear(op: &'static str, args: &[&Unit]) -> Result<Unit, UnitError> {
    let args = require_arity(op, args, 1)?;
    Ok(require_linear(op, args[0])?.clone())
}

fn check_round_or_cast(args: &[&Unit]) -> Result<Unit, UnitError> {
    let args = require_arity("roundOrCast", args, 1)?;
    if args[0].is_point() {
        return Err(op_err(
            "roundOrCast",
            "point units cannot be rounded or cast as linear magnitudes",
        ));
    }
    Ok(args[0].clone())
}

fn check_shift(args: &[&Unit]) -> Result<Unit, UnitError> {
    let args = require_arity("shift", args, 2)?;
    let x = require_linear("shift", args[0])?;
    if !args[1].is_dimensionless_unkinded() {
        return Err(op_err("shift", "shift count must be in `1` (no kind)"));
    }
    Ok(x.clone())
}

fn check_bitwise(args: &[&Unit]) -> Result<Unit, UnitError> {
    if args.is_empty() {
        return Err(op_err("bitwise", "expected at least 1 operand"));
    }
    for &u in args {
        if !u.is_dimensionless_unkinded() {
            return Err(op_err("bitwise", "all operands must be in `1` (no kind)"));
        }
    }
    Ok(Unit::one())
}

fn check_trig(args: &[&Unit], ctx: UnitOpContext) -> Result<Unit, UnitError> {
    let args = require_arity("trig", args, 1)?;
    let u = require_linear("trig", args[0])?;
    if u.kind.is_some() {
        return Err(op_err(
            "trig",
            "trigonometric functions reject kinded units",
        ));
    }
    if u.vec.is_one() {
        return Ok(Unit::one());
    }
    if let Some(rad) = ctx.rad_axis
        && u.vec.as_single_axis() == Some((rad, &Rat::one()))
    {
        return Ok(Unit::one());
    }
    Err(op_err(
        "trig",
        "trigonometric operand must be dimensionless `1` or `rad` (no kind)",
    ))
}

fn check_inv_trig(args: &[&Unit], ctx: UnitOpContext) -> Result<Unit, UnitError> {
    let args = require_arity("invTrig", args, 1)?;
    if !args[0].is_dimensionless_unkinded() {
        return Err(op_err(
            "invTrig",
            "inverse trigonometric operand must be `1` (no kind)",
        ));
    }
    let rad = ctx
        .rad_axis
        .ok_or_else(|| op_err("invTrig", "`rad` axis is not declared in unit context"))?;
    Ok(Unit::axis(rad, None))
}

fn check_atan2(args: &[&Unit], ctx: UnitOpContext) -> Result<Unit, UnitError> {
    let args = require_arity("atan2", args, 2)?;
    let _ = check_same_linear("atan2", args)?;
    let rad = ctx
        .rad_axis
        .ok_or_else(|| op_err("atan2", "`rad` axis is not declared in unit context"))?;
    Ok(Unit::axis(rad, None))
}

fn check_exp(args: &[&Unit]) -> Result<Unit, UnitError> {
    let args = require_arity("exp", args, 1)?;
    let u = args[0];
    if u.is_dimensionless_unkinded() {
        return Ok(Unit::one());
    }
    if matches!(
        u.form,
        UnitForm::Log {
            base: LogBase::Natural
        }
    ) && u.kind.is_none()
    {
        return Ok(Unit::linear(u.vec.clone(), None));
    }
    Err(op_err("exp", "operand must be `1` (no kind) or `log(u)`"))
}

fn check_hyperbolic(args: &[&Unit]) -> Result<Unit, UnitError> {
    let args = require_arity("hyperbolic", args, 1)?;
    if !args[0].is_dimensionless_unkinded() {
        return Err(op_err("hyperbolic", "operand must be `1` (no kind)"));
    }
    Ok(Unit::one())
}

fn check_log(base: LogBase, args: &[&Unit]) -> Result<Unit, UnitError> {
    let args = require_arity("log", args, 1)?;
    let u = require_linear("log", args[0])?;
    if u.kind.is_some() {
        return Err(op_err("log", "logarithm rejects non-empty kinds"));
    }
    Ok(Unit::log(base, u.vec.clone()))
}

fn check_prod_reduce(
    args: &[&Unit],
    const_len: Option<&Int>,
    ctx: UnitOpContext,
) -> Result<Unit, UnitError> {
    let args = require_arity("prodReduce", args, 1)?;
    let u = require_linear("prodReduce", args[0])?;
    match const_len {
        Some(k) => {
            if k.is_negative() {
                return Err(UnitError::InvalidReduceLen { len: k.clone() });
            }
            if k.is_zero() {
                return Ok(Unit::one());
            }
            if *k == Int::one() {
                return Ok(u.clone());
            }
            let kind = if is_dimensionless_ratio(u, ctx) {
                u.kind
            } else {
                None
            };
            Ok(Unit::linear(u.vec.pow(&Rat::from_int(k.clone())), kind))
        }
        None => {
            if !u.is_dimensionless_unkinded() {
                return Err(op_err(
                    "prodReduce",
                    "product reduction over dynamic length requires unit `1` (no kind)",
                ));
            }
            Ok(Unit::one())
        }
    }
}

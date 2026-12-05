//! Logarithmic unit algebra (`§4.12`, all six normative rules).

use zed_num::Rat;

use crate::units::{LogBase, Unit, UnitForm};
use crate::units_affine::cmp::log_fn_name;
use crate::units_affine::{CmpKind, UnitsAffineError};

/// Operations governed by the six normative logarithmic unit rules (`§4.12`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LogUnitOp {
    /// `log_b(u) + log_b(w) -> log_b(u w)` or `log_b(u) + 1 -> log_b(u)`.
    Add,
    /// `log_b(u) - log_b(w) -> log_b(u / w)`, `log_b(u) - 1 -> log_b(u)`, `1 - log_b(u) -> log_b(1/u)`.
    Sub,
    /// Unary `-log_b(u) -> log_b(1/u)`.
    Neg,
    /// Multiplication by scalar `k`: compile-time `Some(k)` -> `log_b(u^k)`; runtime `None` rejected.
    ScaleMul {
        /// Compile-time scalar literal `k`, if known.
        const_scalar: Option<Rat>,
    },
    /// Division by scalar `k`: compile-time `Some(k != 0)` -> `log_b(u^(1/k))`; runtime `None` rejected.
    ScaleDiv {
        /// Compile-time scalar literal `k`, if known.
        const_scalar: Option<Rat>,
    },
    /// Matching log comparisons (`==`..`>=`).
    Cmp(CmpKind),
    /// Matching log `min` / `max`.
    MinMax,
    /// Rounding (`floor`, `ceil`, `round`, `trunc`) preserving the logarithmic unit.
    RoundOrCast,
    /// Inverse exponential: `exp` (`Natural`), `2.0^y` (`Base2`), `10.0^y` (`Base10`).
    InverseExp(LogBase),
    /// Forbidden product of two log units.
    MulLog,
    /// Forbidden quotient of two log units.
    DivLog,
    /// Forbidden power of a log unit.
    Pow,
    /// Forbidden `abs` on a log unit.
    Abs,
    /// Forbidden `sqrt` on a log unit.
    Sqrt,
    /// Forbidden nested `log(log(u))`.
    NestedLog,
    /// Forbidden instantiation of a unit variable to a logarithmic unit.
    InstantiateVar,
}

/// Checks a logarithmic unit operation against all six normative rules (`§4.12`).
pub fn check_log_op(
    op: &LogUnitOp,
    lhs: &Unit,
    rhs: Option<&Unit>,
) -> Result<Unit, UnitsAffineError> {
    match op {
        LogUnitOp::Add => check_log_add_sub(lhs, require_log_rhs("add", rhs)?, false),
        LogUnitOp::Sub => check_log_add_sub(lhs, require_log_rhs("sub", rhs)?, true),
        LogUnitOp::Neg => match lhs.form {
            UnitForm::Log { base } => Ok(Unit::log(base, lhs.vec.inv())),
            _ => Err(log_err("neg", "expected a logarithmic unit", Vec::new())),
        },
        LogUnitOp::ScaleMul { const_scalar } => check_log_scale(lhs, const_scalar.as_ref(), false),
        LogUnitOp::ScaleDiv { const_scalar } => check_log_scale(lhs, const_scalar.as_ref(), true),
        LogUnitOp::Cmp(_) => {
            let r = require_log_rhs("cmp", rhs)?;
            if lhs.is_log() && lhs == r {
                Ok(Unit::one())
            } else {
                Err(log_err(
                    "cmp",
                    "logarithmic comparison requires matching logarithmic units",
                    vec!["y > log(1.0 with units(...))".to_owned()],
                ))
            }
        }
        LogUnitOp::MinMax => {
            let r = require_log_rhs("minMax", rhs)?;
            if lhs.is_log() && lhs == r {
                Ok(lhs.clone())
            } else {
                Err(log_err(
                    "minMax",
                    "logarithmic min/max requires identical logarithmic units",
                    Vec::new(),
                ))
            }
        }
        LogUnitOp::RoundOrCast => {
            if lhs.is_log() {
                Ok(lhs.clone())
            } else {
                Err(log_err(
                    "roundOrCast",
                    "expected a logarithmic unit",
                    Vec::new(),
                ))
            }
        }
        LogUnitOp::InverseExp(exp_base) => check_log_inverse(lhs, *exp_base),
        LogUnitOp::MulLog
        | LogUnitOp::DivLog
        | LogUnitOp::Pow
        | LogUnitOp::Abs
        | LogUnitOp::Sqrt
        | LogUnitOp::NestedLog
        | LogUnitOp::InstantiateVar => {
            let name = match op {
                LogUnitOp::MulLog => "mul",
                LogUnitOp::DivLog => "div",
                LogUnitOp::Pow => "pow",
                LogUnitOp::Abs => "abs",
                LogUnitOp::Sqrt => "sqrt",
                LogUnitOp::NestedLog => "nestedLog",
                _ => "instantiateVar",
            };
            Err(log_err(
                name,
                "operation is forbidden on logarithmic units",
                Vec::new(),
            ))
        }
    }
}

fn check_log_scale(
    lhs: &Unit,
    const_scalar: Option<&Rat>,
    is_div: bool,
) -> Result<Unit, UnitsAffineError> {
    let op = if is_div { "scaleDiv" } else { "scaleMul" };
    let UnitForm::Log { base } = lhs.form else {
        return Err(log_err(op, "expected a logarithmic unit", Vec::new()));
    };
    let Some(k) = const_scalar else {
        return Err(log_err(
            op,
            "scaling a logarithmic unit by a runtime value is forbidden",
            Vec::new(),
        ));
    };
    let exp = if is_div {
        let Ok(inv) = k.recip() else {
            return Err(log_err(
                op,
                "cannot divide a logarithmic unit by zero",
                Vec::new(),
            ));
        };
        inv
    } else {
        k.clone()
    };
    Ok(Unit::log(base, lhs.vec.pow(&exp)))
}

fn check_log_inverse(lhs: &Unit, exp_base: LogBase) -> Result<Unit, UnitsAffineError> {
    if lhs.is_dimensionless_unkinded() {
        return Ok(Unit::one());
    }
    let UnitForm::Log { base } = lhs.form else {
        return Err(log_err(
            "inverseExp",
            "inverse exponential requires `1` or a matching logarithmic unit",
            Vec::new(),
        ));
    };
    if base == exp_base {
        return Ok(Unit::linear(lhs.vec.clone(), None));
    }
    let matching_expr = match base {
        LogBase::Natural => "exp(y)",
        LogBase::Base2 => "2.0^y",
        LogBase::Base10 => "10.0^y",
    };
    Err(log_err(
        "inverseExp",
        format!("base mismatch: inverse {exp_base:?} cannot invert {base:?} unit"),
        vec![
            matching_expr.to_owned(),
            format!("y.to(\"{}(...)\")", log_fn_name(exp_base)),
        ],
    ))
}

fn check_log_add_sub(lhs: &Unit, rhs: &Unit, is_sub: bool) -> Result<Unit, UnitsAffineError> {
    let op = if is_sub { "sub" } else { "add" };
    match (&lhs.form, &rhs.form) {
        (UnitForm::Log { base: b1 }, UnitForm::Log { base: b2 }) => {
            if b1 != b2 {
                return Err(log_err(
                    op,
                    "cannot combine logarithmic units with differing bases",
                    vec![format!("rhs.to(\"{}(...)\")", log_fn_name(*b1))],
                ));
            }
            let vec = if is_sub {
                lhs.vec.div(&rhs.vec)
            } else {
                lhs.vec.mul(&rhs.vec)
            };
            Ok(Unit::log(*b1, vec))
        }
        (UnitForm::Log { .. }, UnitForm::Linear) if rhs.is_dimensionless_unkinded() => {
            Ok(lhs.clone())
        }
        (UnitForm::Linear, UnitForm::Log { base }) if lhs.is_dimensionless_unkinded() => {
            if is_sub {
                Ok(Unit::log(*base, rhs.vec.inv()))
            } else {
                Ok(rhs.clone())
            }
        }
        _ => Err(log_err(
            op,
            "logarithmic addition/subtraction requires matching log units or dimensionless `1`",
            Vec::new(),
        )),
    }
}

fn require_log_rhs<'a>(
    op: &'static str,
    rhs: Option<&'a Unit>,
) -> Result<&'a Unit, UnitsAffineError> {
    rhs.ok_or_else(|| log_err(op, "missing right-hand operand", Vec::new()))
}

fn log_err(op: &'static str, reason: impl Into<String>, repairs: Vec<String>) -> UnitsAffineError {
    UnitsAffineError::LogUnitError {
        op,
        reason: reason.into(),
        repairs,
    }
}

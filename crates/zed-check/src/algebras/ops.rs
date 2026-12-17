//! Division-algebra binary/unary operator and whole-algebra physical-unit
//! grading checks (`design/04-05 §8.1`).

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, RepairOption};
use zed_domains::units::Unit;
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::Span;

use crate::unit_check::UnitCheckEnv;

use super::laws::embed_same_carrier;
use super::model::{AlgebraBinOp, AlgebraType, AlgebraUnaryOp, DivisionAlgebraKind, ScalarCarrier};
use super::{E_ALG_INVALID_OP, E_ALG_NONCOMMUTATIVE_DIV, E_ALG_UNIT_MISMATCH};

/// Verifies whole-algebra physical unit grading across real and imaginary
/// components (`complex(f64) with units("V")`).
///
/// Rejects differing units between real and imaginary components because
/// `re^2 - im^2` requires `u^2 = w^2 => u = w` in `Q^n`, rejects non-linear
/// (point/log) units, and validates exact imaginary component counts (`0`/`1`/`3`/`7`).
pub fn check_component_units(
    kind: DivisionAlgebraKind,
    carrier: ScalarCarrier,
    re_unit: Option<&Unit>,
    im_units: &[Option<&Unit>],
    env: &UnitCheckEnv,
    interner: &Interner,
    span: Span,
) -> Result<AlgebraType, Box<DiagDoc>> {
    let expected_im = usize::from(kind.imag_dim());
    if im_units.len() != expected_im {
        return Err(Box::new(DiagDoc::error(
            E_ALG_INVALID_OP,
            span,
            format!(
                "`{}` constructor requires {expected_im} imaginary component(s), found {}",
                kind.display_name(),
                im_units.len(),
            ),
        )));
    }
    let canon_re = normalize_algebra_unit(re_unit, env, interner, span)?;
    for (idx, &im_u) in im_units.iter().enumerate() {
        let canon_im = normalize_algebra_unit(im_u, env, interner, span)?;
        if canon_im != canon_re {
            let re_s = fmt_opt_unit(canon_re.as_ref(), env, interner);
            let im_s = fmt_opt_unit(canon_im.as_ref(), env, interner);
            return Err(Box::new(
                DiagDoc::error(
                    E_ALG_UNIT_MISMATCH,
                    span,
                    format!(
                        "`{}` real and imaginary component #{idx} carry differing units: `{re_s}` vs \
                            `{im_s}`",
                        kind.display_name(),
                    ),
                )
                .with_note("all components of a normed division algebra must share one unit (`re^2 - \
                    im^2` requires `u^2 = w^2 => u = w` in `Q^n`)"),
            ));
        }
    }
    Ok(AlgebraType {
        kind,
        carrier,
        unit: canon_re,
    })
}

/// Checks a binary operation (`+`, `-`, `*`, `/`, `^ n`) on division algebras,
/// enforcing same-carrier upward embedding, static rejection of `/` on `quat`/`oct`,
/// and exact unit propagation.
pub fn check_algebra_binary(
    op: AlgebraBinOp,
    lhs: &AlgebraType,
    rhs: &AlgebraType,
    env: &UnitCheckEnv,
    interner: &Interner,
    span: Span,
) -> Result<AlgebraType, Box<DiagDoc>> {
    let lu = normalize_algebra_unit(lhs.unit.as_ref(), env, interner, span)?;
    let ru = normalize_algebra_unit(rhs.unit.as_ref(), env, interner, span)?;
    match op {
        AlgebraBinOp::PowInt(exp) => check_pow_int(
            lhs,
            rhs,
            (lu.as_ref(), ru.as_ref()),
            env,
            interner,
            exp,
            span,
        ),
        AlgebraBinOp::Div => check_div_op(lhs, rhs, lu.as_ref(), ru.as_ref(), span),
        AlgebraBinOp::Add | AlgebraBinOp::Sub => {
            let (kind, carrier) = embed_same_carrier(lhs, rhs, span)?;
            if lu != ru {
                let op_sym = if matches!(op, AlgebraBinOp::Add) {
                    "+"
                } else {
                    "-"
                };
                return Err(unit_mismatch_diag(
                    op_sym,
                    lu.as_ref(),
                    ru.as_ref(),
                    env,
                    interner,
                    span,
                ));
            }
            Ok(AlgebraType {
                kind,
                carrier,
                unit: lu,
            })
        }
        AlgebraBinOp::Mul => {
            let (kind, carrier) = embed_same_carrier(lhs, rhs, span)?;
            Ok(AlgebraType {
                kind,
                carrier,
                unit: mul_opt_units(lu.as_ref(), ru.as_ref()),
            })
        }
    }
}

fn check_div_op(
    lhs: &AlgebraType,
    rhs: &AlgebraType,
    lu: Option<&Unit>,
    ru: Option<&Unit>,
    span: Span,
) -> Result<AlgebraType, Box<DiagDoc>> {
    let (kind, carrier) = embed_same_carrier(lhs, rhs, span)?;
    if matches!(kind, DivisionAlgebraKind::Quat | DivisionAlgebraKind::Oct) {
        return Err(Box::new(
            DiagDoc::error(
                E_ALG_NONCOMMUTATIVE_DIV,
                span,
                format!(
                    "`/` is undefined on non-commutative `{}` ({})",
                    kind.display_name(),
                    carrier.display_name(),
                ),
            )
            .with_note(
                "left and right quotients differ (`a * inv(b) != inv(b) * a`); write \
                multiplication by `inv(b)` explicitly",
            )
            .with_repair(RepairOption::single(
                span,
                "a * inv(b)",
                "use right quotient `a * inv(b)`",
            ))
            .with_repair(RepairOption::single(
                span,
                "inv(b) * a",
                "use left quotient `inv(b) * a`",
            )),
        ));
    }
    if !carrier.supports_exact_div() {
        return Err(Box::new(
            DiagDoc::error(
                E_ALG_INVALID_OP,
                span,
                "operator `/` is not defined on integer carrier `int`",
            )
            .with_note("use `div` for flooring integer division, or convert to `rat` / `f64`")
            .with_repair(RepairOption::single(
                span,
                "rat(a) / rat(b)",
                "convert operands to `rat`",
            )),
        ));
    }
    Ok(AlgebraType {
        kind,
        carrier,
        unit: div_opt_units(lu, ru),
    })
}

fn check_pow_int(
    lhs: &AlgebraType,
    rhs: &AlgebraType,
    (lu, ru): (Option<&Unit>, Option<&Unit>),
    env: &UnitCheckEnv,
    interner: &Interner,
    exp: i64,
    span: Span,
) -> Result<AlgebraType, Box<DiagDoc>> {
    if rhs.kind != DivisionAlgebraKind::Real || rhs.carrier != ScalarCarrier::Int {
        return Err(Box::new(DiagDoc::error(
            E_ALG_INVALID_OP,
            span,
            format!(
                "integer power exponent must be scalar `int`, found `{}` ({})",
                rhs.kind.display_name(),
                rhs.carrier.display_name(),
            ),
        )));
    }
    if ru.is_some() {
        return Err(Box::new(DiagDoc::error(
            E_ALG_UNIT_MISMATCH,
            span,
            format!(
                "power exponent must be dimensionless `1`, found `{}`",
                fmt_opt_unit(ru, env, interner),
            ),
        )));
    }
    if exp < 0 && !lhs.carrier.supports_exact_div() {
        return Err(Box::new(DiagDoc::error(
            E_ALG_INVALID_OP,
            span,
            format!("negative integer exponent `{exp}` requires `rat` or float carrier, not `int`"),
        )));
    }
    let unit = if exp == 1 {
        lu.cloned()
    } else {
        lu.and_then(|u| {
            let powered = u.vec.pow(&Rat::from_int(Int::from(exp)));
            if powered.is_one() {
                None
            } else {
                Some(Unit::linear(powered, None))
            }
        })
    };
    Ok(AlgebraType {
        kind: lhs.kind,
        carrier: lhs.carrier,
        unit,
    })
}

/// Checks a unary operation (`-`, `conj`, `re`, `im`, `abs`, `normSq`, `inv`)
/// on a division algebra, propagating exact whole-algebra physical units.
pub fn check_algebra_unary(
    op: AlgebraUnaryOp,
    arg: &AlgebraType,
    env: &UnitCheckEnv,
    interner: &Interner,
    span: Span,
) -> Result<AlgebraType, Box<DiagDoc>> {
    let u = normalize_algebra_unit(arg.unit.as_ref(), env, interner, span)?;
    match op {
        AlgebraUnaryOp::Neg | AlgebraUnaryOp::Conj => Ok(AlgebraType {
            kind: arg.kind,
            carrier: arg.carrier,
            unit: u,
        }),
        AlgebraUnaryOp::Re | AlgebraUnaryOp::Im => Ok(AlgebraType {
            kind: DivisionAlgebraKind::Real,
            carrier: arg.carrier,
            unit: u,
        }),
        AlgebraUnaryOp::Abs => {
            if !arg.carrier.is_float() && arg.kind != DivisionAlgebraKind::Real {
                return Err(Box::new(
                    DiagDoc::error(
                        E_ALG_INVALID_OP,
                        span,
                        format!(
                            "`abs` on `{}` requires a float carrier, found `{}`",
                            arg.kind.display_name(),
                            arg.carrier.display_name(),
                        ),
                    )
                    .with_note("use `normSq(x)` for exact `int`/`rat` squared norm"),
                ));
            }
            Ok(AlgebraType {
                kind: DivisionAlgebraKind::Real,
                carrier: arg.carrier,
                unit: u,
            })
        }
        AlgebraUnaryOp::NormSq => Ok(AlgebraType {
            kind: DivisionAlgebraKind::Real,
            carrier: arg.carrier,
            unit: u.and_then(|unit| {
                let v = unit.vec.pow(&Rat::from_int(Int::from(2)));
                (!v.is_one()).then(|| Unit::linear(v, None))
            }),
        }),
        AlgebraUnaryOp::Inv => check_inv_unary(arg, u, span),
    }
}

fn check_inv_unary(
    arg: &AlgebraType,
    u: Option<Unit>,
    span: Span,
) -> Result<AlgebraType, Box<DiagDoc>> {
    if !arg.carrier.supports_exact_div() {
        return Err(Box::new(
            DiagDoc::error(
                E_ALG_INVALID_OP,
                span,
                format!(
                    "`inv` requires `rat` or float carrier, found `int` on `{}`",
                    arg.kind.display_name(),
                ),
            )
            .with_note("convert the carrier to `rat` or `f64` before inverting"),
        ));
    }
    let inv_u = u.and_then(|unit| {
        let v = unit.vec.inv();
        (!v.is_one()).then(|| Unit::linear(v, None))
    });
    Ok(AlgebraType {
        kind: arg.kind,
        carrier: arg.carrier,
        unit: inv_u,
    })
}

pub(super) fn normalize_algebra_unit(
    unit: Option<&Unit>,
    env: &UnitCheckEnv,
    interner: &Interner,
    span: Span,
) -> Result<Option<Unit>, Box<DiagDoc>> {
    let Some(u) = unit else {
        return Ok(None);
    };
    if !u.is_linear() {
        return Err(Box::new(DiagDoc::error(
            E_ALG_UNIT_MISMATCH,
            span,
            format!(
                "non-linear (point/logarithmic) unit `{}` cannot grade a normed division algebra",
                env.format_unit_diag(u, interner),
            ),
        )));
    }
    Ok((!u.is_dimensionless_unkinded()).then(|| u.clone()))
}

fn mul_opt_units(a: Option<&Unit>, b: Option<&Unit>) -> Option<Unit> {
    match (a, b) {
        (None, None) => None,
        (Some(u), None) | (None, Some(u)) => Some(u.clone()),
        (Some(l), Some(r)) => {
            let v = l.vec.mul(&r.vec);
            (!v.is_one()).then(|| Unit::linear(v, None))
        }
    }
}

fn div_opt_units(a: Option<&Unit>, b: Option<&Unit>) -> Option<Unit> {
    match (a, b) {
        (None, None) => None,
        (Some(l), None) => Some(l.clone()),
        (None, Some(r)) => Some(Unit::linear(r.vec.inv(), None)),
        (Some(l), Some(r)) => {
            let v = l.vec.div(&r.vec);
            (!v.is_one()).then(|| Unit::linear(v, None))
        }
    }
}

pub(super) fn fmt_opt_unit(u: Option<&Unit>, env: &UnitCheckEnv, interner: &Interner) -> String {
    match u {
        None => "1".to_owned(),
        Some(unit) => env.format_unit_diag(unit, interner),
    }
}

pub(super) fn unit_mismatch_diag(
    op_name: &str,
    lu: Option<&Unit>,
    ru: Option<&Unit>,
    env: &UnitCheckEnv,
    interner: &Interner,
    span: Span,
) -> Box<DiagDoc> {
    Box::new(DiagDoc::error(
        E_ALG_UNIT_MISMATCH,
        span,
        format!(
            "unit mismatch in `{op_name}`: `{}` vs `{}`",
            fmt_opt_unit(lu, env, interner),
            fmt_opt_unit(ru, env, interner),
        ),
    ))
}

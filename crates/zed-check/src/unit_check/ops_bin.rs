//! Binary physical-unit operator transfer checking across linear (`§4.1`, `§4.8`),
//! affine point (`§4.10`), logarithmic (`§4.12`), and `assumedUnits(u)` (`§4.6`).

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, RepairOption, RepairSafety};
use zed_domains::units::{LogBase, Unit, UnitForm, UnitOp, check_unit_op};
use zed_domains::units_affine::{
    AffinePointOp, LogUnitOp, NumericKind, PointOpOutcome, check_log_op, check_point_op,
};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::Span;

use super::convert::affine_error_to_diag;
use super::model::{AssumedFlagOp, QuantityType, UnitOrigin, propagate_assumed_flag};
use super::ops::{BinaryUnitOp, const_val_as_rat, make_derived_qty};
use super::{E_UNIT_LOSSY_INT_SCALE, E_UNIT_MISMATCH, UnitCheckEnv};

/// Checked binary physical-unit operation carrying the resulting [`QuantityType`]
/// plus the exact rational scale factor when an affine point operation requires
/// delta/difference rescaling (`§4.10`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedBinaryOp {
    /// Derived result quantity type.
    pub ty: QuantityType,
    /// Exact rational scale factor for affine point operations (`None` for non-point ops).
    pub point_scale: Option<Rat>,
}

/// Checks one binary physical-unit operator (`§4.1`, `§4.6`, `§4.8`, `§4.10`, `§4.12`).
pub fn check_binary_op(
    env: &UnitCheckEnv,
    op: BinaryUnitOp,
    lhs: &QuantityType,
    rhs: &QuantityType,
    interner: &Interner,
    span: Span,
) -> Result<QuantityType, Box<DiagDoc>> {
    check_binary_op_plan(env, op, lhs, rhs, interner, span).map(|checked| checked.ty)
}

/// Checks one binary physical-unit operator and surfaces any affine point scale factor (`§4.10`).
pub fn check_binary_op_plan(
    env: &UnitCheckEnv,
    op: BinaryUnitOp,
    lhs: &QuantityType,
    rhs: &QuantityType,
    interner: &Interner,
    span: Span,
) -> Result<CheckedBinaryOp, Box<DiagDoc>> {
    if !matches!(op, BinaryUnitOp::Pow | BinaryUnitOp::Shift) && lhs.numeric != rhs.numeric {
        return Err(Box::new(DiagDoc::error(
            E_UNIT_MISMATCH,
            span,
            format!(
                "numeric carrier mismatch: `{}` vs `{}`",
                lhs.numeric.name(),
                rhs.numeric.name()
            ),
        )));
    }
    if lhs.is_unitless() && rhs.is_unitless() {
        let ty = if op == BinaryUnitOp::Atan2 {
            let rad = Unit::axis(env.prelude_ids().radian, None);
            QuantityType::strict(lhs.numeric, rad, UnitOrigin::Derived)
        } else {
            QuantityType::unitless(lhs.numeric)
        };
        return Ok(CheckedBinaryOp {
            ty,
            point_scale: None,
        });
    }
    let (lu, ru, out_assumed) = resolve_binary_operands(op, lhs, rhs);
    if lu.is_point() || ru.is_point() {
        return check_point_binary(env, op, lhs, &lu, &ru, out_assumed, interner, span);
    }
    if lu.is_log() || ru.is_log() {
        let ty = check_log_binary(env, op, lhs, rhs, &lu, &ru, interner, span)?;
        return Ok(CheckedBinaryOp {
            ty,
            point_scale: None,
        });
    }
    let ty = check_linear_binary(env, op, lhs, rhs, &lu, &ru, out_assumed, interner, span)?;
    Ok(CheckedBinaryOp {
        ty,
        point_scale: None,
    })
}

fn resolve_binary_operands(
    op: BinaryUnitOp,
    lhs: &QuantityType,
    rhs: &QuantityType,
) -> (Unit, Unit, bool) {
    let lf = lhs.unit.as_ref().map(|g| g.assumed);
    let rf = rhs.unit.as_ref().map(|g| g.assumed);
    let adopts = matches!(
        op,
        BinaryUnitOp::Add | BinaryUnitOp::Sub | BinaryUnitOp::MinMax
    );
    let (lu, ru) = if adopts {
        match (&lhs.unit, &rhs.unit) {
            (Some(lg), None) if lg.assumed && !lg.unit.is_point() && !lg.unit.is_log() => {
                (lg.unit.clone(), lg.unit.clone())
            }
            (None, Some(rg)) if rg.assumed && !rg.unit.is_point() && !rg.unit.is_log() => {
                (rg.unit.clone(), rg.unit.clone())
            }
            _ => (lhs.effective_unit(), rhs.effective_unit()),
        }
    } else {
        (lhs.effective_unit(), rhs.effective_unit())
    };
    let flag_op = match op {
        BinaryUnitOp::Add | BinaryUnitOp::Sub | BinaryUnitOp::MinMax => {
            AssumedFlagOp::AddSubMinMaxClamp
        }
        BinaryUnitOp::Mul => AssumedFlagOp::Mul,
        BinaryUnitOp::Div | BinaryUnitOp::IntDiv => AssumedFlagOp::Div,
        _ => AssumedFlagOp::Other,
    };
    let out_assumed = propagate_assumed_flag(flag_op, lf, rf);
    (lu, ru, out_assumed)
}

#[expect(
    clippy::too_many_arguments,
    reason = "point binary dispatcher pairs operands, units, assumed flag, interner, and span"
)]
fn check_point_binary(
    env: &UnitCheckEnv,
    op: BinaryUnitOp,
    lhs: &QuantityType,
    lu: &Unit,
    ru: &Unit,
    out_assumed: bool,
    interner: &Interner,
    span: Span,
) -> Result<CheckedBinaryOp, Box<DiagDoc>> {
    let pt_op = match op {
        BinaryUnitOp::Add => AffinePointOp::Add,
        BinaryUnitOp::Sub => AffinePointOp::Sub,
        BinaryUnitOp::MinMax => AffinePointOp::MinMax,
        BinaryUnitOp::Div | BinaryUnitOp::IntDiv => AffinePointOp::Div,
        BinaryUnitOp::Pow => AffinePointOp::Pow,
        _ => AffinePointOp::Mul,
    };
    let outcome = check_point_op(env.registry(), interner, pt_op, lu, Some(ru)).map_err(|e| {
        Box::new(affine_error_to_diag(
            E_UNIT_MISMATCH,
            env,
            e,
            interner,
            span,
        ))
    })?;
    if lhs.numeric == NumericKind::Int && !outcome.scale.is_integer() {
        return Err(Box::new(lossy_int_point_scale_diag(
            env, lu, ru, &outcome, interner, span,
        )));
    }
    let keep_assumed = out_assumed && outcome.result_unit.is_point();
    let ty = make_derived_qty(lhs.numeric, outcome.result_unit, keep_assumed);
    Ok(CheckedBinaryOp {
        ty,
        point_scale: Some(outcome.scale),
    })
}

fn lossy_int_point_scale_diag(
    env: &UnitCheckEnv,
    lu: &Unit,
    ru: &Unit,
    outcome: &PointOpOutcome,
    interner: &Interner,
    span: Span,
) -> DiagDoc {
    let l_diag = env.format_unit_diag(lu, interner);
    let r_diag = env.format_unit_diag(ru, interner);
    let mut doc = DiagDoc::error(
        E_UNIT_LOSSY_INT_SCALE,
        span,
        format!(
            "affine point operation on `int` requires non-integer scale factor `{}` (`{l_diag}` vs \
                `{r_diag}`)",
            outcome.scale
        ),
    )
    .with_note(
        "use `rat` or `f64` for exact/floating rescaling, or convert explicitly to the \
        underlying linear unit",
    )
    .with_repair(
        RepairOption::single(span, "rat(x)", "widen operands to exact `rat`")
            .with_safety(RepairSafety::BehaviorPreserving),
    )
    .with_repair(
        RepairOption::single(span, "f64(x)", "convert operands to `f64`")
            .with_safety(RepairSafety::PrecisionOrOrderRelaxing),
    );
    let pt = if lu.is_point() { lu } else { ru };
    if let UnitForm::Point { axis, .. } = pt.form
        && let Some(res) = env.registry().resolved_by_axis(axis)
    {
        let u = env.format_unit_base(&res.underlying_linear, interner);
        doc = doc.with_repair(
            RepairOption::single(
                span,
                format!("t.to(\"{u}\")"),
                format!("convert point reading explicitly to `{u}`"),
            )
            .with_safety(RepairSafety::BehaviorPreserving),
        );
    }
    doc
}

#[expect(
    clippy::too_many_arguments,
    reason = "log binary dispatcher pairs operands, units, interner, and span"
)]
fn check_log_binary(
    env: &UnitCheckEnv,
    op: BinaryUnitOp,
    lhs: &QuantityType,
    rhs: &QuantityType,
    lu: &Unit,
    ru: &Unit,
    interner: &Interner,
    span: Span,
) -> Result<QuantityType, Box<DiagDoc>> {
    let res = match op {
        BinaryUnitOp::Add => check_log_op(&LogUnitOp::Add, lu, Some(ru)),
        BinaryUnitOp::Sub => check_log_op(&LogUnitOp::Sub, lu, Some(ru)),
        BinaryUnitOp::MinMax => check_log_op(&LogUnitOp::MinMax, lu, Some(ru)),
        BinaryUnitOp::Mul => check_log_mul(lhs, rhs, lu, ru),
        BinaryUnitOp::Div => check_log_div(rhs, lu, ru),
        BinaryUnitOp::Pow => check_log_pow(lhs, lu, ru),
        _ => check_log_op(&LogUnitOp::Pow, if lu.is_log() { lu } else { ru }, None),
    }
    .map_err(|e| {
        Box::new(affine_error_to_diag(
            E_UNIT_MISMATCH,
            env,
            e,
            interner,
            span,
        ))
    })?;
    Ok(make_derived_qty(lhs.numeric, res, false))
}

fn check_log_mul(
    lhs: &QuantityType,
    rhs: &QuantityType,
    lu: &Unit,
    ru: &Unit,
) -> Result<Unit, zed_domains::units_affine::UnitsAffineError> {
    if lu.is_log() && ru.is_dimensionless_unkinded() {
        check_log_op(
            &LogUnitOp::ScaleMul {
                const_scalar: const_val_as_rat(rhs.const_val.as_ref()),
            },
            lu,
            None,
        )
    } else if ru.is_log() && lu.is_dimensionless_unkinded() {
        check_log_op(
            &LogUnitOp::ScaleMul {
                const_scalar: const_val_as_rat(lhs.const_val.as_ref()),
            },
            ru,
            None,
        )
    } else {
        check_log_op(&LogUnitOp::MulLog, lu, Some(ru))
    }
}

fn check_log_div(
    rhs: &QuantityType,
    lu: &Unit,
    ru: &Unit,
) -> Result<Unit, zed_domains::units_affine::UnitsAffineError> {
    if lu.is_log() && ru.is_dimensionless_unkinded() {
        check_log_op(
            &LogUnitOp::ScaleDiv {
                const_scalar: const_val_as_rat(rhs.const_val.as_ref()),
            },
            lu,
            None,
        )
    } else {
        check_log_op(&LogUnitOp::DivLog, lu, Some(ru))
    }
}

fn check_log_pow(
    lhs: &QuantityType,
    lu: &Unit,
    ru: &Unit,
) -> Result<Unit, zed_domains::units_affine::UnitsAffineError> {
    if ru.is_log() && lu.is_dimensionless_unkinded() {
        let base_rat = const_val_as_rat(lhs.const_val.as_ref());
        if base_rat == Some(Rat::from_int(Int::from(2))) {
            return check_log_op(&LogUnitOp::InverseExp(LogBase::Base2), ru, None);
        }
        if base_rat == Some(Rat::from_int(Int::from(10))) {
            return check_log_op(&LogUnitOp::InverseExp(LogBase::Base10), ru, None);
        }
    }
    check_log_op(&LogUnitOp::Pow, if lu.is_log() { lu } else { ru }, None)
}

#[expect(
    clippy::too_many_arguments,
    reason = "linear binary dispatcher formats base+shortest diagnostics and repairs"
)]
fn check_linear_binary(
    env: &UnitCheckEnv,
    op: BinaryUnitOp,
    lhs: &QuantityType,
    rhs: &QuantityType,
    lu: &Unit,
    ru: &Unit,
    out_assumed: bool,
    interner: &Interner,
    span: Span,
) -> Result<QuantityType, Box<DiagDoc>> {
    let uop = match op {
        BinaryUnitOp::Add => UnitOp::Add,
        BinaryUnitOp::Sub => UnitOp::Sub,
        BinaryUnitOp::Mul => UnitOp::Mul,
        BinaryUnitOp::Div => UnitOp::Div,
        BinaryUnitOp::IntDiv => UnitOp::IntDiv,
        BinaryUnitOp::Pow => UnitOp::Pow {
            const_exp: const_val_as_rat(rhs.const_val.as_ref()),
        },
        BinaryUnitOp::MinMax | BinaryUnitOp::ModGcdHypot => UnitOp::MinMax,
        BinaryUnitOp::Shift => UnitOp::Shift,
        BinaryUnitOp::Bitwise => UnitOp::Bitwise,
        BinaryUnitOp::Atan2 => UnitOp::Atan2,
    };
    let res = check_unit_op(&uop, &[lu, ru], env.registry().op_context()).map_err(|err| {
        Box::new(enrich_binary_linear_err(
            env,
            op,
            lu,
            ru,
            err.to_string(),
            interner,
            span,
        ))
    })?;
    Ok(make_derived_qty(lhs.numeric, res, out_assumed))
}

fn enrich_binary_linear_err(
    env: &UnitCheckEnv,
    op: BinaryUnitOp,
    lu: &Unit,
    ru: &Unit,
    reason: String,
    interner: &Interner,
    span: Span,
) -> DiagDoc {
    let l_diag = env.format_unit_diag(lu, interner);
    let r_diag = env.format_unit_diag(ru, interner);
    let mut doc = DiagDoc::error(
        E_UNIT_MISMATCH,
        span,
        format!("{reason}: `{l_diag}` vs `{r_diag}`"),
    );
    if matches!(
        op,
        BinaryUnitOp::Add
            | BinaryUnitOp::Sub
            | BinaryUnitOp::MinMax
            | BinaryUnitOp::ModGcdHypot
            | BinaryUnitOp::Atan2
    ) {
        let l_exp = env.registry().expand_vec_to_base(&lu.vec);
        let r_exp = env.registry().expand_vec_to_base(&ru.vec);
        if l_exp.base_vec == r_exp.base_vec {
            let l_base = env.format_unit_base(lu, interner);
            let r_base = env.format_unit_base(ru, interner);
            doc = doc
                .with_repair(
                    RepairOption::single(
                        span,
                        format!("lhs.to(\"{r_base}\")"),
                        format!("convert left operand to `{r_diag}`"),
                    )
                    .with_safety(RepairSafety::BehaviorPreserving),
                )
                .with_repair(
                    RepairOption::single(
                        span,
                        format!("rhs.to(\"{l_base}\")"),
                        format!("convert right operand to `{l_diag}`"),
                    )
                    .with_safety(RepairSafety::BehaviorPreserving),
                );
        }
    }
    doc
}

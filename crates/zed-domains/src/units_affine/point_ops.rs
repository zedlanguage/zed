//! Affine point unit algebra (`§4.10`, `O(1)` per operation).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Rat;

use crate::units::{Unit, UnitDeclId, UnitForm, UnitRegistry};
use crate::units_affine::cmp::{plan_cross_unit_cmp, point_vs_non_point_cmp_err};
use crate::units_affine::print::print_canonical_base_form;
use crate::units_affine::{CmpKind, NumericKind, UnitsAffineError};

/// Operations checked under the affine point unit rules (`§4.10`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AffinePointOp {
    /// Binary addition `lhs + rhs` (Reading + Difference or Difference + Reading).
    Add,
    /// Binary subtraction `lhs - rhs` (Reading - Reading -> Difference, or Reading - Difference -> Reading).
    Sub,
    /// `min`/`max` over readings in the same point unit.
    MinMax,
    /// Ordering or equality comparison (`==`, `!=`, `<`, `<=`, `>`, `>=`).
    Cmp(CmpKind),
    /// Unary negation `-reading` (always rejected).
    Neg,
    /// Absolute value `abs(reading)` (always rejected).
    Abs,
    /// Multiplication `*` (always rejected).
    Mul,
    /// Division `/` (always rejected).
    Div,
    /// Power `^` (always rejected).
    Pow,
    /// Square root `sqrt` (always rejected).
    Sqrt,
    /// Instantiating a polymorphic unit variable to a point unit inside a product (always rejected).
    InstantiateVarInProduct,
}

/// Outcome of a verified `O(1)` affine point unit operation (`§4.10`).
///
/// `scale` is the exact rational multiplier required by lowering/evaluation:
/// - `reading ± diff` (`Add`, `Sub`): `1 / point_def.factor` (e.g. `9/5` for `°F ± K`),
/// - `reading - reading` (`Sub`): `point_def.factor` (e.g. `5/9` for `°F - °F`),
/// - `MinMax` and `Cmp`: `1`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PointOpOutcome {
    /// Resulting physical unit of the operation.
    pub result_unit: Unit,
    /// Exact rational scale factor (`Rat::one()` for unit-scale points, `MinMax`, and `Cmp`).
    pub scale: Rat,
}

/// Checks an `O(1)` affine point unit operation (`§4.10`) and returns the resulting
/// [`PointOpOutcome`] containing both the resulting [`Unit`] and exact rational `scale`.
pub fn check_point_op(
    registry: &UnitRegistry,
    interner: &Interner,
    op: AffinePointOp,
    lhs: &Unit,
    rhs: Option<&Unit>,
) -> Result<PointOpOutcome, UnitsAffineError> {
    match op {
        AffinePointOp::Add => check_point_add(registry, interner, lhs, require_rhs("add", rhs)?),
        AffinePointOp::Sub => check_point_sub(registry, interner, lhs, require_rhs("sub", rhs)?),
        AffinePointOp::MinMax => {
            let r = require_rhs("minMax", rhs)?;
            if lhs.is_point() && lhs == r {
                Ok(PointOpOutcome {
                    result_unit: lhs.clone(),
                    scale: Rat::one(),
                })
            } else {
                let pt = if lhs.is_point() { lhs } else { r };
                Err(point_err(
                    "minMax",
                    "point-unit min/max requires identical point units",
                    point_to_underlying_repair(registry, interner, pt),
                ))
            }
        }
        AffinePointOp::Cmp(kind) => {
            check_point_cmp(registry, interner, lhs, require_rhs("cmp", rhs)?, kind)
        }
        AffinePointOp::Neg
        | AffinePointOp::Abs
        | AffinePointOp::Mul
        | AffinePointOp::Div
        | AffinePointOp::Pow
        | AffinePointOp::Sqrt
        | AffinePointOp::InstantiateVarInProduct => {
            let pt = if lhs.is_point() {
                lhs
            } else {
                rhs.filter(|r| r.is_point()).unwrap_or(lhs)
            };
            let op_name = match op {
                AffinePointOp::Neg => "neg",
                AffinePointOp::Abs => "abs",
                AffinePointOp::Mul => "mul",
                AffinePointOp::Div => "div",
                AffinePointOp::Pow => "pow",
                AffinePointOp::Sqrt => "sqrt",
                _ => "instantiateVar",
            };
            Err(point_err(
                op_name,
                "linear operation is forbidden on affine point units",
                point_to_underlying_repair(registry, interner, pt),
            ))
        }
    }
}

/// Checks `reading ± difference` (`§4.10.2`), requiring `diff` to match the point
/// unit's exact `underlying_linear` unit (after alias expansion, e.g., `K`, `degK`, `°K`,
/// rejecting scaled names like `mK`). Returns `(reading_unit, delta_scale)` where
/// `delta_scale = 1 / point_def.factor` (so `32 °F + 10 K = 32 + 10 * (9/5) = 50 °F`).
pub fn check_point_shift(
    registry: &UnitRegistry,
    interner: &Interner,
    reading: &Unit,
    diff: &Unit,
) -> Result<(Unit, Rat), UnitsAffineError> {
    let UnitForm::Point { axis, .. } = reading.form else {
        return Err(point_err(
            "shift",
            "expected an affine point reading",
            Vec::new(),
        ));
    };
    let Some(res) = registry.resolved_by_axis(axis) else {
        return Err(point_err(
            "shift",
            "point unit axis is not registered",
            Vec::new(),
        ));
    };
    if *diff != res.underlying_linear {
        let u_str = print_canonical_base_form(&res.underlying_linear, registry, interner);
        return Err(point_err(
            "shift",
            format!(
                "difference must be in exact underlying linear unit `{u_str}` (scaled units do not convert implicitly)"
            ),
            vec![format!("d.to(\"{u_str}\")")],
        ));
    }
    let delta_scale = point_decl_scale(registry, res.decl_id, "shift", true)?;
    Ok((reading.clone(), delta_scale))
}

fn check_point_add(
    registry: &UnitRegistry,
    interner: &Interner,
    lhs: &Unit,
    rhs: &Unit,
) -> Result<PointOpOutcome, UnitsAffineError> {
    if lhs.is_point() && rhs.is_point() {
        return Err(point_err(
            "add",
            "cannot add two affine point readings directly",
            point_to_underlying_repair(registry, interner, lhs),
        ));
    }
    let (result_unit, scale) = if lhs.is_point() {
        check_point_shift(registry, interner, lhs, rhs)?
    } else {
        check_point_shift(registry, interner, rhs, lhs)?
    };
    Ok(PointOpOutcome { result_unit, scale })
}

fn check_point_sub(
    registry: &UnitRegistry,
    interner: &Interner,
    lhs: &Unit,
    rhs: &Unit,
) -> Result<PointOpOutcome, UnitsAffineError> {
    if lhs.is_point() && rhs.is_point() {
        if lhs != rhs {
            return Err(point_err(
                "sub",
                "subtracting two readings requires the exact same point unit",
                point_to_underlying_repair(registry, interner, lhs),
            ));
        }
        return point_underlying_linear_and_scale(registry, lhs);
    }
    if lhs.is_point() {
        let (result_unit, scale) = check_point_shift(registry, interner, lhs, rhs)?;
        return Ok(PointOpOutcome { result_unit, scale });
    }
    Err(point_err(
        "sub",
        "cannot subtract a point reading from a linear difference",
        point_to_underlying_repair(registry, interner, rhs),
    ))
}

fn check_point_cmp(
    registry: &UnitRegistry,
    interner: &Interner,
    lhs: &Unit,
    rhs: &Unit,
    kind: CmpKind,
) -> Result<PointOpOutcome, UnitsAffineError> {
    if lhs.is_point() && rhs.is_point() {
        let _ = plan_cross_unit_cmp(
            registry,
            interner,
            lhs,
            rhs,
            NumericKind::Rat,
            NumericKind::Rat,
            None,
            kind,
        )?;
        return Ok(PointOpOutcome {
            result_unit: Unit::one(),
            scale: Rat::one(),
        });
    }
    let (pt, on_left) = if lhs.is_point() {
        (lhs, true)
    } else {
        (rhs, false)
    };
    Err(point_vs_non_point_cmp_err(
        registry, interner, pt, kind, on_left,
    ))
}

fn require_rhs<'a>(op: &'static str, rhs: Option<&'a Unit>) -> Result<&'a Unit, UnitsAffineError> {
    rhs.ok_or_else(|| point_err(op, "missing right-hand operand", Vec::new()))
}

fn point_decl_scale(
    registry: &UnitRegistry,
    decl_id: UnitDeclId,
    op: &'static str,
    invert: bool,
) -> Result<Rat, UnitsAffineError> {
    let Some(decl) = registry.decl(decl_id) else {
        return Err(point_err(
            op,
            "point unit declaration is missing",
            Vec::new(),
        ));
    };
    let Ok(inv) = decl.factor.recip() else {
        return Err(point_err(
            op,
            "point unit scale factor must be non-zero",
            Vec::new(),
        ));
    };
    Ok(if invert { inv } else { decl.factor.clone() })
}

fn point_underlying_linear_and_scale(
    registry: &UnitRegistry,
    pt: &Unit,
) -> Result<PointOpOutcome, UnitsAffineError> {
    if let UnitForm::Point { axis, .. } = pt.form
        && let Some(res) = registry.resolved_by_axis(axis)
    {
        let scale = point_decl_scale(registry, res.decl_id, "sub", false)?;
        return Ok(PointOpOutcome {
            result_unit: res.underlying_linear.clone(),
            scale,
        });
    }
    Err(point_err("sub", "unregistered point axis", Vec::new()))
}

fn point_to_underlying_repair(
    registry: &UnitRegistry,
    interner: &Interner,
    pt: &Unit,
) -> Vec<String> {
    if let UnitForm::Point { axis, .. } = pt.form
        && let Some(res) = registry.resolved_by_axis(axis)
    {
        let u = print_canonical_base_form(&res.underlying_linear, registry, interner);
        return vec![format!("t.to(\"{u}\")")];
    }
    Vec::new()
}

fn point_err(
    op: &'static str,
    reason: impl Into<String>,
    repairs: Vec<String>,
) -> UnitsAffineError {
    UnitsAffineError::PointUnitError {
        op,
        reason: reason.into(),
        repairs,
    }
}

#[cfg(test)]
mod tests {
    use std::error::Error;

    use zed_intern::Interner;
    use zed_num::Rat;

    use super::{AffinePointOp, check_point_op, check_point_shift};
    use crate::units::build_prelude_registry;
    use crate::units_affine::UnitsAffineError;

    #[test]
    fn r6_r2_n1_missing_decl_and_zero_factor_fail_closed() -> Result<(), Box<dyn Error>> {
        let mut int = Interner::new();
        let (mut reg, _) = build_prelude_registry(&mut int)?;
        let deg_c = reg.resolve_text("°C", &mut int)?;
        let kelvin = reg.resolve_text("K", &mut int)?;

        let mut reg_zero = reg.clone();
        for d in &mut reg_zero.decls {
            d.factor = Rat::zero();
        }
        assert!(matches!(
            check_point_shift(&reg_zero, &int, &deg_c, &kelvin),
            Err(UnitsAffineError::PointUnitError { op: "shift", .. })
        ));
        assert!(matches!(
            check_point_op(&reg_zero, &int, AffinePointOp::Sub, &deg_c, Some(&deg_c)),
            Err(UnitsAffineError::PointUnitError { op: "sub", .. })
        ));

        let mut reg_missing = reg;
        reg_missing.decls.clear();
        assert!(matches!(
            check_point_shift(&reg_missing, &int, &deg_c, &kelvin),
            Err(UnitsAffineError::PointUnitError { op: "shift", .. })
        ));
        assert!(matches!(
            check_point_op(&reg_missing, &int, AffinePointOp::Sub, &deg_c, Some(&deg_c)),
            Err(UnitsAffineError::PointUnitError { op: "sub", .. })
        ));
        Ok(())
    }
}

//! Exact lossless argument rescaling (`§4.7`), explicit `.to(t)` conversions
//! (`§4.9`, `§4.10`, `§4.12.6`), and exact cross-unit comparisons (`§4.10.4`,
//! `§4.11`, `§4.12.3`) with verified closed repair menus.

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, RepairOption, RepairSafety};
use zed_domains::units::{GradedUnit, Unit};
use zed_domains::units_affine::{
    AffineTransform, CmpKind, ConversionPlan, ConversionTransform, CrossUnitCmpPlan, NumericKind,
    RescalePlan, UnitsAffineError, apply_conversion, eval_cross_unit_cmp, plan_cross_unit_cmp,
    plan_explicit_conversion, plan_implicit_rescale,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;

use super::model::{QuantityType, RescaleSite, UnitOrigin, attach_text_repairs};
use super::{
    E_UNIT_COMPARISON_REJECTED, E_UNIT_CONVERSION_REJECTED, E_UNIT_RESCALE_REJECTED, UnitCheckEnv,
};

/// Result of a verified implicit lossless argument rescale (`§4.7`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedRescale {
    /// Compiled rescaling plan (zero-cost when identity or folded constant).
    pub plan: RescalePlan,
    /// Resulting quantity type after adopting/rescaling to the target parameter unit.
    pub result: QuantityType,
}

/// Result of a verified explicit `.to(t)` conversion (`§4.9`, `§4.10`, `§4.12.6`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedConversion {
    /// Compiled conversion plan.
    pub plan: ConversionPlan,
    /// Resulting quantity type (strict `units(t)`, `assumed = false`, optional folded const).
    pub result: QuantityType,
}

/// Result of a verified exact cross-unit comparison (`§4.10.4`, `§4.11`, `§4.12.3`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedComparison {
    /// Exact comparison plan (finer unit / common base / affine / same log unit).
    pub plan: CrossUnitCmpPlan,
    /// Compile-time evaluated boolean when both operands are constant.
    pub folded_bool: Option<bool>,
}

/// Checks exact lossless implicit argument rescaling (`§4.7` — SOLE implicit
/// rescaling in Zed) at a parameter, struct field, morphism key, or annotation site.
#[expect(
    clippy::too_many_arguments,
    reason = "normative §4.7 check requires env, argument, target unit/numeric/var flags, site, interner, and span"
)]
pub fn check_arg_rescale(
    env: &UnitCheckEnv,
    arg: &QuantityType,
    target_unit: Option<&GradedUnit>,
    target_numeric: NumericKind,
    target_is_unit_var: bool,
    site: RescaleSite,
    interner: &Interner,
    span: Span,
) -> Result<CheckedRescale, Box<DiagDoc>> {
    if arg.numeric != target_numeric {
        return Err(Box::new(
            DiagDoc::error(
                E_UNIT_RESCALE_REJECTED,
                span,
                format!(
                    "{} numeric type mismatch: expected `{}`, found `{}`",
                    site.label(),
                    target_numeric.name(),
                    arg.numeric.name()
                ),
            )
            .with_repair(
                RepairOption::single(
                    span,
                    format!("{}(arg)", target_numeric.name()),
                    format!("cast argument to `{}`", target_numeric.name()),
                )
                .with_safety(RepairSafety::BehaviorPreserving),
            ),
        ));
    }
    let Some(dst_graded) = target_unit else {
        return check_rescale_into_unitless(env, arg, site, interner, span);
    };
    // Only unannotated unitless arguments (`arg.unit.is_none()`) may adopt `assumedUnits(u)`.
    // Values that already carry a unit fact (including derived `1`) follow strict rules (§4.6).
    let src_unit = arg.effective_unit();
    let allow_assumed_adoption = arg.is_unitless() && dst_graded.assumed;
    let plan = plan_implicit_rescale(
        env.registry(),
        interner,
        &src_unit,
        &dst_graded.unit,
        arg.numeric,
        arg.const_val.as_ref(),
        allow_assumed_adoption,
        target_is_unit_var,
    )
    .map_err(|err| {
        Box::new(affine_error_to_diag(
            E_UNIT_RESCALE_REJECTED,
            env,
            err,
            interner,
            span,
        ))
    })?;

    let scaled_bounds = match &plan.folded_const {
        Some(zed_domains::ConstNumericVal::Int(n)) => Some((n.clone(), n.clone())),
        _ => rescale_int_bounds(arg.int_bounds.as_ref(), &plan.conversion.transform),
    };
    let mut result = QuantityType {
        numeric: target_numeric,
        unit: Some(GradedUnit::strict(dst_graded.unit.clone())),
        origin: UnitOrigin::Derived,
        written: None,
        const_val: plan.folded_const.clone(),
        int_bounds: scaled_bounds,
    };
    if arg.is_unitless() && dst_graded.assumed {
        result.const_val = arg.const_val.clone();
    }
    Ok(CheckedRescale { plan, result })
}

fn rescale_int_bounds(
    bounds: Option<&(Int, Int)>,
    transform: &ConversionTransform,
) -> Option<(Int, Int)> {
    let (lo, hi) = bounds?;
    match transform {
        ConversionTransform::Identity => Some((lo.clone(), hi.clone())),
        ConversionTransform::Linear(AffineTransform::ExactInt { scale, offset }) => {
            let a = lo.mul(scale).add(offset);
            let b = hi.mul(scale).add(offset);
            Some((a.clone().min(b.clone()), a.max(b)))
        }
        _ => None,
    }
}

fn check_rescale_into_unitless(
    env: &UnitCheckEnv,
    arg: &QuantityType,
    site: RescaleSite,
    interner: &Interner,
    span: Span,
) -> Result<CheckedRescale, Box<DiagDoc>> {
    if let Some(src_g) = &arg.unit
        && !src_g.unit.is_dimensionless_unkinded()
    {
        let src_diag = env.format_unit_diag(&src_g.unit, interner);
        let src_base = env.format_unit_base(&src_g.unit, interner);
        let mut doc = DiagDoc::error(
            E_UNIT_RESCALE_REJECTED,
            span,
            format!(
                "{} expects a unitless `{}` value, found `{src_diag}`",
                site.label(),
                arg.numeric.name()
            ),
        );
        if src_g.unit.kind.is_some() && src_g.unit.vec.is_one() {
            doc = doc.with_repair(
                RepairOption::single(span, ".to(\"1\")", "drop unit kind via `.to(\"1\")`")
                    .with_safety(RepairSafety::BehaviorPreserving),
            );
        } else {
            doc = doc
                .with_repair(
                    RepairOption::single(
                        span,
                        format!("without units(\"{src_base}\")"),
                        format!("strip unit explicitly via `without units(\"{src_base}\")`"),
                    )
                    .with_safety(RepairSafety::BehaviorPreserving),
                )
                .with_repair(
                    RepairOption::single(
                        span,
                        format!("with units(\"{src_base}\")"),
                        format!(
                            "declare target {} with `units(\"{src_base}\")`",
                            site.label()
                        ),
                    )
                    .with_safety(RepairSafety::ApiChanging),
                );
        }
        return Err(Box::new(doc));
    }
    let plan = RescalePlan {
        conversion: ConversionPlan {
            numeric_kind: arg.numeric,
            dst_unit: Unit::one(),
            transform: ConversionTransform::Identity,
        },
        folded_const: arg.const_val.clone(),
    };
    Ok(CheckedRescale {
        plan,
        result: QuantityType {
            numeric: arg.numeric,
            unit: None,
            origin: UnitOrigin::Unitless,
            written: None,
            const_val: arg.const_val.clone(),
            int_bounds: arg.int_bounds.clone(),
        },
    })
}

/// Checks an explicit `.to(target_text)` conversion (`§4.9`, `§4.10`, `§4.12.6`).
pub fn check_explicit_to(
    env: &mut UnitCheckEnv,
    src: &QuantityType,
    target_text: &str,
    interner: &mut Interner,
    span: Span,
) -> Result<CheckedConversion, Box<DiagDoc>> {
    let dst_unit = env.resolve_unit_text(target_text, interner, span)?;
    let src_unit = src.effective_unit();
    let plan =
        plan_explicit_conversion(env.registry(), interner, &src_unit, &dst_unit, src.numeric)
            .map_err(|err| {
                Box::new(affine_error_to_diag(
                    E_UNIT_CONVERSION_REJECTED,
                    env,
                    err,
                    interner,
                    span,
                ))
            })?;
    let folded_const = match &src.const_val {
        Some(v) => Some(apply_conversion(&plan, v).map_err(|err| {
            Box::new(affine_error_to_diag(
                E_UNIT_CONVERSION_REJECTED,
                env,
                err,
                interner,
                span,
            ))
        })?),
        None => None,
    };
    let result = QuantityType {
        numeric: src.numeric,
        unit: Some(GradedUnit::strict(dst_unit)),
        origin: UnitOrigin::Written,
        written: Some(target_text.to_owned()),
        const_val: folded_const,
        int_bounds: None,
    };
    Ok(CheckedConversion { plan, result })
}

/// Checks an exact cross-unit comparison (`==`, `!=`, `<`, `<=`, `>`, `>=`)
/// enforcing all `§4.6`, `§4.10.4`, `§4.11`, and `§4.12.3` rules.
pub fn check_unit_comparison(
    env: &UnitCheckEnv,
    lhs: &QuantityType,
    rhs: &QuantityType,
    op: CmpKind,
    interner: &Interner,
    span: Span,
) -> Result<CheckedComparison, Box<DiagDoc>> {
    let (lhs_unit, rhs_unit) = resolve_cmp_units(lhs, rhs);
    let bounds_pair = lhs
        .int_bounds
        .as_ref()
        .or(rhs.int_bounds.as_ref())
        .map(|(lo, hi)| (lo, hi));
    let plan = plan_cross_unit_cmp(
        env.registry(),
        interner,
        &lhs_unit,
        &rhs_unit,
        lhs.numeric,
        rhs.numeric,
        bounds_pair,
        op,
    )
    .map_err(|err| {
        Box::new(affine_error_to_diag(
            E_UNIT_COMPARISON_REJECTED,
            env,
            err,
            interner,
            span,
        ))
    })?;
    let folded_bool = match (&lhs.const_val, &rhs.const_val) {
        (Some(lv), Some(rv)) => Some(eval_cross_unit_cmp(&plan, lv, rv, op).map_err(|err| {
            Box::new(affine_error_to_diag(
                E_UNIT_COMPARISON_REJECTED,
                env,
                err,
                interner,
                span,
            ))
        })?),
        _ => None,
    };
    Ok(CheckedComparison { plan, folded_bool })
}

fn resolve_cmp_units(lhs: &QuantityType, rhs: &QuantityType) -> (Unit, Unit) {
    match (&lhs.unit, &rhs.unit) {
        (Some(lg), None) if lg.assumed && !lg.unit.is_point() && !lg.unit.is_log() => {
            (lg.unit.clone(), lg.unit.clone())
        }
        (None, Some(rg)) if rg.assumed && !rg.unit.is_point() && !rg.unit.is_log() => {
            (rg.unit.clone(), rg.unit.clone())
        }
        _ => (lhs.effective_unit(), rhs.effective_unit()),
    }
}

pub(crate) fn affine_error_to_diag(
    code: &'static str,
    env: &UnitCheckEnv,
    err: UnitsAffineError,
    interner: &Interner,
    span: Span,
) -> DiagDoc {
    let headline = err.to_string();
    let mut doc = DiagDoc::error(code, span, headline);
    match err {
        UnitsAffineError::IncompatibleDimensions {
            src,
            dst,
            missing_ratio,
        } => {
            doc = doc.with_note(format!(
                "source `{src}` and target `{dst}` differ by base dimension factor `{missing_ratio}`"
            ));
        }
        UnitsAffineError::LossyImplicitRescale { repairs, .. } => {
            doc = doc.with_note(
                "implicit argument rescaling is permitted only when exact and lossless (§4.7)",
            );
            doc = attach_text_repairs(doc, span, &repairs, RepairSafety::PrecisionOrOrderRelaxing);
        }
        UnitsAffineError::ImplicitKindChange { repairs, .. }
        | UnitsAffineError::ImplicitIntoPointUnit { repairs, .. } => {
            doc = attach_text_repairs(doc, span, &repairs, RepairSafety::BehaviorPreserving);
        }
        UnitsAffineError::UnitlessToStrictUnits { repairs, .. } => {
            for (idx, r) in repairs.iter().enumerate() {
                let safety = if idx == 0 {
                    RepairSafety::ApiChanging
                } else {
                    RepairSafety::BehaviorPreserving
                };
                doc = doc.with_repair(
                    RepairOption::single(span, r.clone(), format!("use `{r}`")).with_safety(safety),
                );
            }
        }
        UnitsAffineError::UnitVariableRescaleForbidden => {
            doc = doc.with_note(
                "a parameter whose unit is a polymorphic unit variable never implicitly rescales (§4.7)",
            );
        }
        UnitsAffineError::IrrationalConversion {
            factor_desc,
            repairs,
            ..
        } => {
            doc = doc.with_note(format!("irrational conversion factor: `{factor_desc}`"));
            doc = attach_text_repairs(doc, span, &repairs, RepairSafety::PrecisionOrOrderRelaxing);
        }
        UnitsAffineError::NonIntegerConversion { ratio, repairs, .. } => {
            doc = doc.with_note(format!(
                "exact ratio `{ratio}` is not an integer on `int` (only `bit -> B` rounds up)"
            ));
            doc = attach_text_repairs(doc, span, &repairs, RepairSafety::BehaviorPreserving);
        }
        UnitsAffineError::PointUnitError { repairs, .. }
        | UnitsAffineError::CrossUnitCmpError { repairs, .. }
        | UnitsAffineError::NumericTypeMismatch { repairs, .. }
        | UnitsAffineError::LogUnitError { repairs, .. } => {
            doc = attach_text_repairs(doc, span, &repairs, RepairSafety::BehaviorPreserving);
        }
    }
    let _ = (env, interner);
    doc
}

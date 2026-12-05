//! Exact lossless argument rescaling (`§4.7`) and explicit `.to(t)` conversions
//! (`§4.9`, `§4.10`, `§4.12.6`).

use zed_intern::Interner;
use zed_num::{Int, Rat};

use crate::units::{BaseExpansion, Unit, UnitRegistry};
pub use crate::units_affine::convert_log::apply_conversion;
use crate::units_affine::convert_log::{
    compute_linear_point_relation, describe_irrational_factor, eval_offset_float,
    plan_log_conversion,
};
use crate::units_affine::float_exact::{
    eval_expansion_factor_f32, eval_expansion_factor_f64, rat_to_f32_exact, rat_to_f64_exact,
};
use crate::units_affine::print::print_canonical_base_form;
use crate::units_affine::{ConstNumericVal, NumericKind, UnitsAffineError};

/// Compiled affine transformation `x -> x * scale + offset` (or `ceil(x / 8)` for `bit -> B`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AffineTransform {
    /// Exact rational scale and offset (for `rat`).
    ExactRat {
        /// Multiplicative scale factor.
        scale: Rat,
        /// Additive offset (zero for linear-to-linear).
        offset: Rat,
    },
    /// Exact integer scale and offset (for `int`).
    ExactInt {
        /// Exact integer multiplier.
        scale: Int,
        /// Exact integer offset.
        offset: Int,
    },
    /// Normative `§4.9` `int` exception: `(n with units("bit")).to("B") == ceil(n / 8)`.
    BitToByteCeil,
    /// Single-rounded composite float scale and offset (for `f64` / `f32`).
    FloatSingleRounded {
        /// Composite scale rounded once to `f64` (canonical bits).
        scale_f64_bits: u64,
        /// Composite offset rounded once to `f64` (canonical bits).
        offset_f64_bits: u64,
        /// Composite scale rounded once to `f32` (canonical bits).
        scale_f32_bits: u32,
        /// Composite offset rounded once to `f32` (canonical bits).
        offset_f32_bits: u32,
    },
}

/// Compiled logarithmic unit transformation `y -> y * base_scale + shift` (`§4.12.6`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LogTransform {
    /// Exact rational log conversion (when `b1 == b2` and `log_b(ratio) ∈ Q`).
    ExactRat {
        /// Exact rational base scale (`1`).
        base_scale: Rat,
        /// Exact rational shift `log_b(ratio)`.
        shift: Rat,
    },
    /// Exact integer log conversion (when `b1 == b2` and `log_b(ratio) ∈ Z`).
    ExactInt {
        /// Exact integer shift `log_b(ratio)`.
        shift: Int,
    },
    /// Single-rounded composite float log conversion (`y * log_{b2}(b1) + log_{b2}(ratio)`).
    FloatSingleRounded {
        /// `log_{b2}(b1)` rounded once to `f64`.
        base_scale_f64_bits: u64,
        /// `log_{b2}(ratio)` rounded once to `f64`.
        shift_f64_bits: u64,
        /// `log_{b2}(b1)` rounded once to `f32`.
        base_scale_f32_bits: u32,
        /// `log_{b2}(ratio)` rounded once to `f32`.
        shift_f32_bits: u32,
    },
}

/// Unified transformation emitted by [`plan_implicit_rescale`] and [`plan_explicit_conversion`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConversionTransform {
    /// Zero-cost identity (same scale & offset, or kind-only / assumedUnits adoption).
    Identity,
    /// Linear or affine point conversion (`§4.7`, `§4.9`, `§4.10`).
    Linear(AffineTransform),
    /// Logarithmic unit conversion (`§4.12.6`).
    Log(LogTransform),
}

/// Compile-time plan for an explicit `.to(t)` conversion (`§4.9`, `§4.10`, `§4.12.6`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConversionPlan {
    /// Numeric representation of the operand.
    pub numeric_kind: NumericKind,
    /// Destination unit.
    pub dst_unit: Unit,
    /// Compiled transformation.
    pub transform: ConversionTransform,
}

/// Compile-time plan for an implicit lossless argument rescale (`§4.7`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RescalePlan {
    /// Underlying conversion plan.
    pub conversion: ConversionPlan,
    /// Compile-time folded constant value (zero runtime cost when `Some`).
    pub folded_const: Option<ConstNumericVal>,
}

impl RescalePlan {
    /// Returns `true` iff this rescale incurs zero runtime operations (identity or folded constant).
    #[must_use]
    pub fn is_zero_cost(&self) -> bool {
        self.folded_const.is_some()
            || matches!(self.conversion.transform, ConversionTransform::Identity)
    }

    fn identity(
        numeric_kind: NumericKind,
        dst_unit: &Unit,
        const_val: Option<&ConstNumericVal>,
    ) -> Self {
        Self {
            conversion: ConversionPlan {
                numeric_kind,
                dst_unit: dst_unit.clone(),
                transform: ConversionTransform::Identity,
            },
            folded_const: const_val.cloned(),
        }
    }
}

/// Plans exact lossless argument rescaling from `src_unit` to `dst_unit` (`§4.7`).
#[expect(
    clippy::too_many_arguments,
    reason = "normative §4.7 signature takes registry, interner, src/dst units, numeric kind, const value, and parameter qualifiers"
)]
pub fn plan_implicit_rescale(
    registry: &UnitRegistry,
    interner: &Interner,
    src_unit: &Unit,
    dst_unit: &Unit,
    numeric_kind: NumericKind,
    const_val: Option<&ConstNumericVal>,
    dst_is_assumed_units: bool,
    dst_is_unit_var: bool,
) -> Result<RescalePlan, UnitsAffineError> {
    if dst_is_unit_var {
        return if src_unit == dst_unit {
            Ok(RescalePlan::identity(numeric_kind, dst_unit, const_val))
        } else {
            Err(UnitsAffineError::UnitVariableRescaleForbidden)
        };
    }
    if src_unit == dst_unit {
        return Ok(RescalePlan::identity(numeric_kind, dst_unit, const_val));
    }
    let src_str = print_canonical_base_form(src_unit, registry, interner);
    let dst_str = print_canonical_base_form(dst_unit, registry, interner);
    if src_unit.is_dimensionless_unkinded() {
        return if dst_is_assumed_units {
            Ok(RescalePlan::identity(numeric_kind, dst_unit, const_val))
        } else {
            Err(UnitsAffineError::UnitlessToStrictUnits {
                dst: dst_str.clone(),
                repairs: vec![
                    format!("assumedUnits(\"{dst_str}\")"),
                    format!("with units(\"{dst_str}\")"),
                ],
            })
        };
    }
    if src_unit.kind != dst_unit.kind {
        return Err(UnitsAffineError::ImplicitKindChange {
            src: src_str,
            dst: dst_str.clone(),
            repairs: vec![format!(".to(\"{dst_str}\")")],
        });
    }
    if dst_unit.is_point() && !src_unit.is_point() {
        return Err(UnitsAffineError::ImplicitIntoPointUnit {
            src: src_str,
            dst: dst_str.clone(),
            repairs: vec![format!(".to(\"{dst_str}\")")],
        });
    }
    if numeric_kind == NumericKind::Int
        && let Some(ConstNumericVal::Int(n)) = const_val
        && !src_unit.is_log()
        && !dst_unit.is_log()
    {
        return plan_implicit_int_const(registry, interner, src_unit, dst_unit, n);
    }
    plan_implicit_via_explicit(
        registry,
        interner,
        src_unit,
        dst_unit,
        numeric_kind,
        const_val,
        &src_str,
        &dst_str,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal helper factoring explicit conversion fallback and constant folding out of plan_implicit_rescale"
)]
fn plan_implicit_via_explicit(
    registry: &UnitRegistry,
    interner: &Interner,
    src_unit: &Unit,
    dst_unit: &Unit,
    numeric_kind: NumericKind,
    const_val: Option<&ConstNumericVal>,
    src_str: &str,
    dst_str: &str,
) -> Result<RescalePlan, UnitsAffineError> {
    let conversion =
        match plan_explicit_conversion(registry, interner, src_unit, dst_unit, numeric_kind) {
            Ok(plan) => {
                if matches!(
                    plan.transform,
                    ConversionTransform::Linear(AffineTransform::BitToByteCeil)
                ) {
                    return Err(UnitsAffineError::LossyImplicitRescale {
                        src: src_str.to_owned(),
                        dst: dst_str.to_owned(),
                        repairs: vec![format!(".to(\"{dst_str}\")")],
                    });
                }
                plan
            }
            Err(UnitsAffineError::NonIntegerConversion { .. }) => {
                return Err(UnitsAffineError::LossyImplicitRescale {
                    src: src_str.to_owned(),
                    dst: dst_str.to_owned(),
                    repairs: vec![format!(".to(\"{dst_str}\")")],
                });
            }
            Err(other) => return Err(other),
        };
    let folded_const = match const_val {
        Some(v) => Some(apply_conversion(&conversion, v)?),
        None => None,
    };
    Ok(RescalePlan {
        conversion,
        folded_const,
    })
}

fn plan_implicit_int_const(
    registry: &UnitRegistry,
    interner: &Interner,
    src_unit: &Unit,
    dst_unit: &Unit,
    n: &Int,
) -> Result<RescalePlan, UnitsAffineError> {
    let src_str = print_canonical_base_form(src_unit, registry, interner);
    let dst_str = print_canonical_base_form(dst_unit, registry, interner);
    let (scale_exp, offset_rat_opt) =
        compute_linear_point_relation(registry, interner, src_unit, dst_unit)?;
    let (Some(scale_rat), Some(offset_rat)) = (
        scale_exp.rational_ratio_to(&BaseExpansion::one()),
        offset_rat_opt,
    ) else {
        return Err(UnitsAffineError::IrrationalConversion {
            src: src_str,
            dst: dst_str,
            factor_desc: describe_irrational_factor(&scale_exp),
            repairs: vec!["convert to `f64`".to_owned()],
        });
    };
    let exact = Rat::from_int(n.clone()).mul(&scale_rat).add(&offset_rat);
    if !exact.is_integer() {
        return Err(UnitsAffineError::LossyImplicitRescale {
            src: src_str.clone(),
            dst: dst_str.clone(),
            repairs: vec![format!("({n} with units(\"{src_str}\")).to(\"{dst_str}\")")],
        });
    }
    Ok(RescalePlan {
        conversion: ConversionPlan {
            numeric_kind: NumericKind::Int,
            dst_unit: dst_unit.clone(),
            transform: ConversionTransform::Identity,
        },
        folded_const: Some(ConstNumericVal::Int(exact.num())),
    })
}

/// Plans an explicit `.to(t)` conversion (`§4.9`, `§4.10`, `§4.12.6`).
pub fn plan_explicit_conversion(
    registry: &UnitRegistry,
    interner: &Interner,
    src_unit: &Unit,
    dst_unit: &Unit,
    numeric_kind: NumericKind,
) -> Result<ConversionPlan, UnitsAffineError> {
    if src_unit.is_log() || dst_unit.is_log() {
        return plan_log_conversion(registry, interner, src_unit, dst_unit, numeric_kind);
    }
    let (ratio_exp, offset_rat_opt) =
        compute_linear_point_relation(registry, interner, src_unit, dst_unit)?;
    let src_str = print_canonical_base_form(src_unit, registry, interner);
    let dst_str = print_canonical_base_form(dst_unit, registry, interner);

    if let (Some(scale_rat), Some(offset_rat)) = (
        ratio_exp.rational_ratio_to(&BaseExpansion::one()),
        &offset_rat_opt,
    ) {
        return plan_rational_linear_conversion(
            registry,
            src_unit,
            dst_unit,
            numeric_kind,
            scale_rat,
            offset_rat,
            &src_str,
            &dst_str,
        );
    }
    if !numeric_kind.is_float() {
        return Err(UnitsAffineError::IrrationalConversion {
            src: src_str,
            dst: dst_str.clone(),
            factor_desc: describe_irrational_factor(&ratio_exp),
            repairs: vec![format!("f64(x).to(\"{dst_str}\")")],
        });
    }
    let s64 = eval_expansion_factor_f64(&ratio_exp);
    let s32 = eval_expansion_factor_f32(&ratio_exp);
    let (o64, o32) = eval_offset_float(registry, src_unit, dst_unit);
    Ok(ConversionPlan {
        numeric_kind,
        dst_unit: dst_unit.clone(),
        transform: ConversionTransform::Linear(AffineTransform::FloatSingleRounded {
            scale_f64_bits: s64.to_bits(),
            offset_f64_bits: o64.to_bits(),
            scale_f32_bits: s32.to_bits(),
            offset_f32_bits: o32.to_bits(),
        }),
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal dispatch for exact rational linear/point conversions"
)]
fn plan_rational_linear_conversion(
    registry: &UnitRegistry,
    src_unit: &Unit,
    dst_unit: &Unit,
    numeric_kind: NumericKind,
    scale_rat: Rat,
    offset_rat: &Rat,
    src_str: &str,
    dst_str: &str,
) -> Result<ConversionPlan, UnitsAffineError> {
    if scale_rat == Rat::one() && offset_rat.is_zero() {
        return Ok(ConversionPlan {
            numeric_kind,
            dst_unit: dst_unit.clone(),
            transform: ConversionTransform::Identity,
        });
    }
    match numeric_kind {
        NumericKind::Rat => Ok(ConversionPlan {
            numeric_kind,
            dst_unit: dst_unit.clone(),
            transform: ConversionTransform::Linear(AffineTransform::ExactRat {
                scale: scale_rat,
                offset: offset_rat.clone(),
            }),
        }),
        NumericKind::Int => {
            if is_bit_to_byte(registry, src_unit, dst_unit) && offset_rat.is_zero() {
                return Ok(ConversionPlan {
                    numeric_kind,
                    dst_unit: dst_unit.clone(),
                    transform: ConversionTransform::Linear(AffineTransform::BitToByteCeil),
                });
            }
            if scale_rat.is_integer() && offset_rat.is_integer() {
                Ok(ConversionPlan {
                    numeric_kind,
                    dst_unit: dst_unit.clone(),
                    transform: ConversionTransform::Linear(AffineTransform::ExactInt {
                        scale: scale_rat.num(),
                        offset: offset_rat.num(),
                    }),
                })
            } else {
                Err(UnitsAffineError::NonIntegerConversion {
                    src: src_str.to_owned(),
                    dst: dst_str.to_owned(),
                    ratio: scale_rat,
                    repairs: vec![format!("rat(x).to(\"{dst_str}\")")],
                })
            }
        }
        NumericKind::F64 | NumericKind::F32 => Ok(ConversionPlan {
            numeric_kind,
            dst_unit: dst_unit.clone(),
            transform: ConversionTransform::Linear(AffineTransform::FloatSingleRounded {
                scale_f64_bits: rat_to_f64_exact(&scale_rat).to_bits(),
                offset_f64_bits: rat_to_f64_exact(offset_rat).to_bits(),
                scale_f32_bits: rat_to_f32_exact(&scale_rat).to_bits(),
                offset_f32_bits: rat_to_f32_exact(offset_rat).to_bits(),
            }),
        }),
    }
}

fn is_bit_to_byte(registry: &UnitRegistry, src: &Unit, dst: &Unit) -> bool {
    if !src.is_linear() || !dst.is_linear() {
        return false;
    }
    let (Some((sa, se)), Some((da, de))) = (src.vec.as_single_axis(), dst.vec.as_single_axis())
    else {
        return false;
    };
    *se == Rat::one()
        && *de == Rat::one()
        && registry.axis_name(sa) == Some("bit")
        && registry.axis_name(da) == Some("B")
}

//! Logarithmic `.to(t)` planning (`§4.12.6`) and shared affine base-expansion
//! relation helpers for [`super::convert`] and [`super::cmp`].

use zed_intern::Interner;
use zed_num::{Int, Rat, ceil_div};

use crate::units::{BaseExpansion, LogBase, Unit, UnitForm, UnitRegistry};
use crate::units_affine::bigfloat::{BigFloat, eval_expansion_bigfloat, eval_expansion_ln};
use crate::units_affine::convert::{
    AffineTransform, ConversionPlan, ConversionTransform, LogTransform,
};
use crate::units_affine::print::print_canonical_base_form;
use crate::units_affine::{ConstNumericVal, NumericKind, UnitsAffineError};

/// Applies a compiled [`ConversionPlan`] to a concrete [`ConstNumericVal`].
pub fn apply_conversion(
    plan: &ConversionPlan,
    val: &ConstNumericVal,
) -> Result<ConstNumericVal, UnitsAffineError> {
    if val.kind() != plan.numeric_kind {
        return Err(UnitsAffineError::NumericTypeMismatch {
            lhs: val.kind(),
            rhs: plan.numeric_kind,
            repairs: vec![format!("{}(x)", plan.numeric_kind.name())],
        });
    }
    match &plan.transform {
        ConversionTransform::Identity => Ok(val.clone()),
        ConversionTransform::Linear(tr) => Ok(apply_affine_transform(tr, val)),
        ConversionTransform::Log(tr) => Ok(apply_log_transform(tr, val)),
    }
}

fn apply_affine_transform(tr: &AffineTransform, val: &ConstNumericVal) -> ConstNumericVal {
    match (tr, val) {
        (AffineTransform::ExactRat { scale, offset }, ConstNumericVal::Rat(r)) => {
            ConstNumericVal::Rat(r.mul(scale).add(offset))
        }
        (AffineTransform::ExactInt { scale, offset }, ConstNumericVal::Int(n)) => {
            ConstNumericVal::Int(n.mul(scale).add(offset))
        }
        (AffineTransform::BitToByteCeil, ConstNumericVal::Int(n)) => {
            ConstNumericVal::Int(ceil_div(n, &Int::from(8)).unwrap_or(Int::zero()))
        }
        (
            AffineTransform::FloatSingleRounded {
                scale_f64_bits,
                offset_f64_bits,
                ..
            },
            ConstNumericVal::F64(x),
        ) => {
            let (s, o) = (
                f64::from_bits(*scale_f64_bits),
                f64::from_bits(*offset_f64_bits),
            );
            ConstNumericVal::from_f64(if o == 0.0 {
                x.get() * s
            } else {
                x.get() * s + o
            })
        }
        (
            AffineTransform::FloatSingleRounded {
                scale_f32_bits,
                offset_f32_bits,
                ..
            },
            ConstNumericVal::F32(x),
        ) => {
            let (s, o) = (
                f32::from_bits(*scale_f32_bits),
                f32::from_bits(*offset_f32_bits),
            );
            ConstNumericVal::from_f32(if o == 0.0 {
                x.get() * s
            } else {
                x.get() * s + o
            })
        }
        _ => val.clone(),
    }
}

fn apply_log_transform(tr: &LogTransform, val: &ConstNumericVal) -> ConstNumericVal {
    match (tr, val) {
        (LogTransform::ExactRat { base_scale, shift }, ConstNumericVal::Rat(r)) => {
            ConstNumericVal::Rat(r.mul(base_scale).add(shift))
        }
        (LogTransform::ExactInt { shift }, ConstNumericVal::Int(n)) => {
            ConstNumericVal::Int(n.add(shift))
        }
        (
            LogTransform::FloatSingleRounded {
                base_scale_f64_bits,
                shift_f64_bits,
                ..
            },
            ConstNumericVal::F64(x),
        ) => {
            let (bs, sh) = (
                f64::from_bits(*base_scale_f64_bits),
                f64::from_bits(*shift_f64_bits),
            );
            ConstNumericVal::from_f64(x.get() * bs + sh)
        }
        (
            LogTransform::FloatSingleRounded {
                base_scale_f32_bits,
                shift_f32_bits,
                ..
            },
            ConstNumericVal::F32(x),
        ) => {
            let (bs, sh) = (
                f32::from_bits(*base_scale_f32_bits),
                f32::from_bits(*shift_f32_bits),
            );
            ConstNumericVal::from_f32(x.get() * bs + sh)
        }
        _ => val.clone(),
    }
}

pub(crate) fn plan_log_conversion(
    registry: &UnitRegistry,
    interner: &Interner,
    src_unit: &Unit,
    dst_unit: &Unit,
    numeric_kind: NumericKind,
) -> Result<ConversionPlan, UnitsAffineError> {
    let (UnitForm::Log { base: b1 }, UnitForm::Log { base: b2 }) = (&src_unit.form, &dst_unit.form)
    else {
        return Err(UnitsAffineError::LogUnitError {
            op: "to",
            reason: "logarithmic `.to(...)` requires both source and destination to be logarithmic"
                .to_owned(),
            repairs: Vec::new(),
        });
    };
    let s_exp = registry.expand_vec_to_base(&src_unit.vec);
    let d_exp = registry.expand_vec_to_base(&dst_unit.vec);
    if s_exp.base_vec != d_exp.base_vec {
        let missing = d_exp.base_vec.div(&s_exp.base_vec);
        return Err(UnitsAffineError::IncompatibleDimensions {
            src: print_canonical_base_form(src_unit, registry, interner),
            dst: print_canonical_base_form(dst_unit, registry, interner),
            missing_ratio: print_canonical_base_form(
                &Unit::linear(missing, None),
                registry,
                interner,
            ),
        });
    }
    let ratio_exp = s_exp.mul_pow(&d_exp, &Rat::from_int(Int::from(-1)));
    let exact_shift = if b1 == b2 {
        exact_log_base_rat(*b2, &ratio_exp)
    } else {
        None
    };
    if let Some(shift_rat) = exact_shift
        && let Some(plan) = plan_exact_log_shift(
            registry,
            interner,
            src_unit,
            dst_unit,
            numeric_kind,
            shift_rat,
        )?
    {
        return Ok(plan);
    }
    if !numeric_kind.is_float() {
        return Err(UnitsAffineError::IrrationalConversion {
            src: print_canonical_base_form(src_unit, registry, interner),
            dst: print_canonical_base_form(dst_unit, registry, interner),
            factor_desc: format!("logarithmic conversion from {b1:?} to {b2:?}"),
            repairs: vec!["convert to `f64`".to_owned()],
        });
    }
    Ok(build_float_log_plan(
        *b1,
        *b2,
        &ratio_exp,
        dst_unit,
        numeric_kind,
    ))
}

fn plan_exact_log_shift(
    registry: &UnitRegistry,
    interner: &Interner,
    src_unit: &Unit,
    dst_unit: &Unit,
    numeric_kind: NumericKind,
    shift_rat: Rat,
) -> Result<Option<ConversionPlan>, UnitsAffineError> {
    if shift_rat.is_zero() {
        return Ok(Some(ConversionPlan {
            numeric_kind,
            dst_unit: dst_unit.clone(),
            transform: ConversionTransform::Identity,
        }));
    }
    match numeric_kind {
        NumericKind::Rat => Ok(Some(ConversionPlan {
            numeric_kind,
            dst_unit: dst_unit.clone(),
            transform: ConversionTransform::Log(LogTransform::ExactRat {
                base_scale: Rat::one(),
                shift: shift_rat,
            }),
        })),
        NumericKind::Int => {
            if shift_rat.is_integer() {
                Ok(Some(ConversionPlan {
                    numeric_kind,
                    dst_unit: dst_unit.clone(),
                    transform: ConversionTransform::Log(LogTransform::ExactInt {
                        shift: shift_rat.num(),
                    }),
                }))
            } else {
                Err(UnitsAffineError::NonIntegerConversion {
                    src: print_canonical_base_form(src_unit, registry, interner),
                    dst: print_canonical_base_form(dst_unit, registry, interner),
                    ratio: shift_rat,
                    repairs: vec!["convert to `rat`".to_owned()],
                })
            }
        }
        NumericKind::F64 | NumericKind::F32 => Ok(None),
    }
}

fn build_float_log_plan(
    b1: LogBase,
    b2: LogBase,
    ratio_exp: &BaseExpansion,
    dst_unit: &Unit,
    numeric_kind: NumericKind,
) -> ConversionPlan {
    let ln_b1 = log_base_ln(b1);
    let ln_b2 = log_base_ln(b2);
    let base_scale = if b1 == b2 {
        BigFloat::one()
    } else {
        ln_b1.div(&ln_b2)
    };
    let shift_bf = if ratio_exp.rational_ratio_to(&BaseExpansion::one()) == Some(Rat::one()) {
        BigFloat::zero()
    } else {
        eval_expansion_ln(ratio_exp).div(&ln_b2)
    };
    ConversionPlan {
        numeric_kind,
        dst_unit: dst_unit.clone(),
        transform: ConversionTransform::Log(LogTransform::FloatSingleRounded {
            base_scale_f64_bits: base_scale.to_f64().to_bits(),
            shift_f64_bits: shift_bf.to_f64().to_bits(),
            base_scale_f32_bits: base_scale.to_f32().to_bits(),
            shift_f32_bits: shift_bf.to_f32().to_bits(),
        }),
    }
}

fn log_base_ln(b: LogBase) -> BigFloat {
    match b {
        LogBase::Natural => BigFloat::one(),
        LogBase::Base2 => BigFloat::ln2(),
        LogBase::Base10 => BigFloat::ln10(),
    }
}

fn exact_log_base_rat(base: LogBase, ratio_exp: &BaseExpansion) -> Option<Rat> {
    if !ratio_exp.pi_power.is_zero() {
        return None;
    }
    if ratio_exp.fractional_factors.is_empty() && ratio_exp.rational_factor == Rat::one() {
        return Some(Rat::zero());
    }
    let base_int: u64 = match base {
        LogBase::Natural => return None,
        LogBase::Base2 => 2,
        LogBase::Base10 => 10,
    };
    let mut d_int = Int::one();
    for (_, exp) in &ratio_exp.fractional_factors {
        d_int = d_int.lcm(exp.den_ref());
        if d_int.as_small().is_none_or(|v| v <= 0 || v > 256) {
            return None;
        }
    }
    const MAX_LOG_FACTOR_BITS: u64 = 4096;
    let mut prod = ratio_exp
        .rational_factor
        .pow_checked(&d_int, MAX_LOG_FACTOR_BITS)
        .ok()?;
    for (b, exp) in &ratio_exp.fractional_factors {
        let mult = d_int.div_euclid(exp.den_ref()).unwrap_or(Int::one());
        let scaled = exp.num_ref().mul(&mult);
        let term = b.pow_checked(&scaled, MAX_LOG_FACTOR_BITS).ok()?;
        prod = prod.mul(&term);
        if prod.num_ref().bit_len() > MAX_LOG_FACTOR_BITS
            || prod.den_ref().bit_len() > MAX_LOG_FACTOR_BITS
        {
            return None;
        }
    }
    let k = exact_int_log_rat(&prod, base_int)?;
    Rat::new(Int::from(k), d_int).ok()
}

fn exact_int_log_rat(r: &Rat, base: u64) -> Option<i64> {
    if *r == Rat::one() {
        return Some(0);
    }
    let b = Int::from(base as i64);
    if r.is_integer() {
        exact_int_log_pos(r.num_ref(), &b)
    } else if *r.num_ref() == Int::one() {
        exact_int_log_pos(r.den_ref(), &b).map(|k| -k)
    } else {
        None
    }
}

fn exact_int_log_pos(n: &Int, base: &Int) -> Option<i64> {
    let mut cur = n.clone();
    let mut k = 0i64;
    while cur > Int::one() {
        let rem = cur.rem_euclid(base).ok()?;
        if !rem.is_zero() {
            return None;
        }
        cur = cur.div_euclid(base).ok()?;
        k += 1;
    }
    Some(k)
}

pub(crate) fn unit_affine_base_parts(
    registry: &UnitRegistry,
    unit: &Unit,
) -> (BaseExpansion, BaseExpansion, Rat) {
    match &unit.form {
        UnitForm::Point { axis, offset } => {
            if let Some(res) = registry.resolved_by_axis(*axis) {
                let under_exp = registry.expand_vec_to_base(&res.underlying_linear.vec);
                (res.base_expansion.clone(), under_exp, offset.clone())
            } else {
                let b = BaseExpansion::from_base_axis(*axis);
                (b.clone(), b, offset.clone())
            }
        }
        UnitForm::Linear | UnitForm::Log { .. } => {
            let exp = registry.expand_vec_to_base(&unit.vec);
            (exp, BaseExpansion::one(), Rat::zero())
        }
    }
}

pub(crate) fn compute_linear_point_relation(
    registry: &UnitRegistry,
    interner: &Interner,
    src_unit: &Unit,
    dst_unit: &Unit,
) -> Result<(BaseExpansion, Option<Rat>), UnitsAffineError> {
    let (s_exp, s_uexp, s_off) = unit_affine_base_parts(registry, src_unit);
    let (d_exp, d_uexp, d_off) = unit_affine_base_parts(registry, dst_unit);
    if s_exp.base_vec != d_exp.base_vec {
        let missing = d_exp.base_vec.div(&s_exp.base_vec);
        return Err(UnitsAffineError::IncompatibleDimensions {
            src: print_canonical_base_form(src_unit, registry, interner),
            dst: print_canonical_base_form(dst_unit, registry, interner),
            missing_ratio: print_canonical_base_form(
                &Unit::linear(missing, None),
                registry,
                interner,
            ),
        });
    }
    let scale_exp = s_exp.mul_pow(&d_exp, &Rat::from_int(Int::from(-1)));
    let offset_rat_opt = if s_off.is_zero() && d_off.is_zero() {
        Some(Rat::zero())
    } else {
        let s_term = if s_off.is_zero() {
            Some(Rat::zero())
        } else {
            s_uexp.rational_ratio_to(&d_exp).map(|r| s_off.mul(&r))
        };
        let d_term = if d_off.is_zero() {
            Some(Rat::zero())
        } else {
            d_uexp.rational_ratio_to(&d_exp).map(|r| d_off.mul(&r))
        };
        s_term.zip(d_term).map(|(a, b)| a.sub(&b))
    };
    Ok((scale_exp, offset_rat_opt))
}

pub(crate) fn eval_offset_float(
    registry: &UnitRegistry,
    src_unit: &Unit,
    dst_unit: &Unit,
) -> (f64, f32) {
    let (_, s_uexp, s_off) = unit_affine_base_parts(registry, src_unit);
    let (d_exp, d_uexp, d_off) = unit_affine_base_parts(registry, dst_unit);
    if s_off.is_zero() && d_off.is_zero() {
        return (0.0, 0.0);
    }
    let s_bf = if s_off.is_zero() {
        BigFloat::zero()
    } else {
        let rel = s_uexp.mul_pow(&d_exp, &Rat::from_int(Int::from(-1)));
        BigFloat::from_rat(&s_off).mul(&eval_expansion_bigfloat(&rel))
    };
    let d_bf = if d_off.is_zero() {
        BigFloat::zero()
    } else {
        let rel = d_uexp.mul_pow(&d_exp, &Rat::from_int(Int::from(-1)));
        let mut t = BigFloat::from_rat(&d_off).mul(&eval_expansion_bigfloat(&rel));
        t.neg = !t.neg;
        t
    };
    let total = s_bf.add(&d_bf);
    (total.to_f64(), total.to_f32())
}

pub(crate) fn describe_irrational_factor(exp: &BaseExpansion) -> String {
    let mut parts = Vec::new();
    if !exp.pi_power.is_zero() {
        parts.push(format!("pi^({})", exp.pi_power));
    }
    for (b, q) in &exp.fractional_factors {
        parts.push(format!("({b})^({q})"));
    }
    if parts.is_empty() {
        "irrational factor".to_owned()
    } else {
        parts.join(" * ")
    }
}

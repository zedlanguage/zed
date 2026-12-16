//! Exact cross-unit comparison planning and evaluation (`§4.10.4`, `§4.11`).

use std::cmp::Ordering;

use zed_intern::Interner;
use zed_num::{Int, Rat};

use crate::units::{BaseExpansion, LogBase, Unit, UnitForm, UnitRegistry};
use crate::units_affine::convert_log::{describe_irrational_factor, unit_affine_base_parts};
use crate::units_affine::float_exact::{
    cmp_float_affine_f32, cmp_float_affine_f64, cmp_float_scaled_f32, cmp_float_scaled_f64,
};
use crate::units_affine::print::print_canonical_base_form;
use crate::units_affine::{CmpKind, ConstNumericVal, NumericKind, UnitsAffineError};

/// Exact comparison strategy produced by [`plan_cross_unit_cmp`] (`§4.11`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CmpStrategy {
    /// Identical unit (linear, point, or log): compare directly with zero scaling.
    SameUnit,
    /// `lhs` is an exact integer multiple `p` of `rhs`: compare `x * p` vs `y`.
    ScaleLhsByInt(Int),
    /// `rhs` is an exact integer multiple `q` of `lhs`: compare `x` vs `y * q`.
    ScaleRhsByInt(Int),
    /// Reduced rational ratio `p / q` with `p > 1, q > 1`: compare `x * p` vs `y * q`.
    ScaleBoth {
        /// Left exact integer multiplier `p`.
        lhs_mul: Int,
        /// Right exact integer multiplier `q`.
        rhs_mul: Int,
    },
    /// Two rationally related affine point units: compare `x * s1 + o1` vs `y * s2 + o2`.
    AffinePointExact {
        /// Left scale relative to common `#base`.
        lhs_scale: Rat,
        /// Left offset in common `#base`.
        lhs_offset: Rat,
        /// Right scale relative to common `#base`.
        rhs_scale: Rat,
        /// Right offset in common `#base`.
        rhs_offset: Rat,
    },
}

/// Compiled plan for exact cross-unit comparison (`§4.11`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CrossUnitCmpPlan {
    /// Numeric type shared by both operands.
    pub numeric_kind: NumericKind,
    /// Exact comparison strategy.
    pub strategy: CmpStrategy,
}

/// Plans an exact cross-unit comparison (`§4.11`), enforcing all four normative rejections.
#[expect(
    clippy::too_many_arguments,
    reason = "normative §4.11 planner inspects both units, both numeric kinds, optional int bounds for lossless f64 menu, and operator"
)]
pub fn plan_cross_unit_cmp(
    registry: &UnitRegistry,
    interner: &Interner,
    lhs_unit: &Unit,
    rhs_unit: &Unit,
    lhs_num: NumericKind,
    rhs_num: NumericKind,
    int_bounds: Option<(&Int, &Int)>,
    op: CmpKind,
) -> Result<CrossUnitCmpPlan, UnitsAffineError> {
    if lhs_num != rhs_num {
        let repairs = mismatched_numeric_repairs(lhs_num, rhs_num, int_bounds);
        return Err(UnitsAffineError::NumericTypeMismatch {
            lhs: lhs_num,
            rhs: rhs_num,
            repairs,
        });
    }
    if lhs_unit.kind != rhs_unit.kind {
        return Err(UnitsAffineError::CrossUnitCmpError {
            reason: "cannot compare units with differing kinds".to_owned(),
            repairs: Vec::new(),
        });
    }
    match (&lhs_unit.form, &rhs_unit.form) {
        (UnitForm::Log { .. }, _) | (_, UnitForm::Log { .. }) => {
            plan_log_cmp(registry, interner, lhs_unit, rhs_unit, lhs_num, op)
        }
        (UnitForm::Point { .. }, UnitForm::Point { .. }) => {
            plan_point_cmp(registry, interner, lhs_unit, rhs_unit, lhs_num)
        }
        (UnitForm::Point { .. }, UnitForm::Linear) => Err(point_vs_non_point_cmp_err(
            registry, interner, lhs_unit, op, true,
        )),
        (UnitForm::Linear, UnitForm::Point { .. }) => Err(point_vs_non_point_cmp_err(
            registry, interner, rhs_unit, op, false,
        )),
        (UnitForm::Linear, UnitForm::Linear) => {
            plan_linear_cmp(registry, interner, lhs_unit, rhs_unit, lhs_num)
        }
    }
}

fn plan_log_cmp(
    registry: &UnitRegistry,
    interner: &Interner,
    lhs_unit: &Unit,
    rhs_unit: &Unit,
    num: NumericKind,
    op: CmpKind,
) -> Result<CrossUnitCmpPlan, UnitsAffineError> {
    match (&lhs_unit.form, &rhs_unit.form) {
        (UnitForm::Log { base: lb }, UnitForm::Log { base: rb })
            if lb == rb && lhs_unit.vec == rhs_unit.vec =>
        {
            Ok(CrossUnitCmpPlan {
                numeric_kind: num,
                strategy: CmpStrategy::SameUnit,
            })
        }
        (UnitForm::Log { base }, UnitForm::Linear) if rhs_unit.is_dimensionless_unkinded() => {
            let inner = print_canonical_base_form(
                &Unit::linear(lhs_unit.vec.clone(), None),
                registry,
                interner,
            );
            Err(UnitsAffineError::LogUnitError {
                op: "cmp",
                reason: "cannot compare a logarithmic unit against bare dimensionless `0`"
                    .to_owned(),
                repairs: vec![format!(
                    "y {} {}(1.0 with units(\"{inner}\"))",
                    op.symbol(),
                    log_fn_name(*base)
                )],
            })
        }
        (UnitForm::Linear, UnitForm::Log { base }) if lhs_unit.is_dimensionless_unkinded() => {
            let inner = print_canonical_base_form(
                &Unit::linear(rhs_unit.vec.clone(), None),
                registry,
                interner,
            );
            Err(UnitsAffineError::LogUnitError {
                op: "cmp",
                reason: "cannot compare bare dimensionless `0` against a logarithmic unit"
                    .to_owned(),
                repairs: vec![format!(
                    "{}(1.0 with units(\"{inner}\")) {} y",
                    log_fn_name(*base),
                    op.symbol()
                )],
            })
        }
        _ => Err(UnitsAffineError::LogUnitError {
            op: "cmp",
            reason: "logarithmic comparison requires matching base and inner unit".to_owned(),
            repairs: Vec::new(),
        }),
    }
}

fn plan_point_cmp(
    registry: &UnitRegistry,
    interner: &Interner,
    lhs_unit: &Unit,
    rhs_unit: &Unit,
    num: NumericKind,
) -> Result<CrossUnitCmpPlan, UnitsAffineError> {
    if lhs_unit == rhs_unit {
        return Ok(CrossUnitCmpPlan {
            numeric_kind: num,
            strategy: CmpStrategy::SameUnit,
        });
    }
    let (l_exp, l_uexp, l_off) = unit_affine_base_parts(registry, lhs_unit);
    let (r_exp, r_uexp, r_off) = unit_affine_base_parts(registry, rhs_unit);
    if l_exp.base_vec != r_exp.base_vec {
        let missing = r_exp.base_vec.div(&l_exp.base_vec);
        return Err(UnitsAffineError::IncompatibleDimensions {
            src: print_canonical_base_form(lhs_unit, registry, interner),
            dst: print_canonical_base_form(rhs_unit, registry, interner),
            missing_ratio: print_canonical_base_form(
                &Unit::linear(missing, None),
                registry,
                interner,
            ),
        });
    }
    let base_id = BaseExpansion {
        base_vec: l_exp.base_vec.clone(),
        rational_factor: Rat::one(),
        pi_power: l_exp.pi_power.clone(),
        fractional_factors: l_exp.fractional_factors.clone(),
    };
    let (Some(ls), Some(lu), Some(rs), Some(ru)) = (
        l_exp.rational_ratio_to(&base_id),
        l_uexp.rational_ratio_to(&base_id),
        r_exp.rational_ratio_to(&base_id),
        r_uexp.rational_ratio_to(&base_id),
    ) else {
        let src_s = print_canonical_base_form(lhs_unit, registry, interner);
        let dst_s = print_canonical_base_form(rhs_unit, registry, interner);
        return Err(UnitsAffineError::IrrationalConversion {
            src: src_s.clone(),
            dst: dst_s.clone(),
            factor_desc: "irrational point-unit ratio".to_owned(),
            repairs: vec![format!("a.to(\"{dst_s}\")"), format!("b.to(\"{src_s}\")")],
        });
    };
    Ok(CrossUnitCmpPlan {
        numeric_kind: num,
        strategy: CmpStrategy::AffinePointExact {
            lhs_scale: ls,
            lhs_offset: l_off.mul(&lu),
            rhs_scale: rs,
            rhs_offset: r_off.mul(&ru),
        },
    })
}

fn plan_linear_cmp(
    registry: &UnitRegistry,
    interner: &Interner,
    lhs_unit: &Unit,
    rhs_unit: &Unit,
    num: NumericKind,
) -> Result<CrossUnitCmpPlan, UnitsAffineError> {
    if lhs_unit.vec == rhs_unit.vec {
        return Ok(CrossUnitCmpPlan {
            numeric_kind: num,
            strategy: CmpStrategy::SameUnit,
        });
    }
    let l_exp = registry.expand_vec_to_base(&lhs_unit.vec);
    let r_exp = registry.expand_vec_to_base(&rhs_unit.vec);
    if l_exp.base_vec != r_exp.base_vec {
        let missing = r_exp.base_vec.div(&l_exp.base_vec);
        return Err(UnitsAffineError::IncompatibleDimensions {
            src: print_canonical_base_form(lhs_unit, registry, interner),
            dst: print_canonical_base_form(rhs_unit, registry, interner),
            missing_ratio: print_canonical_base_form(
                &Unit::linear(missing, None),
                registry,
                interner,
            ),
        });
    }
    let Some(ratio) = l_exp.rational_ratio_to(&r_exp) else {
        let ratio_exp = l_exp.mul_pow(&r_exp, &Rat::from_int(Int::from(-1)));
        let src_s = print_canonical_base_form(lhs_unit, registry, interner);
        let dst_s = print_canonical_base_form(rhs_unit, registry, interner);
        return Err(UnitsAffineError::IrrationalConversion {
            src: src_s.clone(),
            dst: dst_s.clone(),
            factor_desc: describe_irrational_factor(&ratio_exp),
            repairs: vec![format!("a.to(\"{dst_s}\")"), format!("b.to(\"{src_s}\")")],
        });
    };
    let strategy = if ratio == Rat::one() {
        CmpStrategy::SameUnit
    } else if *ratio.den_ref() == Int::one() {
        CmpStrategy::ScaleLhsByInt(ratio.num())
    } else if *ratio.num_ref() == Int::one() {
        CmpStrategy::ScaleRhsByInt(ratio.den())
    } else {
        CmpStrategy::ScaleBoth {
            lhs_mul: ratio.num(),
            rhs_mul: ratio.den(),
        }
    };
    Ok(CrossUnitCmpPlan {
        numeric_kind: num,
        strategy,
    })
}

/// Evaluates an exact cross-unit comparison (`§4.10`, `§4.11`) on concrete values.
pub fn eval_cross_unit_cmp(
    plan: &CrossUnitCmpPlan,
    lhs: &ConstNumericVal,
    rhs: &ConstNumericVal,
    op: CmpKind,
) -> Result<bool, UnitsAffineError> {
    if lhs.kind() != plan.numeric_kind || rhs.kind() != plan.numeric_kind {
        return Err(UnitsAffineError::NumericTypeMismatch {
            lhs: lhs.kind(),
            rhs: rhs.kind(),
            repairs: Vec::new(),
        });
    }
    let ord: Option<Ordering> = match (&plan.strategy, lhs, rhs) {
        (CmpStrategy::SameUnit, ConstNumericVal::Int(a), ConstNumericVal::Int(b)) => Some(a.cmp(b)),
        (CmpStrategy::SameUnit, ConstNumericVal::Rat(a), ConstNumericVal::Rat(b)) => Some(a.cmp(b)),
        (CmpStrategy::SameUnit, ConstNumericVal::F64(a), ConstNumericVal::F64(b)) => {
            a.get().partial_cmp(&b.get())
        }
        (CmpStrategy::SameUnit, ConstNumericVal::F32(a), ConstNumericVal::F32(b)) => {
            a.get().partial_cmp(&b.get())
        }
        (CmpStrategy::ScaleLhsByInt(p), a, b) => eval_scaled_ord(a, p, b, &Int::one()),
        (CmpStrategy::ScaleRhsByInt(q), a, b) => eval_scaled_ord(a, &Int::one(), b, q),
        (CmpStrategy::ScaleBoth { lhs_mul, rhs_mul }, a, b) => {
            eval_scaled_ord(a, lhs_mul, b, rhs_mul)
        }
        (
            CmpStrategy::AffinePointExact {
                lhs_scale,
                lhs_offset,
                rhs_scale,
                rhs_offset,
            },
            a,
            b,
        ) => eval_affine_ord(a, lhs_scale, lhs_offset, b, rhs_scale, rhs_offset),
        _ => None,
    };
    Ok(op.apply_ord(ord))
}

fn eval_scaled_ord(
    lhs: &ConstNumericVal,
    p: &Int,
    rhs: &ConstNumericVal,
    q: &Int,
) -> Option<Ordering> {
    match (lhs, rhs) {
        (ConstNumericVal::Int(a), ConstNumericVal::Int(b)) => Some(a.mul(p).cmp(&b.mul(q))),
        (ConstNumericVal::Rat(a), ConstNumericVal::Rat(b)) => Some(
            a.mul(&Rat::from_int(p.clone()))
                .cmp(&b.mul(&Rat::from_int(q.clone()))),
        ),
        (ConstNumericVal::F64(a), ConstNumericVal::F64(b)) => {
            cmp_float_scaled_f64(a.get(), p, b.get(), q)
        }
        (ConstNumericVal::F32(a), ConstNumericVal::F32(b)) => {
            cmp_float_scaled_f32(a.get(), p, b.get(), q)
        }
        _ => None,
    }
}

fn eval_affine_ord(
    lhs: &ConstNumericVal,
    s1: &Rat,
    o1: &Rat,
    rhs: &ConstNumericVal,
    s2: &Rat,
    o2: &Rat,
) -> Option<Ordering> {
    match (lhs, rhs) {
        (ConstNumericVal::Int(a), ConstNumericVal::Int(b)) => {
            let ar = Rat::from_int(a.clone()).mul(s1).add(o1);
            let br = Rat::from_int(b.clone()).mul(s2).add(o2);
            Some(ar.cmp(&br))
        }
        (ConstNumericVal::Rat(a), ConstNumericVal::Rat(b)) => {
            Some(a.mul(s1).add(o1).cmp(&b.mul(s2).add(o2)))
        }
        (ConstNumericVal::F64(a), ConstNumericVal::F64(b)) => {
            cmp_float_affine_f64(a.get(), s1, o1, b.get(), s2, o2)
        }
        (ConstNumericVal::F32(a), ConstNumericVal::F32(b)) => {
            cmp_float_affine_f32(a.get(), s1, o1, b.get(), s2, o2)
        }
        _ => None,
    }
}

pub(crate) fn point_vs_non_point_cmp_err(
    registry: &UnitRegistry,
    interner: &Interner,
    pt: &Unit,
    op: CmpKind,
    point_on_left: bool,
) -> UnitsAffineError {
    let pt_s = print_canonical_base_form(pt, registry, interner);
    let under_s = if let UnitForm::Point { axis, .. } = pt.form
        && let Some(res) = registry.resolved_by_axis(axis)
    {
        print_canonical_base_form(&res.underlying_linear, registry, interner)
    } else {
        "K".to_owned()
    };
    let sym = op.symbol();
    let repairs = if point_on_left {
        vec![
            format!("t.to(\"{under_s}\") {sym} x"),
            format!("t {sym} x.to(\"{pt_s}\")"),
        ]
    } else {
        vec![
            format!("x {sym} t.to(\"{under_s}\")"),
            format!("x.to(\"{pt_s}\") {sym} t"),
        ]
    };
    UnitsAffineError::CrossUnitCmpError {
        reason: format!("cannot compare point reading `{pt_s}` directly with non-point unit"),
        repairs,
    }
}

fn mismatched_numeric_repairs(
    lhs: NumericKind,
    rhs: NumericKind,
    int_bounds: Option<(&Int, &Int)>,
) -> Vec<String> {
    let float_kind = match (lhs, rhs) {
        (NumericKind::Int, f) | (f, NumericKind::Int) if f.is_float() => Some(f),
        _ => None,
    };
    if let Some(fk) = float_kind {
        let max_exact = if fk == NumericKind::F64 {
            Int::from(1i64 << 53)
        } else {
            Int::from(1i64 << 24)
        };
        let min_exact = max_exact.neg();
        if let Some((lo, hi)) = int_bounds
            && *lo >= min_exact
            && *hi <= max_exact
        {
            return vec![format!("{}(x)", fk.name()), "compare in `rat`".to_owned()];
        }
        return vec!["compare in `rat`".to_owned()];
    }
    vec!["convert both operands to one numeric type".to_owned()]
}

pub(crate) fn log_fn_name(base: LogBase) -> &'static str {
    match base {
        LogBase::Natural => "log",
        LogBase::Base2 => "log2",
        LogBase::Base10 => "log10",
    }
}

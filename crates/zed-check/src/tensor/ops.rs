//! Tensor and linear-algebra operator checking (`+`, `-`, unary `-`, scalar
//! scaling, binary `*` refusal with repairs, `matmul`, `dot`, `norm`, `cross`,
//! `inv`, `solve`) combining shape unification and per-level unit algebra (`§8.4`).

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, RepairOption, RepairSafety};
use zed_domains::shapes::{
    ShapeError, ShapeUnifier, TensorShape, check_cross_shapes, check_dot_shapes,
    check_entrywise_shapes, check_inv_shape, check_matmul_shapes, check_norm_shape,
    check_solve_shapes,
};
use zed_domains::units::{Unit, UnitOp};
use zed_intern::Interner;
use zed_span::Span;

use crate::unit_check::UnitCheckEnv;

use super::units::{
    LevelUnitMap, TensorType, check_contracted_level_units, check_uniform_single_map, eval_unit_op,
    unit_div, unit_mul,
};
use super::units_entry::check_entrywise_units_equal;
use super::{
    E_TENSOR_BINARY_MUL, E_TENSOR_CARRIER_ERROR, E_TENSOR_CROSS_DIM, E_TENSOR_INVALID_DIM,
    E_TENSOR_NONLINEAR_OBLIGATION, E_TENSOR_SHAPE_MISMATCH,
};

/// Scalar carrier type for tensor elements (`§8.4`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TensorCarrier {
    /// Arbitrary-precision integer `int`.
    Int,
    /// Exact rational `rat`.
    Rat,
    /// IEEE binary64 `f64`.
    F64,
    /// IEEE binary32 `f32`.
    F32,
    /// IEEE binary16 `f16`.
    F16,
    /// Brain floating-point `bf16`.
    Bf16,
    /// Complex division algebra `complex`.
    Complex,
    /// Quaternion division algebra `quat` (non-commutative).
    Quat,
    /// Octonion division algebra `oct` (non-associative; no `inv`/`solve`).
    Oct,
}

impl TensorCarrier {
    /// Returns `true` iff `solve` and `inv` are defined over this carrier
    /// (`§8.4`: `rat`, floats, `complex`, and `quat` — never `oct` or `int`).
    #[must_use]
    pub const fn supports_inv_solve(self) -> bool {
        matches!(
            self,
            Self::Rat | Self::F64 | Self::F32 | Self::F16 | Self::Bf16 | Self::Complex | Self::Quat
        )
    }

    /// Returns `true` iff scalar multiplication is non-commutative (`s * v != v * s`).
    #[must_use]
    pub const fn is_non_commutative(self) -> bool {
        matches!(self, Self::Quat | Self::Oct)
    }

    /// Canonical Zed carrier spelling.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Int => "int",
            Self::Rat => "rat",
            Self::F64 => "f64",
            Self::F32 => "f32",
            Self::F16 => "f16",
            Self::Bf16 => "bf16",
            Self::Complex => "complex",
            Self::Quat => "quat",
            Self::Oct => "oct",
        }
    }
}

/// Entrywise binary tensor operator (`+` or `-`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EntrywiseOp {
    /// Entrywise addition `u + v`.
    Add,
    /// Entrywise subtraction `u - v`.
    Sub,
}

/// Scalar scaling operation (`s * v`, `v * s`, or `v / s`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ScalarScaleOp {
    /// Left scalar scaling `s * v`.
    LeftMul,
    /// Right scalar scaling `v * s`.
    RightMul,
    /// Right scalar division `v / s`.
    RightDiv,
}

/// Converts a domain [`ShapeError`] into a structured [`DiagDoc`] with permanent
/// diagnostic code (`E_TENSOR_*`).
#[must_use]
pub fn shape_error_to_diag(err: ShapeError, span: Span) -> DiagDoc {
    match err {
        ShapeError::NegativeExtent { .. } | ShapeError::NonIntegerExtent { .. } => {
            DiagDoc::error(E_TENSOR_INVALID_DIM, span, err.to_string())
        }
        ShapeError::CrossDimensionInvalid { .. } => {
            DiagDoc::error(E_TENSOR_CROSS_DIM, span, err.to_string())
        }
        ShapeError::StructuralRefusal { obligation } => DiagDoc::error(
            E_TENSOR_NONLINEAR_OBLIGATION,
            span,
            format!(
                "nonlinear/coupled tensor shape requires proof obligation: {}",
                obligation.obligation
            ),
        )
        .with_note(obligation.refusal.to_string()),
        ShapeError::RankMismatch { .. }
        | ShapeError::DimensionMismatch { .. }
        | ShapeError::UnsatConstraints { .. }
        | ShapeError::RankTooLow { .. }
        | ShapeError::NonInvertibleRank { .. } => {
            DiagDoc::error(E_TENSOR_SHAPE_MISMATCH, span, err.to_string())
        }
    }
}

fn map_shape_err<T>(res: Result<T, ShapeError>, span: Span) -> Result<T, Box<DiagDoc>> {
    match res {
        Ok(v) => Ok(v),
        Err(e) => Err(Box::new(shape_error_to_diag(e, span))),
    }
}

/// Checks entrywise `+` or `-` between two tensors (`§8.4`): exact carrier,
/// exact invariant shape, and identical entry units.
pub fn check_tensor_entrywise(
    unifier: &mut ShapeUnifier,
    env: &UnitCheckEnv,
    _op: EntrywiseOp,
    lhs: &TensorType,
    rhs: &TensorType,
    interner: &Interner,
    span: Span,
) -> Result<TensorType, Box<DiagDoc>> {
    check_same_carrier(lhs.carrier, rhs.carrier, "entrywise tensor op", span)?;
    lhs.validate_level_units(span)?;
    rhs.validate_level_units(span)?;
    let shape = map_shape_err(
        check_entrywise_shapes(unifier, &lhs.shape, &rhs.shape),
        span,
    )?;
    check_entrywise_units_equal(env, lhs, rhs, interner, span)?;
    Ok(TensorType {
        carrier: lhs.carrier,
        shape,
        leaf_unit: lhs.leaf_unit.clone(),
        level_units: lhs.level_units.clone(),
    })
}

/// Checks unary negation `-v` on a tensor (preserves carrier, shape, and linear units;
/// rejects affine point and logarithmic units per `UnitOp::Neg`).
pub fn check_tensor_neg(v: &TensorType, span: Span) -> Result<TensorType, Box<DiagDoc>> {
    map_shape_err(v.shape.validate_static_nonneg(), span)?;
    v.validate_level_units(span)?;
    let has_non_linear = !v.leaf_unit.is_linear()
        || v.level_units
            .iter()
            .flatten()
            .any(|m| m.key_units.iter().any(|u| !u.is_linear()));
    if has_non_linear {
        return Err(Box::new(DiagDoc::error(
            super::E_TENSOR_LEVEL_UNIT_ERROR,
            span,
            "unary `-` requires linear (non-point, non-log) tensor units",
        )));
    }
    Ok(v.clone())
}

/// Checks scalar scaling `s * v`, `v * s`, or `v / s` (`§8.4`).
pub fn check_tensor_scalar_scale(
    env: &UnitCheckEnv,
    op: ScalarScaleOp,
    tensor: &TensorType,
    scalar_carrier: TensorCarrier,
    scalar_unit: &Unit,
    span: Span,
) -> Result<TensorType, Box<DiagDoc>> {
    check_same_carrier(
        tensor.carrier,
        scalar_carrier,
        "scalar tensor scaling",
        span,
    )?;
    map_shape_err(tensor.shape.validate_static_nonneg(), span)?;
    tensor.validate_level_units(span)?;
    let leaf_unit = match op {
        ScalarScaleOp::LeftMul => unit_mul(env, scalar_unit, &tensor.leaf_unit, span)?,
        ScalarScaleOp::RightMul => unit_mul(env, &tensor.leaf_unit, scalar_unit, span)?,
        ScalarScaleOp::RightDiv => unit_div(env, &tensor.leaf_unit, scalar_unit, span)?,
    };
    Ok(TensorType {
        carrier: tensor.carrier,
        shape: tensor.shape.clone(),
        leaf_unit,
        level_units: tensor.level_units.clone(),
    })
}

/// Rejects binary `*` between two tensors (`§8.4`) with actionable repairs
/// for `dot`, `matmul`, `cross`, and elementwise Hadamard `into`.
#[must_use]
pub fn check_tensor_binary_mul_rejected(lhs: &TensorType, rhs: &TensorType, span: Span) -> DiagDoc {
    let mut doc = DiagDoc::error(
        E_TENSOR_BINARY_MUL,
        span,
        format!(
            "binary `*` is not defined between rank-{} and rank-{} tensors (use explicit `matmul`, `dot`, `cross`, or elementwise `into`)",
            lhs.shape.rank(),
            rhs.shape.rank()
        ),
    )
    .with_repair(
        RepairOption::single(span, "matmul(u, v)", "tensor contraction `matmul(u, v)`")
            .with_safety(RepairSafety::BehaviorPreserving),
    )
    .with_repair(
        RepairOption::single(span, "dot(u, v)", "inner / Frobenius product `dot(u, v)`")
            .with_safety(RepairSafety::BehaviorPreserving),
    )
    .with_repair(
        RepairOption::single(
            span,
            "(u, v) into (i -> u[i] * v[i])",
            "elementwise Hadamard product `(u, v) into (i -> u[i] * v[i])`",
        )
        .with_safety(RepairSafety::BehaviorPreserving),
    );
    if lhs.shape.rank() == 1 && rhs.shape.rank() == 1 {
        doc = doc.with_repair(
            RepairOption::single(span, "cross(u, v)", "3D/7D cross product `cross(u, v)`")
                .with_safety(RepairSafety::BehaviorPreserving),
        );
    }
    doc
}

/// Checks tensor contraction `matmul(a, b)` (`§8.4`):
/// unifies contracted inner axis `c`, requires every contracted index `j` to yield
/// an identical product unit, and produces shape `(r1..rp, k1..kq)`.
pub fn check_tensor_matmul(
    unifier: &mut ShapeUnifier,
    env: &UnitCheckEnv,
    lhs: &TensorType,
    rhs: &TensorType,
    interner: &Interner,
    span: Span,
) -> Result<TensorType, Box<DiagDoc>> {
    check_same_carrier(lhs.carrier, rhs.carrier, "matmul", span)?;
    lhs.validate_level_units(span)?;
    rhs.validate_level_units(span)?;
    let (shape, _contracted) =
        map_shape_err(check_matmul_shapes(unifier, &lhs.shape, &rhs.shape), span)?;
    let p = lhs.shape.rank() - 1;
    let contracted_u = check_contracted_level_units(
        env,
        lhs.level_units[p].as_ref(),
        rhs.level_units[0].as_ref(),
        "matmul",
        interner,
        span,
    )?;
    let lr_leaf = unit_mul(env, &lhs.leaf_unit, &rhs.leaf_unit, span)?;
    let leaf_unit = unit_mul(env, &lr_leaf, &contracted_u, span)?;
    let mut level_units = Vec::with_capacity(p + rhs.shape.rank() - 1);
    level_units.extend_from_slice(&lhs.level_units[..p]);
    level_units.extend_from_slice(&rhs.level_units[1..]);
    Ok(TensorType {
        carrier: lhs.carrier,
        shape,
        leaf_unit,
        level_units,
    })
}

/// Checks inner / Frobenius product `dot(u, v)` (`§8.4`), returning a rank-0 scalar tensor.
pub fn check_tensor_dot(
    unifier: &mut ShapeUnifier,
    env: &UnitCheckEnv,
    lhs: &TensorType,
    rhs: &TensorType,
    interner: &Interner,
    span: Span,
) -> Result<TensorType, Box<DiagDoc>> {
    check_same_carrier(lhs.carrier, rhs.carrier, "dot", span)?;
    lhs.validate_level_units(span)?;
    rhs.validate_level_units(span)?;
    let shape = map_shape_err(check_dot_shapes(unifier, &lhs.shape, &rhs.shape), span)?;
    let mut acc_u = unit_mul(env, &lhs.leaf_unit, &rhs.leaf_unit, span)?;
    for (lm, rm) in lhs.level_units.iter().zip(&rhs.level_units) {
        let axis_u =
            check_contracted_level_units(env, lm.as_ref(), rm.as_ref(), "dot", interner, span)?;
        acc_u = unit_mul(env, &acc_u, &axis_u, span)?;
    }
    Ok(TensorType {
        carrier: lhs.carrier,
        shape,
        leaf_unit: acc_u,
        level_units: Vec::new(),
    })
}

/// Checks `norm(u)` (`sqrt(re(dot(u, u)))`, `§8.4`), returning a rank-0 scalar tensor.
pub fn check_tensor_norm(
    env: &UnitCheckEnv,
    u: &TensorType,
    interner: &Interner,
    span: Span,
) -> Result<TensorType, Box<DiagDoc>> {
    u.validate_level_units(span)?;
    let shape = map_shape_err(check_norm_shape(&u.shape), span)?;
    let mut entry_u = u.leaf_unit.clone();
    for map in u.level_units.iter().flatten() {
        let uniform = check_uniform_single_map(env, map, "norm", interner, span)?;
        entry_u = unit_mul(env, &entry_u, &uniform, span)?;
    }
    let sq = unit_mul(env, &entry_u, &entry_u, span)?;
    let out_u = eval_unit_op(env, &UnitOp::Sqrt, &[&sq], span)?;
    Ok(TensorType {
        carrier: u.carrier,
        shape,
        leaf_unit: out_u,
        level_units: Vec::new(),
    })
}

/// Checks 3D / 7D cross product `cross(u, v)` (`§8.4`, Hurwitz's theorem).
pub fn check_tensor_cross(
    unifier: &mut ShapeUnifier,
    env: &UnitCheckEnv,
    lhs: &TensorType,
    rhs: &TensorType,
    interner: &Interner,
    span: Span,
) -> Result<TensorType, Box<DiagDoc>> {
    check_same_carrier(lhs.carrier, rhs.carrier, "cross", span)?;
    lhs.validate_level_units(span)?;
    rhs.validate_level_units(span)?;
    let shape = map_shape_err(check_cross_shapes(unifier, &lhs.shape, &rhs.shape), span)?;
    let lu = match &lhs.level_units[0] {
        Some(m) => {
            let u0 = check_uniform_single_map(env, m, "cross", interner, span)?;
            unit_mul(env, &lhs.leaf_unit, &u0, span)?
        }
        None => lhs.leaf_unit.clone(),
    };
    let ru = match &rhs.level_units[0] {
        Some(m) => {
            let u0 = check_uniform_single_map(env, m, "cross", interner, span)?;
            unit_mul(env, &rhs.leaf_unit, &u0, span)?
        }
        None => rhs.leaf_unit.clone(),
    };
    let leaf_unit = unit_mul(env, &lu, &ru, span)?;
    Ok(TensorType {
        carrier: lhs.carrier,
        shape,
        leaf_unit,
        level_units: vec![None],
    })
}

/// Checks `inv(a)` on a `2m`-level square operator (`§8.4`):
/// requires `rat`, float, `complex`, or `quat` (never `oct`), transposes output
/// and input axis groups (`r -> c -> T` becomes `c -> r -> T`), and computes
/// exact inverted units `C(c)^{-1} * R(r)^{-1}` (plus `leaf_unit^{-1}`).
pub fn check_tensor_inv(
    unifier: &mut ShapeUnifier,
    env: &UnitCheckEnv,
    a: &TensorType,
    span: Span,
) -> Result<TensorType, Box<DiagDoc>> {
    check_inv_carrier(a.carrier, "inv", span)?;
    a.validate_level_units(span)?;
    let shape = map_shape_err(check_inv_shape(unifier, &a.shape), span)?;
    let leaf_unit = unit_div(env, &Unit::one(), &a.leaf_unit, span)?;
    let m = a.shape.rank() / 2;
    let mut inv_levels: Vec<Option<LevelUnitMap>> = Vec::with_capacity(a.shape.rank());
    for opt_map in a.level_units[m..].iter().chain(&a.level_units[..m]) {
        match opt_map {
            Some(map) => inv_levels.push(Some(map.invert(env, span)?)),
            None => inv_levels.push(None),
        }
    }
    Ok(TensorType {
        carrier: a.carrier,
        shape,
        leaf_unit,
        level_units: inv_levels,
    })
}

/// Checks linear system `solve(a, b)` (`§8.4`) over `rat`, float, `complex`, or `quat`
/// (never `oct`): validates `a` (`2m`-level square operator) against `b` (`(r1..rm, k1..kq)`),
/// enforces compatible row units `R(r)^{-1} * B_row(r)` across every contracted axis,
/// and returns `(c1..cm, k1..kq)` with exact units `C(c)^{-1} * ...`.
pub fn check_tensor_solve(
    unifier: &mut ShapeUnifier,
    env: &UnitCheckEnv,
    a: &TensorType,
    b: &TensorType,
    interner: &Interner,
    span: Span,
) -> Result<TensorType, Box<DiagDoc>> {
    check_inv_carrier(a.carrier, "solve", span)?;
    check_same_carrier(a.carrier, b.carrier, "solve", span)?;
    a.validate_level_units(span)?;
    b.validate_level_units(span)?;
    let shape: TensorShape = map_shape_err(check_solve_shapes(unifier, &a.shape, &b.shape), span)?;
    let m = a.shape.rank() / 2;
    let mut leaf_unit = unit_div(env, &b.leaf_unit, &a.leaf_unit, span)?;
    for i in 0..m {
        let inv_row = match &a.level_units[i] {
            Some(rm) => Some(rm.invert(env, span)?),
            None => None,
        };
        let row_factor = check_contracted_level_units(
            env,
            inv_row.as_ref(),
            b.level_units[i].as_ref(),
            "solve",
            interner,
            span,
        )?;
        leaf_unit = unit_mul(env, &leaf_unit, &row_factor, span)?;
    }
    let mut level_units: Vec<Option<LevelUnitMap>> = Vec::with_capacity(shape.rank());
    for opt_map in &a.level_units[m..] {
        match opt_map {
            Some(map) => level_units.push(Some(map.invert(env, span)?)),
            None => level_units.push(None),
        }
    }
    level_units.extend_from_slice(&b.level_units[m..]);
    Ok(TensorType {
        carrier: a.carrier,
        shape,
        leaf_unit,
        level_units,
    })
}

fn check_same_carrier(
    lhs: TensorCarrier,
    rhs: TensorCarrier,
    op: &str,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    if lhs != rhs {
        return Err(Box::new(DiagDoc::error(
            E_TENSOR_CARRIER_ERROR,
            span,
            format!(
                "{op}: scalar carrier mismatch (`{}` vs `{}`)",
                lhs.as_str(),
                rhs.as_str()
            ),
        )));
    }
    Ok(())
}

fn check_inv_carrier(carrier: TensorCarrier, op: &str, span: Span) -> Result<(), Box<DiagDoc>> {
    if !carrier.supports_inv_solve() {
        return Err(Box::new(DiagDoc::error(
            E_TENSOR_CARRIER_ERROR,
            span,
            format!(
                "`{op}` is not defined over `{}` (supported carriers: `rat`, floats, `complex`, `quat`; never `oct` or `int`)",
                carrier.as_str()
            ),
        )));
    }
    Ok(())
}

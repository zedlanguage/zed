//! Matrix operator checking (`transpose`, `trace`, `det`, `cholesky`, `solve`,
//! `inv`) combining dependent squareness unification, physical unit algebra,
//! scalar carrier validation, and structured matrix dispatch (`R6-02a/linalg-ops`,
//! `design/04-05 §8.4`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::shapes::{ShapeUnifier, TensorShape};
use zed_domains::units::{Unit, UnitOp};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::Span;

use crate::tensor::ops::{TensorCarrier, check_tensor_inv, check_tensor_solve};
use crate::tensor::units::{LevelUnitMap, TensorType, eval_unit_op, static_usize, unit_mul};
use crate::unit_check::UnitCheckEnv;

use super::contraction::{CheckedLinalgResult, map_shape};
use super::dispatch::{LinalgOpKind, plan_dispatch};
use super::structure::StructuredMatrixKind;
use super::{E_LINALG_CARRIER_ERROR, E_LINALG_SHAPE_MISMATCH, E_LINALG_UNIT_MISMATCH};

fn unify_square_rank2(
    unifier: &mut ShapeUnifier,
    mat: &TensorType,
    op_name: &str,
    span: Span,
) -> Result<TensorShape, Box<DiagDoc>> {
    if mat.shape.rank() != 2 {
        return Err(Box::new(DiagDoc::error(
            E_LINALG_SHAPE_MISMATCH,
            span,
            format!(
                "`{op_name}` requires a square rank-2 matrix, found rank `{}`",
                mat.shape.rank(),
            ),
        )));
    }
    if mat.shape.axes[0].extent != mat.shape.axes[1].extent {
        map_shape(
            unifier.unify_size(0, &mat.shape.axes[0].extent, &mat.shape.axes[1].extent),
            span,
        )?;
    }
    let ext = if mat.shape.axes[0].extent.as_const().is_some() {
        mat.shape.axes[0].extent.clone()
    } else {
        mat.shape.axes[1].extent.clone()
    };
    let mut axes = mat.shape.axes.clone();
    axes[0].extent = ext.clone();
    axes[1].extent = ext;
    map_shape(TensorShape::new(axes), span)
}

/// Checks matrix transpose `transpose([T; b..., m, n]) -> [T; b..., n, m]`
/// preserving per-level unit maps and applying [`super::closure_transpose`].
pub fn check_transpose(
    mat: &TensorType,
    mat_struct: StructuredMatrixKind,
    span: Span,
) -> Result<CheckedLinalgResult, Box<DiagDoc>> {
    mat.validate_level_units(span)?;
    let rank = mat.shape.rank();
    if rank < 2 {
        return Err(Box::new(DiagDoc::error(
            E_LINALG_SHAPE_MISMATCH,
            span,
            format!("`transpose` requires a tensor of rank >= 2, found rank `{rank}`"),
        )));
    }
    let mut axes = mat.shape.axes.clone();
    let mut level_units = mat.level_units.clone();
    axes.swap(rank - 2, rank - 1);
    level_units.swap(rank - 2, rank - 1);
    let shape = map_shape(TensorShape::new(axes), span)?;
    let dispatch = plan_dispatch(LinalgOpKind::Transpose, mat_struct, None, true);
    Ok(CheckedLinalgResult {
        tensor: TensorType {
            carrier: mat.carrier,
            shape,
            leaf_unit: mat.leaf_unit.clone(),
            level_units,
        },
        dispatch,
    })
}

/// Checks matrix trace `trace([T; n, n]) -> T`, enforcing squareness and uniform
/// diagonal entry units `leaf_unit * R[i] * C[i]` across all `i in 0..n`.
pub fn check_trace(
    unifier: &mut ShapeUnifier,
    env: &UnitCheckEnv,
    mat: &TensorType,
    mat_struct: StructuredMatrixKind,
    interner: &Interner,
    span: Span,
) -> Result<CheckedLinalgResult, Box<DiagDoc>> {
    mat.validate_level_units(span)?;
    let _sq = unify_square_rank2(unifier, mat, "trace", span)?;
    let diag_unit = check_diagonal_uniform_unit(env, mat, interner, span)?;
    let dispatch = plan_dispatch(LinalgOpKind::Trace, mat_struct, None, true);
    Ok(CheckedLinalgResult {
        tensor: TensorType {
            carrier: mat.carrier,
            shape: TensorShape::scalar(),
            leaf_unit: diag_unit,
            level_units: Vec::new(),
        },
        dispatch,
    })
}

fn check_diagonal_uniform_unit(
    env: &UnitCheckEnv,
    mat: &TensorType,
    interner: &Interner,
    span: Span,
) -> Result<Unit, Box<DiagDoc>> {
    match (mat.level_units[0].as_ref(), mat.level_units[1].as_ref()) {
        (None, None) => Ok(mat.leaf_unit.clone()),
        (Some(r), None) => uniform_diag_single(env, &mat.leaf_unit, r, interner, span),
        (None, Some(c)) => uniform_diag_single(env, &mat.leaf_unit, c, interner, span),
        (Some(r), Some(c)) => {
            let first = unit_mul(env, &r.key_units[0], &c.key_units[0], span)?;
            for i in 1..r.len() {
                let cur = unit_mul(env, &r.key_units[i], &c.key_units[i], span)?;
                if cur != first {
                    return Err(Box::new(DiagDoc::error(
                        E_LINALG_UNIT_MISMATCH,
                        span,
                        format!(
                            "`trace` diagonal entry {i} has unit `{}`, expected `{}`",
                            env.format_unit_diag(&cur, interner),
                            env.format_unit_diag(&first, interner),
                        ),
                    )));
                }
            }
            unit_mul(env, &mat.leaf_unit, &first, span)
        }
    }
}

fn uniform_diag_single(
    env: &UnitCheckEnv,
    leaf: &Unit,
    map: &LevelUnitMap,
    interner: &Interner,
    span: Span,
) -> Result<Unit, Box<DiagDoc>> {
    let first = &map.key_units[0];
    for (i, cur) in map.key_units.iter().enumerate().skip(1) {
        if cur != first {
            return Err(Box::new(DiagDoc::error(
                E_LINALG_UNIT_MISMATCH,
                span,
                format!(
                    "`trace` diagonal entry {i} has unit `{}`, expected `{}`",
                    env.format_unit_diag(cur, interner),
                    env.format_unit_diag(first, interner),
                ),
            )));
        }
    }
    unit_mul(env, leaf, first, span)
}

/// Checks matrix determinant `det([T; n, n]) -> T`, enforcing squareness,
/// associative carrier (rejects `oct`), and exact physical unit `leaf^n * Π R[i] * Π C[j]`.
pub fn check_det(
    unifier: &mut ShapeUnifier,
    env: &UnitCheckEnv,
    mat: &TensorType,
    mat_struct: StructuredMatrixKind,
    span: Span,
) -> Result<CheckedLinalgResult, Box<DiagDoc>> {
    mat.validate_level_units(span)?;
    if matches!(mat.carrier, TensorCarrier::Oct | TensorCarrier::Quat) {
        return Err(Box::new(DiagDoc::error(
            E_LINALG_CARRIER_ERROR,
            span,
            format!(
                "`det` requires a commutative scalar carrier, found `{}`",
                mat.carrier.as_str(),
            ),
        )));
    }
    let sq = unify_square_rank2(unifier, mat, "det", span)?;
    let one = Unit::one();
    let mut det_unit = if mat.leaf_unit == one {
        one
    } else {
        let Some(n) = static_usize(&sq.axes[0].extent) else {
            return Err(Box::new(DiagDoc::error(
                E_LINALG_UNIT_MISMATCH,
                span,
                "`det` on a non-dimensionless matrix requires a compile-time static extent `n` to compute `unit^n`",
            )));
        };
        let exp = Rat::from_int(Int::from(i64::try_from(n).unwrap_or(0)));
        eval_unit_op(
            env,
            &UnitOp::Pow {
                const_exp: Some(exp),
            },
            &[&mat.leaf_unit, &one],
            span,
        )?
    };
    for map in mat.level_units.iter().flatten() {
        for u in &map.key_units {
            det_unit = unit_mul(env, &det_unit, u, span)?;
        }
    }
    let dispatch = plan_dispatch(LinalgOpKind::Det, mat_struct, None, true);
    Ok(CheckedLinalgResult {
        tensor: TensorType {
            carrier: mat.carrier,
            shape: TensorShape::scalar(),
            leaf_unit: det_unit,
            level_units: Vec::new(),
        },
        dispatch,
    })
}

/// Checks Cholesky factorization `cholesky([T; n, n]) -> LowerTriangular([T; n, n])`,
/// requiring squareness, real/complex field carrier, exact `sqrt` unit factorability,
/// and eliding `#notPositiveDefinite` when `mat_struct == Spd`.
pub fn check_cholesky(
    unifier: &mut ShapeUnifier,
    env: &UnitCheckEnv,
    mat: &TensorType,
    mat_struct: StructuredMatrixKind,
    interner: &Interner,
    span: Span,
) -> Result<CheckedLinalgResult, Box<DiagDoc>> {
    mat.validate_level_units(span)?;
    if !matches!(
        mat.carrier,
        TensorCarrier::F64
            | TensorCarrier::F32
            | TensorCarrier::F16
            | TensorCarrier::Bf16
            | TensorCarrier::Complex
    ) {
        return Err(Box::new(DiagDoc::error(
            E_LINALG_CARRIER_ERROR,
            span,
            format!(
                "`cholesky` requires a floating-point or complex scalar carrier, found `{}`",
                mat.carrier.as_str(),
            ),
        )));
    }
    let sq = unify_square_rank2(unifier, mat, "cholesky", span)?;
    let root_leaf = eval_unit_op(env, &UnitOp::Sqrt, &[&mat.leaf_unit], span).map_err(|_| {
        Box::new(DiagDoc::error(
            E_LINALG_UNIT_MISMATCH,
            span,
            format!(
                "`cholesky` requires a unit admitting an exact square root, found `{}`",
                env.format_unit_diag(&mat.leaf_unit, interner),
            ),
        ))
    })?;
    let level_units = check_cholesky_level_units(mat, span)?;
    let dispatch = plan_dispatch(LinalgOpKind::Cholesky, mat_struct, None, true);
    Ok(CheckedLinalgResult {
        tensor: TensorType {
            carrier: mat.carrier,
            shape: sq,
            leaf_unit: root_leaf,
            level_units,
        },
        dispatch,
    })
}

fn check_cholesky_level_units(
    mat: &TensorType,
    span: Span,
) -> Result<Vec<Option<LevelUnitMap>>, Box<DiagDoc>> {
    match (mat.level_units[0].as_ref(), mat.level_units[1].as_ref()) {
        (None, None) => Ok(vec![None, None]),
        (Some(r), Some(c)) if r == c => Ok(vec![Some(r.clone()), None]),
        _ => Err(Box::new(DiagDoc::error(
            E_LINALG_UNIT_MISMATCH,
            span,
            "`cholesky` requires symmetric row/column level unit maps `L * L^T`",
        ))),
    }
}

/// Checks linear solve `solve(A, b)` delegating exact shape, carrier, and
/// inverted per-level unit algebra to [`check_tensor_solve`], then attaching
/// structured dispatch (`DiagonalScale`, `ForwardSubstitution`, `BackSubstitution`,
/// `OrthogonalTranspose`, `UnitaryConjTranspose`, `CholeskySolve`, `BandedLu`,
/// `DenseLuPartialPivot`) and elided failure atoms.
pub fn check_solve_op(
    unifier: &mut ShapeUnifier,
    env: &UnitCheckEnv,
    lhs: &TensorType,
    rhs: &TensorType,
    lhs_struct: StructuredMatrixKind,
    interner: &Interner,
    span: Span,
) -> Result<CheckedLinalgResult, Box<DiagDoc>> {
    let tensor = check_tensor_solve(unifier, env, lhs, rhs, interner, span)?;
    let dispatch = plan_dispatch(LinalgOpKind::Solve, lhs_struct, None, true);
    Ok(CheckedLinalgResult { tensor, dispatch })
}

/// Checks matrix inverse `inv(A)` delegating exact shape, carrier, and
/// inverted per-level unit algebra to [`check_tensor_inv`], then attaching
/// structured dispatch and [`super::closure_inv`] output structure.
pub fn check_inv_op(
    unifier: &mut ShapeUnifier,
    env: &UnitCheckEnv,
    mat: &TensorType,
    mat_struct: StructuredMatrixKind,
    span: Span,
) -> Result<CheckedLinalgResult, Box<DiagDoc>> {
    let tensor = check_tensor_inv(unifier, env, mat, span)?;
    let dispatch = plan_dispatch(LinalgOpKind::Inv, mat_struct, None, true);
    Ok(CheckedLinalgResult { tensor, dispatch })
}

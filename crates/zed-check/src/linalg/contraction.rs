//! Tensor contraction checking: batched `matmul`, `matvec`, `outer`, `dot`,
//! Hurwitz 3D/7D `cross`, `norm2`, and `frobeniusNorm` (`R6-02a/linalg-ops`,
//! `design/04-05 §8.4`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::shapes::{ShapeAxis, ShapeUnifier, SizeExpr, TensorShape};
use zed_intern::Interner;
use zed_span::Span;

use crate::tensor::ops::{
    TensorCarrier, check_tensor_cross, check_tensor_dot, check_tensor_matmul, check_tensor_norm,
    shape_error_to_diag,
};
use crate::tensor::units::{
    LevelUnitMap, TensorType, check_contracted_level_units, static_usize, unit_mul,
};
use crate::unit_check::UnitCheckEnv;

use super::dispatch::{
    ComplexityClass, FailureAtomSet, LinalgAlgorithm, LinalgDispatchPlan, LinalgOpKind,
    plan_dispatch,
};
use super::structure::StructuredMatrixKind;
use super::{E_LINALG_CARRIER_ERROR, E_LINALG_CROSS_DIM, E_LINALG_SHAPE_MISMATCH};

/// Result of checking any linear-algebra operation: exact result [`TensorType`]
/// paired with its static [`LinalgDispatchPlan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedLinalgResult {
    /// Checked result carrier, dependent shape, leaf unit, and per-level unit maps.
    pub tensor: TensorType,
    /// Selected specialized kernel, complexity class, output structure, and failure atoms.
    pub dispatch: LinalgDispatchPlan,
}

pub(super) fn check_same_carrier(
    lhs: TensorCarrier,
    rhs: TensorCarrier,
    op_name: &str,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    if lhs == rhs {
        Ok(())
    } else {
        Err(Box::new(DiagDoc::error(
            E_LINALG_CARRIER_ERROR,
            span,
            format!(
                "`{op_name}` requires identical scalar carriers, found `{}` and `{}`",
                lhs.as_str(),
                rhs.as_str(),
            ),
        )))
    }
}

pub(super) fn map_shape<T>(
    res: Result<T, zed_domains::shapes::ShapeError>,
    span: Span,
) -> Result<T, Box<DiagDoc>> {
    res.map_err(|e| Box::new(shape_error_to_diag(e, span)))
}

pub(super) fn unify_axis_pair(
    unifier: &mut ShapeUnifier,
    axis_idx: usize,
    a: &ShapeAxis,
    b: &ShapeAxis,
    span: Span,
) -> Result<ShapeAxis, Box<DiagDoc>> {
    if a.extent != b.extent {
        map_shape(unifier.unify_size(axis_idx, &a.extent, &b.extent), span)?;
    }
    let extent = if a.extent.as_const().is_some() {
        a.extent.clone()
    } else {
        b.extent.clone()
    };
    Ok(ShapeAxis {
        name: a.name.or(b.name),
        extent,
    })
}

type BatchPrefix = (Vec<ShapeAxis>, Vec<Option<LevelUnitMap>>);

fn check_batch_prefix(
    unifier: &mut ShapeUnifier,
    env: &UnitCheckEnv,
    lhs: &TensorType,
    rhs: &TensorType,
    batch_rank: usize,
    span: Span,
) -> Result<BatchPrefix, Box<DiagDoc>> {
    let mut axes = Vec::with_capacity(batch_rank);
    let mut maps = Vec::with_capacity(batch_rank);
    for i in 0..batch_rank {
        axes.push(unify_axis_pair(
            unifier,
            i,
            &lhs.shape.axes[i],
            &rhs.shape.axes[i],
            span,
        )?);
        let merged = merge_aligned_level_maps(
            env,
            lhs.level_units[i].as_ref(),
            rhs.level_units[i].as_ref(),
            span,
        )?;
        maps.push(merged);
    }
    Ok((axes, maps))
}

fn merge_aligned_level_maps(
    env: &UnitCheckEnv,
    lhs_map: Option<&LevelUnitMap>,
    rhs_map: Option<&LevelUnitMap>,
    span: Span,
) -> Result<Option<LevelUnitMap>, Box<DiagDoc>> {
    match (lhs_map, rhs_map) {
        (None, None) => Ok(None),
        (Some(l), None) => Ok(Some(l.clone())),
        (None, Some(r)) => Ok(Some(r.clone())),
        (Some(l), Some(r)) => {
            let mut key_units = Vec::with_capacity(l.len());
            for (lu, ru) in l.key_units.iter().zip(&r.key_units) {
                key_units.push(unit_mul(env, lu, ru, span)?);
            }
            Ok(Some(LevelUnitMap {
                axis_name: l.axis_name.or(r.axis_name),
                key_units,
            }))
        }
    }
}

/// Checks spec-conformant tensor `matmul` (`design/04-05 §8.4`), contracting `lhs`'s
/// last axis with `rhs`'s first axis: `[r1..rp, c] * [c, k1..kq] -> [r1..rp, k1..kq]`.
#[expect(
    clippy::too_many_arguments,
    reason = "spec matmul checker needs unifier, unit env, both tensors, both structures, interner, and span"
)]
pub fn check_spec_matmul(
    unifier: &mut ShapeUnifier,
    env: &UnitCheckEnv,
    lhs: &TensorType,
    rhs: &TensorType,
    lhs_struct: StructuredMatrixKind,
    rhs_struct: StructuredMatrixKind,
    interner: &Interner,
    span: Span,
) -> Result<CheckedLinalgResult, Box<DiagDoc>> {
    let tensor = check_tensor_matmul(unifier, env, lhs, rhs, interner, span)?;
    let dispatch = plan_dispatch(LinalgOpKind::Matmul, lhs_struct, Some(rhs_struct), true);
    Ok(CheckedLinalgResult { tensor, dispatch })
}

/// Checks batched matrix multiplication `[T; b..., m, k] * [T; b..., k, n] -> [T; b..., m, n]`
/// with exact shape unification, contracted unit algebra, and structured matrix dispatch.
#[expect(
    clippy::too_many_arguments,
    reason = "batched matmul checker needs unifier, unit env, both tensors, both structures, interner, and span"
)]
pub fn check_batched_matmul(
    unifier: &mut ShapeUnifier,
    env: &UnitCheckEnv,
    lhs: &TensorType,
    rhs: &TensorType,
    lhs_struct: StructuredMatrixKind,
    rhs_struct: StructuredMatrixKind,
    interner: &Interner,
    span: Span,
) -> Result<CheckedLinalgResult, Box<DiagDoc>> {
    check_same_carrier(lhs.carrier, rhs.carrier, "matmul", span)?;
    map_shape(lhs.shape.validate_static_nonneg(), span)?;
    map_shape(rhs.shape.validate_static_nonneg(), span)?;
    lhs.validate_level_units(span)?;
    rhs.validate_level_units(span)?;
    let (lr, rr) = (lhs.shape.rank(), rhs.shape.rank());
    if lr < 2 || rr < 2 || lr != rr {
        return Err(Box::new(DiagDoc::error(
            E_LINALG_SHAPE_MISMATCH,
            span,
            format!(
                "`matmul` requires matching rank >= 2 tensors (`[b..., m, k]` and `[b..., k, n]`), found rank `{lr}` and rank `{rr}`"
            ),
        )));
    }
    let (mut axes, mut level_units) = check_batch_prefix(unifier, env, lhs, rhs, lr - 2, span)?;
    let _k = unify_axis_pair(
        unifier,
        lr - 1,
        &lhs.shape.axes[lr - 1],
        &rhs.shape.axes[rr - 2],
        span,
    )?;
    axes.push(lhs.shape.axes[lr - 2].clone());
    axes.push(rhs.shape.axes[rr - 1].clone());
    let contracted_u = check_contracted_level_units(
        env,
        lhs.level_units[lr - 1].as_ref(),
        rhs.level_units[rr - 2].as_ref(),
        "matmul",
        interner,
        span,
    )?;
    let lr_leaf = unit_mul(env, &lhs.leaf_unit, &rhs.leaf_unit, span)?;
    let leaf_unit = unit_mul(env, &lr_leaf, &contracted_u, span)?;
    level_units.push(lhs.level_units[lr - 2].clone());
    level_units.push(rhs.level_units[rr - 1].clone());
    let shape = map_shape(TensorShape::new(axes), span)?;
    let dispatch = plan_dispatch(LinalgOpKind::Matmul, lhs_struct, Some(rhs_struct), true);
    Ok(CheckedLinalgResult {
        tensor: TensorType {
            carrier: lhs.carrier,
            shape,
            leaf_unit,
            level_units,
        },
        dispatch,
    })
}

/// Checks matrix-vector product `[T; b..., m, k] * [T; b..., k] -> [T; b..., m]`.
pub fn check_matvec(
    unifier: &mut ShapeUnifier,
    env: &UnitCheckEnv,
    mat: &TensorType,
    vec: &TensorType,
    mat_struct: StructuredMatrixKind,
    interner: &Interner,
    span: Span,
) -> Result<CheckedLinalgResult, Box<DiagDoc>> {
    check_same_carrier(mat.carrier, vec.carrier, "matvec", span)?;
    map_shape(mat.shape.validate_static_nonneg(), span)?;
    map_shape(vec.shape.validate_static_nonneg(), span)?;
    mat.validate_level_units(span)?;
    vec.validate_level_units(span)?;
    let (mr, vr) = (mat.shape.rank(), vec.shape.rank());
    if mr < 2 || vr + 1 != mr {
        return Err(Box::new(DiagDoc::error(
            E_LINALG_SHAPE_MISMATCH,
            span,
            format!(
                "`matvec` expects `[b..., m, k]` and `[b..., k]`, found rank `{mr}` and rank `{vr}`"
            ),
        )));
    }
    let (mut axes, mut level_units) = check_batch_prefix(unifier, env, mat, vec, mr - 2, span)?;
    let _k = unify_axis_pair(
        unifier,
        mr - 1,
        &mat.shape.axes[mr - 1],
        &vec.shape.axes[vr - 1],
        span,
    )?;
    axes.push(mat.shape.axes[mr - 2].clone());
    let contracted_u = check_contracted_level_units(
        env,
        mat.level_units[mr - 1].as_ref(),
        vec.level_units[vr - 1].as_ref(),
        "matvec",
        interner,
        span,
    )?;
    let mv_leaf = unit_mul(env, &mat.leaf_unit, &vec.leaf_unit, span)?;
    let leaf_unit = unit_mul(env, &mv_leaf, &contracted_u, span)?;
    level_units.push(mat.level_units[mr - 2].clone());
    let shape = map_shape(TensorShape::new(axes), span)?;
    let dispatch = plan_dispatch(LinalgOpKind::Matvec, mat_struct, None, true);
    Ok(CheckedLinalgResult {
        tensor: TensorType {
            carrier: mat.carrier,
            shape,
            leaf_unit,
            level_units,
        },
        dispatch,
    })
}

/// Checks rank-1 outer product `outer([T; m], [T; n]) -> [T; m, n]`.
pub fn check_outer(
    env: &UnitCheckEnv,
    lhs: &TensorType,
    rhs: &TensorType,
    span: Span,
) -> Result<CheckedLinalgResult, Box<DiagDoc>> {
    check_same_carrier(lhs.carrier, rhs.carrier, "outer", span)?;
    map_shape(lhs.shape.validate_static_nonneg(), span)?;
    map_shape(rhs.shape.validate_static_nonneg(), span)?;
    lhs.validate_level_units(span)?;
    rhs.validate_level_units(span)?;
    if lhs.shape.rank() != 1 || rhs.shape.rank() != 1 {
        return Err(Box::new(DiagDoc::error(
            E_LINALG_SHAPE_MISMATCH,
            span,
            format!(
                "`outer` requires two rank-1 vectors, found rank `{}` and rank `{}`",
                lhs.shape.rank(),
                rhs.shape.rank(),
            ),
        )));
    }
    let leaf_unit = unit_mul(env, &lhs.leaf_unit, &rhs.leaf_unit, span)?;
    let shape = map_shape(
        TensorShape::new(vec![lhs.shape.axes[0].clone(), rhs.shape.axes[0].clone()]),
        span,
    )?;
    let level_units = vec![lhs.level_units[0].clone(), rhs.level_units[0].clone()];
    let dispatch = plan_dispatch(LinalgOpKind::Outer, StructuredMatrixKind::Dense, None, true);
    Ok(CheckedLinalgResult {
        tensor: TensorType {
            carrier: lhs.carrier,
            shape,
            leaf_unit,
            level_units,
        },
        dispatch,
    })
}

/// Checks Hurwitz cross product `cross(u, v)` enforcing exact dimension `3` or `7`.
pub fn check_hurwitz_cross(
    unifier: &mut ShapeUnifier,
    env: &UnitCheckEnv,
    lhs: &TensorType,
    rhs: &TensorType,
    interner: &Interner,
    span: Span,
) -> Result<CheckedLinalgResult, Box<DiagDoc>> {
    check_hurwitz_cross_dim(unifier, env, lhs, rhs, None, interner, span)
}

/// Checks an explicit-dimension Hurwitz cross product (`cross3` or `cross7`),
/// rejecting the other Hurwitz dimension (`cross3` on 7D, `cross7` on 3D) with
/// [`E_LINALG_CROSS_DIM`].
pub fn check_hurwitz_cross_exact(
    unifier: &mut ShapeUnifier,
    env: &UnitCheckEnv,
    lhs: &TensorType,
    rhs: &TensorType,
    expected_dim: usize,
    interner: &Interner,
    span: Span,
) -> Result<CheckedLinalgResult, Box<DiagDoc>> {
    check_hurwitz_cross_dim(unifier, env, lhs, rhs, Some(expected_dim), interner, span)
}

fn check_hurwitz_cross_dim(
    unifier: &mut ShapeUnifier,
    env: &UnitCheckEnv,
    lhs: &TensorType,
    rhs: &TensorType,
    expected_dim: Option<usize>,
    interner: &Interner,
    span: Span,
) -> Result<CheckedLinalgResult, Box<DiagDoc>> {
    let mut tensor = match check_tensor_cross(unifier, env, lhs, rhs, interner, span) {
        Ok(t) => t,
        Err(diag) => {
            if diag.code.as_str() == crate::tensor::E_TENSOR_CROSS_DIM {
                return Err(Box::new(DiagDoc::error(
                    E_LINALG_CROSS_DIM,
                    span,
                    format!(
                        "{} (Hurwitz's theorem admits orthogonal cross products only in dimensions 3 and 7)",
                        diag.headline
                    ),
                )));
            }
            return Err(diag);
        }
    };
    if let Some(req) = expected_dim {
        let req_expr = SizeExpr::from_usize(req);
        if tensor.shape.axes[0].extent != req_expr {
            unifier
                .unify_size(0, &tensor.shape.axes[0].extent, &req_expr)
                .map_err(|e| {
                    Box::new(DiagDoc::error(
                        E_LINALG_CROSS_DIM,
                        span,
                        format!("`cross{req}` requires dimension `{req}`: {e}"),
                    ))
                })?;
        }
        tensor.shape.axes[0].extent = req_expr;
    }
    let dim = expected_dim
        .or_else(|| static_usize(&tensor.shape.axes[0].extent))
        .unwrap_or(3);
    let alg = if dim == 7 {
        LinalgAlgorithm::HurwitzCross7
    } else {
        LinalgAlgorithm::HurwitzCross3
    };
    Ok(CheckedLinalgResult {
        tensor,
        dispatch: LinalgDispatchPlan {
            op: LinalgOpKind::Cross,
            algorithm: alg,
            complexity: ComplexityClass::O1,
            result_structure: StructuredMatrixKind::Dense,
            failures: FailureAtomSet::default(),
        },
    })
}

/// Checks inner product `dot(u, v)` returning rank-0 scalar + [`LinalgAlgorithm::VectorDot`].
pub fn check_dot_op(
    unifier: &mut ShapeUnifier,
    env: &UnitCheckEnv,
    lhs: &TensorType,
    rhs: &TensorType,
    interner: &Interner,
    span: Span,
) -> Result<CheckedLinalgResult, Box<DiagDoc>> {
    let tensor = check_tensor_dot(unifier, env, lhs, rhs, interner, span)?;
    let dispatch = plan_dispatch(LinalgOpKind::Dot, StructuredMatrixKind::Dense, None, true);
    Ok(CheckedLinalgResult { tensor, dispatch })
}

/// Checks vector Euclidean 2-norm `norm2(v)` (rank 1, uniform entry units).
pub fn check_norm2_op(
    env: &UnitCheckEnv,
    vec: &TensorType,
    interner: &Interner,
    span: Span,
) -> Result<CheckedLinalgResult, Box<DiagDoc>> {
    if vec.shape.rank() != 1 {
        return Err(Box::new(DiagDoc::error(
            E_LINALG_SHAPE_MISMATCH,
            span,
            format!(
                "`norm2` requires a rank-1 vector, found rank `{}`",
                vec.shape.rank()
            ),
        )));
    }
    let tensor = check_tensor_norm(env, vec, interner, span)?;
    let dispatch = plan_dispatch(LinalgOpKind::Norm2, StructuredMatrixKind::Dense, None, true);
    Ok(CheckedLinalgResult { tensor, dispatch })
}

/// Checks matrix Frobenius norm `frobeniusNorm(a)` (rank 2, uniform entry units).
pub fn check_frobenius_norm_op(
    env: &UnitCheckEnv,
    mat: &TensorType,
    interner: &Interner,
    span: Span,
) -> Result<CheckedLinalgResult, Box<DiagDoc>> {
    if mat.shape.rank() != 2 {
        return Err(Box::new(DiagDoc::error(
            E_LINALG_SHAPE_MISMATCH,
            span,
            format!(
                "`frobeniusNorm` requires a rank-2 matrix, found rank `{}`",
                mat.shape.rank()
            ),
        )));
    }
    let tensor = check_tensor_norm(env, mat, interner, span)?;
    let dispatch = plan_dispatch(
        LinalgOpKind::FrobeniusNorm,
        StructuredMatrixKind::Dense,
        None,
        true,
    );
    Ok(CheckedLinalgResult { tensor, dispatch })
}

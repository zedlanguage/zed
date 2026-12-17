//! Compile-time-finite per-level unit maps and unit-bearing [`TensorType`]
//! descriptors (`design/04-05 §8.4`).
//!
//! Each entry's unit is the exact product of the tensor's leaf unit and all
//! level-key units: `leaf_unit * Π_{l=0..k} level_unit[l][i_l]`.

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::shapes::{SizeExpr, TensorShape};
use zed_domains::units::{Unit, UnitOp, check_unit_op};
use zed_intern::{Interner, SymId};
use zed_span::Span;

use crate::unit_check::UnitCheckEnv;

use super::E_TENSOR_LEVEL_UNIT_ERROR;
use super::ops::TensorCarrier;

/// Per-key unit map attached to a compile-time-finite tensor level, e.g.
/// `(i: int[0..<2] with units(["m", "m/s"])) -> f64` or a combined tuple-keyed
/// level `(p: (Body, Qty) with units(["m", "m/s", "kg", "kg m/s"])) -> f64`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LevelUnitMap {
    /// Optional level / axis name.
    pub axis_name: Option<SymId>,
    /// Resolved canonical linear unit for each finite key `0..len`.
    pub key_units: Vec<Unit>,
}

impl LevelUnitMap {
    /// Parses and validates a compile-time-finite array of `UnitText` strings
    /// against `env`, enforcing non-empty linear (non-point, non-log) units and
    /// exact length agreement with `expected_len` when supplied.
    pub fn from_unit_texts(
        env: &mut UnitCheckEnv,
        texts: &[&str],
        axis_name: Option<SymId>,
        expected_len: Option<usize>,
        interner: &mut Interner,
        span: Span,
    ) -> Result<Self, Box<DiagDoc>> {
        if let Some(exp) = expected_len
            && texts.len() != exp
        {
            return Err(Box::new(DiagDoc::error(
                E_TENSOR_LEVEL_UNIT_ERROR,
                span,
                format!(
                    "level unit map length mismatch: axis has finite extent `{exp}`, found `{}` unit entries",
                    texts.len()
                ),
            )));
        }
        if texts.is_empty() {
            return Err(Box::new(DiagDoc::error(
                E_TENSOR_LEVEL_UNIT_ERROR,
                span,
                "level unit map `units([...])` must specify at least one finite key unit",
            )));
        }
        let mut key_units = Vec::with_capacity(texts.len());
        for (idx, txt) in texts.iter().enumerate() {
            let u = env.resolve_unit_text(txt, interner, span)?;
            if u.is_point() || u.is_log() {
                return Err(Box::new(DiagDoc::error(
                    E_TENSOR_LEVEL_UNIT_ERROR,
                    span,
                    format!(
                        "level unit entry {idx} (`{txt}`) must be a multiplicative linear unit (affine point/log units cannot form level-unit products)"
                    ),
                )));
            }
            key_units.push(u);
        }
        Ok(Self {
            axis_name,
            key_units,
        })
    }

    /// Number of finite keys in this level unit map.
    #[must_use]
    pub fn len(&self) -> usize {
        self.key_units.len()
    }

    /// Returns `true` when this map has zero entries.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.key_units.is_empty()
    }

    /// Returns the unit associated with key index `key`, or `None` if out of range.
    #[must_use]
    pub fn unit_at(&self, key: usize) -> Option<&Unit> {
        self.key_units.get(key)
    }

    /// Computes elementwise reciprocal level units `u_k^{-1}` for matrix/operator
    /// inversion (`§8.4`: `inv(R(r) * C(c))` carries `C(c)^{-1} * R(r)^{-1}`).
    pub fn invert(&self, env: &UnitCheckEnv, span: Span) -> Result<Self, Box<DiagDoc>> {
        let one = Unit::one();
        let mut inv = Vec::with_capacity(self.key_units.len());
        for u in &self.key_units {
            inv.push(unit_div(env, &one, u, span)?);
        }
        Ok(Self {
            axis_name: self.axis_name,
            key_units: inv,
        })
    }
}

/// Complete checked tensor type combining scalar carrier, dependent shape,
/// leaf physical unit, and optional per-level finite unit maps (`§8.4`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TensorType {
    /// Leaf scalar carrier (`f64`, `f32`, `rat`, `complex`, `quat`, `oct`, etc.).
    pub carrier: TensorCarrier,
    /// Dependent $k$-level tensor shape.
    pub shape: TensorShape,
    /// Leaf physical unit (defaults to dimensionless `1`).
    pub leaf_unit: Unit,
    /// Per-level optional finite unit map, parallel to `shape.axes`.
    pub level_units: Vec<Option<LevelUnitMap>>,
}

impl TensorType {
    /// Constructs a unitless tensor with no per-level unit maps.
    #[must_use]
    pub fn plain(carrier: TensorCarrier, shape: TensorShape) -> Self {
        let rank = shape.rank();
        Self {
            carrier,
            shape,
            leaf_unit: Unit::one(),
            level_units: vec![None; rank],
        }
    }

    /// Constructs a tensor with an explicit leaf unit and per-level unit maps,
    /// validating that every mapped level has a matching static finite extent.
    pub fn with_units(
        carrier: TensorCarrier,
        shape: TensorShape,
        leaf_unit: Unit,
        level_units: Vec<Option<LevelUnitMap>>,
        span: Span,
    ) -> Result<Self, Box<DiagDoc>> {
        let t = Self {
            carrier,
            shape,
            leaf_unit,
            level_units,
        };
        t.validate_level_units(span)?;
        Ok(t)
    }

    /// Validates that `level_units.len() == shape.rank()` and every `Some(map)`
    /// attaches to a compile-time-finite axis whose static extent equals `map.len()`.
    pub fn validate_level_units(&self, span: Span) -> Result<(), Box<DiagDoc>> {
        if self.level_units.len() != self.shape.rank() {
            return Err(Box::new(DiagDoc::error(
                E_TENSOR_LEVEL_UNIT_ERROR,
                span,
                format!(
                    "level unit vector length `{}` does not match tensor rank `{}`",
                    self.level_units.len(),
                    self.shape.rank()
                ),
            )));
        }
        for (i, (axis, map_opt)) in self.shape.axes.iter().zip(&self.level_units).enumerate() {
            if let Some(map) = map_opt {
                if map.is_empty() {
                    return Err(Box::new(DiagDoc::error(
                        E_TENSOR_LEVEL_UNIT_ERROR,
                        span,
                        format!("level unit map on axis {i} must be non-empty"),
                    )));
                }
                let Some(ext) = static_usize(&axis.extent) else {
                    return Err(Box::new(DiagDoc::error(
                        E_TENSOR_LEVEL_UNIT_ERROR,
                        span,
                        format!(
                            "level unit map on axis {i} requires a compile-time-finite static extent, found `{}`",
                            axis.extent
                        ),
                    )));
                };
                if ext != map.len() {
                    return Err(Box::new(DiagDoc::error(
                        E_TENSOR_LEVEL_UNIT_ERROR,
                        span,
                        format!(
                            "level unit map on axis {i} has `{}` entries, expected static extent `{ext}`",
                            map.len()
                        ),
                    )));
                }
            }
        }
        Ok(())
    }

    /// Computes the exact unit of entry `(indices[0], ..., indices[k-1])` as
    /// `leaf_unit * Π_l level_units[l][indices[l]]` (`§8.4`).
    pub fn entry_unit(
        &self,
        indices: &[usize],
        env: &UnitCheckEnv,
        span: Span,
    ) -> Result<Unit, Box<DiagDoc>> {
        if indices.len() != self.shape.rank() {
            return Err(Box::new(DiagDoc::error(
                E_TENSOR_LEVEL_UNIT_ERROR,
                span,
                format!(
                    "expected {} index/indices for rank-{} tensor, found {}",
                    self.shape.rank(),
                    self.shape.rank(),
                    indices.len()
                ),
            )));
        }
        let mut acc = self.leaf_unit.clone();
        for (axis_idx, (&key, map_opt)) in indices.iter().zip(&self.level_units).enumerate() {
            if let Some(ext) = static_usize(&self.shape.axes[axis_idx].extent)
                && key >= ext
            {
                return Err(Box::new(DiagDoc::error(
                    E_TENSOR_LEVEL_UNIT_ERROR,
                    span,
                    format!("index `{key}` out of bounds for axis {axis_idx} of extent `{ext}`"),
                )));
            }
            if let Some(map) = map_opt {
                let Some(u) = map.unit_at(key) else {
                    return Err(Box::new(DiagDoc::error(
                        E_TENSOR_LEVEL_UNIT_ERROR,
                        span,
                        format!("index `{key}` out of bounds for axis {axis_idx} unit map"),
                    )));
                };
                acc = unit_mul(env, &acc, u, span)?;
            }
        }
        Ok(acc)
    }
}

pub(crate) fn static_usize(expr: &SizeExpr) -> Option<usize> {
    let c = expr.as_const()?;
    if c.is_negative() {
        return None;
    }
    c.to_i64().and_then(|v| usize::try_from(v).ok())
}

pub(crate) fn eval_unit_op(
    env: &UnitCheckEnv,
    op: &UnitOp,
    args: &[&Unit],
    span: Span,
) -> Result<Unit, Box<DiagDoc>> {
    match check_unit_op(op, args, env.registry().op_context()) {
        Ok(u) => Ok(u),
        Err(err) => Err(Box::new(DiagDoc::error(
            E_TENSOR_LEVEL_UNIT_ERROR,
            span,
            err.to_string(),
        ))),
    }
}

pub(crate) fn unit_mul(
    env: &UnitCheckEnv,
    lhs: &Unit,
    rhs: &Unit,
    span: Span,
) -> Result<Unit, Box<DiagDoc>> {
    eval_unit_op(env, &UnitOp::Mul, &[lhs, rhs], span)
}

pub(crate) fn unit_div(
    env: &UnitCheckEnv,
    lhs: &Unit,
    rhs: &Unit,
    span: Span,
) -> Result<Unit, Box<DiagDoc>> {
    eval_unit_op(env, &UnitOp::Div, &[lhs, rhs], span)
}

/// Checks in `O(k)` time that contracting two aligned axes with optional
/// [`LevelUnitMap`]s produces an identical product unit across every key `j`,
/// returning that common contracted unit factor.
pub(crate) fn check_contracted_level_units(
    env: &UnitCheckEnv,
    lhs_map: Option<&LevelUnitMap>,
    rhs_map: Option<&LevelUnitMap>,
    axis_label: &str,
    interner: &Interner,
    span: Span,
) -> Result<Unit, Box<DiagDoc>> {
    match (lhs_map, rhs_map) {
        (None, None) => Ok(Unit::one()),
        (Some(lm), None) => check_uniform_single_map(env, lm, axis_label, interner, span),
        (None, Some(rm)) => check_uniform_single_map(env, rm, axis_label, interner, span),
        (Some(lm), Some(rm)) => {
            if lm.len() != rm.len() {
                return Err(Box::new(DiagDoc::error(
                    E_TENSOR_LEVEL_UNIT_ERROR,
                    span,
                    format!(
                        "{axis_label}: contracted level unit maps differ in length (`{}` vs `{}`)",
                        lm.len(),
                        rm.len()
                    ),
                )));
            }
            let first = unit_mul(env, &lm.key_units[0], &rm.key_units[0], span)?;
            for j in 1..lm.len() {
                let cur = unit_mul(env, &lm.key_units[j], &rm.key_units[j], span)?;
                if cur != first {
                    return Err(Box::new(DiagDoc::error(
                        E_TENSOR_LEVEL_UNIT_ERROR,
                        span,
                        format!(
                            "{axis_label}: contracted index {j} produces unit `{}` which differs from index 0 unit `{}` (all contracted terms must share one unit)",
                            env.format_unit_diag(&cur, interner),
                            env.format_unit_diag(&first, interner),
                        ),
                    )));
                }
            }
            Ok(first)
        }
    }
}

pub(crate) fn check_uniform_single_map(
    env: &UnitCheckEnv,
    map: &LevelUnitMap,
    axis_label: &str,
    interner: &Interner,
    span: Span,
) -> Result<Unit, Box<DiagDoc>> {
    let first = &map.key_units[0];
    for (j, cur) in map.key_units.iter().enumerate().skip(1) {
        if cur != first {
            return Err(Box::new(DiagDoc::error(
                E_TENSOR_LEVEL_UNIT_ERROR,
                span,
                format!(
                    "{axis_label}: contracted/reduced index {j} has unit `{}` which differs from index 0 unit `{}`",
                    env.format_unit_diag(cur, interner),
                    env.format_unit_diag(first, interner),
                ),
            )));
        }
    }
    Ok(first.clone())
}

#[cfg(test)]
mod slice_d4_cov_tests {
    use super::*;
    use crate::tensor::ops::{
        EntrywiseOp, ScalarScaleOp, check_tensor_binary_mul_rejected, check_tensor_cross,
        check_tensor_dot, check_tensor_entrywise, check_tensor_inv, check_tensor_matmul,
        check_tensor_neg, check_tensor_norm, check_tensor_scalar_scale, check_tensor_solve,
    };
    use zed_domains::{ShapeAxis, ShapeUnifier, SizeExpr, TensorShape, Unit};
    use zed_span::{BytePos, FileId};

    #[test]
    fn tensor_units_and_ops_error_paths() {
        let mut interner = zed_intern::Interner::new();
        let env = UnitCheckEnv::with_prelude(&mut interner).expect("prelude");
        let sp = Span::new(FileId(0), BytePos(0), BytePos(1));
        let one = Unit::one();
        let s2 = TensorShape::new(vec![ShapeAxis::unnamed(SizeExpr::from_usize(2))]).expect("s2");
        let s3 = TensorShape::new(vec![ShapeAxis::unnamed(SizeExpr::from_usize(3))]).expect("s3");
        let s22 = TensorShape::new(vec![
            ShapeAxis::unnamed(SizeExpr::from_usize(2)),
            ShapeAxis::unnamed(SizeExpr::from_usize(2)),
        ])
        .expect("s22");
        let v2 = TensorType::with_units(TensorCarrier::F64, s2, one.clone(), vec![None], sp)
            .expect("v2");
        let v3 = TensorType::with_units(TensorCarrier::F64, s3, one.clone(), vec![None], sp)
            .expect("v3");
        let m22 =
            TensorType::with_units(TensorCarrier::F64, s22, one.clone(), vec![None, None], sp)
                .expect("m22");

        // Indexing errors: rank mismatch & out-of-bounds
        assert!(v2.entry_unit(&[0, 1], &env, sp).is_err());
        assert!(v2.entry_unit(&[5], &env, sp).is_err());
        assert!(static_usize(&SizeExpr::var(zed_domains::SizeVarId(0))).is_none());

        // Ops error & happy paths
        let mut u = ShapeUnifier::new();
        assert!(
            check_tensor_entrywise(&mut u, &env, EntrywiseOp::Add, &v2, &v3, &interner, sp)
                .is_err()
        );
        assert!(check_tensor_neg(&v2, sp).is_ok());
        assert!(
            check_tensor_scalar_scale(
                &env,
                ScalarScaleOp::LeftMul,
                &v2,
                TensorCarrier::F64,
                &one,
                sp,
            )
            .is_ok()
        );
        let _ = check_tensor_binary_mul_rejected(&v2, &v2, sp);
        assert!(check_tensor_matmul(&mut u, &env, &v2, &v3, &interner, sp).is_err());
        assert!(check_tensor_dot(&mut u, &env, &v2, &v3, &interner, sp).is_err());
        assert!(check_tensor_norm(&env, &m22, &interner, sp).is_ok());
        assert!(check_tensor_cross(&mut u, &env, &v2, &v2, &interner, sp).is_err());
        assert!(check_tensor_inv(&mut u, &env, &v2, sp).is_err());
        assert!(check_tensor_solve(&mut u, &env, &v2, &v2, &interner, sp).is_err());
    }
}

//! Domain-level exact tensor shape rules (`matmul`, `dot`, `norm`, `cross`,
//! `inv`, `solve`, entrywise `+`/`-`) enforcing exact morphism domain
//! invariance and Hurwitz's theorem (`design/04-05 §8.4`).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_num::Int;

use super::ShapeError;
use super::expr::AffineSize;
use super::expr::SizeExpr;
use super::unify::ShapeUnifier;

/// Single axis of a dependent tensor shape (`[T; name: d]` or `[T; d]`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ShapeAxis {
    /// Optional level name (`n:`, `h:`, `w:`, `c:`).
    pub name: Option<SymId>,
    /// Axis extent expression (`int[0..]`, wildcard, symbolic, affine, or nonlinear).
    pub extent: SizeExpr,
}

impl ShapeAxis {
    /// Creates an unnamed shape axis.
    #[must_use]
    pub const fn unnamed(extent: SizeExpr) -> Self {
        Self { name: None, extent }
    }

    /// Creates a named shape axis (`name: extent`).
    #[must_use]
    pub const fn named(name: SymId, extent: SizeExpr) -> Self {
        Self {
            name: Some(name),
            extent,
        }
    }
}

/// Canonical $k$-level dependent tensor shape `[T; d1, ..., dk]`, equivalent to
/// nested exact morphisms `int[0..<d1] -> ... -> int[0..<dk] -> T` (`§8.4`).
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct TensorShape {
    /// Ordered axes from outermost (`0`) to innermost (`rank - 1`).
    pub axes: Vec<ShapeAxis>,
}

impl TensorShape {
    /// Rank-0 scalar shape `[]`.
    #[must_use]
    pub const fn scalar() -> Self {
        Self { axes: Vec::new() }
    }

    /// Rank-1 vector shape `[T; extent]`.
    #[must_use]
    pub fn vector(extent: SizeExpr) -> Self {
        Self {
            axes: vec![ShapeAxis::unnamed(extent)],
        }
    }

    /// Rank-2 matrix shape `[T; rows, cols]`.
    #[must_use]
    pub fn matrix(rows: SizeExpr, cols: SizeExpr) -> Self {
        Self {
            axes: vec![ShapeAxis::unnamed(rows), ShapeAxis::unnamed(cols)],
        }
    }

    /// Constructs a shape from explicit axes after checking static extents are non-negative.
    pub fn new(axes: Vec<ShapeAxis>) -> Result<Self, ShapeError> {
        let shape = Self { axes };
        shape.validate_static_nonneg()?;
        Ok(shape)
    }

    /// Number of levels (rank `k`).
    #[must_use]
    pub fn rank(&self) -> usize {
        self.axes.len()
    }

    /// Looks up an axis by optional level name.
    #[must_use]
    pub fn axis_index_by_name(&self, name: SymId) -> Option<usize> {
        self.axes.iter().position(|a| a.name == Some(name))
    }

    /// Returns static constant dimensions when every axis is a concrete integer.
    #[must_use]
    pub fn static_dims(&self) -> Option<Vec<Int>> {
        let mut dims = Vec::with_capacity(self.axes.len());
        for a in &self.axes {
            dims.push(a.extent.as_const()?.clone());
        }
        Some(dims)
    }

    /// Validates that every static constant axis extent is non-negative (`>= 0`).
    pub fn validate_static_nonneg(&self) -> Result<(), ShapeError> {
        for (i, ax) in self.axes.iter().enumerate() {
            if let Some(c) = ax.extent.as_const()
                && c.is_negative()
            {
                return Err(ShapeError::NegativeExtent {
                    axis: i,
                    value: c.clone(),
                });
            }
        }
        Ok(())
    }

    /// Swaps the output-group `(0..m)` and input-group `(m..2m)` of a `2m`-level
    /// linear operator shape (`r1..rm -> c1..cm -> T` becomes `c1..cm -> r1..rm -> T`).
    pub fn transpose_2m(&self) -> Result<Self, ShapeError> {
        let k = self.axes.len();
        if k < 2 || k % 2 != 0 {
            return Err(ShapeError::NonInvertibleRank {
                op: "transpose_2m",
                rank: k,
            });
        }
        let m = k / 2;
        let mut axes = Vec::with_capacity(k);
        axes.extend_from_slice(&self.axes[m..]);
        axes.extend_from_slice(&self.axes[..m]);
        Ok(Self { axes })
    }
}

/// Exact invariant shape equality (`lhs.rank() == rhs.rank()` and `lhs[i] == rhs[i]`
/// for every axis `i`; never silent inner joins).
pub fn unify_exact_shapes(
    unifier: &mut ShapeUnifier,
    lhs: &TensorShape,
    rhs: &TensorShape,
    context: &'static str,
) -> Result<TensorShape, ShapeError> {
    lhs.validate_static_nonneg()?;
    rhs.validate_static_nonneg()?;
    if lhs.rank() != rhs.rank() {
        return Err(ShapeError::RankMismatch {
            expected: lhs.rank(),
            actual: rhs.rank(),
            context,
        });
    }
    let mut axes = Vec::with_capacity(lhs.rank());
    for (i, (la, ra)) in lhs.axes.iter().zip(&rhs.axes).enumerate() {
        unifier.unify_size(i, &la.extent, &ra.extent)?;
        let chosen_extent = if la.extent.as_const().is_some() {
            la.extent.clone()
        } else {
            ra.extent.clone()
        };
        axes.push(ShapeAxis {
            name: la.name.or(ra.name),
            extent: chosen_extent,
        });
    }
    Ok(TensorShape { axes })
}

/// Entrywise `+` / `-` shape check (exact rank & invariant axis-by-axis equality).
pub fn check_entrywise_shapes(
    unifier: &mut ShapeUnifier,
    lhs: &TensorShape,
    rhs: &TensorShape,
) -> Result<TensorShape, ShapeError> {
    unify_exact_shapes(unifier, lhs, rhs, "entrywise tensor op")
}

/// Tensor contraction `matmul`:
/// `a: (r1, ..., rp, c)` (`rank >= 1`), `b: (c, k1, ..., kq)` (`rank >= 1`)
/// yields output shape `(r1, ..., rp, k1, ..., kq)` and returns `(out_shape, contracted_c)`.
pub fn check_matmul_shapes(
    unifier: &mut ShapeUnifier,
    lhs: &TensorShape,
    rhs: &TensorShape,
) -> Result<(TensorShape, SizeExpr), ShapeError> {
    lhs.validate_static_nonneg()?;
    rhs.validate_static_nonneg()?;
    if lhs.rank() < 1 {
        return Err(ShapeError::RankTooLow {
            op: "matmul",
            min_rank: 1,
            actual: lhs.rank(),
        });
    }
    if rhs.rank() < 1 {
        return Err(ShapeError::RankTooLow {
            op: "matmul",
            min_rank: 1,
            actual: rhs.rank(),
        });
    }
    let p = lhs.rank() - 1;
    let lhs_c = &lhs.axes[p].extent;
    let rhs_c = &rhs.axes[0].extent;
    unifier.unify_size(p, lhs_c, rhs_c)?;
    let contracted = if lhs_c.as_const().is_some() {
        lhs_c.clone()
    } else {
        rhs_c.clone()
    };
    let mut axes = Vec::with_capacity(p + rhs.rank() - 1);
    axes.extend_from_slice(&lhs.axes[..p]);
    axes.extend_from_slice(&rhs.axes[1..]);
    Ok((TensorShape { axes }, contracted))
}

/// Inner / Frobenius product `dot`: requires identical rank (`>= 1`) and exact shape.
/// Returns scalar shape `TensorShape::scalar()`.
pub fn check_dot_shapes(
    unifier: &mut ShapeUnifier,
    lhs: &TensorShape,
    rhs: &TensorShape,
) -> Result<TensorShape, ShapeError> {
    if lhs.rank() < 1 {
        return Err(ShapeError::RankTooLow {
            op: "dot",
            min_rank: 1,
            actual: lhs.rank(),
        });
    }
    let _ = unify_exact_shapes(unifier, lhs, rhs, "dot")?;
    Ok(TensorShape::scalar())
}

/// Norm `norm(u)`: validates non-negative static extents on `u` (`rank >= 1`), returns scalar.
pub fn check_norm_shape(shape: &TensorShape) -> Result<TensorShape, ShapeError> {
    shape.validate_static_nonneg()?;
    if shape.rank() < 1 {
        return Err(ShapeError::RankTooLow {
            op: "norm",
            min_rank: 1,
            actual: shape.rank(),
        });
    }
    Ok(TensorShape::scalar())
}

/// Cross product `cross(u, v)` (`§8.4`): by Hurwitz's theorem, strictly defined
/// for rank-1 vectors of dimension `3` or `7` ONLY.
pub fn check_cross_shapes(
    unifier: &mut ShapeUnifier,
    lhs: &TensorShape,
    rhs: &TensorShape,
) -> Result<TensorShape, ShapeError> {
    lhs.validate_static_nonneg()?;
    rhs.validate_static_nonneg()?;
    if lhs.rank() != 1 {
        return Err(ShapeError::RankMismatch {
            expected: 1,
            actual: lhs.rank(),
            context: "cross",
        });
    }
    if rhs.rank() != 1 {
        return Err(ShapeError::RankMismatch {
            expected: 1,
            actual: rhs.rank(),
            context: "cross",
        });
    }
    let merged = unify_exact_shapes(unifier, lhs, rhs, "cross")?;
    let sol = unifier.solve()?;
    let dim_expr = &merged.axes[0].extent;
    let three = Int::from(3);
    let seven = Int::from(7);
    let resolved = sol.resolved_const(dim_expr);
    match resolved {
        Some(c) if c == three || c == seven => Ok(TensorShape {
            axes: vec![ShapeAxis {
                name: merged.axes[0].name,
                extent: SizeExpr::Affine(super::AffineSize::constant(c)),
            }],
        }),
        Some(c) => Err(ShapeError::CrossDimensionInvalid {
            actual: c.to_string(),
        }),
        None => Err(ShapeError::CrossDimensionInvalid {
            actual: format!("{dim_expr} (must be statically proved equal to 3 or 7)"),
        }),
    }
}

/// Matrix / `2m`-level operator inverse `inv(a)` (`§8.4`):
/// requires even rank `2m >= 2`, pairs output axes `0..m` against input axes `m..2m`
/// (enforcing squareness `r_i == c_i`), and returns transposed shape `(c1..cm, r1..rm)`.
pub fn check_inv_shape(
    unifier: &mut ShapeUnifier,
    shape: &TensorShape,
) -> Result<TensorShape, ShapeError> {
    shape.validate_static_nonneg()?;
    let k = shape.rank();
    if k < 2 || k % 2 != 0 {
        return Err(ShapeError::NonInvertibleRank { op: "inv", rank: k });
    }
    let m = k / 2;
    for i in 0..m {
        unifier.unify_size(i, &shape.axes[i].extent, &shape.axes[m + i].extent)?;
    }
    shape.transpose_2m()
}

/// Linear system `solve(a, b)` (`§8.4`):
/// `a` is a `2m`-level square operator `(r1..rm, c1..cm)`, `b` has shape
/// `(r1..rm, k1..kq)` (`b.rank() >= m`); unifies `a[0..m] == b[0..m]` and returns
/// `(c1..cm, k1..kq)`.
pub fn check_solve_shapes(
    unifier: &mut ShapeUnifier,
    a_shape: &TensorShape,
    b_shape: &TensorShape,
) -> Result<TensorShape, ShapeError> {
    a_shape.validate_static_nonneg()?;
    b_shape.validate_static_nonneg()?;
    let k = a_shape.rank();
    if k < 2 || k % 2 != 0 {
        return Err(ShapeError::NonInvertibleRank {
            op: "solve",
            rank: k,
        });
    }
    let m = k / 2;
    if b_shape.rank() < m {
        return Err(ShapeError::RankTooLow {
            op: "solve",
            min_rank: m,
            actual: b_shape.rank(),
        });
    }
    for i in 0..m {
        unifier.unify_size(i, &a_shape.axes[i].extent, &a_shape.axes[m + i].extent)?;
        unifier.unify_size(i, &a_shape.axes[i].extent, &b_shape.axes[i].extent)?;
    }
    let mut axes = Vec::with_capacity(m + (b_shape.rank() - m));
    axes.extend_from_slice(&a_shape.axes[m..]);
    axes.extend_from_slice(&b_shape.axes[m..]);
    Ok(TensorShape { axes })
}

/// Propagates singleton assignments across `eqs` in `O(V + E)` via a Kahn worklist.
pub(super) fn propagate_singleton_eqs(
    bounds: &mut [crate::interval::Interval],
    eqs: &[AffineSize],
) -> Result<bool, ShapeError> {
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); bounds.len()];
    let mut unfixed = Vec::with_capacity(eqs.len());
    let mut queue = std::collections::VecDeque::new();
    for (ei, eq) in eqs.iter().enumerate() {
        let mut free = 0usize;
        for (v, _) in &eq.terms {
            if bounds[v.0 as usize].as_singleton().is_none() {
                free += 1;
                adj[v.0 as usize].push(ei);
            }
        }
        unfixed.push(free);
        if free <= 1 {
            queue.push_back(ei);
        }
    }
    let mut progressed = false;
    while let Some(ei) = queue.pop_front() {
        let mut constant = eqs[ei].constant.clone();
        let mut free_term: Option<(super::SizeVarId, zed_num::Int)> = None;
        for (v, c) in &eqs[ei].terms {
            if let Some(val) = bounds[v.0 as usize].as_singleton() {
                constant = constant.add(&c.mul(val));
            } else {
                free_term = Some((*v, c.clone()));
            }
        }
        let collapsed = match free_term {
            Some(t) => AffineSize::new(constant, vec![t]),
            None => AffineSize::constant(constant),
        };
        let target = collapsed.terms.first().map(|(v, _)| *v);
        super::unify::handle_collapsed_eq(bounds, &collapsed)?;
        if let Some(v) = target {
            progressed = true;
            for &dep in &adj[v.0 as usize] {
                if unfixed[dep] > 0 {
                    unfixed[dep] -= 1;
                    if unfixed[dep] == 1 {
                        queue.push_back(dep);
                    }
                }
            }
        }
    }
    Ok(progressed)
}

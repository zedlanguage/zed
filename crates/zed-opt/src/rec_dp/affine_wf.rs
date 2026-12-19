//! General `d`-dimensional integer affine-hyperplane wavefront geometry and
//! unimodular skew planner for recursive-to-DP lowering (`Wave O22A`).
//!
//! For `d >= 1` recursion indices and constant dependence vectors
//! `d_k = p - p_src in Z^d` (positive, zero, or negative components), the
//! wavefront is the integer affine function `w(p) = n . p + c` with a primitive
//! normal `n in Z^d` satisfying `n . d_k >= 1`, so every source point lies on a
//! strictly earlier hyperplane. The planner additionally derives a unimodular
//! shear `U in GL_d(Z)` (`det U = +/-1`) with `U d_k >= 0` componentwise, turning
//! skewed recurrences (e.g. `f(i - 1, j) + f(i - 1, j + 1)`) into non-negative
//! skewed coordinates where rectangular tiles are legal.

#![forbid(unsafe_code)]

use thiserror::Error;

use super::affine_solve::{dot_i128, gcd_u64, solve_normal};

/// Exact affine wavefront geometry certified for one dependence cone.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AffineWavefrontShape {
    /// Number of recursion indices `d >= 1`.
    pub dims: usize,
    /// Primitive (`gcd == 1`) integer hyperplane normal `n in Z^d`.
    pub normal: Vec<i64>,
    /// `min_k n . d_k >= 1`.
    pub min_wave_step: i64,
    /// `L = max_k n . d_k >= 1`; a live frontier ring needs `L + 1` slices.
    pub max_wave_lag: i64,
    /// `true` iff every dependence component is `>= 0` (rectangular tiling legal).
    pub is_axis_nonneg: bool,
    /// Row-major `d x d` unimodular shear `U` with `(U d_k)_r >= 0` for all `k, r`.
    pub unimodular_shear: Vec<Vec<i64>>,
}

/// Fail-closed reasons returned by the affine wavefront planner and verifier.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum AffineWavefrontError {
    /// `dims == 0`.
    #[error("affine wavefront requires at least one recursion index")]
    ZeroDims,
    /// No dependence vectors were supplied.
    #[error("affine wavefront requires at least one dependence vector")]
    NoDependences,
    /// Dependence vector `index` has a length different from `dims`.
    #[error("dependence vector {index} has the wrong dimension")]
    DimMismatch {
        /// Offending dependence index.
        index: usize,
    },
    /// Dependence vector `index` is identically zero (direct self-cycle).
    #[error("dependence vector {index} is zero (self-cycle)")]
    ZeroDependence {
        /// Offending dependence index.
        index: usize,
    },
    /// No separating hyperplane exists (`0 in conv{d_k}`: cyclic recurrence).
    #[error("no separating integer hyperplane exists (cyclic dependence cone)")]
    Infeasible,
    /// Exact `i128` arithmetic overflowed (fail closed).
    #[error("affine wavefront arithmetic overflowed")]
    Overflow,
    /// The certified normal is not primitive or violates `n . d_k >= 1`.
    #[error("normal is not a primitive separating hyperplane")]
    BadNormal,
    /// Recorded `min_wave_step` / `max_wave_lag` / `is_axis_nonneg` disagree with `deps`.
    #[error("recorded wave step, lag, or axis flag is inconsistent")]
    BadSummary,
    /// `U` is not a `d x d` integer matrix with `det(U) = +/-1`.
    #[error("shear matrix is not unimodular")]
    NotUnimodular,
    /// Some `(U d_k)_r < 0`.
    #[error("shear matrix leaves a negative skewed dependence component")]
    NegativeSkew,
}

/// Solves the exact affine wavefront geometry for `deps` over `dims` indices.
///
/// # Errors
/// Returns [`AffineWavefrontError`] when the cone is empty, malformed, cyclic,
/// or exact arithmetic overflows.
pub fn solve_affine_wavefront(
    dims: usize,
    deps: &[Vec<i64>],
) -> Result<AffineWavefrontShape, AffineWavefrontError> {
    check_deps(dims, deps)?;
    let normal = solve_normal(dims, deps).ok_or(AffineWavefrontError::Infeasible)?;
    let (min_wave_step, max_wave_lag) = wave_steps(&normal, deps)?;
    let is_axis_nonneg = deps.iter().all(|d| d.iter().all(|&c| c >= 0));
    let unimodular_shear = if is_axis_nonneg {
        identity(dims)
    } else {
        skew_shear(&normal, deps)?
    };
    let shape = AffineWavefrontShape {
        dims,
        normal,
        min_wave_step,
        max_wave_lag,
        is_axis_nonneg,
        unimodular_shear,
    };
    verify_affine_wavefront_shape(&shape, deps)?;
    Ok(shape)
}

/// Independently re-verifies every certified property of `shape` against `deps`:
/// primitive `n` with `n . d_k >= 1`, consistent step/lag/axis summaries,
/// `det(U) in {-1, +1}`, and `(U d_k)_r >= 0` for every `k, r`.
///
/// # Errors
/// Returns the first violated property as an [`AffineWavefrontError`].
pub fn verify_affine_wavefront_shape(
    shape: &AffineWavefrontShape,
    deps: &[Vec<i64>],
) -> Result<(), AffineWavefrontError> {
    check_deps(shape.dims, deps)?;
    if shape.normal.len() != shape.dims || !is_primitive(&shape.normal) {
        return Err(AffineWavefrontError::BadNormal);
    }
    let (lo, hi) = wave_steps(&shape.normal, deps)?;
    let axis = deps.iter().all(|d| d.iter().all(|&c| c >= 0));
    if lo != shape.min_wave_step || hi != shape.max_wave_lag || axis != shape.is_axis_nonneg {
        return Err(AffineWavefrontError::BadSummary);
    }
    let u = &shape.unimodular_shear;
    if u.len() != shape.dims || u.iter().any(|row| row.len() != shape.dims) {
        return Err(AffineWavefrontError::NotUnimodular);
    }
    if determinant(u)?.abs() != 1 {
        return Err(AffineWavefrontError::NotUnimodular);
    }
    for d in deps {
        for row in u {
            if dot_i128(row, d).ok_or(AffineWavefrontError::Overflow)? < 0 {
                return Err(AffineWavefrontError::NegativeSkew);
            }
        }
    }
    Ok(())
}

impl AffineWavefrontShape {
    /// Minimum number of live frontier slices (`L + 1`).
    #[must_use]
    pub fn ring_slices(&self) -> u32 {
        u32::try_from(self.max_wave_lag.saturating_add(1)).unwrap_or(u32::MAX)
    }

    /// Exact wave index `n . p` of point `p` (`None` on overflow or mismatch).
    #[must_use]
    pub fn wave_of(&self, p: &[i64]) -> Option<i64> {
        dot_i128(&self.normal, p).and_then(|v| i64::try_from(v).ok())
    }

    /// Applies the shear: `tau = U p` (`None` on overflow or mismatch).
    #[must_use]
    pub fn skew_point(&self, p: &[i64]) -> Option<Vec<i64>> {
        self.unimodular_shear
            .iter()
            .map(|row| dot_i128(row, p).and_then(|v| i64::try_from(v).ok()))
            .collect()
    }

    /// Exact `(w_min, w_max)` of `n . p` over the box `0 <= p_r < box_dims[r]`
    /// (attained at box corners); `None` for an empty box or mismatch.
    #[must_use]
    pub fn wave_bounds(&self, box_dims: &[usize]) -> Option<(i64, i64)> {
        if box_dims.len() != self.dims || box_dims.contains(&0) {
            return None;
        }
        let (mut lo, mut hi) = (0i128, 0i128);
        for (&n, &ext) in self.normal.iter().zip(box_dims) {
            let far = i128::from(n).checked_mul(i128::try_from(ext - 1).ok()?)?;
            lo = lo.checked_add(far.min(0))?;
            hi = hi.checked_add(far.max(0))?;
        }
        Some((i64::try_from(lo).ok()?, i64::try_from(hi).ok()?))
    }

    /// Enumerates every lattice point `p` of the box `0 <= p_r < box_dims[r]` on
    /// hyperplane slice `n . p == w`, in lexicographic order.
    ///
    /// Runs in `O(prod_{r != a} box_dims[r])` for the solved axis `a` (the last
    /// axis with `n_a != 0`); every free-coordinate combination must be visited
    /// once because each may contribute one slice point.
    #[must_use]
    pub fn slice_points(&self, box_dims: &[usize], w: i64) -> Vec<Vec<i64>> {
        let mut out = Vec::new();
        let Some(axis) = self.normal.iter().rposition(|&c| c != 0) else {
            return out;
        };
        if box_dims.len() != self.dims || box_dims.contains(&0) {
            return out;
        }
        let n_a = i128::from(self.normal[axis]);
        let ext_a = i128::try_from(box_dims[axis]).unwrap_or(i128::MAX);
        let mut p = vec![0i64; self.dims];
        loop {
            let partial = self
                .normal
                .iter()
                .zip(&p)
                .enumerate()
                .filter(|&(r, _)| r != axis)
                .try_fold(0i128, |acc, (_, (&c, &x))| {
                    acc.checked_add(i128::from(c) * i128::from(x))
                });
            if let Some(part) = partial
                && let Some(rem) = i128::from(w).checked_sub(part)
                && rem % n_a == 0
                && (0..ext_a).contains(&(rem / n_a))
                && let Ok(val) = i64::try_from(rem / n_a)
            {
                p[axis] = val;
                out.push(p.clone());
                p[axis] = 0;
            }
            if !advance_odometer(&mut p, box_dims, axis) {
                return out;
            }
        }
    }
}

/// Advances `p` lexicographically over the box, skipping `skip`; `false` when done.
fn advance_odometer(p: &mut [i64], box_dims: &[usize], skip: usize) -> bool {
    for r in (0..p.len()).rev() {
        if r == skip {
            continue;
        }
        let ext = i64::try_from(box_dims[r]).unwrap_or(i64::MAX);
        if p[r] + 1 < ext {
            p[r] += 1;
            return true;
        }
        p[r] = 0;
    }
    false
}

fn check_deps(dims: usize, deps: &[Vec<i64>]) -> Result<(), AffineWavefrontError> {
    if dims == 0 {
        return Err(AffineWavefrontError::ZeroDims);
    }
    if deps.is_empty() {
        return Err(AffineWavefrontError::NoDependences);
    }
    for (index, d) in deps.iter().enumerate() {
        if d.len() != dims {
            return Err(AffineWavefrontError::DimMismatch { index });
        }
        if d.iter().all(|&c| c == 0) {
            return Err(AffineWavefrontError::ZeroDependence { index });
        }
    }
    Ok(())
}

fn wave_steps(normal: &[i64], deps: &[Vec<i64>]) -> Result<(i64, i64), AffineWavefrontError> {
    let (mut lo, mut hi) = (i64::MAX, i64::MIN);
    for d in deps {
        let v = dot_i128(normal, d).ok_or(AffineWavefrontError::Overflow)?;
        let v = i64::try_from(v).map_err(|_| AffineWavefrontError::Overflow)?;
        if v < 1 {
            return Err(AffineWavefrontError::BadNormal);
        }
        lo = lo.min(v);
        hi = hi.max(v);
    }
    Ok((lo, hi))
}

fn is_primitive(v: &[i64]) -> bool {
    v.iter()
        .fold(0u64, |acc, &c| gcd_u64(acc, c.unsigned_abs()))
        == 1
}

fn identity(dims: usize) -> Vec<Vec<i64>> {
    (0..dims)
        .map(|r| (0..dims).map(|c| i64::from(r == c)).collect())
        .collect()
}

/// Builds `U = [n; B + c n]`: `[n; B]` is the unimodular completion of the
/// primitive normal `n`, and adding `c_r >= 0` copies of row `n` to row `r`
/// (determinant-preserving) lifts every `row_r . d_k` to `>= 0` because
/// `n . d_k >= 1`.
pub(super) fn skew_shear(
    normal: &[i64],
    deps: &[Vec<i64>],
) -> Result<Vec<Vec<i64>>, AffineWavefrontError> {
    let mut u = unimodular_completion(normal)?;
    for row in u.iter_mut().skip(1) {
        let mut lift = 0i128;
        for d in deps {
            let rd = dot_i128(row, d).ok_or(AffineWavefrontError::Overflow)?;
            let nd = dot_i128(normal, d).ok_or(AffineWavefrontError::Overflow)?;
            if rd < 0 && nd > 0 {
                lift = lift.max((-rd + nd - 1) / nd);
            }
        }
        let lift = i64::try_from(lift).map_err(|_| AffineWavefrontError::Overflow)?;
        for (cell, &n) in row.iter_mut().zip(normal) {
            *cell = n
                .checked_mul(lift)
                .and_then(|x| cell.checked_add(x))
                .ok_or(AffineWavefrontError::Overflow)?;
        }
    }
    Ok(u)
}

/// Extended-Euclid column reduction `n W = e_1` tracking `W^{-1}` by the
/// inverse row operations; the first row of `W^{-1}` is then exactly `n`.
pub(super) fn unimodular_completion(normal: &[i64]) -> Result<Vec<Vec<i64>>, AffineWavefrontError> {
    let dims = normal.len();
    let mut v: Vec<i128> = normal.iter().map(|&c| i128::from(c)).collect();
    let mut winv: Vec<Vec<i128>> = (0..dims)
        .map(|r| (0..dims).map(|c| i128::from(r == c)).collect())
        .collect();
    while let Some(piv) = (0..dims)
        .filter(|&i| v[i] != 0)
        .min_by_key(|&i| v[i].unsigned_abs())
        .filter(|&p| (0..dims).any(|j| j != p && v[j] != 0))
    {
        for j in 0..dims {
            if j == piv || v[j] == 0 {
                continue;
            }
            let q = v[j] / v[piv];
            v[j] -= q * v[piv];
            let src = winv[j].clone();
            for (dst, s) in winv[piv].iter_mut().zip(src) {
                *dst = s
                    .checked_mul(q)
                    .and_then(|x| dst.checked_add(x))
                    .ok_or(AffineWavefrontError::Overflow)?;
            }
        }
    }
    let lead = v.iter().position(|&c| c != 0).unwrap_or(0);
    if v.get(lead).is_none_or(|c| c.abs() != 1) {
        return Err(AffineWavefrontError::BadNormal);
    }
    winv.swap(0, lead);
    if v[lead] < 0 {
        winv[0].iter_mut().for_each(|c| *c = -*c);
    }
    winv.into_iter()
        .map(|row| {
            row.into_iter()
                .map(|c| i64::try_from(c).map_err(|_| AffineWavefrontError::Overflow))
                .collect()
        })
        .collect()
}

/// Exact integer determinant by fraction-free Bareiss elimination with row
/// pivoting (`O(d^3)` — irreducible for a general dense `d x d` determinant).
fn determinant(m: &[Vec<i64>]) -> Result<i128, AffineWavefrontError> {
    let n = m.len();
    let mut a: Vec<Vec<i128>> = m
        .iter()
        .map(|row| row.iter().map(|&c| i128::from(c)).collect())
        .collect();
    let (mut sign, mut prev) = (1i128, 1i128);
    for k in 0..n {
        let Some(p) = (k..n).find(|&r| a[r][k] != 0) else {
            return Ok(0);
        };
        if p != k {
            a.swap(p, k);
            sign = -sign;
        }
        let akk = a[k][k];
        let (top, bottom) = a.split_at_mut(k + 1);
        let pivot_row = &top[k];
        for row in bottom.iter_mut() {
            let rik = row[k];
            for (cell, &pkj) in row.iter_mut().zip(pivot_row.iter()).skip(k + 1) {
                let num = cell
                    .checked_mul(akk)
                    .zip(rik.checked_mul(pkj))
                    .and_then(|(x, y)| x.checked_sub(y))
                    .ok_or(AffineWavefrontError::Overflow)?;
                *cell = num / prev;
            }
        }
        prev = akk;
    }
    Ok(sign * a[n - 1][n - 1])
}

pub(super) mod ring2_types {
    use zed_ds::Id;
    use zed_span::Span;
    use zed_zir::{EdgeFact, FuncId, NodeId, NodeKind, RegionId, ValueId, ValueOrigin, ZirModule};

    use crate::laws::index::ModuleIndex;

    pub(in crate::rec_dp) enum Row0ZeroSpec {
        OuterVal(ValueId),
        EvalStepAtZero,
    }

    pub(in crate::rec_dp) struct SliceExpr {
        pub(in crate::rec_dp) param: ValueId,
        pub(in crate::rec_dp) nodes: Vec<NodeId>,
        pub(in crate::rec_dp) result: ValueId,
    }

    pub(in crate::rec_dp) struct CellExpr {
        pub(in crate::rec_dp) params: (ValueId, ValueId, ValueId, ValueId),
        pub(in crate::rec_dp) nodes: Vec<NodeId>,
        pub(in crate::rec_dp) gets: [Vec<(NodeId, ValueId)>; 3],
        pub(in crate::rec_dp) result: ValueId,
    }

    pub(in crate::rec_dp) struct Ring2Plan {
        pub(in crate::rec_dp) func: FuncId,
        pub(in crate::rec_dp) reg_id: RegionId,
        pub(in crate::rec_dp) entry_nid: NodeId,
        pub(in crate::rec_dp) span: Span,
        pub(in crate::rec_dp) bounds: (ValueId, ValueId),
        pub(in crate::rec_dp) facts: (EdgeFact, EdgeFact, EdgeFact, EdgeFact),
        pub(in crate::rec_dp) dummy_val: i64,
        pub(in crate::rec_dp) r0_zero: Row0ZeroSpec,
        pub(in crate::rec_dp) steps: (SliceExpr, SliceExpr),
        pub(in crate::rec_dp) cell: CellExpr,
        pub(in crate::rec_dp) post_gets: Vec<(RegionId, NodeId, ValueId, EdgeFact)>,
        pub(in crate::rec_dp) dead_nids: Vec<NodeId>,
    }

    pub(in crate::rec_dp) struct Ring2Index {
        pub(in crate::rec_dp) base: ModuleIndex,
        pub(in crate::rec_dp) users: Vec<Vec<(RegionId, NodeId)>>,
        pub(in crate::rec_dp) in_results: Vec<bool>,
        pub(in crate::rec_dp) node_pos: Vec<u32>,
    }

    impl Ring2Index {
        pub(in crate::rec_dp) fn build(src: &ZirModule) -> Self {
            let base = ModuleIndex::build(src);
            let mut users = vec![Vec::new(); src.values.len()];
            let mut in_results = vec![false; src.values.len()];
            let mut node_pos = vec![0u32; src.nodes.len()];
            for (rid, reg) in src.regions.iter_enumerated() {
                for (pos, &nid) in reg.nodes.iter().enumerate() {
                    node_pos[nid.index()] = u32::try_from(pos).unwrap_or(u32::MAX);
                    let ins = src.node_inputs(nid).unwrap_or(&[]);
                    if matches!(src.nodes.get(nid).map(|n| n.kind), Some(NodeKind::Return)) {
                        ins.iter().for_each(|&v| in_results[v.index()] = true);
                    } else {
                        ins.iter().for_each(|&v| users[v.index()].push((rid, nid)));
                    }
                }
                reg.results
                    .iter()
                    .for_each(|&v| in_results[v.index()] = true);
            }
            Self {
                base,
                users,
                in_results,
                node_pos,
            }
        }

        pub(in crate::rec_dp) fn dominates(
            &self,
            src: &ZirModule,
            vid: ValueId,
            reg: RegionId,
            pos: u32,
        ) -> bool {
            let Some(vdef) = src.values.get(vid) else {
                return false;
            };
            if vdef.region == reg {
                return match vdef.origin {
                    ValueOrigin::RegionParam { .. } => true,
                    ValueOrigin::NodeOutput { node, .. } => self.node_pos[node.index()] < pos,
                };
            }
            let mut cur = self.base.region_parent[reg.index()];
            while let Some(anc) = cur {
                if anc == vdef.region {
                    return true;
                }
                cur = self.base.region_parent[anc.index()];
            }
            false
        }
    }
}

//! Exact unimodular integer skewing `U in GL_d(Z)` with verified integer inverse
//! `U^{-1}`, and the intra-hyperplane SIMD step vector solver `v in ker(n) ∩ Z^d`.
//!
//! # Unimodular Skew Theorem
//! Every elementary row operation `row_r += f * row_s` (`r != s`, determinant `+1`),
//! row swap (`-1`), and row negation (`-1`) is unimodular, so any finite product of
//! them lies in `GL_d(Z)`. Each operation is mirrored on the tracked inverse as the matching inverse
//! column operation (`col_s -= f * col_r`, column swap, column negation), so the pair
//! `(U, U^{-1})` remains exact by induction. [`UnimodularSkew::verify`] re-checks
//! `U * U^{-1} == I_d` in overflow-free `i128` before any plan is accepted.
//!
//! # Strip Independence Theorem
//! If `n . v == 0` and `n . d_k >= 1` for every dependence `d_k`, then no lane
//! difference `j * v` (`j != 0`) equals any `d_k` (its hyperplane step is `0`), so the
//! `W` cells `p, p + v, ..., p + (W - 1) v` are pairwise independent and may be computed
//! in one SIMD pass with zero data races.

#![forbid(unsafe_code)]

use crate::wavefront::WavefrontError;

const OVERFLOW: WavefrontError = WavefrontError::HyperplaneOverflow;

fn to_i64(v: i128) -> Result<i64, WavefrontError> {
    i64::try_from(v).map_err(|_| OVERFLOW)
}

/// Exact unimodular skew pair `(U, U^{-1})` stored row-major as `d x d` `i64` matrices.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct UnimodularSkew {
    dim: usize,
    u: Vec<i64>,
    inv: Vec<i64>,
}

impl UnimodularSkew {
    /// Returns the identity skew `U = U^{-1} = I_d` (zero skew overhead).
    #[must_use]
    pub fn identity(dim: usize) -> Self {
        let mut u = vec![0i64; dim * dim];
        for r in 0..dim {
            u[r * dim + r] = 1;
        }
        Self {
            dim,
            inv: u.clone(),
            u,
        }
    }

    /// Validates a caller-supplied pair, failing closed unless both matrices are
    /// `d x d` and `U * U^{-1} == I_d` holds exactly (rejecting non-unimodular `U`).
    pub fn from_parts(dim: usize, u: &[i64], inv: &[i64]) -> Result<Self, WavefrontError> {
        let cells = dim.checked_mul(dim).ok_or(OVERFLOW)?;
        if dim == 0 || u.len() != cells || inv.len() != cells {
            return Err(WavefrontError::DimensionMismatch {
                expected: cells,
                got: u.len().min(inv.len()),
            });
        }
        let skew = Self {
            dim,
            u: u.to_vec(),
            inv: inv.to_vec(),
        };
        skew.verify()?;
        Ok(skew)
    }

    /// Returns the lattice dimension `d`.
    #[inline]
    #[must_use]
    pub const fn dim(&self) -> usize {
        self.dim
    }

    /// Borrows the row-major `d x d` skew matrix `U`.
    #[inline]
    #[must_use]
    pub fn matrix(&self) -> &[i64] {
        &self.u
    }

    /// Borrows the row-major `d x d` exact integer inverse `U^{-1}`.
    #[inline]
    #[must_use]
    pub fn inverse(&self) -> &[i64] {
        &self.inv
    }

    /// Returns `true` iff `U == I_d`.
    #[must_use]
    pub fn is_identity(&self) -> bool {
        self.u == Self::identity(self.dim).u
    }

    /// Re-verifies `U * U^{-1} == I_d` and `U^{-1} * U == I_d` in exact `i128`.
    pub fn verify(&self) -> Result<(), WavefrontError> {
        let d = self.dim;
        for (a, b) in [(&self.u, &self.inv), (&self.inv, &self.u)] {
            for r in 0..d {
                for c in 0..d {
                    let mut acc = 0i128;
                    for k in 0..d {
                        let term = i128::from(a[r * d + k]) * i128::from(b[k * d + c]);
                        acc = acc.checked_add(term).ok_or(OVERFLOW)?;
                    }
                    if acc != i128::from(r == c) {
                        return Err(WavefrontError::InvalidHyperplane {
                            reason: "skew matrix is not unimodular: U * U^-1 != I",
                        });
                    }
                }
            }
        }
        Ok(())
    }

    /// Computes `out = M * x` for `M in {U, U^{-1}}` with checked `i64` results.
    fn mul(m: &[i64], d: usize, x: &[i64], out: &mut [i64]) -> Result<(), WavefrontError> {
        if x.len() != d || out.len() != d {
            return Err(WavefrontError::DimensionMismatch {
                expected: d,
                got: x.len().min(out.len()),
            });
        }
        for (r, slot) in out.iter_mut().enumerate() {
            let row = &m[r * d..(r + 1) * d];
            let mut acc = 0i128;
            for (&a, &b) in row.iter().zip(x) {
                acc = acc
                    .checked_add(i128::from(a) * i128::from(b))
                    .ok_or(OVERFLOW)?;
            }
            *slot = to_i64(acc)?;
        }
        Ok(())
    }

    /// Computes `out = U * x` (checked, fail-closed on dimension mismatch or overflow).
    pub fn apply(&self, x: &[i64], out: &mut [i64]) -> Result<(), WavefrontError> {
        Self::mul(&self.u, self.dim, x, out)
    }

    /// Computes `out = U^{-1} * x` (checked, fail-closed on dimension mismatch or overflow).
    pub fn apply_inverse(&self, x: &[i64], out: &mut [i64]) -> Result<(), WavefrontError> {
        Self::mul(&self.inv, self.dim, x, out)
    }

    /// Applies `row_r(U) += f * row_s(U)` and mirrors `col_s(U^-1) -= f * col_r(U^-1)`.
    fn add_row_multiple(&mut self, r: usize, s: usize, f: i64) -> Result<(), WavefrontError> {
        let d = self.dim;
        for c in 0..d {
            let src = i128::from(self.u[s * d + c]) * i128::from(f);
            self.u[r * d + c] = to_i64(i128::from(self.u[r * d + c]) + src)?;
        }
        for row in 0..d {
            let src = i128::from(self.inv[row * d + r]) * i128::from(f);
            self.inv[row * d + s] = to_i64(i128::from(self.inv[row * d + s]) - src)?;
        }
        Ok(())
    }

    /// Swaps rows `r, s` of `U` and columns `r, s` of `U^{-1}`.
    fn swap_rows(&mut self, r: usize, s: usize) {
        let d = self.dim;
        for c in 0..d {
            self.u.swap(r * d + c, s * d + c);
            self.inv.swap(c * d + r, c * d + s);
        }
    }

    /// Negates row `r` of `U` and column `r` of `U^{-1}`.
    fn negate_row(&mut self, r: usize) -> Result<(), WavefrontError> {
        let d = self.dim;
        for c in 0..d {
            self.u[r * d + c] = self.u[r * d + c].checked_neg().ok_or(OVERFLOW)?;
            self.inv[c * d + r] = self.inv[c * d + r].checked_neg().ok_or(OVERFLOW)?;
        }
        Ok(())
    }
}

/// Returns `true` iff every component of every dependence vector is `>= 0`.
#[must_use]
pub fn deps_nonnegative(deps: &[Vec<i32>]) -> bool {
    deps.iter().all(|dep| dep.iter().all(|&x| x >= 0))
}

fn transform_deps(
    skew: &UnimodularSkew,
    deps: &[Vec<i32>],
) -> Result<Vec<Vec<i64>>, WavefrontError> {
    let d = skew.dim;
    let mut out = Vec::with_capacity(deps.len());
    for dep in deps {
        let x: Vec<i64> = dep.iter().map(|&v| i64::from(v)).collect();
        let mut y = vec![0i64; d];
        skew.apply(&x, &mut y)?;
        out.push(y);
    }
    Ok(out)
}

/// Smallest `f >= 0` with `cur + f * piv >= 0` for every `(cur, piv)` with `cur < 0`
/// and `piv > 0` (`ceil(-cur / piv)`).
fn min_shear_factor(pairs: impl Iterator<Item = (i64, i64)>) -> i64 {
    pairs
        .filter(|&(cur, piv)| cur < 0 && piv > 0)
        .map(|(cur, piv)| (-i128::from(cur) + i128::from(piv) - 1) / i128::from(piv))
        .map(|f| i64::try_from(f).unwrap_or(i64::MAX))
        .max()
        .unwrap_or(0)
}

/// Greedy lower-unitriangular shear `row_r += f_{r,s} * row_s` (`s < r`).
fn greedy_shear(dim: usize, deps: &[Vec<i32>]) -> Result<Option<UnimodularSkew>, WavefrontError> {
    let mut skew = UnimodularSkew::identity(dim);
    for r in 0..dim {
        for s in 0..r {
            let t = transform_deps(&skew, deps)?;
            let f = min_shear_factor(t.iter().map(|y| (y[r], y[s])));
            if f > 0 {
                skew.add_row_multiple(r, s, f)?;
            }
        }
        if transform_deps(&skew, deps)?.iter().any(|y| y[r] < 0) {
            return Ok(None);
        }
    }
    Ok(Some(skew))
}

/// Completes the primitive normal `n / gcd(n)` to a unimodular `U` whose first row
/// is `n / gcd(n)` via extended-Euclid column reduction, then shears every other row
/// by a non-negative multiple of row `0` so all skewed dependences are `>= 0`.
fn normal_row_skew(normal: &[i64], deps: &[Vec<i32>]) -> Result<UnimodularSkew, WavefrontError> {
    let d = normal.len();
    let mut skew = UnimodularSkew::identity(d);
    let mut y: Vec<i128> = normal.iter().map(|&v| i128::from(v)).collect();
    loop {
        let nonzero: Vec<usize> = (0..d).filter(|&i| y[i] != 0).collect();
        let Some(&piv) = nonzero.iter().min_by_key(|&&i| (y[i].unsigned_abs(), i)) else {
            return Err(WavefrontError::InvalidHyperplane {
                reason: "hyperplane normal must be non-zero",
            });
        };
        if nonzero.len() == 1 {
            if piv != 0 {
                skew.swap_rows(0, piv);
                y.swap(0, piv);
            }
            if y[0] < 0 {
                skew.negate_row(0)?;
                y[0] = -y[0];
            }
            break;
        }
        for &a in nonzero.iter().filter(|&&a| a != piv) {
            let q = y[a].div_euclid(y[piv]);
            y[a] -= q * y[piv];
            skew.add_row_multiple(piv, a, to_i64(q)?)?;
        }
    }
    for r in 1..d {
        let t = transform_deps(&skew, deps)?;
        let f = min_shear_factor(t.iter().map(|y| (y[r], y[0])));
        if f > 0 {
            skew.add_row_multiple(r, 0, f)?;
        }
    }
    Ok(skew)
}

/// Constructs the exact unimodular skew `U` making every skewed dependence `U d_k >= 0`.
///
/// Returns `I_d` when all `d_{k,r} >= 0`; otherwise tries a greedy lower-unitriangular
/// shear (e.g. `[[1, 0], [1, 1]]` for `{(1, 0), (1, -1)}`) and falls back to the
/// normal-row completion. Fails closed unless `U * U^{-1} == I_d` and `U d_k >= 0`.
pub fn plan_unimodular_skew(
    normal: &[i64],
    deps: &[Vec<i32>],
) -> Result<UnimodularSkew, WavefrontError> {
    let d = normal.len();
    let skew = if deps_nonnegative(deps) {
        UnimodularSkew::identity(d)
    } else if let Some(s) = greedy_shear(d, deps)? {
        s
    } else {
        normal_row_skew(normal, deps)?
    };
    skew.verify()?;
    if transform_deps(&skew, deps)?
        .iter()
        .flatten()
        .any(|&x| x < 0)
    {
        return Err(WavefrontError::InvalidHyperplane {
            reason: "unimodular skew left a negative skewed dependence component",
        });
    }
    Ok(skew)
}

/// Certified intra-hyperplane SIMD step `v in ker(n) ∩ Z^d \ {0}` with its exact
/// row-major linear memory stride `sum_r v_r * stride_r`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SimdStepVec {
    /// Primitive step vector `v` (first non-zero component positive, `n . v == 0`).
    pub step: Vec<i64>,
    /// Exact signed linear stride `sum_r v_r * stride_r` between adjacent lanes.
    pub linear_stride: i64,
}

/// Verifies `n . v == 0` exactly (`i128`), failing closed on mismatch or `v == 0`.
pub fn verify_step_in_kernel(normal: &[i64], step: &[i64]) -> Result<(), WavefrontError> {
    if normal.len() != step.len() {
        return Err(WavefrontError::DimensionMismatch {
            expected: normal.len(),
            got: step.len(),
        });
    }
    let dot: i128 = normal
        .iter()
        .zip(step)
        .map(|(&a, &b)| i128::from(a) * i128::from(b))
        .sum();
    if dot != 0 || step.iter().all(|&x| x == 0) {
        return Err(WavefrontError::InvalidHyperplane {
            reason: "SIMD step vector must be non-zero and satisfy n . v == 0",
        });
    }
    Ok(())
}

/// Computes the exact signed linear stride `sum_r v_r * stride_r` (checked).
pub fn linear_stride_of(step: &[i64], strides: &[usize]) -> Result<i64, WavefrontError> {
    if step.len() != strides.len() {
        return Err(WavefrontError::DimensionMismatch {
            expected: strides.len(),
            got: step.len(),
        });
    }
    let mut acc = 0i128;
    for (&v, &s) in step.iter().zip(strides) {
        let s = i128::try_from(s).map_err(|_| OVERFLOW)?;
        acc = acc.checked_add(i128::from(v) * s).ok_or(OVERFLOW)?;
    }
    to_i64(acc)
}

const fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn pair_step(normal: &[i64], r: usize, s: usize) -> Result<Vec<i64>, WavefrontError> {
    let (nr, ns) = (i128::from(normal[r]), i128::from(normal[s]));
    let g = gcd_u128(nr.unsigned_abs(), ns.unsigned_abs());
    let g = i128::try_from(g).map_err(|_| OVERFLOW)?;
    let (mut vr, mut vs) = (ns / g, -(nr / g));
    if vr < 0 {
        vr = -vr;
        vs = -vs;
    }
    let mut step = vec![0i64; normal.len()];
    step[r] = to_i64(vr)?;
    step[s] = to_i64(vs)?;
    Ok(step)
}

/// Solves for the primitive SIMD step `v in ker(n) ∩ Z^d` minimizing `|linear_stride|`.
///
/// Candidates are unit axes `e_r` with `n_r == 0` (contiguous lanes) and the pairwise
/// kernel generators `(n_s e_r - n_r e_s) / gcd(n_r, n_s)`. Returns `None` for `d == 1`.
pub fn solve_simd_step(
    normal: &[i64],
    strides: &[usize],
) -> Result<Option<SimdStepVec>, WavefrontError> {
    let d = normal.len();
    if strides.len() != d {
        return Err(WavefrontError::DimensionMismatch {
            expected: d,
            got: strides.len(),
        });
    }
    let mut cands: Vec<Vec<i64>> = Vec::new();
    for (r, _) in normal.iter().enumerate().filter(|&(_, &nr)| nr == 0) {
        let mut e = vec![0i64; d];
        e[r] = 1;
        cands.push(e);
    }
    for (r, &nr) in normal.iter().enumerate() {
        for (s, &ns) in normal.iter().enumerate().skip(r + 1) {
            if nr != 0 && ns != 0 {
                cands.push(pair_step(normal, r, s)?);
            }
        }
    }
    let mut best: Option<SimdStepVec> = None;
    for step in cands {
        verify_step_in_kernel(normal, &step)?;
        let linear_stride = linear_stride_of(&step, strides)?;
        if best
            .as_ref()
            .is_none_or(|b| linear_stride.unsigned_abs() < b.linear_stride.unsigned_abs())
        {
            best = Some(SimdStepVec {
                step,
                linear_stride,
            });
        }
    }
    Ok(best)
}

//! Reusable scratch workspace for zero-allocation Newtonian fixpoint iteration
//! and Kleene matrix closure (`0 -> 0 B` heap traffic across repeated solves).

#![forbid(unsafe_code)]

use super::poly::{NewtonConfig, NewtonError, PolySystem, PolyVar};
use super::semiring::IdempotentSemiring;
use super::tropical_exact::kleene_star_matrix_tropical_i128;

/// Reusable scratch buffers for [`kleene_star_matrix_into`] and
/// [`solve_newton_scc_into`].
///
/// Pre-sizing with [`NewtonWorkspace::with_capacity`] eliminates all heap
/// allocations across repeated fixed-point solves of SCCs up to `max_scc_dim`
/// and monomial degree up to `max_term_degree`.
#[derive(Clone, Debug)]
pub struct NewtonWorkspace<S> {
    pub(super) f_vals: Vec<S>,
    pub(super) next_vals: Vec<S>,
    pub(super) jac: Vec<S>,
    pub(super) row_k: Vec<S>,
    pub(super) col_k: Vec<S>,
    pub(super) pref: Vec<S>,
    pub(super) suff: Vec<S>,
    pub(super) comp_vars: Vec<usize>,
}

impl<S> Default for NewtonWorkspace<S> {
    fn default() -> Self {
        Self::new()
    }
}

impl<S> NewtonWorkspace<S> {
    /// Creates an empty workspace that grows lazily on demand.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            f_vals: Vec::new(),
            next_vals: Vec::new(),
            jac: Vec::new(),
            row_k: Vec::new(),
            col_k: Vec::new(),
            pref: Vec::new(),
            suff: Vec::new(),
            comp_vars: Vec::new(),
        }
    }

    /// Pre-allocates scratch buffers so subsequent solves up to `max_scc_dim`
    /// and `max_term_degree` perform zero heap allocations.
    #[must_use]
    pub fn with_capacity(max_scc_dim: usize, max_term_degree: usize) -> Self {
        let mat_cap = max_scc_dim.saturating_mul(max_scc_dim);
        Self {
            f_vals: Vec::with_capacity(max_scc_dim),
            next_vals: Vec::with_capacity(max_scc_dim),
            jac: Vec::with_capacity(mat_cap),
            row_k: Vec::with_capacity(max_scc_dim),
            col_k: Vec::with_capacity(max_scc_dim),
            pref: Vec::with_capacity(max_term_degree),
            suff: Vec::with_capacity(max_term_degree),
            comp_vars: Vec::with_capacity(max_scc_dim),
        }
    }
}

/// Computes the exact Kleene star closure `A*` of a flat row-major `dim × dim`
/// matrix reusing `ws` scratch buffers (`0 B` heap allocation when `ws` is
/// pre-sized to `dim` for non-signed-tropical semirings).
///
/// Fails closed with [`NewtonError::MatrixDimMismatch`] when `mat.len() != dim * dim`.
pub fn kleene_star_matrix_into<S: IdempotentSemiring>(
    mat: &mut [S],
    dim: usize,
    ws: &mut NewtonWorkspace<S>,
) -> Result<(), NewtonError> {
    if dim.checked_mul(dim) != Some(mat.len()) {
        return Err(NewtonError::MatrixDimMismatch {
            dim,
            len: mat.len(),
        });
    }
    if S::from_tropical_signed_i128(None).is_some() {
        kleene_star_matrix_tropical_i128(mat, dim)?;
    } else {
        kleene_star_matrix_with_scratch(mat, dim, &mut ws.row_k, &mut ws.col_k);
    }
    Ok(())
}

/// Solves a single SCC of `sys` in place inside `values` using caller-owned
/// scratch buffers `ws`, returning `(rounds, converged)`.
///
/// Performs zero heap allocations when `ws` is pre-sized for `comp_vars.len()`
/// and the system's maximum monomial degree.
pub fn solve_newton_scc_into<S: IdempotentSemiring>(
    sys: &PolySystem<S>,
    comp_vars: &[usize],
    global_to_local: &[u32],
    values: &mut [S],
    config: NewtonConfig,
    ws: &mut NewtonWorkspace<S>,
) -> Result<(usize, bool), NewtonError> {
    config.validate()?;
    sys.validate()?;
    let n = sys.num_vars();
    let c = comp_vars.len();
    if c > config.max_scc_dim {
        return Err(NewtonError::SccDimExceeded {
            dim: c,
            limit: config.max_scc_dim,
        });
    }
    if values.len() < n || global_to_local.len() < n {
        return Err(NewtonError::InvalidConfig { field: "values" });
    }
    for &u in comp_vars {
        if u >= n {
            return Err(NewtonError::InvalidVar {
                var: PolyVar(u32::try_from(u).unwrap_or(u32::MAX)),
                num_vars: n,
            });
        }
    }
    if c == 0 {
        return Ok((0, true));
    }
    Ok(solve_newton_scc_with_workspace(
        sys,
        comp_vars,
        global_to_local,
        values,
        config,
        ws,
    ))
}

pub(super) fn kleene_star_matrix_with_scratch<S: IdempotentSemiring>(
    mat: &mut [S],
    dim: usize,
    row_k: &mut Vec<S>,
    col_k: &mut Vec<S>,
) {
    if dim == 0 {
        return;
    }
    if dim == 1 {
        mat[0] = mat[0].star().add(&S::one());
        return;
    }
    row_k.clear();
    row_k.resize(dim, S::zero());
    col_k.clear();
    col_k.resize(dim, S::zero());

    for k in 0..dim {
        let star_kk = mat[k * dim + k].star();
        for (j, slot) in row_k.iter_mut().enumerate() {
            *slot = star_kk.mul(&mat[k * dim + j]);
        }
        for (i, slot) in col_k.iter_mut().enumerate() {
            *slot = mat[i * dim + k].clone();
        }
        for (i, ci) in col_k.iter().enumerate() {
            if ci.is_zero() {
                continue;
            }
            let row_off = i * dim;
            for (j, rj) in row_k.iter().enumerate() {
                if rj.is_zero() {
                    continue;
                }
                let contrib = ci.mul(rj);
                mat[row_off + j] = mat[row_off + j].add(&contrib);
            }
        }
    }
    let one = S::one();
    for i in 0..dim {
        let diag = i * dim + i;
        mat[diag] = mat[diag].add(&one);
    }
}

pub(super) fn solve_newton_scc_with_workspace<S: IdempotentSemiring>(
    sys: &PolySystem<S>,
    comp_vars: &[usize],
    global_to_local: &[u32],
    values: &mut [S],
    config: NewtonConfig,
    ws: &mut NewtonWorkspace<S>,
) -> (usize, bool) {
    let c = comp_vars.len();
    ws.f_vals.clear();
    ws.f_vals.resize(c, S::zero());
    ws.next_vals.clear();
    ws.next_vals.resize(c, S::zero());
    ws.jac.clear();
    ws.jac.resize(c * c, S::zero());
    let mut rounds = 0usize;

    while rounds < config.max_rounds {
        rounds += 1;
        let mut at_fixpoint = true;
        for (i, &u) in comp_vars.iter().enumerate() {
            let fv = sys.eval_var_at(u, values);
            if fv != values[u] {
                at_fixpoint = false;
            }
            ws.f_vals[i] = fv;
        }
        if at_fixpoint {
            return (rounds, true);
        }
        sys.eval_jacobian_block_with_scratch(
            comp_vars,
            global_to_local,
            values,
            &mut ws.jac,
            &mut ws.pref,
            &mut ws.suff,
        );
        kleene_star_matrix_with_scratch(&mut ws.jac, c, &mut ws.row_k, &mut ws.col_k);

        for i in 0..c {
            let mut acc = values[comp_vars[i]].clone();
            let row_off = i * c;
            for j in 0..c {
                if ws.jac[row_off + j].is_zero() || ws.f_vals[j].is_zero() {
                    continue;
                }
                let prod = ws.jac[row_off + j].mul(&ws.f_vals[j]);
                acc = acc.add(&prod);
            }
            ws.next_vals[i] = acc;
        }
        for (i, &u) in comp_vars.iter().enumerate() {
            values[u] = ws.next_vals[i].clone();
        }
    }
    let at_fixpoint = comp_vars
        .iter()
        .all(|&u| sys.eval_var_at(u, values) == values[u]);
    (rounds, at_fixpoint)
}

#[cfg(test)]
#[path = "workspace_tests.rs"]
mod workspace_tests;

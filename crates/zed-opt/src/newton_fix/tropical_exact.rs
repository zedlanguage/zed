//! Exact `i128` signed-tropical Newtonian SCC solver and Bellman-Ford negative-cycle
//! verifier eliminating `i64` clamping hazards for [`super::TropicalI64`].

#![forbid(unsafe_code)]

use zed_ds::NodeId;

use super::poly::{NewtonConfig, NewtonError, NewtonReport, PolyExpr, PolySystem, PolyTerm};
use super::semiring::IdempotentSemiring;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum Trop128 {
    NegInf,
    Finite(i128),
    #[default]
    Inf,
}

impl Trop128 {
    #[inline]
    fn from_semi<S: IdempotentSemiring>(v: &S) -> Self {
        if v.is_zero() {
            return Self::Inf;
        }
        match v.tropical_signed_i128() {
            Some(None) => Self::NegInf,
            Some(Some(w)) => Self::Finite(w),
            None => Self::Inf,
        }
    }

    #[inline]
    fn to_semi<S: IdempotentSemiring>(self) -> S {
        match self {
            Self::Inf => S::zero(),
            Self::NegInf => S::from_tropical_signed_i128(None).unwrap_or_else(S::zero),
            Self::Finite(w) => S::from_tropical_signed_i128(Some(w)).unwrap_or_else(S::zero),
        }
    }
}

impl IdempotentSemiring for Trop128 {
    #[inline]
    fn zero() -> Self {
        Self::Inf
    }

    #[inline]
    fn one() -> Self {
        Self::Finite(0)
    }

    #[inline]
    fn add(&self, other: &Self) -> Self {
        match (*self, *other) {
            (Self::NegInf, _) | (_, Self::NegInf) => Self::NegInf,
            (Self::Inf, b) => b,
            (a, Self::Inf) => a,
            (Self::Finite(a), Self::Finite(b)) => Self::Finite(a.min(b)),
        }
    }

    #[inline]
    fn mul(&self, other: &Self) -> Self {
        match (*self, *other) {
            (Self::Inf, _) | (_, Self::Inf) => Self::Inf,
            (Self::NegInf, _) | (_, Self::NegInf) => Self::NegInf,
            (Self::Finite(a), Self::Finite(b)) => match a.checked_add(b) {
                Some(sum) => Self::Finite(sum),
                None if a < 0 => Self::NegInf,
                None => Self::Inf,
            },
        }
    }

    #[inline]
    fn star(&self) -> Self {
        match *self {
            Self::NegInf => Self::NegInf,
            Self::Finite(w) if w < 0 => Self::NegInf,
            Self::Finite(_) | Self::Inf => Self::Finite(0),
        }
    }
}

fn lift_system<S: IdempotentSemiring>(sys: &PolySystem<S>) -> PolySystem<Trop128> {
    let mut lifted = PolySystem::new();
    for eq in sys.equations() {
        let mut expr = PolyExpr::new();
        for term in &eq.terms {
            expr.terms.push(PolyTerm::new(
                Trop128::from_semi(&term.coeff),
                term.vars.clone(),
            ));
        }
        let _ = lifted.add_equation(expr);
    }
    lifted
}

pub(super) fn kleene_star_matrix_tropical_i128<S: IdempotentSemiring>(mat: &mut [S], dim: usize) {
    if dim == 0 {
        return;
    }
    let mut lifted: Vec<Trop128> = mat.iter().map(Trop128::from_semi).collect();
    kleene_star_trop128(&mut lifted, dim);
    for (dst, src) in mat.iter_mut().zip(lifted) {
        *dst = src.to_semi();
    }
}

fn kleene_star_trop128(mat: &mut [Trop128], dim: usize) {
    let mut row_k = vec![Trop128::Inf; dim];
    let mut col_k = vec![Trop128::Inf; dim];
    for k in 0..dim {
        let star_kk = mat[k * dim + k].star();
        for (j, slot) in row_k.iter_mut().enumerate() {
            *slot = star_kk.mul(&mat[k * dim + j]);
        }
        for (i, slot) in col_k.iter_mut().enumerate() {
            *slot = mat[i * dim + k];
        }
        for (i, &ci) in col_k.iter().enumerate() {
            if ci.is_zero() {
                continue;
            }
            let row_off = i * dim;
            for (j, &rj) in row_k.iter().enumerate() {
                if rj.is_zero() {
                    continue;
                }
                let contrib = ci.mul(&rj);
                mat[row_off + j] = mat[row_off + j].add(&contrib);
            }
        }
    }
    for i in 0..dim {
        let diag = i * dim + i;
        mat[diag] = mat[diag].add(&Trop128::one());
    }
}

/// Verifies no finite variable in `comp_vars` can still relax along a negative
/// cycle via `c`-step exact `i128` Bellman-Ford, promoting any relaxing node
/// (and its dependents) to `Trop128::NegInf`.
fn verify_and_close_negative_cycles(
    sys: &PolySystem<Trop128>,
    comp_vars: &[usize],
    tvals: &mut [Trop128],
) {
    let c = comp_vars.len();
    let mut next = vec![Trop128::Inf; c];
    for _ in 0..c {
        let mut changed = false;
        for (i, &u) in comp_vars.iter().enumerate() {
            let fv = sys.eval_var_at(u, tvals);
            let merged = tvals[u].add(&fv);
            if merged != tvals[u] {
                changed = true;
            }
            next[i] = merged;
        }
        for (i, &u) in comp_vars.iter().enumerate() {
            tvals[u] = next[i];
        }
        if !changed {
            return;
        }
    }
    // Round c + 1: any node that STILL strictly improves lies on or is reachable
    // from an exact negative-weight cycle -> promote to NegInf and propagate!
    let mut any_neg_cycle = false;
    for &u in comp_vars {
        let fv = sys.eval_var_at(u, tvals);
        if tvals[u].add(&fv) != tvals[u] {
            tvals[u] = Trop128::NegInf;
            any_neg_cycle = true;
        }
    }
    if any_neg_cycle {
        for _ in 0..c {
            for (i, &u) in comp_vars.iter().enumerate() {
                next[i] = tvals[u].add(&sys.eval_var_at(u, tvals));
            }
            for (i, &u) in comp_vars.iter().enumerate() {
                tvals[u] = next[i];
            }
        }
    }
}

pub(super) fn solve_newton_tropical_i128<S: IdempotentSemiring>(
    sys: &PolySystem<S>,
    components: &[Vec<NodeId>],
    has_self_loop: &[bool],
    config: NewtonConfig,
) -> Result<(Vec<S>, NewtonReport), NewtonError> {
    let lifted = lift_system(sys);
    let n = lifted.num_vars();
    let mut tvals = vec![Trop128::Inf; n];
    let mut global_to_local = vec![u32::MAX; n];
    let mut max_rounds = 0usize;
    let mut max_scc_dim = 0usize;
    let mut converged = true;

    for comp in components {
        let c = comp.len();
        max_scc_dim = max_scc_dim.max(c);
        if c > config.max_scc_dim {
            return Err(NewtonError::SccDimExceeded {
                dim: c,
                limit: config.max_scc_dim,
            });
        }
        if c == 1 {
            let u = comp[0].index();
            if !has_self_loop[u] {
                tvals[u] = lifted.eval_var_at(u, &tvals);
                max_rounds = max_rounds.max(1);
                continue;
            }
        }
        let mut comp_vars: Vec<usize> = comp.iter().map(|id| id.index()).collect();
        comp_vars.sort_unstable();
        for (local, &u) in comp_vars.iter().enumerate() {
            global_to_local[u] = u32::try_from(local).unwrap_or(u32::MAX);
        }
        let (scc_rounds, scc_conv) =
            solve_newton_scc_trop128(&lifted, &comp_vars, &global_to_local, &mut tvals, config);
        for &u in &comp_vars {
            global_to_local[u] = u32::MAX;
        }
        max_rounds = max_rounds.max(scc_rounds);
        converged &= scc_conv;
    }

    let values = tvals.into_iter().map(Trop128::to_semi).collect();
    Ok((
        values,
        NewtonReport {
            rounds: max_rounds,
            scc_count: components.len(),
            max_scc_dim,
            converged,
        },
    ))
}

fn solve_newton_scc_trop128(
    lifted: &PolySystem<Trop128>,
    comp_vars: &[usize],
    global_to_local: &[u32],
    tvals: &mut [Trop128],
    config: NewtonConfig,
) -> (usize, bool) {
    let c = comp_vars.len();
    let mut f_vals = vec![Trop128::Inf; c];
    let mut next_vals = vec![Trop128::Inf; c];
    let mut jac = vec![Trop128::Inf; c * c];
    let mut rounds = 0usize;

    while rounds < config.max_rounds {
        rounds += 1;
        let mut at_fixpoint = true;
        for (i, &u) in comp_vars.iter().enumerate() {
            let fv = lifted.eval_var_at(u, tvals);
            if fv != tvals[u] {
                at_fixpoint = false;
            }
            f_vals[i] = fv;
        }
        if at_fixpoint {
            break;
        }
        lifted.eval_jacobian_block(comp_vars, global_to_local, tvals, &mut jac);
        kleene_star_trop128(&mut jac, c);

        for i in 0..c {
            let mut acc = tvals[comp_vars[i]];
            let row_off = i * c;
            for j in 0..c {
                if jac[row_off + j].is_zero() || f_vals[j].is_zero() {
                    continue;
                }
                acc = acc.add(&jac[row_off + j].mul(&f_vals[j]));
            }
            next_vals[i] = acc;
        }
        for (i, &u) in comp_vars.iter().enumerate() {
            tvals[u] = next_vals[i];
        }
    }

    verify_and_close_negative_cycles(lifted, comp_vars, tvals);
    let at_fixpoint = comp_vars
        .iter()
        .all(|&u| lifted.eval_var_at(u, tvals) == tvals[u]);
    (rounds, at_fixpoint)
}

pub(super) fn solve_kleene_naive_tropical_i128<S: IdempotentSemiring>(
    sys: &PolySystem<S>,
    max_rounds: usize,
) -> (Vec<S>, NewtonReport) {
    let lifted = lift_system(sys);
    let n = lifted.num_vars();
    let mut tvals = vec![Trop128::Inf; n];
    let mut rounds = 0usize;
    let mut converged = false;
    while rounds < max_rounds {
        rounds += 1;
        let next = lifted.eval_at(&tvals);
        if next == tvals {
            converged = true;
            break;
        }
        tvals = next;
    }
    if !converged {
        converged = lifted.eval_at(&tvals) == tvals;
    }
    let out = tvals.into_iter().map(Trop128::to_semi).collect();
    (
        out,
        NewtonReport {
            rounds,
            scc_count: usize::from(n > 0),
            max_scc_dim: n,
            converged,
        },
    )
}

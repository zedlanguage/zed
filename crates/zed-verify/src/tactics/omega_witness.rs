//! Exact integer witness back-substitution, Omega gray-shadow retry around a
//! stuck integer variable, and bounded integer box search (`R6-03/tactics-audit`).

#![forbid(unsafe_code)]

use zed_num::Int;

use crate::linear::{LinearIneq, LinearProblem, VarDomain};

use super::omega::{SolverState, run_ingest_and_elim, verify_integer_assignment};
use super::types::{OmegaRefusal, OmegaVerdict, OmegaWorkBudget};

fn div_ceil_pos(num: &Int, den: &Int) -> Int {
    num.neg().div_floor(den).unwrap_or_default().neg()
}

fn index_rows_by_var(rows: &[LinearIneq], num_vars: usize) -> Vec<Vec<usize>> {
    let mut by_var = vec![Vec::new(); num_vars];
    for (ri, row) in rows.iter().enumerate() {
        for t in &row.terms {
            if let Some(bucket) = by_var.get_mut(t.var as usize)
                && bucket.last() != Some(&ri)
            {
                bucket.push(ri);
            }
        }
    }
    by_var
}

/// Computes exact integer interval `[lo, hi]` allowed for `var` given already
/// assigned variables in `assigned` across indexed `row_ids` mentioning `var`.
fn bounds_for_var(
    rows: &[LinearIneq],
    row_ids: &[usize],
    var: u32,
    assigned: &[Option<Int>],
) -> (Option<Int>, Option<Int>) {
    let mut lo: Option<Int> = None;
    let mut hi: Option<Int> = None;
    for &ri in row_ids {
        let row = &rows[ri];
        let mut target_coeff: Option<&Int> = None;
        let mut rest = Int::zero();
        let mut skip = false;
        for t in &row.terms {
            if t.var == var {
                target_coeff = Some(&t.coeff);
            } else if let Some(val) = &assigned[t.var as usize] {
                rest = rest.add(&t.coeff.mul(val));
            } else {
                skip = true;
                break;
            }
        }
        let (false, Some(c)) = (skip, target_coeff) else {
            continue;
        };
        let rhs = row.bound.sub(&rest);
        if c.is_positive() {
            let ub = rhs.div_floor(c).unwrap_or_default();
            hi = Some(match hi {
                Some(cur) if cur < ub => cur,
                _ => ub,
            });
        } else {
            let pos_c = c.neg();
            let lb = div_ceil_pos(&rhs.neg(), &pos_c);
            lo = Some(match lo {
                Some(cur) if cur > lb => cur,
                _ => lb,
            });
        }
    }
    (lo, hi)
}

fn pick_int_in_bounds(lo: Option<Int>, hi: Option<Int>) -> Option<Int> {
    match (lo, hi) {
        (Some(l), Some(u)) => {
            if l > u {
                None
            } else if !l.is_positive() && !u.is_negative() {
                Some(Int::zero())
            } else {
                Some(l)
            }
        }
        (Some(l), None) => Some(if !l.is_positive() { Int::zero() } else { l }),
        (None, Some(u)) => Some(if !u.is_negative() { Int::zero() } else { u }),
        (None, None) => Some(Int::zero()),
    }
}

/// Attempts exact integer back-substitution in reverse elimination order.
/// Returns `Ok(env)` only after independently verifying `env` against `problem`.
/// On an integer gap (`lo > hi`), returns `Err(Some(stuck_var))`.
pub(crate) fn extract_witness_or_resolve_gray(
    state: &SolverState<'_>,
) -> Result<Vec<Int>, Option<u32>> {
    let n = state.problem.domains.len();
    let all_rows: Vec<LinearIneq> = state.rows.iter().map(|r| r.ineq.clone()).collect();
    let by_var = index_rows_by_var(&all_rows, n);
    let mut assigned: Vec<Option<Int>> = vec![None; n];

    for &var in state.elim_order.iter().rev() {
        let (lo, hi) = bounds_for_var(&all_rows, &by_var[var as usize], var, &assigned);
        match pick_int_in_bounds(lo, hi) {
            Some(val) => assigned[var as usize] = Some(val),
            None => return Err(Some(var)),
        }
    }
    let env: Vec<Int> = assigned
        .into_iter()
        .map(Option::unwrap_or_default)
        .collect();
    if verify_integer_assignment(state.problem, &env) {
        Ok(env)
    } else {
        Err(None)
    }
}

/// Retries proof-producing Fourier–Motzkin + Gomory–Chvátal elimination by
/// deferring `stuck_var` to the END so all surrounding variables are eliminated
/// first, isolating `stuck_var` and triggering exact GCD cuts (resolving Pugh's
/// gray-shadow diamonds such as `2x + y <= 2, -2x + y <= 0, y >= 1`).
pub(crate) fn retry_eliminating_around_stuck(
    problem: &LinearProblem,
    budget: OmegaWorkBudget,
    stuck_var: u32,
) -> OmegaVerdict {
    let mut state = SolverState::new(problem, budget);
    if let Some(verdict) = run_ingest_and_elim(&mut state, Some(stuck_var)) {
        return verdict;
    }
    if let Ok(env) = extract_witness_or_resolve_gray(&state) {
        return OmegaVerdict::Counterexample { assignment: env };
    }
    if let Some(env) = bounded_gray_box_search(&state) {
        return OmegaVerdict::Counterexample { assignment: env };
    }
    OmegaVerdict::Refused(OmegaRefusal::UnresolvedIntegerShadow)
}

/// Bounded iterative search over narrow integer slices along the first
/// eliminated variable when a real-feasible gray shadow still admits an
/// integer witness (e.g., `2x + 3y == 5` where `y = 0` fails but `y = 1` works).
fn bounded_gray_box_search(state: &SolverState<'_>) -> Option<Vec<Int>> {
    let problem = state.problem;
    if !problem.domains.iter().all(|&d| d == VarDomain::Int) {
        return None;
    }
    let last_var = *state.elim_order.last()?;
    let all_rows: Vec<LinearIneq> = state.rows.iter().map(|r| r.ineq.clone()).collect();
    let n = problem.domains.len();
    let by_var = index_rows_by_var(&all_rows, n);
    let base_assigned = vec![None; n];
    let (lo_opt, hi_opt) = bounds_for_var(
        &all_rows,
        &by_var[last_var as usize],
        last_var,
        &base_assigned,
    );
    let center = pick_int_in_bounds(lo_opt.clone(), hi_opt.clone())?;
    let max_probes = state.budget.max_box_samples.min(128);

    for step in 0..max_probes {
        let delta = if step % 2 == 0 {
            Int::from((step / 2) as i64)
        } else {
            Int::from(-((step / 2 + 1) as i64))
        };
        let cand = center.add(&delta);
        if lo_opt.as_ref().is_some_and(|l| &cand < l) || hi_opt.as_ref().is_some_and(|u| &cand > u)
        {
            continue;
        }
        let mut assigned = vec![None; n];
        assigned[last_var as usize] = Some(cand);
        let mut ok = true;
        for &var in state.elim_order.iter().rev() {
            if var == last_var {
                continue;
            }
            let (l, u) = bounds_for_var(&all_rows, &by_var[var as usize], var, &assigned);
            match pick_int_in_bounds(l, u) {
                Some(v) => assigned[var as usize] = Some(v),
                None => {
                    ok = false;
                    break;
                }
            }
        }
        if ok {
            let env: Vec<Int> = assigned
                .into_iter()
                .map(Option::unwrap_or_default)
                .collect();
            if verify_integer_assignment(problem, &env) {
                return Some(env);
            }
        }
    }
    None
}

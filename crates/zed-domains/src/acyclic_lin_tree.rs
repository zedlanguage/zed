//! Acyclic forest solver internals for [`crate::acyclic_lin`]:
//! - Fixpoint singleton substitution (`O(V + E)`) eliminating pinned variables
//!   and solving all triangular cores prior to cycle classification.
//! - Exact integer normalization & row-level GCD divisibility checks.
//! - `O(k)` pre-summed interval propagation (eliminating `O(k^2)` scans on wide rows).
//! - `O(k)` prefix/suffix modular congruence propagation along bipartite trees.

use std::collections::VecDeque;

use zed_num::{DEFAULT_CRT_MAX_BITS, Int, Rat, egcd, gcd, lcm_checked};

use crate::acyclic_lin::tighten_unary;
use crate::congruence::Congruence;
use crate::constraint::{CmpOp, LinearConstraint, LinearTerm};
use crate::interval::Interval;
use crate::product::DomainProduct;
use crate::refusal::DomainRefusal;

/// Reduced active multi-variable row with singleton variables substituted out.
pub(crate) struct ActiveRow {
    pub(crate) terms: Vec<LinearTerm>,
    pub(crate) op: CmpOp,
    pub(crate) rhs: Rat,
    pub(crate) int_eq: Option<(Vec<Int>, Int)>,
}

/// Substitutes all known and newly derived singleton variables out of `raw_multi`
/// in `O(V + E)` via Kahn `row_unsolved_deg <= 1` fixpoint elimination.
///
/// Returns `Ok(None)` on unsatisfiability, or `Ok(Some(rows))` where every
/// surviving row has at least two strictly non-singleton variables.
pub(crate) fn substitute_singletons_fixpoint(
    bounds: &mut [Interval],
    raw_multi: &[&LinearConstraint],
) -> Result<Option<Vec<ActiveRow>>, DomainRefusal> {
    let var_count = bounds.len();
    let mut row_rhs: Vec<Rat> = raw_multi.iter().map(|c| c.rhs.clone()).collect();
    let mut row_unsolved: Vec<usize> = raw_multi.iter().map(|c| c.terms.len()).collect();
    let mut row_done = vec![false; raw_multi.len()];
    let mut var_rows: Vec<Vec<(usize, usize)>> = vec![Vec::new(); var_count];
    for (ri, c) in raw_multi.iter().enumerate() {
        for (ti, t) in c.terms.iter().enumerate() {
            var_rows[t.var.0 as usize].push((ri, ti));
        }
    }

    let mut queued = vec![false; var_count];
    let mut subbed = vec![false; var_count];
    let mut queue: VecDeque<usize> = VecDeque::new();
    for (v, iv) in bounds.iter().enumerate() {
        if iv.as_singleton().is_some() {
            queued[v] = true;
            queue.push_back(v);
        }
    }

    while let Some(v) = queue.pop_front() {
        subbed[v] = true;
        let Some(val) = bounds[v].as_singleton().cloned() else {
            continue;
        };
        let val_rat = Rat::from_int(val);
        for &(ri, ti) in &var_rows[v] {
            if row_done[ri] {
                continue;
            }
            let c = raw_multi[ri];
            row_rhs[ri] = row_rhs[ri].sub(&c.terms[ti].coeff.mul(&val_rat));
            row_unsolved[ri] -= 1;
            if row_unsolved[ri] == 1 {
                row_done[ri] = true;
                if let Some(rem_term) = c.terms.iter().find(|t| !subbed[t.var.0 as usize]) {
                    if !tighten_unary(bounds, rem_term, c.op, &row_rhs[ri]) {
                        return Ok(None);
                    }
                    let u = rem_term.var.0 as usize;
                    if !queued[u] && bounds[u].as_singleton().is_some() {
                        queued[u] = true;
                        queue.push_back(u);
                    }
                }
            }
        }
    }

    build_active_rows(raw_multi, &row_done, &row_rhs, &subbed)
}

fn build_active_rows(
    raw_multi: &[&LinearConstraint],
    row_done: &[bool],
    row_rhs: &[Rat],
    subbed: &[bool],
) -> Result<Option<Vec<ActiveRow>>, DomainRefusal> {
    let mut active = Vec::new();
    for (ri, c) in raw_multi.iter().enumerate() {
        if row_done[ri] {
            continue;
        }
        let terms: Vec<LinearTerm> = c
            .terms
            .iter()
            .filter(|t| !subbed[t.var.0 as usize])
            .cloned()
            .collect();
        let int_eq = if c.op == CmpOp::Eq {
            let Some(norm) = normalize_int_eq(&terms, &row_rhs[ri])? else {
                return Ok(None);
            };
            Some(norm)
        } else {
            None
        };
        active.push(ActiveRow {
            terms,
            op: c.op,
            rhs: row_rhs[ri].clone(),
            int_eq,
        });
    }
    Ok(Some(active))
}

/// Clears rational denominators of `sum c_i x_i == rhs` into primitive integer
/// form `sum a_i x_i == b` with `gcd(|a_i|) == 1`.
///
/// Returns `Ok(None)` when `gcd(|a_i|)` does not divide `b` (integer UNSAT).
fn normalize_int_eq(
    terms: &[LinearTerm],
    rhs: &Rat,
) -> Result<Option<(Vec<Int>, Int)>, DomainRefusal> {
    let mut denom_lcm = rhs.den_ref().clone();
    for t in terms {
        denom_lcm = lcm_checked(&denom_lcm, t.coeff.den_ref(), DEFAULT_CRT_MAX_BITS)
            .map_err(|_| DomainRefusal::modulus_overflow(DEFAULT_CRT_MAX_BITS))?;
    }
    let mut coeffs: Vec<Int> = Vec::with_capacity(terms.len());
    let mut g = Int::zero();
    for t in terms {
        let scale = denom_lcm.div_floor(t.coeff.den_ref()).unwrap_or_default();
        let a = t.coeff.num_ref().mul(&scale);
        g = gcd(&g, &a);
        coeffs.push(a);
    }
    let rhs_scale = denom_lcm.div_floor(rhs.den_ref()).unwrap_or_default();
    let b = rhs.num_ref().mul(&rhs_scale);
    if !b.rem_positive(&g).is_ok_and(|r| r.is_zero()) {
        return Ok(None);
    }
    if g > Int::one() {
        for a in &mut coeffs {
            *a = a.div_floor(&g).unwrap_or_default();
        }
        return Ok(Some((coeffs, b.div_floor(&g).unwrap_or_default())));
    }
    Ok(Some((coeffs, b)))
}

/// Runs three linear bipartite-tree sweeps (`order`, `order.rev()`, `order`)
/// propagating both `O(k)` pre-summed intervals and `O(k)` prefix/suffix
/// modular congruences across all active rows.
pub(crate) fn propagate_forest_ordered(
    bounds: &mut [Interval],
    rows: &[ActiveRow],
    order: &[usize],
) -> Result<bool, DomainRefusal> {
    let mut congs: Vec<Congruence> = bounds
        .iter()
        .map(|iv| match iv.as_singleton() {
            Some(v) => Congruence::singleton(v.clone()),
            None => Congruence::top(),
        })
        .collect();

    for &ci in order {
        if !propagate_row(bounds, &mut congs, &rows[ci])? {
            return Ok(false);
        }
    }
    for &ci in order.iter().rev() {
        if !propagate_row(bounds, &mut congs, &rows[ci])? {
            return Ok(false);
        }
    }
    for &ci in order {
        if !propagate_row(bounds, &mut congs, &rows[ci])? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn propagate_row(
    bounds: &mut [Interval],
    congs: &mut [Congruence],
    row: &ActiveRow,
) -> Result<bool, DomainRefusal> {
    if let Some((coeffs, rhs_int)) = &row.int_eq
        && !propagate_row_congruences(bounds, congs, &row.terms, coeffs, rhs_int)?
    {
        return Ok(false);
    }
    Ok(propagate_row_intervals_linear(bounds, congs, row))
}

/// `O(k)` prefix/suffix congruence propagation for a normalized integer equality
/// `sum_i coeffs[i] * x_i == rhs_int`.
fn propagate_row_congruences(
    bounds: &mut [Interval],
    congs: &mut [Congruence],
    terms: &[LinearTerm],
    coeffs: &[Int],
    rhs_int: &Int,
) -> Result<bool, DomainRefusal> {
    let k = terms.len();
    let mut scaled: Vec<Congruence> = Vec::with_capacity(k);
    for (t, a) in terms.iter().zip(coeffs.iter()) {
        let c = &congs[t.var.0 as usize];
        scaled.push(Congruence::new(a.abs().mul(&c.modulus), a.mul(&c.residue)));
    }

    let mut prefix: Vec<Congruence> = Vec::with_capacity(k + 1);
    prefix.push(Congruence::singleton(Int::zero()));
    for s in &scaled {
        let next = prefix[prefix.len() - 1].add(s);
        prefix.push(next);
    }
    let mut suffix: Vec<Congruence> = vec![Congruence::singleton(Int::zero()); k + 1];
    for i in (0..k).rev() {
        suffix[i] = scaled[i].add(&suffix[i + 1]);
    }

    let rhs_c = Congruence::singleton(rhs_int.clone());
    for (i, (t, a)) in terms.iter().zip(coeffs.iter()).enumerate() {
        let other_sum = prefix[i].add(&suffix[i + 1]);
        let target = rhs_c.sub(&other_sum);
        let Some(derived) = solve_linear_cong(a, &target) else {
            return Ok(false);
        };
        let v = t.var.0 as usize;
        let Some(met) = congs[v].meet(&derived, DEFAULT_CRT_MAX_BITS)? else {
            return Ok(false);
        };
        let reduced = DomainProduct::reduce(bounds[v].clone(), met);
        if reduced.interval.is_empty() {
            return Ok(false);
        }
        bounds[v] = reduced.interval;
        congs[v] = reduced.congruence;
    }
    Ok(true)
}

/// Solves `a * x ≡ target.residue (mod target.modulus)` (`a != 0`).
fn solve_linear_cong(a: &Int, target: &Congruence) -> Option<Congruence> {
    if target.modulus.is_zero() {
        let abs_a = a.abs();
        if !target
            .residue
            .rem_positive(&abs_a)
            .is_ok_and(|r| r.is_zero())
        {
            return None;
        }
        return Some(Congruence::singleton(
            target.residue.div_floor(a).unwrap_or_default(),
        ));
    }
    let (g, s, _) = egcd(a, &target.modulus);
    if !target.residue.rem_positive(&g).is_ok_and(|r| r.is_zero()) {
        return None;
    }
    let m_new = target.modulus.div_floor(&g).unwrap_or_default();
    let r_div = target.residue.div_floor(&g).unwrap_or_default();
    Some(Congruence::new(m_new, r_div.mul(&s)))
}

/// `O(k)` pre-summed interval propagation for `row`, updating aggregate sums
/// incrementally in `O(1)` whenever a variable tightens.
fn propagate_row_intervals_linear(
    bounds: &mut [Interval],
    congs: &mut [Congruence],
    row: &ActiveRow,
) -> bool {
    let k = row.terms.len();
    let mut scaled: Vec<(Option<Rat>, Option<Rat>)> = Vec::with_capacity(k);
    let mut fin_lo = Rat::zero();
    let mut inf_lo = 0usize;
    let mut fin_hi = Rat::zero();
    let mut inf_hi = 0usize;

    for t in &row.terms {
        let (lo, hi) = scale_interval_rat(&bounds[t.var.0 as usize], &t.coeff);
        match &lo {
            Some(v) => fin_lo = fin_lo.add(v),
            None => inf_lo += 1,
        }
        match &hi {
            Some(v) => fin_hi = fin_hi.add(v),
            None => inf_hi += 1,
        }
        scaled.push((lo, hi));
    }

    for (i, t) in row.terms.iter().enumerate() {
        let (ref old_lo, ref old_hi) = scaled[i];
        let sum_lo = other_bound_sum(&fin_lo, inf_lo, old_lo);
        let sum_hi = other_bound_sum(&fin_hi, inf_hi, old_hi);
        let v = t.var.0 as usize;
        let prev = bounds[v].clone();
        if !apply_target_bounds(bounds, t, row.op, &row.rhs, sum_lo, sum_hi) {
            return false;
        }
        if bounds[v] != prev {
            let reduced = DomainProduct::reduce(bounds[v].clone(), congs[v].clone());
            if reduced.interval.is_empty() {
                return false;
            }
            bounds[v] = reduced.interval;
            congs[v] = reduced.congruence;
            let (new_lo, new_hi) = scale_interval_rat(&bounds[v], &t.coeff);
            update_bound_sum(&mut fin_lo, &mut inf_lo, &scaled[i].0, &new_lo);
            update_bound_sum(&mut fin_hi, &mut inf_hi, &scaled[i].1, &new_hi);
            scaled[i] = (new_lo, new_hi);
        }
    }
    true
}

fn other_bound_sum(fin_sum: &Rat, inf_count: usize, self_val: &Option<Rat>) -> Option<Rat> {
    match (inf_count, self_val) {
        (0, Some(v)) => Some(fin_sum.sub(v)),
        (1, None) => Some(fin_sum.clone()),
        _ => None,
    }
}

fn update_bound_sum(
    fin_sum: &mut Rat,
    inf_count: &mut usize,
    old_val: &Option<Rat>,
    new_val: &Option<Rat>,
) {
    match old_val {
        Some(v) => *fin_sum = fin_sum.sub(v),
        None => *inf_count -= 1,
    }
    match new_val {
        Some(v) => *fin_sum = fin_sum.add(v),
        None => *inf_count += 1,
    }
}

fn apply_target_bounds(
    bounds: &mut [Interval],
    target: &LinearTerm,
    op: CmpOp,
    rhs: &Rat,
    sum_lo: Option<Rat>,
    sum_hi: Option<Rat>,
) -> bool {
    match op {
        CmpOp::Eq => {
            if let Some(lo) = &sum_lo
                && !tighten_unary(bounds, target, CmpOp::Le, &rhs.sub(lo))
            {
                return false;
            }
            if let Some(hi) = &sum_hi
                && !tighten_unary(bounds, target, CmpOp::Ge, &rhs.sub(hi))
            {
                return false;
            }
            true
        }
        CmpOp::Le | CmpOp::Lt => match &sum_lo {
            Some(lo) => tighten_unary(bounds, target, op, &rhs.sub(lo)),
            None => true,
        },
        CmpOp::Ge | CmpOp::Gt => match &sum_hi {
            Some(hi) => tighten_unary(bounds, target, op, &rhs.sub(hi)),
            None => true,
        },
        CmpOp::Ne => true,
    }
}

fn scale_interval_rat(iv: &Interval, coeff: &Rat) -> (Option<Rat>, Option<Rat>) {
    let Interval::Range { lo, hi } = iv else {
        return (None, None);
    };
    let r_lo = lo.as_finite().map(|n| Rat::from_int(n.clone()).mul(coeff));
    let r_hi = hi.as_finite().map(|n| Rat::from_int(n.clone()).mul(coeff));
    if coeff.is_negative() {
        (r_hi, r_lo)
    } else {
        (r_lo, r_hi)
    }
}

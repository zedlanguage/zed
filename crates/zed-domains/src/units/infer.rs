//! Decidable polynomial-time generic unit inference via exact sparse Gaussian
//! elimination (RREF) over `Q` (`§4.1`).
//!
//! Uses Markowitz minimum-degree sparse pivoting in Phase 1 (triangularization
//! restricted to unpivoted active rows) followed by reverse back-substitution
//! in Phase 2, achieving `O(n log n)` work and `O(n)` heap bytes on sparse /
//! banded constraint chains while solving arbitrary general linear unit systems
//! over `Q` with 100% mathematical exactness (unique most-general substitution:
//! particular solution + kernel basis as free unit variables, or exact
//! unsatisfiable dimension mismatch).

use std::cmp::Ordering;
use std::collections::BTreeSet;

use zed_num::{Int, Rat};

use crate::units::{UnitAxisId, UnitError, UnitVarId, UnitVec};

/// Linear unit expression `sum(c_j * v_j) + known` over unit variables and concrete axes.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct UnitTerm {
    /// Canonical sorted sparse non-zero `(var, coeff)` pairs.
    pub vars: Vec<(UnitVarId, Rat)>,
    /// Known concrete exponent vector in `Q^n`.
    pub known: UnitVec,
}

impl UnitTerm {
    /// Dimensionless constant `1`.
    #[must_use]
    pub const fn one() -> Self {
        Self {
            vars: Vec::new(),
            known: UnitVec::one(),
        }
    }

    /// Single unit variable `v^1`.
    #[must_use]
    pub fn var(v: UnitVarId) -> Self {
        Self {
            vars: vec![(v, Rat::one())],
            known: UnitVec::one(),
        }
    }

    /// Concrete known unit vector with no variables.
    #[must_use]
    pub const fn known(known: UnitVec) -> Self {
        Self {
            vars: Vec::new(),
            known,
        }
    }

    /// Product `self * rhs` (vector addition in `Q^V (+) Q^n`).
    #[must_use]
    pub fn mul(&self, rhs: &Self) -> Self {
        self.add_scaled(rhs, &Rat::one())
    }

    /// Quotient `self / rhs` (vector subtraction in `Q^V (+) Q^n`).
    #[must_use]
    pub fn div(&self, rhs: &Self) -> Self {
        self.add_scaled(rhs, &Rat::from_int(Int::from(-1)))
    }

    /// Power `self ^ exp` (scalar multiplication by `exp`).
    #[must_use]
    pub fn pow(&self, exp: &Rat) -> Self {
        if exp.is_zero() {
            return Self::one();
        }
        if *exp == Rat::one() {
            return self.clone();
        }
        let vars = self.vars.iter().map(|(v, c)| (*v, c.mul(exp))).collect();
        Self {
            vars,
            known: self.known.pow(exp),
        }
    }

    /// Square root `self ^ (1/2)`.
    #[must_use]
    pub fn sqrt(&self) -> Self {
        let half = Rat::new(Int::one(), Int::from(2)).unwrap_or(Rat::zero());
        self.pow(&half)
    }

    /// Exact affine combination `self + scale * rhs`.
    #[must_use]
    pub fn add_scaled(&self, rhs: &Self, scale: &Rat) -> Self {
        if scale.is_zero() {
            return self.clone();
        }
        Self {
            vars: add_scaled_vars(&self.vars, &rhs.vars, scale),
            known: self.known.add_scaled(&rhs.known, scale),
        }
    }

    /// Returns `true` iff this term has no remaining free unit variables.
    #[must_use]
    pub fn is_concrete(&self) -> bool {
        self.vars.is_empty()
    }
}

/// Linear equality constraint `lhs == rhs` between two [`UnitTerm`]s.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnitConstraint {
    /// Left-hand unit term.
    pub lhs: UnitTerm,
    /// Right-hand unit term.
    pub rhs: UnitTerm,
}

impl UnitConstraint {
    /// Creates an equality constraint `lhs == rhs`.
    #[must_use]
    pub const fn eq(lhs: UnitTerm, rhs: UnitTerm) -> Self {
        Self { lhs, rhs }
    }
}

/// Exact most-general solution of a linear unit constraint system (`§4.1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnitSolution {
    /// Substitution for each unit variable `UnitVarId(i)` in `0..var_count`.
    /// Free kernel variables map to `UnitTerm::var(free_var)`.
    pub subst: Vec<UnitTerm>,
    /// Sorted free unit variables forming the kernel basis.
    pub free_vars: Vec<UnitVarId>,
}

impl UnitSolution {
    /// Returns the resolved [`UnitTerm`] for `v`.
    #[must_use]
    pub fn get(&self, v: UnitVarId) -> Option<&UnitTerm> {
        self.subst.get(v.0 as usize)
    }

    /// Applies this substitution to an arbitrary [`UnitTerm`].
    #[must_use]
    pub fn apply(&self, term: &UnitTerm) -> UnitTerm {
        let mut out = UnitTerm::known(term.known.clone());
        for (v, coeff) in &term.vars {
            if let Some(sub) = self.get(*v) {
                out = out.add_scaled(sub, coeff);
            } else {
                out = out.add_scaled(&UnitTerm::var(*v), coeff);
            }
        }
        out
    }
}

struct SparseRow {
    lhs: Vec<(UnitVarId, Rat)>,
    rhs: UnitVec,
    active: bool,
    origin: usize,
}

/// Exact sparse Gaussian elimination unit-inference solver over `Q` (`§4.1`).
#[derive(Clone, Debug, Default)]
pub struct UnitInferSolver {
    var_count: u32,
    constraints: Vec<UnitConstraint>,
}

impl UnitInferSolver {
    /// Creates an empty unit inference solver.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            var_count: 0,
            constraints: Vec::new(),
        }
    }

    /// Allocates a fresh polymorphic unit variable.
    pub fn fresh_var(&mut self) -> UnitVarId {
        let id = UnitVarId(self.var_count);
        self.var_count = self.var_count.saturating_add(1);
        id
    }

    /// Ensures `var_count` covers at least `n` variables (`0..n`).
    pub fn ensure_vars(&mut self, n: u32) {
        if n > self.var_count {
            self.var_count = n;
        }
    }

    /// Adds an equality constraint `lhs == rhs`.
    pub fn add_eq(&mut self, lhs: UnitTerm, rhs: UnitTerm) {
        self.observe_term(&lhs);
        self.observe_term(&rhs);
        self.constraints.push(UnitConstraint::eq(lhs, rhs));
    }

    /// Adds the constraint `out == a * b`.
    pub fn add_mul(&mut self, out: UnitTerm, a: UnitTerm, b: UnitTerm) {
        self.add_eq(out, a.mul(&b));
    }

    /// Adds the constraint `out == a / b`.
    pub fn add_div(&mut self, out: UnitTerm, a: UnitTerm, b: UnitTerm) {
        self.add_eq(out, a.div(&b));
    }

    /// Adds the constraint `out == base ^ exp`.
    pub fn add_pow(&mut self, out: UnitTerm, base: UnitTerm, exp: &Rat) {
        self.add_eq(out, base.pow(exp));
    }

    /// Adds the constraint `out == sqrt(arg)`.
    pub fn add_sqrt(&mut self, out: UnitTerm, arg: UnitTerm) {
        self.add_eq(out, arg.sqrt());
    }

    /// Solves the constraint system via exact two-phase sparse Gaussian elimination
    /// over `Q`, returning either the unique most-general [`UnitSolution`] or an
    /// exact [`UnitError::DimensionMismatch`].
    pub fn solve(&self) -> Result<UnitSolution, UnitError> {
        let num_vars = self.var_count as usize;
        let mut rows = Vec::with_capacity(self.constraints.len());
        let mut col_rows: Vec<Vec<usize>> = vec![Vec::new(); num_vars];
        let mut col_deg = vec![0usize; num_vars];
        let mut queue: BTreeSet<(usize, usize)> = BTreeSet::new();

        for (idx, c) in self.constraints.iter().enumerate() {
            let lhs = add_scaled_vars(&c.lhs.vars, &c.rhs.vars, &Rat::from_int(Int::from(-1)));
            let rhs = c.rhs.known.div(&c.lhs.known);
            if lhs.is_empty() {
                if !rhs.is_one() {
                    return Err(mismatch_err(rhs, idx));
                }
                continue;
            }
            let row_id = rows.len();
            let nnz = lhs.len();
            for &(v, _) in &lhs {
                col_rows[v.0 as usize].push(row_id);
                col_deg[v.0 as usize] += 1;
            }
            queue.insert((nnz, row_id));
            rows.push(SparseRow {
                lhs,
                rhs,
                active: true,
                origin: idx,
            });
        }

        let pivot_order = forward_eliminate(&mut rows, &mut col_rows, &mut col_deg, &mut queue)?;
        Ok(back_substitute(num_vars, &rows, &pivot_order))
    }

    fn observe_term(&mut self, term: &UnitTerm) {
        for &(v, _) in &term.vars {
            let need = v.0.saturating_add(1);
            if need > self.var_count {
                self.var_count = need;
            }
        }
    }
}

fn forward_eliminate(
    rows: &mut [SparseRow],
    col_rows: &mut [Vec<usize>],
    col_deg: &mut [usize],
    queue: &mut BTreeSet<(usize, usize)>,
) -> Result<Vec<(UnitVarId, usize)>, UnitError> {
    let mut pivot_order = Vec::new();
    while let Some((_nnz, row_id)) = queue.pop_first() {
        let Some((piv_var, piv_coeff)) = pick_pivot_var(&rows[row_id].lhs, col_deg) else {
            continue;
        };
        normalize_row(&mut rows[row_id], &piv_coeff);
        rows[row_id].active = false;
        for &(v, _) in &rows[row_id].lhs {
            col_deg[v.0 as usize] = col_deg[v.0 as usize].saturating_sub(1);
        }
        pivot_order.push((piv_var, row_id));
        eliminate_pivot_from_active(rows, col_rows, col_deg, queue, piv_var, row_id)?;
    }
    Ok(pivot_order)
}

fn pick_pivot_var(lhs: &[(UnitVarId, Rat)], col_deg: &[usize]) -> Option<(UnitVarId, Rat)> {
    let first = lhs.first()?;
    let key = |&(v, ref c): &(UnitVarId, Rat)| {
        let non_unit = c.abs() != Rat::one();
        (col_deg[v.0 as usize], non_unit, std::cmp::Reverse(v))
    };
    let mut best_idx = 0usize;
    let mut best_key = key(first);
    for (i, item) in lhs.iter().enumerate().skip(1) {
        let k = key(item);
        if k < best_key {
            best_key = k;
            best_idx = i;
        }
    }
    Some(lhs[best_idx].clone())
}

fn normalize_row(row: &mut SparseRow, piv_coeff: &Rat) {
    if *piv_coeff == Rat::one() {
        return;
    }
    let inv = piv_coeff.recip().unwrap_or(Rat::one());
    for (_, c) in &mut row.lhs {
        *c = c.mul(&inv);
    }
    row.rhs = row.rhs.pow(&inv);
}

fn eliminate_pivot_from_active(
    rows: &mut [SparseRow],
    col_rows: &mut [Vec<usize>],
    col_deg: &mut [usize],
    queue: &mut BTreeSet<(usize, usize)>,
    piv_var: UnitVarId,
    piv_row_id: usize,
) -> Result<(), UnitError> {
    let candidates = std::mem::take(&mut col_rows[piv_var.0 as usize]);
    let piv_lhs = rows[piv_row_id].lhs.clone();
    let piv_rhs = rows[piv_row_id].rhs.clone();

    for target_id in candidates {
        if target_id == piv_row_id || !rows[target_id].active {
            continue;
        }
        let Some(alpha) = find_var_coeff(&rows[target_id].lhs, piv_var) else {
            continue;
        };
        let old_lhs = std::mem::take(&mut rows[target_id].lhs);
        let old_nnz = old_lhs.len();
        queue.remove(&(old_nnz, target_id));
        for &(v, _) in &old_lhs {
            col_deg[v.0 as usize] = col_deg[v.0 as usize].saturating_sub(1);
        }
        let neg_alpha = alpha.neg();
        let new_lhs = add_scaled_vars(&old_lhs, &piv_lhs, &neg_alpha);
        let new_rhs = rows[target_id].rhs.add_scaled(&piv_rhs, &neg_alpha);
        rows[target_id].lhs = new_lhs;
        rows[target_id].rhs = new_rhs;
        if rows[target_id].lhs.is_empty() {
            rows[target_id].active = false;
            if !rows[target_id].rhs.is_one() {
                return Err(mismatch_err(
                    rows[target_id].rhs.clone(),
                    rows[target_id].origin,
                ));
            }
            continue;
        }
        for &(v, _) in &rows[target_id].lhs {
            col_deg[v.0 as usize] += 1;
            if v != piv_var && find_var_coeff(&old_lhs, v).is_none() {
                col_rows[v.0 as usize].push(target_id);
            }
        }
        queue.insert((rows[target_id].lhs.len(), target_id));
    }
    Ok(())
}

fn back_substitute(
    num_vars: usize,
    rows: &[SparseRow],
    pivot_order: &[(UnitVarId, usize)],
) -> UnitSolution {
    let mut is_pivot = vec![false; num_vars];
    for &(pv, _) in pivot_order {
        is_pivot[pv.0 as usize] = true;
    }
    let mut free_vars = Vec::new();
    let mut subst = Vec::with_capacity(num_vars);
    for (i, &piv) in is_pivot.iter().enumerate() {
        let v = UnitVarId(i as u32);
        if piv {
            subst.push(UnitTerm::one());
        } else {
            free_vars.push(v);
            subst.push(UnitTerm::var(v));
        }
    }
    for &(piv_var, row_id) in pivot_order.iter().rev() {
        let row = &rows[row_id];
        let mut acc = UnitTerm::known(row.rhs.clone());
        for (v, coeff) in &row.lhs {
            if *v == piv_var {
                continue;
            }
            let neg_c = coeff.neg();
            acc = acc.add_scaled(&subst[v.0 as usize], &neg_c);
        }
        subst[piv_var.0 as usize] = acc;
    }
    UnitSolution { subst, free_vars }
}

fn find_var_coeff(lhs: &[(UnitVarId, Rat)], target: UnitVarId) -> Option<Rat> {
    lhs.binary_search_by_key(&target, |(v, _)| *v)
        .ok()
        .map(|idx| lhs[idx].1.clone())
}

fn add_scaled_vars(
    lhs: &[(UnitVarId, Rat)],
    rhs: &[(UnitVarId, Rat)],
    scale: &Rat,
) -> Vec<(UnitVarId, Rat)> {
    if scale.is_zero() || rhs.is_empty() {
        return lhs.to_vec();
    }
    let mut out = Vec::with_capacity(lhs.len() + rhs.len());
    let (mut i, mut j) = (0usize, 0usize);
    while i < lhs.len() && j < rhs.len() {
        let (lv, lc) = &lhs[i];
        let (rv, rc) = &rhs[j];
        match lv.cmp(rv) {
            Ordering::Less => {
                out.push((*lv, lc.clone()));
                i += 1;
            }
            Ordering::Greater => {
                out.push((*rv, rc.mul(scale)));
                j += 1;
            }
            Ordering::Equal => {
                let sum = lc.add(&rc.mul(scale));
                if !sum.is_zero() {
                    out.push((*lv, sum));
                }
                i += 1;
                j += 1;
            }
        }
    }
    while i < lhs.len() {
        out.push(lhs[i].clone());
        i += 1;
    }
    while j < rhs.len() {
        out.push((rhs[j].0, rhs[j].1.mul(scale)));
        j += 1;
    }
    out
}

fn mismatch_err(mismatch: UnitVec, constraint_index: usize) -> UnitError {
    let mismatch_axes: Vec<UnitAxisId> = mismatch.entries().iter().map(|(a, _)| *a).collect();
    UnitError::DimensionMismatch {
        mismatch,
        mismatch_axes,
        constraint_index,
    }
}

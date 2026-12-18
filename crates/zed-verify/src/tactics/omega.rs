//! Certificate-producing Omega / Presburger linear integer solver emitting
//! minimal independently verified 3-opcode [`FarkasCert`] witnesses
//! (`R6-03/tactics-audit`).
//!
//! Uses sparse adjacency lists + a lazy min-heap over `pos_deg * neg_deg` so
//! linear chains run in strictly `O((V + E) log V)` work and `O(V + E)` memory,
//! with immediate Gomory–Chvátal GCD tightening (`FarkasStep::gomory_cut`) and
//! deterministic work-budget guards.

#![forbid(unsafe_code)]

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use zed_hash::FastHashMap;
use zed_num::Int;

use crate::farkas::{FarkasError, verify_farkas};
use crate::linear::{
    Combine, FarkasCert, FarkasStep, LinearIneq, LinearProblem, LinearTerm, VarDomain, check_row,
    weighted_sum,
};

use super::omega_witness::{extract_witness_or_resolve_gray, retry_eliminating_around_stuck};
use super::types::{OmegaRefusal, OmegaVerdict, OmegaWorkBudget};

#[derive(Clone, Debug)]
pub(crate) struct TrackedRow {
    pub(crate) ineq: LinearIneq,
    pub(crate) step_id: u32,
    pub(crate) alive: bool,
}

pub(crate) struct SolverState<'a> {
    pub(crate) problem: &'a LinearProblem,
    pub(crate) budget: OmegaWorkBudget,
    pub(crate) steps: Vec<FarkasStep>,
    pub(crate) rows: Vec<TrackedRow>,
    pub(crate) pos_rows: Vec<Vec<usize>>,
    pub(crate) neg_rows: Vec<Vec<usize>>,
    pub(crate) pos_deg: Vec<usize>,
    pub(crate) neg_deg: Vec<usize>,
    pub(crate) elim_order: Vec<u32>,
    pub(crate) eliminated: Vec<bool>,
    pub(crate) seen_best: FastHashMap<Vec<LinearTerm>, Int>,
    pub(crate) heap: BinaryHeap<Reverse<(usize, u32)>>,
}

impl<'a> SolverState<'a> {
    pub(crate) fn new(problem: &'a LinearProblem, budget: OmegaWorkBudget) -> Self {
        let n = problem.domains.len();
        Self {
            problem,
            budget,
            steps: Vec::new(),
            rows: Vec::new(),
            pos_rows: vec![Vec::new(); n],
            neg_rows: vec![Vec::new(); n],
            pos_deg: vec![0; n],
            neg_deg: vec![0; n],
            elim_order: Vec::with_capacity(n),
            eliminated: vec![false; n],
            seen_best: FastHashMap::default(),
            heap: BinaryHeap::with_capacity(n),
        }
    }

    pub(crate) fn push_step(&mut self, step: FarkasStep) -> Result<u32, OmegaRefusal> {
        if self.steps.len() >= self.budget.max_steps {
            return Err(OmegaRefusal::BudgetExceeded { kind: "steps" });
        }
        let id = self.steps.len() as u32;
        self.steps.push(step);
        Ok(id)
    }

    fn row_bits_ok(&self, row: &LinearIneq) -> bool {
        if row.bound.bit_len() > self.budget.max_coeff_bits {
            return false;
        }
        row.terms
            .iter()
            .all(|t| t.coeff.bit_len() <= self.budget.max_coeff_bits)
    }

    fn all_vars_int(&self, row: &LinearIneq) -> bool {
        row.terms
            .iter()
            .all(|t| self.problem.domains.get(t.var as usize) == Some(&VarDomain::Int))
    }

    /// Normalizes `row` via Gomory–Chvátal GCD tightening when all variables are
    /// integer and `gcd > 1`, registers it, and returns `Ok(Some(step_id))` on
    /// immediate contradiction `0 <= b` (`b < 0`).
    pub(crate) fn add_row(
        &mut self,
        mut ineq: LinearIneq,
        mut step_id: u32,
    ) -> Result<Option<u32>, OmegaRefusal> {
        if !self.row_bits_ok(&ineq) {
            return Err(OmegaRefusal::BudgetExceeded { kind: "coeff_bits" });
        }
        if ineq.is_contradiction() {
            return Ok(Some(step_id));
        }
        if ineq.terms.is_empty() {
            return Ok(None);
        }
        if self.all_vars_int(&ineq)
            && let Some(g) = row_coeff_gcd(&ineq)
            && g > Int::one()
        {
            step_id = self.push_step(FarkasStep::gomory_cut(step_id, g.clone()))?;
            ineq = divide_floor_row(ineq, &g);
        }
        if self
            .seen_best
            .get(&ineq.terms)
            .is_some_and(|prev| prev <= &ineq.bound)
        {
            return Ok(None);
        }
        if self.rows.len() >= self.budget.max_rows {
            return Err(OmegaRefusal::BudgetExceeded { kind: "rows" });
        }
        self.seen_best
            .insert(ineq.terms.clone(), ineq.bound.clone());
        let row_idx = self.rows.len();
        for t in &ineq.terms {
            let v = t.var as usize;
            if t.coeff.is_positive() {
                self.pos_rows[v].push(row_idx);
                self.pos_deg[v] += 1;
            } else {
                self.neg_rows[v].push(row_idx);
                self.neg_deg[v] += 1;
            }
            if !self.eliminated[v] {
                let score = self.pos_deg[v].saturating_mul(self.neg_deg[v]);
                self.heap.push(Reverse((score, t.var)));
            }
        }
        self.rows.push(TrackedRow {
            ineq,
            step_id,
            alive: true,
        });
        Ok(None)
    }

    pub(crate) fn deactivate_row(&mut self, row_idx: usize) {
        self.rows[row_idx].alive = false;
        let terms: Vec<(u32, bool)> = self.rows[row_idx]
            .ineq
            .terms
            .iter()
            .map(|t| (t.var, t.coeff.is_positive()))
            .collect();
        for (var, is_pos) in terms {
            let v = var as usize;
            if is_pos {
                self.pos_deg[v] = self.pos_deg[v].saturating_sub(1);
            } else {
                self.neg_deg[v] = self.neg_deg[v].saturating_sub(1);
            }
            if !self.eliminated[v] {
                let score = self.pos_deg[v].saturating_mul(self.neg_deg[v]);
                self.heap.push(Reverse((score, var)));
            }
        }
    }

    pub(crate) fn ingest_problem(&mut self) -> Result<Option<u32>, OmegaRefusal> {
        let var_count = self.problem.domains.len();
        for (index, row) in self.problem.premises.iter().enumerate() {
            check_row(row, var_count)
                .map_err(|defect| FarkasError::MalformedPremise { index, defect })?;
        }
        if let Some(goal) = &self.problem.goal {
            check_row(goal, var_count).map_err(|defect| FarkasError::MalformedGoal { defect })?;
            for t in &goal.terms {
                if self.problem.domains.get(t.var as usize) != Some(&VarDomain::Int) {
                    return Err(OmegaRefusal::NonIntegerGoal { var: t.var });
                }
            }
        }
        for (idx, row) in self.problem.premises.iter().enumerate() {
            let sid = self.push_step(FarkasStep::Premise(idx as u32))?;
            if let Some(c) = self.add_row(row.clone(), sid)? {
                return Ok(Some(c));
            }
        }
        if let Some(goal) = &self.problem.goal {
            let sid = self.push_step(FarkasStep::NegatedGoal)?;
            let negated = negate_int_ineq(goal);
            if let Some(c) = self.add_row(negated, sid)? {
                return Ok(Some(c));
            }
        }
        for v in 0..var_count {
            let score = self.pos_deg[v].saturating_mul(self.neg_deg[v]);
            self.heap.push(Reverse((score, v as u32)));
        }
        Ok(None)
    }

    pub(crate) fn eliminate_var(&mut self, var: u32) -> Result<Option<u32>, OmegaRefusal> {
        let v = var as usize;
        self.eliminated[v] = true;
        self.elim_order.push(var);

        let pos: Vec<usize> = self.pos_rows[v]
            .iter()
            .filter_map(|&r| self.rows[r].alive.then_some(r))
            .collect();
        let neg: Vec<usize> = self.neg_rows[v]
            .iter()
            .filter_map(|&r| self.rows[r].alive.then_some(r))
            .collect();

        for &u_idx in &pos {
            for &l_idx in &neg {
                let (u_ineq, u_step) = (self.rows[u_idx].ineq.clone(), self.rows[u_idx].step_id);
                let (l_ineq, l_step) = (self.rows[l_idx].ineq.clone(), self.rows[l_idx].step_id);
                let a = coeff_of(&u_ineq, var);
                let c = coeff_of(&l_ineq, var).neg();
                let g = a.gcd(&c);
                let w_u = c.div_floor(&g).unwrap_or(Int::one());
                let w_l = a.div_floor(&g).unwrap_or(Int::one());
                let combined = weighted_sum(&w_u, &u_ineq, &w_l, &l_ineq);
                let sid = self.push_step(FarkasStep::add_scaled(w_u, u_step, w_l, l_step))?;
                if let Some(contra) = self.add_row(combined, sid)? {
                    return Ok(Some(contra));
                }
            }
        }
        for r in pos {
            self.deactivate_row(r);
        }
        for r in neg {
            self.deactivate_row(r);
        }
        Ok(None)
    }

    pub(crate) fn run_elimination(
        &mut self,
        defer_var: Option<u32>,
    ) -> Result<Option<u32>, OmegaRefusal> {
        while let Some(Reverse((score, var))) = self.heap.pop() {
            let v = var as usize;
            if self.eliminated[v] || defer_var == Some(var) {
                continue;
            }
            let current = self.pos_deg[v].saturating_mul(self.neg_deg[v]);
            if current != score {
                continue;
            }
            if let Some(contra) = self.eliminate_var(var)? {
                return Ok(Some(contra));
            }
        }
        if let Some(dv) = defer_var
            && !self.eliminated[dv as usize]
            && let Some(contra) = self.eliminate_var(dv)?
        {
            return Ok(Some(contra));
        }
        Ok(None)
    }
}

pub(super) fn negate_int_ineq(goal: &LinearIneq) -> LinearIneq {
    LinearIneq {
        terms: goal
            .terms
            .iter()
            .map(|t| LinearTerm {
                var: t.var,
                coeff: t.coeff.neg(),
            })
            .collect(),
        bound: goal.bound.add(&Int::one()).neg(),
    }
}

fn coeff_of(row: &LinearIneq, var: u32) -> Int {
    row.terms
        .binary_search_by_key(&var, |t| t.var)
        .ok()
        .map_or_else(Int::zero, |i| row.terms[i].coeff.clone())
}

fn row_coeff_gcd(row: &LinearIneq) -> Option<Int> {
    let mut iter = row.terms.iter();
    let first = iter.next()?;
    let mut g = first.coeff.abs();
    for t in iter {
        g = g.gcd(&t.coeff.abs());
        if g == Int::one() {
            return Some(g);
        }
    }
    Some(g)
}

fn divide_floor_row(row: LinearIneq, g: &Int) -> LinearIneq {
    LinearIneq {
        terms: row
            .terms
            .into_iter()
            .map(|t| LinearTerm {
                var: t.var,
                coeff: t.coeff.div_floor(g).unwrap_or_default(),
            })
            .collect(),
        bound: row.bound.div_floor(g).unwrap_or_default(),
    }
}

/// Compacts `steps` to the minimal backward-reachable DAG ending at `root_step`.
pub(crate) fn prune_farkas_cert(steps: &[FarkasStep], root_step: u32) -> FarkasCert {
    let mut keep = vec![false; steps.len()];
    let mut stack = vec![root_step as usize];
    while let Some(idx) = stack.pop() {
        let Some(slot) = keep.get_mut(idx) else {
            continue;
        };
        if *slot {
            continue;
        }
        *slot = true;
        if let Some(FarkasStep::Combine(c)) = steps.get(idx) {
            stack.push(c.r1 as usize);
            stack.push(c.r2 as usize);
        }
    }
    let mut remap = vec![0u32; steps.len()];
    let mut out = Vec::new();
    for (old_idx, step) in steps.iter().enumerate() {
        if !keep[old_idx] {
            continue;
        }
        remap[old_idx] = out.len() as u32;
        let mapped = match step {
            FarkasStep::Premise(id) => FarkasStep::Premise(*id),
            FarkasStep::NegatedGoal => FarkasStep::NegatedGoal,
            FarkasStep::Combine(c) => FarkasStep::Combine(Combine {
                w1: c.w1.clone(),
                r1: remap.get(c.r1 as usize).copied().unwrap_or(0),
                w2: c.w2.clone(),
                r2: remap.get(c.r2 as usize).copied().unwrap_or(0),
                divisor: c.divisor.clone(),
            }),
        };
        out.push(mapped);
    }
    FarkasCert { steps: out }
}

pub(crate) fn finalize_proved(
    problem: &LinearProblem,
    steps: &[FarkasStep],
    contra_step: u32,
) -> OmegaVerdict {
    let cert = prune_farkas_cert(steps, contra_step);
    let steps_used = cert.steps.len();
    match verify_farkas(problem, &cert) {
        Ok(conclusion) => OmegaVerdict::Proved {
            cert,
            conclusion,
            steps_used,
        },
        Err(err) => OmegaVerdict::Refused(OmegaRefusal::MalformedProblem(err)),
    }
}

/// Independently verifies that an exact integer assignment `env` satisfies every
/// premise in `problem.premises` and (if `problem.goal` is `Some`) violates `goal`.
#[must_use]
pub fn verify_integer_assignment(problem: &LinearProblem, env: &[Int]) -> bool {
    if env.len() != problem.domains.len() {
        return false;
    }
    let eval_row = |row: &LinearIneq| -> Option<Int> {
        let mut sum = Int::zero();
        for t in &row.terms {
            let val = env.get(t.var as usize)?;
            sum = sum.add(&t.coeff.mul(val));
        }
        Some(sum)
    };
    for prem in &problem.premises {
        if eval_row(prem).is_none_or(|val| val > prem.bound) {
            return false;
        }
    }
    if let Some(goal) = &problem.goal
        && eval_row(goal).is_none_or(|val| val <= goal.bound)
    {
        return false;
    }
    true
}

pub(crate) fn run_ingest_and_elim(
    state: &mut SolverState<'_>,
    defer_var: Option<u32>,
) -> Option<OmegaVerdict> {
    match state.ingest_problem() {
        Ok(Some(contra)) => return Some(finalize_proved(state.problem, &state.steps, contra)),
        Err(refusal) => return Some(OmegaVerdict::Refused(refusal)),
        Ok(None) => {}
    }
    match state.run_elimination(defer_var) {
        Ok(Some(contra)) => Some(finalize_proved(state.problem, &state.steps, contra)),
        Err(refusal) => Some(OmegaVerdict::Refused(refusal)),
        Ok(None) => None,
    }
}

/// Runs the self-checking Omega / Presburger linear integer tactic over
/// `problem` within deterministic `budget`.
///
/// Every `Proved` verdict carries a compacted 3-opcode [`FarkasCert`] verified
/// by [`crate::verify_farkas`]; every `Counterexample` carries an exact integer
/// assignment verified by [`verify_integer_assignment`].
#[must_use]
pub fn prove_presburger_linear(problem: &LinearProblem, budget: OmegaWorkBudget) -> OmegaVerdict {
    let mut state = SolverState::new(problem, budget);
    if let Some(verdict) = run_ingest_and_elim(&mut state, None) {
        return verdict;
    }
    match extract_witness_or_resolve_gray(&state) {
        Ok(env) => OmegaVerdict::Counterexample { assignment: env },
        Err(Some(stuck_var)) => retry_eliminating_around_stuck(problem, budget, stuck_var),
        Err(None) => OmegaVerdict::Refused(OmegaRefusal::UnresolvedIntegerShadow),
    }
}

/// Convenience wrapper deciding unsatisfiability of `premises` over `domains`
/// (`goal: None`) and producing a verified [`FarkasCert`] on contradiction.
#[must_use]
pub fn prove_omega_contradiction(
    premises: &[LinearIneq],
    domains: &[VarDomain],
    budget: OmegaWorkBudget,
) -> OmegaVerdict {
    let problem = LinearProblem {
        domains: domains.to_vec(),
        premises: premises.to_vec(),
        goal: None,
    };
    prove_presburger_linear(&problem, budget)
}

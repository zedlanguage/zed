//! Sealed [`ProofKernel`] bridge wrapping Omega/Presburger [`FarkasCert`]
//! witnesses into verified [`ProofTerm::Domain`] / [`ProofTerm::Implies`]
//! derivations (`R6-03/tactics-audit`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_num::Int;

use crate::linear::{FarkasStep, LinearIneq, LinearProblem, LinearTerm, VarDomain};
use crate::proof_kernel::{
    BinOp, LawContext, ProofError, ProofExpr, ProofKernel, ProofTerm, ProofVal, UnOp,
};

use super::omega::{negate_int_ineq, prove_omega_contradiction};
use super::types::{KernelOmegaOutcome, OmegaRefusal, OmegaVerdict, OmegaWorkBudget};

#[derive(Clone, Debug)]
struct LinForm {
    coeffs: FastHashMap<u32, Int>,
    constant: Int,
    negated: bool,
}

impl LinForm {
    fn constant(c: Int) -> Self {
        Self {
            coeffs: FastHashMap::default(),
            constant: c,
            negated: false,
        }
    }

    fn var(idx: u32) -> Self {
        let mut coeffs = FastHashMap::default();
        coeffs.insert(idx, Int::one());
        Self {
            coeffs,
            constant: Int::zero(),
            negated: false,
        }
    }

    fn neg_owned(mut self) -> Self {
        self.negated = !self.negated;
        self.constant = self.constant.neg();
        self
    }

    fn scale_owned(mut self, factor: &Int) -> Self {
        if factor.is_zero() {
            return Self::constant(Int::zero());
        }
        let mag = if factor.is_negative() {
            self.negated = !self.negated;
            factor.neg()
        } else {
            factor.clone()
        };
        if mag != Int::one() {
            for c in self.coeffs.values_mut() {
                *c = c.mul(&mag);
            }
        }
        self.constant = self.constant.mul(factor);
        self
    }

    /// Small-to-large signed merge (`<= O(n log n)` across arbitrary expression trees).
    fn add_owned(mut self, mut other: Self) -> Self {
        if self.coeffs.len() < other.coeffs.len() {
            std::mem::swap(&mut self, &mut other);
        }
        let same_sign = self.negated == other.negated;
        for (v, cb) in other.coeffs {
            let delta = if same_sign { cb } else { cb.neg() };
            let next = match self.coeffs.get(&v) {
                Some(prev) => prev.add(&delta),
                None => delta,
            };
            if next.is_zero() {
                self.coeffs.remove(&v);
            } else {
                self.coeffs.insert(v, next);
            }
        }
        self.constant = self.constant.add(&other.constant);
        self
    }

    fn into_le_zero(self) -> LinearIneq {
        let neg = self.negated;
        let mut pairs: Vec<(u32, Int)> = self
            .coeffs
            .into_iter()
            .map(|(v, c)| (v, if neg { c.neg() } else { c }))
            .collect();
        pairs.sort_unstable_by_key(|(v, _)| *v);
        LinearIneq {
            terms: pairs
                .into_iter()
                .map(|(var, coeff)| LinearTerm { var, coeff })
                .collect(),
            bound: self.constant.neg(),
        }
    }

    fn into_lt_zero(self) -> LinearIneq {
        let mut row = self.into_le_zero();
        row.bound = row.bound.sub(&Int::one());
        row
    }
}

fn extract_lin_form(expr: &ProofExpr, map: &FastHashMap<SymId, u32>) -> Option<LinForm> {
    enum Op {
        Add,
        Sub,
        Mul,
    }
    enum Task<'a> {
        Visit(&'a ProofExpr),
        Neg,
        Bin(Op),
    }
    let mut tasks = vec![Task::Visit(expr)];
    let mut vals: Vec<LinForm> = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            Task::Visit(node) => match node {
                ProofExpr::Val(ProofVal::Int(n)) => vals.push(LinForm::constant(n.clone())),
                ProofExpr::Var(sym) => vals.push(LinForm::var(*map.get(sym)?)),
                ProofExpr::Unary { op: UnOp::Neg, arg } => {
                    tasks.push(Task::Neg);
                    tasks.push(Task::Visit(arg));
                }
                ProofExpr::Binary { op, lhs, rhs } => {
                    let bop = match op {
                        BinOp::Add => Op::Add,
                        BinOp::Sub => Op::Sub,
                        BinOp::Mul => Op::Mul,
                        _ => return None,
                    };
                    tasks.push(Task::Bin(bop));
                    tasks.push(Task::Visit(rhs));
                    tasks.push(Task::Visit(lhs));
                }
                _ => return None,
            },
            Task::Neg => {
                let a = vals.pop()?;
                vals.push(a.neg_owned());
            }
            Task::Bin(op) => {
                let b = vals.pop()?;
                let a = vals.pop()?;
                let res = match op {
                    Op::Add => a.add_owned(b),
                    Op::Sub => a.add_owned(b.neg_owned()),
                    Op::Mul if a.coeffs.is_empty() => {
                        let factor = a.constant;
                        b.scale_owned(&factor)
                    }
                    Op::Mul if b.coeffs.is_empty() => {
                        let factor = b.constant;
                        a.scale_owned(&factor)
                    }
                    Op::Mul => return None,
                };
                vals.push(res);
            }
        }
    }
    vals.pop()
}

fn expr_to_linear_rows(expr: &ProofExpr, map: &FastHashMap<SymId, u32>) -> Option<Vec<LinearIneq>> {
    let ProofExpr::Binary { op, lhs, rhs } = expr else {
        return None;
    };
    let diff = extract_lin_form(lhs, map)?.add_owned(extract_lin_form(rhs, map)?.neg_owned());
    match op {
        BinOp::Le => Some(vec![diff.into_le_zero()]),
        BinOp::Lt => Some(vec![diff.into_lt_zero()]),
        BinOp::Ge => Some(vec![diff.neg_owned().into_le_zero()]),
        BinOp::Gt => Some(vec![diff.neg_owned().into_lt_zero()]),
        BinOp::Eq => Some(vec![
            diff.clone().into_le_zero(),
            diff.neg_owned().into_le_zero(),
        ]),
        _ => None,
    }
}

/// Solves a linear integer implication `hyps[0] => ... => hyps[k-1] => goal`
/// using the Omega/Presburger tactic and, on proof, produces a sealed
/// [`crate::Theorem`] independently verified through [`ProofKernel::verify`].
///
/// # Errors
/// Returns [`ProofError`] if variable mapping, linear extraction, or sealed
/// [`ProofKernel::verify`] rejects the proposition.
pub fn prove_presburger_with_kernel(
    ctx: &LawContext,
    var_map: &[SymId],
    hyps: &[ProofExpr],
    goal: &ProofExpr,
    budget: OmegaWorkBudget,
) -> Result<KernelOmegaOutcome, ProofError> {
    if budget.max_steps == 0 || hyps.len() > budget.max_steps {
        return Ok(KernelOmegaOutcome::Refused(OmegaRefusal::BudgetExceeded {
            kind: "steps",
        }));
    }
    let (map, mut premises, dropped_hyp) = linear_hypotheses(var_map, hyps)?;
    let goal_rows = expr_to_linear_rows(goal, &map).ok_or(ProofError::DomainGoalMismatch)?;
    if goal_rows.len() != 1 {
        return Err(ProofError::DomainGoalMismatch);
    }
    let goal_row = goal_rows
        .into_iter()
        .next()
        .ok_or(ProofError::DomainGoalMismatch)?;
    let domains = vec![VarDomain::Int; var_map.len()];
    let negated_index = premises.len();
    premises.push(negate_int_ineq(&goal_row));
    let outcome = prove_omega_contradiction(&premises, &domains, budget);
    match outcome {
        OmegaVerdict::Proved { mut cert, .. } => {
            // Restore the kernel's distinguished goal citation before checking the theorem.
            premises.pop();
            for step in &mut cert.steps {
                if matches!(step, FarkasStep::Premise(i) if *i as usize == negated_index) {
                    *step = FarkasStep::NegatedGoal;
                }
            }
            let problem = LinearProblem {
                domains,
                premises,
                goal: Some(goal_row),
            };
            let mut prop = goal.clone();
            let mut term = ProofTerm::Domain {
                var_map: var_map.to_vec(),
                problem: Box::new(problem),
                cert: cert.clone(),
            };
            for hyp in hyps.iter().rev() {
                prop = ProofExpr::binary(BinOp::Implies, hyp.clone(), prop);
                term = ProofTerm::Implies {
                    assume: Box::new(hyp.clone()),
                    then: Box::new(term),
                };
            }
            let theorem = ProofKernel::verify(ctx, &prop, &term)?;
            Ok(KernelOmegaOutcome::Proved {
                theorem,
                proof_term: term,
                cert,
            })
        }
        OmegaVerdict::Counterexample { .. } if dropped_hyp => Ok(KernelOmegaOutcome::Refused(
            OmegaRefusal::UnresolvedIntegerShadow,
        )),
        OmegaVerdict::Counterexample { assignment } => {
            Ok(KernelOmegaOutcome::Counterexample { assignment })
        }
        OmegaVerdict::Refused(refusal) => Ok(KernelOmegaOutcome::Refused(refusal)),
    }
}

type LinearHypotheses = (FastHashMap<SymId, u32>, Vec<LinearIneq>, bool);

fn linear_hypotheses(
    var_map: &[SymId],
    hyps: &[ProofExpr],
) -> Result<LinearHypotheses, ProofError> {
    let mut map = FastHashMap::with_capacity_and_hasher(var_map.len(), Default::default());
    for (idx, &sym) in var_map.iter().enumerate() {
        if map.insert(sym, idx as u32).is_some() {
            return Err(ProofError::DomainInvalidVarMap);
        }
    }
    let mut premises = Vec::new();
    let mut dropped_hyp = false;
    for hyp in hyps {
        let mut stack = vec![hyp];
        while let Some(node) = stack.pop() {
            if let ProofExpr::Binary {
                op: BinOp::And,
                lhs,
                rhs,
            } = node
            {
                stack.push(rhs);
                stack.push(lhs);
                continue;
            }
            if let Some(rows) = expr_to_linear_rows(node, &map) {
                premises.extend(rows);
            } else {
                dropped_hyp = true;
            }
        }
    }
    Ok((map, premises, dropped_hyp))
}

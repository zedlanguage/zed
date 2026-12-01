//! Independent `O(|cert|)` replay of 3-opcode Farkas / Gomory–Chvátal linear
//! contradiction certificates over exact integers.
//!
//! Soundness invariant (formalized in `verify/lean/ZedVerify.lean`): every row
//! produced while replaying is satisfied by every assignment that satisfies
//! all premises (and, once `NegatedGoal` is cited, violates the goal), with
//! integer variables taking integer values. A final row `0 <= b` with `b < 0`
//! is unsatisfiable, so no such assignment exists.

use thiserror::Error;
use zed_num::Int;

use crate::linear::{
    Combine, FarkasCert, FarkasStep, LinearIneq, LinearProblem, LinearTerm, RowDefect, VarDomain,
    check_row, weighted_sum,
};

/// Conclusion established by an accepted linear certificate.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FarkasConclusion {
    /// The premises alone admit no assignment.
    Infeasible,
    /// The premises entail the goal (its integer negation was refuted).
    EntailsGoal,
}

/// Rejection reasons of the linear certificate replayer.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum FarkasError {
    /// The certificate contains no steps.
    #[error("empty linear certificate")]
    EmptyCertificate,
    /// Premise `index` is not in canonical sparse form.
    #[error("malformed premise {index}: {defect:?}")]
    MalformedPremise {
        /// Premise index.
        index: usize,
        /// Structural defect.
        defect: RowDefect,
    },
    /// The goal row is not in canonical sparse form.
    #[error("malformed goal: {defect:?}")]
    MalformedGoal {
        /// Structural defect.
        defect: RowDefect,
    },
    /// Step `step` cites a premise index outside the constraint store.
    #[error("step {step} cites missing premise {premise}")]
    PremiseOutOfRange {
        /// Step index.
        step: usize,
        /// Cited premise index.
        premise: u32,
    },
    /// Step `step` references a row that is not strictly earlier.
    #[error("step {step} references non-earlier step {reference}")]
    StepRefOutOfRange {
        /// Step index.
        step: usize,
        /// Referenced step index.
        reference: u32,
    },
    /// Step `step` uses a zero or negative combination weight.
    #[error("step {step} uses a non-positive weight")]
    NonPositiveWeight {
        /// Step index.
        step: usize,
    },
    /// Step `step` uses a zero or negative tightening divisor.
    #[error("step {step} uses a non-positive divisor")]
    NonPositiveDivisor {
        /// Step index.
        step: usize,
    },
    /// Step `step` cites `NegatedGoal` but the problem declares no goal.
    #[error("step {step} cites a missing goal")]
    MissingGoal {
        /// Step index.
        step: usize,
    },
    /// The goal mentions rational variable `var`, so its strict negation has
    /// no exact `<=` integer form.
    #[error("step {step} negates a goal over rational variable {var}")]
    NonIntegerGoal {
        /// Step index.
        step: usize,
        /// Rational variable.
        var: u32,
    },
    /// Step `step` tightens a row containing rational variable `var`.
    #[error("step {step} tightens over rational variable {var}")]
    CutOnRationalVar {
        /// Step index.
        step: usize,
        /// Rational variable.
        var: u32,
    },
    /// Step `step` tightens a row whose coefficient of `var` is not divisible.
    #[error("step {step} tightens non-divisible coefficient of variable {var}")]
    CutNotDivisible {
        /// Step index.
        step: usize,
        /// Variable with a non-divisible coefficient.
        var: u32,
    },
    /// The final row is not a constant inequality `0 <= b` with `b < 0`.
    #[error("final row is not a contradiction")]
    NotContradiction,
}

/// Row storage slot: premises are borrowed zero-copy, derived rows are owned
/// until their last reference has been replayed.
enum Slot {
    Premise(u32),
    Owned(LinearIneq),
    Released,
}

/// Validates canonical premise/goal rows and every backward reference of
/// `cert`, returning the number of later references to each step.
///
/// # Errors
/// Returns the first structural [`FarkasError`] encountered.
pub fn check_farkas_structure(
    problem: &LinearProblem,
    cert: &FarkasCert,
) -> Result<Vec<u32>, FarkasError> {
    let var_count = problem.domains.len();
    for (index, row) in problem.premises.iter().enumerate() {
        check_row(row, var_count)
            .map_err(|defect| FarkasError::MalformedPremise { index, defect })?;
    }
    if let Some(goal) = &problem.goal {
        check_row(goal, var_count).map_err(|defect| FarkasError::MalformedGoal { defect })?;
    }
    if cert.steps.is_empty() {
        return Err(FarkasError::EmptyCertificate);
    }
    let mut uses = vec![0u32; cert.steps.len()];
    for (step, op) in cert.steps.iter().enumerate() {
        match op {
            FarkasStep::Premise(premise) => {
                if *premise as usize >= problem.premises.len() {
                    return Err(FarkasError::PremiseOutOfRange {
                        step,
                        premise: *premise,
                    });
                }
            }
            FarkasStep::NegatedGoal => {
                if problem.goal.is_none() {
                    return Err(FarkasError::MissingGoal { step });
                }
            }
            FarkasStep::Combine(c) => {
                if !c.w1.is_positive() || !c.w2.is_positive() {
                    return Err(FarkasError::NonPositiveWeight { step });
                }
                if c.divisor.as_ref().is_some_and(|d| !d.is_positive()) {
                    return Err(FarkasError::NonPositiveDivisor { step });
                }
                for reference in [c.r1, c.r2] {
                    let r = reference as usize;
                    if r >= step {
                        return Err(FarkasError::StepRefOutOfRange { step, reference });
                    }
                    uses[r] = uses[r].saturating_add(1);
                }
            }
        }
    }
    Ok(uses)
}

/// Independently replays `cert` against `problem` in `O(Σ step row sizes)`.
///
/// # Errors
/// Returns a [`FarkasError`] describing the first rejected step.
pub fn verify_farkas(
    problem: &LinearProblem,
    cert: &FarkasCert,
) -> Result<FarkasConclusion, FarkasError> {
    let mut uses = check_farkas_structure(problem, cert)?;
    let last = cert.steps.len() - 1;
    let mut slots: Vec<Slot> = Vec::with_capacity(cert.steps.len());
    let mut cited_goal = false;
    for (step, op) in cert.steps.iter().enumerate() {
        let slot = match op {
            FarkasStep::Premise(id) => Slot::Premise(*id),
            FarkasStep::NegatedGoal => {
                cited_goal = true;
                Slot::Owned(negate_goal(step, problem)?)
            }
            FarkasStep::Combine(c) => {
                let row = combine_rows(step, c, problem, &slots)?;
                release(&mut slots, &mut uses, c.r1, last);
                release(&mut slots, &mut uses, c.r2, last);
                Slot::Owned(row)
            }
        };
        // Rows never cited later (other than the final row) are dropped at once.
        slots.push(if uses[step] == 0 && step != last {
            Slot::Released
        } else {
            slot
        });
    }
    let final_row = slots.last().and_then(|s| slot_row(s, problem));
    if !final_row.is_some_and(LinearIneq::is_contradiction) {
        return Err(FarkasError::NotContradiction);
    }
    Ok(if cited_goal {
        FarkasConclusion::EntailsGoal
    } else {
        FarkasConclusion::Infeasible
    })
}

fn slot_row<'a>(slot: &'a Slot, problem: &'a LinearProblem) -> Option<&'a LinearIneq> {
    match slot {
        Slot::Premise(id) => problem.premises.get(*id as usize),
        Slot::Owned(row) => Some(row),
        Slot::Released => None,
    }
}

/// Decrements the remaining-reference count of `reference` and frees its row
/// after the final citation (the certificate's last row is always retained).
fn release(slots: &mut [Slot], uses: &mut [u32], reference: u32, last: usize) {
    let r = reference as usize;
    uses[r] = uses[r].saturating_sub(1);
    if uses[r] == 0 && r != last {
        slots[r] = Slot::Released;
    }
}

fn negate_goal(step: usize, problem: &LinearProblem) -> Result<LinearIneq, FarkasError> {
    let goal = problem
        .goal
        .as_ref()
        .ok_or(FarkasError::MissingGoal { step })?;
    let mut terms = Vec::with_capacity(goal.terms.len());
    for term in &goal.terms {
        if domain_of(problem, term.var) != VarDomain::Int {
            return Err(FarkasError::NonIntegerGoal {
                step,
                var: term.var,
            });
        }
        terms.push(LinearTerm {
            var: term.var,
            coeff: term.coeff.neg(),
        });
    }
    Ok(LinearIneq {
        terms,
        bound: goal.bound.add(&Int::one()).neg(),
    })
}

fn combine_rows(
    step: usize,
    c: &Combine,
    problem: &LinearProblem,
    slots: &[Slot],
) -> Result<LinearIneq, FarkasError> {
    let (Some(a), Some(b)) = (
        slots.get(c.r1 as usize).and_then(|s| slot_row(s, problem)),
        slots.get(c.r2 as usize).and_then(|s| slot_row(s, problem)),
    ) else {
        return Err(FarkasError::StepRefOutOfRange {
            step,
            reference: c.r1,
        });
    };
    let sum = weighted_sum(&c.w1, a, &c.w2, b);
    match &c.divisor {
        None => Ok(sum),
        Some(d) => tighten(step, sum, d, problem),
    }
}

/// Gomory–Chvátal rounding: when every variable of `row` is integer-valued and
/// every coefficient is divisible by `d > 0`, the left-hand side is `d` times
/// an integer, so `Σ (c_i / d) · x_i <= floor(bound / d)` holds.
fn tighten(
    step: usize,
    row: LinearIneq,
    d: &Int,
    problem: &LinearProblem,
) -> Result<LinearIneq, FarkasError> {
    let mut terms = Vec::with_capacity(row.terms.len());
    for term in row.terms {
        if domain_of(problem, term.var) != VarDomain::Int {
            return Err(FarkasError::CutOnRationalVar {
                step,
                var: term.var,
            });
        }
        let Ok(coeff) = term.coeff.div_floor(d) else {
            return Err(FarkasError::NonPositiveDivisor { step });
        };
        if coeff.mul(d) != term.coeff {
            return Err(FarkasError::CutNotDivisible {
                step,
                var: term.var,
            });
        }
        terms.push(LinearTerm {
            var: term.var,
            coeff,
        });
    }
    let Ok(bound) = row.bound.div_floor(d) else {
        return Err(FarkasError::NonPositiveDivisor { step });
    };
    Ok(LinearIneq { terms, bound })
}

fn domain_of(problem: &LinearProblem, var: u32) -> VarDomain {
    problem
        .domains
        .get(var as usize)
        .copied()
        .unwrap_or(VarDomain::Rat)
}

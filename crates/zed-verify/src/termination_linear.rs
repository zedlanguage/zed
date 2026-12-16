//! Exact integer/Farkas linear obligation verification for numeric descent,
//! weak numeric preservation, numeric loop variants, and explicit `@measure(e)`.

use zed_hash::FastHashSet;
use zed_num::Int;

use crate::farkas::{FarkasConclusion, verify_farkas};
use crate::linear::{FarkasStep, LinearIneq, LinearTerm};
use crate::termination::{
    AffineMeasure, LinearObligationWitness, NumericEdgeWitness, TerminationVerifyError,
};

/// Validates that `measure` has strictly ascending `var < param_count` nonzero terms.
pub(crate) fn check_affine_measure(
    member_idx: usize,
    measure: &AffineMeasure,
    param_count: u32,
) -> Result<(), TerminationVerifyError> {
    let mut prev: Option<u32> = None;
    for (var, coeff) in &measure.terms {
        if *var >= param_count {
            return Err(TerminationVerifyError::MalformedAffineMeasure {
                member_idx,
                detail: "measure variable index out of parameter range",
            });
        }
        if prev.is_some_and(|p| *var <= p) {
            return Err(TerminationVerifyError::MalformedAffineMeasure {
                member_idx,
                detail: "measure terms must be strictly sorted with distinct variables",
            });
        }
        if coeff.is_zero() {
            return Err(TerminationVerifyError::MalformedAffineMeasure {
                member_idx,
                detail: "measure term carries zero coefficient",
            });
        }
        prev = Some(*var);
    }
    Ok(())
}

/// Independently replays a strict [`NumericEdgeWitness`] (`LinearDecrease` or
/// `ConstantHalving`), rejecting [`NumericEdgeWitness::WeakNonIncrease`].
pub(crate) fn verify_strict_numeric_edge_witness(
    expected_lower_bound: Option<&Int>,
    witness: &NumericEdgeWitness,
) -> Result<(), TerminationVerifyError> {
    if matches!(witness, NumericEdgeWitness::WeakNonIncrease { .. }) {
        return Err(TerminationVerifyError::NumericGoalMismatch {
            detail: "strict numeric obligation requires LinearDecrease or ConstantHalving",
        });
    }
    verify_numeric_edge_witness(expected_lower_bound, witness)
}

/// Independently replays a [`NumericEdgeWitness`] via [`verify_farkas`], verifying
/// exact goal-inequality identity, non-vacuous premises, optional
/// `expected_lower_bound` agreement, and `FarkasConclusion::EntailsGoal`.
pub(crate) fn verify_numeric_edge_witness(
    expected_lower_bound: Option<&Int>,
    witness: &NumericEdgeWitness,
) -> Result<(), TerminationVerifyError> {
    match witness {
        NumericEdgeWitness::LinearDecrease {
            lower_bound,
            floor,
            decrease,
        } => {
            check_expected_floor(
                expected_lower_bound,
                lower_bound,
                "numeric witness lower_bound disagrees with claimed floor",
            )?;
            verify_linear_decrease_pair(lower_bound, floor, decrease)
        }
        NumericEdgeWitness::ConstantHalving {
            divisor,
            lower_bound,
            floor,
            decrease,
        } => {
            if *divisor < 2 {
                return Err(TerminationVerifyError::InvalidNumericDivisor { divisor: *divisor });
            }
            if lower_bound < &Int::one() {
                return Err(TerminationVerifyError::NumericGoalMismatch {
                    detail: "halving witness lower_bound must be >= 1",
                });
            }
            check_expected_floor(
                expected_lower_bound,
                lower_bound,
                "halving witness lower_bound disagrees with claimed floor",
            )?;
            verify_halving_pair(*divisor, lower_bound, floor, decrease)
        }
        NumericEdgeWitness::WeakNonIncrease {
            lower_bound,
            floor,
            non_increase,
        } => {
            check_expected_floor(
                expected_lower_bound,
                lower_bound,
                "weak numeric witness lower_bound disagrees with claimed floor",
            )?;
            verify_weak_non_increase_pair(lower_bound, floor, non_increase)
        }
    }
}

fn check_expected_floor(
    expected: Option<&Int>,
    actual: &Int,
    detail: &'static str,
) -> Result<(), TerminationVerifyError> {
    if let Some(exp) = expected
        && actual != exp
    {
        return Err(TerminationVerifyError::NumericGoalMismatch { detail });
    }
    Ok(())
}

pub(crate) fn floor_goal_ineq(lower_bound: &Int) -> LinearIneq {
    LinearIneq {
        terms: vec![LinearTerm {
            var: 0,
            coeff: Int::from(-1),
        }],
        bound: lower_bound.neg(),
    }
}

pub(crate) fn diff_goal_ineq(rhs: Int) -> LinearIneq {
    LinearIneq {
        terms: vec![
            LinearTerm {
                var: 0,
                coeff: Int::from(-1),
            },
            LinearTerm {
                var: 1,
                coeff: Int::one(),
            },
        ],
        bound: rhs,
    }
}

fn verify_linear_decrease_pair(
    lower_bound: &Int,
    floor: &LinearObligationWitness,
    decrease: &LinearObligationWitness,
) -> Result<(), TerminationVerifyError> {
    verify_goal_witness(
        floor,
        &floor_goal_ineq(lower_bound),
        true,
        "numeric floor goal must be -x[0] <= -lower_bound",
    )?;
    verify_goal_witness(
        decrease,
        &diff_goal_ineq(Int::from(-1)),
        false,
        "numeric decrease goal must be -x[0] + x[1] <= -1",
    )
}

fn verify_halving_pair(
    divisor: i64,
    lower_bound: &Int,
    floor: &LinearObligationWitness,
    decrease: &LinearObligationWitness,
) -> Result<(), TerminationVerifyError> {
    verify_goal_witness(
        floor,
        &floor_goal_ineq(lower_bound),
        true,
        "halving floor goal must be -x[0] <= -lower_bound (with lower_bound >= 1)",
    )?;
    let expected_dec = LinearIneq {
        terms: vec![
            LinearTerm {
                var: 0,
                coeff: Int::from(-1),
            },
            LinearTerm {
                var: 1,
                coeff: Int::from(divisor),
            },
        ],
        bound: Int::zero(),
    };
    verify_goal_witness(
        decrease,
        &expected_dec,
        false,
        "halving decrease goal must be -x[0] + d*x[1] <= 0",
    )
}

fn verify_weak_non_increase_pair(
    lower_bound: &Int,
    floor: &LinearObligationWitness,
    non_increase: &LinearObligationWitness,
) -> Result<(), TerminationVerifyError> {
    verify_goal_witness(
        floor,
        &floor_goal_ineq(lower_bound),
        true,
        "weak numeric floor goal must be -x[0] <= -lower_bound",
    )?;
    verify_goal_witness(
        non_increase,
        &diff_goal_ineq(Int::zero()),
        false,
        "weak numeric non-increase goal must be -x[0] + x[1] <= 0",
    )
}

/// Verifies `M_caller(x) >= 0`, i.e., goal `-M_caller(x) <= 0`.
pub(crate) fn verify_measure_floor_witness(
    measure: &AffineMeasure,
    witness: &LinearObligationWitness,
) -> Result<(), TerminationVerifyError> {
    let expected = build_measure_floor_goal(measure);
    verify_goal_witness(
        witness,
        &expected,
        true,
        "measure floor goal must equal -M_caller(x) <= 0",
    )
}

/// Verifies `M_callee(y) <= M_caller(x) - 1` over variables `[x_0..x_{p_u-1}, y_0..y_{p_v-1}]`.
pub(crate) fn verify_measure_decrease_witness(
    caller_m: &AffineMeasure,
    caller_params: u32,
    callee_idx: usize,
    callee_m: &AffineMeasure,
    witness: &LinearObligationWitness,
) -> Result<(), TerminationVerifyError> {
    let expected = build_measure_decrease_goal(caller_m, caller_params, callee_idx, callee_m)?;
    verify_goal_witness(
        witness,
        &expected,
        false,
        "measure decrease goal must equal M_callee(y) - M_caller(x) <= -1",
    )
}

fn verify_goal_witness(
    witness: &LinearObligationWitness,
    expected_goal: &LinearIneq,
    reject_sole_cited_copy: bool,
    detail: &'static str,
) -> Result<(), TerminationVerifyError> {
    if witness.problem.goal.as_ref() != Some(expected_goal) {
        return Err(TerminationVerifyError::NumericGoalMismatch { detail });
    }
    check_non_vacuous_premises(witness, expected_goal, reject_sole_cited_copy)?;
    let conclusion = verify_farkas(&witness.problem, &witness.cert)?;
    if conclusion != FarkasConclusion::EntailsGoal {
        return Err(TerminationVerifyError::NumericGoalMismatch {
            detail: "Farkas replay did not cite NegatedGoal (Infeasible instead of EntailsGoal)",
        });
    }
    Ok(())
}

fn check_non_vacuous_premises(
    witness: &LinearObligationWitness,
    expected_goal: &LinearIneq,
    reject_sole_cited_copy: bool,
) -> Result<(), TerminationVerifyError> {
    if expected_goal.is_contradiction() {
        return Err(TerminationVerifyError::VacuousLinearPremise {
            detail: "linear goal is an unsatisfiable constant inequality",
        });
    }
    if witness.problem.premises.is_empty() {
        return Err(TerminationVerifyError::VacuousLinearPremise {
            detail: "linear witness supplies no premises",
        });
    }
    for p in &witness.problem.premises {
        if p.is_contradiction() {
            return Err(TerminationVerifyError::VacuousLinearPremise {
                detail: "linear witness contains an unsatisfiable constant premise",
            });
        }
    }
    if witness
        .problem
        .premises
        .iter()
        .all(|p| is_tautological_copy_of(p, expected_goal) || is_const_tautology(p))
        && witness
            .problem
            .premises
            .iter()
            .any(|p| is_tautological_copy_of(p, expected_goal))
    {
        return Err(TerminationVerifyError::VacuousLinearPremise {
            detail: "linear witness assumes only the goal itself and trivial tautologies",
        });
    }
    let mut cited: FastHashSet<u32> = FastHashSet::default();
    for step in &witness.cert.steps {
        if let FarkasStep::Premise(id) = step {
            cited.insert(*id);
        }
    }
    if !cited.is_empty() {
        let mut has_copy = false;
        let mut all_vacuous = true;
        for &id in &cited {
            let Some(p) = witness.problem.premises.get(id as usize) else {
                all_vacuous = false;
                break;
            };
            if is_tautological_copy_of(p, expected_goal) {
                has_copy = true;
            } else if !is_const_tautology(p) {
                all_vacuous = false;
                break;
            }
        }
        if has_copy && all_vacuous && (reject_sole_cited_copy || cited.len() > 1) {
            return Err(TerminationVerifyError::VacuousLinearPremise {
                detail: "linear witness derives the goal solely from itself and trivial tautologies",
            });
        }
    }
    Ok(())
}

/// Returns `true` iff `premise` equals `k * goal` (including exact scaled RHS
/// `premise.bound == k * goal.bound`) for some positive integer `k >= 1`.
fn is_tautological_copy_of(premise: &LinearIneq, goal: &LinearIneq) -> bool {
    if premise.terms.len() != goal.terms.len() {
        return false;
    }
    if premise.terms.is_empty() {
        return premise.bound == goal.bound;
    }
    let first_p = &premise.terms[0];
    let first_g = &goal.terms[0];
    if first_p.var != first_g.var {
        return false;
    }
    let Ok(k) = first_p.coeff.div_floor(&first_g.coeff) else {
        return false;
    };
    if !k.is_positive() {
        return false;
    }
    for (pt, gt) in premise.terms.iter().zip(goal.terms.iter()) {
        if pt.var != gt.var || gt.coeff.mul(&k) != pt.coeff {
            return false;
        }
    }
    goal.bound.mul(&k) == premise.bound
}

pub(crate) fn build_measure_floor_goal(measure: &AffineMeasure) -> LinearIneq {
    let terms = measure
        .terms
        .iter()
        .map(|(v, c)| LinearTerm {
            var: *v,
            coeff: c.neg(),
        })
        .collect();
    LinearIneq {
        terms,
        bound: measure.constant.clone(),
    }
}

pub(crate) fn build_measure_decrease_goal(
    caller_m: &AffineMeasure,
    caller_params: u32,
    callee_idx: usize,
    callee_m: &AffineMeasure,
) -> Result<LinearIneq, TerminationVerifyError> {
    let mut terms = Vec::with_capacity(caller_m.terms.len() + callee_m.terms.len());
    for (v, c) in &caller_m.terms {
        terms.push(LinearTerm {
            var: *v,
            coeff: c.neg(),
        });
    }
    for (v, c) in &callee_m.terms {
        let Some(var) = caller_params.checked_add(*v) else {
            return Err(TerminationVerifyError::MalformedAffineMeasure {
                member_idx: callee_idx,
                detail: "caller and callee parameter indices overflow u32",
            });
        };
        terms.push(LinearTerm {
            var,
            coeff: c.clone(),
        });
    }
    let bound = caller_m.constant.sub(&callee_m.constant).sub(&Int::one());
    Ok(LinearIneq { terms, bound })
}

fn is_const_tautology(ineq: &LinearIneq) -> bool {
    ineq.terms.is_empty() && !ineq.bound.is_negative()
}

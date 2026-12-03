//! Exact integer/Farkas linear obligation verification and witness builders for
//! numeric descent, numeric loop variants, and explicit `@measure(e)` proofs.

use zed_num::Int;

use crate::farkas::{FarkasConclusion, verify_farkas};
use crate::linear::{FarkasCert, FarkasStep, LinearIneq, LinearProblem, LinearTerm, VarDomain};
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

/// Independently replays a [`NumericEdgeWitness`] via [`verify_farkas`], verifying
/// exact goal-inequality identity, optional `expected_lower_bound` agreement, and
/// `FarkasConclusion::EntailsGoal`.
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
            if let Some(exp) = expected_lower_bound
                && lower_bound != exp
            {
                return Err(TerminationVerifyError::NumericGoalMismatch {
                    detail: "numeric witness lower_bound disagrees with claimed floor",
                });
            }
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
            if let Some(exp) = expected_lower_bound
                && lower_bound != exp
            {
                return Err(TerminationVerifyError::NumericGoalMismatch {
                    detail: "halving witness lower_bound disagrees with claimed floor",
                });
            }
            verify_halving_pair(*divisor, lower_bound, floor, decrease)
        }
    }
}

fn verify_linear_decrease_pair(
    lower_bound: &Int,
    floor: &LinearObligationWitness,
    decrease: &LinearObligationWitness,
) -> Result<(), TerminationVerifyError> {
    let expected_floor = LinearIneq {
        terms: vec![LinearTerm {
            var: 0,
            coeff: Int::from(-1),
        }],
        bound: lower_bound.neg(),
    };
    verify_goal_witness(
        floor,
        &expected_floor,
        "numeric floor goal must be -x[0] <= -lower_bound",
    )?;
    let expected_dec = LinearIneq {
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
        bound: Int::from(-1),
    };
    verify_goal_witness(
        decrease,
        &expected_dec,
        "numeric decrease goal must be -x[0] + x[1] <= -1",
    )
}

fn verify_halving_pair(
    divisor: i64,
    lower_bound: &Int,
    floor: &LinearObligationWitness,
    decrease: &LinearObligationWitness,
) -> Result<(), TerminationVerifyError> {
    let expected_floor = LinearIneq {
        terms: vec![LinearTerm {
            var: 0,
            coeff: Int::from(-1),
        }],
        bound: lower_bound.neg(),
    };
    verify_goal_witness(
        floor,
        &expected_floor,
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
        "halving decrease goal must be -x[0] + d*x[1] <= 0",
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
        "measure floor goal must equal -M_caller(x) <= 0",
    )
}

/// Verifies `M_callee(y) <= M_caller(x) - 1` over variables `[x_0..x_{p_u-1}, y_0..y_{p_v-1}]`.
pub(crate) fn verify_measure_decrease_witness(
    caller_m: &AffineMeasure,
    caller_params: u32,
    callee_m: &AffineMeasure,
    witness: &LinearObligationWitness,
) -> Result<(), TerminationVerifyError> {
    let expected = build_measure_decrease_goal(caller_m, caller_params, callee_m);
    verify_goal_witness(
        witness,
        &expected,
        "measure decrease goal must equal M_callee(y) - M_caller(x) <= -1",
    )
}

fn verify_goal_witness(
    witness: &LinearObligationWitness,
    expected_goal: &LinearIneq,
    detail: &'static str,
) -> Result<(), TerminationVerifyError> {
    if witness.problem.goal.as_ref() != Some(expected_goal) {
        return Err(TerminationVerifyError::NumericGoalMismatch { detail });
    }
    let conclusion = verify_farkas(&witness.problem, &witness.cert)?;
    if conclusion != FarkasConclusion::EntailsGoal {
        return Err(TerminationVerifyError::NumericGoalMismatch {
            detail: "Farkas replay did not cite NegatedGoal (Infeasible instead of EntailsGoal)",
        });
    }
    Ok(())
}

fn build_measure_floor_goal(measure: &AffineMeasure) -> LinearIneq {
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

fn build_measure_decrease_goal(
    caller_m: &AffineMeasure,
    caller_params: u32,
    callee_m: &AffineMeasure,
) -> LinearIneq {
    let mut terms = Vec::with_capacity(caller_m.terms.len() + callee_m.terms.len());
    for (v, c) in &caller_m.terms {
        terms.push(LinearTerm {
            var: *v,
            coeff: c.neg(),
        });
    }
    for (v, c) in &callee_m.terms {
        terms.push(LinearTerm {
            var: caller_params.saturating_add(*v),
            coeff: c.clone(),
        });
    }
    let bound = caller_m.constant.sub(&callee_m.constant).sub(&Int::one());
    LinearIneq { terms, bound }
}

/// Builds a verified 3-opcode Farkas witness for `-x[0] <= -lower_bound` and
/// `-x[0] + x[1] <= -step` (`step >= 1`).
#[must_use]
pub fn build_linear_decrease_witness(lower_bound: &Int, step: &Int) -> NumericEdgeWitness {
    let floor_goal = LinearIneq {
        terms: vec![LinearTerm {
            var: 0,
            coeff: Int::from(-1),
        }],
        bound: lower_bound.neg(),
    };
    let floor = direct_entailment_witness(vec![VarDomain::Int], floor_goal.clone(), floor_goal);

    let dec_premise = LinearIneq {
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
        bound: step.neg(),
    };
    let dec_goal = LinearIneq {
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
        bound: Int::from(-1),
    };
    let decrease =
        direct_entailment_witness(vec![VarDomain::Int, VarDomain::Int], dec_premise, dec_goal);
    NumericEdgeWitness::LinearDecrease {
        lower_bound: lower_bound.clone(),
        floor,
        decrease,
    }
}

/// Builds a verified 3-opcode Farkas witness for positive halving `x >= 1` and
/// `divisor * y <= x` (`divisor >= 2`).
#[must_use]
pub fn build_constant_halving_witness(divisor: i64) -> NumericEdgeWitness {
    build_constant_halving_witness_with_floor(divisor, &Int::one())
}

/// Builds a verified 3-opcode Farkas witness for positive halving
/// `x >= lower_bound >= 1` and `divisor * y <= x` (`divisor >= 2`).
#[must_use]
pub fn build_constant_halving_witness_with_floor(
    divisor: i64,
    lower_bound: &Int,
) -> NumericEdgeWitness {
    let floor_goal = LinearIneq {
        terms: vec![LinearTerm {
            var: 0,
            coeff: Int::from(-1),
        }],
        bound: lower_bound.neg(),
    };
    let floor = direct_entailment_witness(vec![VarDomain::Int], floor_goal.clone(), floor_goal);

    let dec_goal = LinearIneq {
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
    let decrease = direct_entailment_witness(
        vec![VarDomain::Int, VarDomain::Int],
        dec_goal.clone(),
        dec_goal,
    );
    NumericEdgeWitness::ConstantHalving {
        divisor,
        lower_bound: lower_bound.clone(),
        floor,
        decrease,
    }
}

/// Builds a verified 3-opcode Farkas witness proving `measure(x) >= 0` (`-M(x) <= 0`)
/// over `param_count` integer variables.
#[must_use]
pub fn build_measure_floor_witness(
    measure: &AffineMeasure,
    param_count: u32,
) -> LinearObligationWitness {
    let goal = build_measure_floor_goal(measure);
    direct_entailment_witness(
        vec![VarDomain::Int; param_count as usize],
        goal.clone(),
        goal,
    )
}

/// Builds a verified 3-opcode Farkas witness proving `M_callee(y) <= M_caller(x) - 1`
/// over `caller_params + callee_params` integer variables.
#[must_use]
pub fn build_measure_decrease_witness(
    caller_m: &AffineMeasure,
    caller_params: u32,
    callee_m: &AffineMeasure,
    callee_params: u32,
) -> LinearObligationWitness {
    let goal = build_measure_decrease_goal(caller_m, caller_params, callee_m);
    let total_vars = (caller_params as usize).saturating_add(callee_params as usize);
    direct_entailment_witness(vec![VarDomain::Int; total_vars], goal.clone(), goal)
}

fn direct_entailment_witness(
    domains: Vec<VarDomain>,
    premise: LinearIneq,
    goal: LinearIneq,
) -> LinearObligationWitness {
    let problem = LinearProblem {
        domains,
        premises: vec![premise],
        goal: Some(goal),
    };
    let cert = FarkasCert {
        steps: vec![
            FarkasStep::Premise(0),
            FarkasStep::NegatedGoal,
            FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
        ],
    };
    LinearObligationWitness { problem, cert }
}

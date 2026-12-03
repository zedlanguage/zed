//! Grounded 3-opcode Farkas witness builders (plus legacy ungrounded builders
//! kept solely for API compatibility and rejected fail-closed by verification).

use zed_num::Int;

use crate::linear::{
    Combine, FarkasCert, FarkasStep, LinearIneq, LinearProblem, LinearTerm, VarDomain,
};
use crate::termination::{AffineMeasure, LinearObligationWitness, NumericEdgeWitness};
use crate::termination_linear::{
    build_measure_decrease_goal, build_measure_floor_goal, diff_goal_ineq, floor_goal_ineq,
};

/// Builds a grounded 3-opcode Farkas witness for `x >= lower_bound` from a
/// strictly stronger guard `x >= guard_lb` (`guard_lb > lower_bound`) and exact
/// affine step equality `y = x - step` (`step >= 1`).
#[must_use]
pub fn build_guarded_linear_decrease_witness(
    lower_bound: &Int,
    guard_lb: &Int,
    step: &Int,
) -> NumericEdgeWitness {
    let floor = direct_entailment_witness(
        vec![VarDomain::Int],
        vec![floor_goal_ineq(guard_lb)],
        floor_goal_ineq(lower_bound),
    );
    let dec_hi = diff_goal_ineq(step.neg());
    let dec_lo = LinearIneq {
        terms: vec![
            LinearTerm {
                var: 0,
                coeff: Int::one(),
            },
            LinearTerm {
                var: 1,
                coeff: Int::from(-1),
            },
        ],
        bound: step.clone(),
    };
    let decrease = direct_entailment_witness(
        vec![VarDomain::Int, VarDomain::Int],
        vec![dec_hi, dec_lo],
        diff_goal_ineq(Int::from(-1)),
    );
    NumericEdgeWitness::LinearDecrease {
        lower_bound: lower_bound.clone(),
        floor,
        decrease,
    }
}

/// Builds a grounded 3-opcode Farkas witness for positive halving
/// `x >= lower_bound >= 1` from guard `x >= guard_lb` (`guard_lb > lower_bound`)
/// and Euclidean division bounds `d * y <= x <= d * y + (d - 1)`.
#[must_use]
pub fn build_guarded_halving_witness(
    divisor: i64,
    lower_bound: &Int,
    guard_lb: &Int,
) -> NumericEdgeWitness {
    let floor = direct_entailment_witness(
        vec![VarDomain::Int],
        vec![floor_goal_ineq(guard_lb)],
        floor_goal_ineq(lower_bound),
    );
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
    let dec_rem = LinearIneq {
        terms: vec![
            LinearTerm {
                var: 0,
                coeff: Int::one(),
            },
            LinearTerm {
                var: 1,
                coeff: Int::from(divisor).neg(),
            },
        ],
        bound: Int::from(divisor.saturating_sub(1)),
    };
    let decrease = direct_entailment_witness(
        vec![VarDomain::Int, VarDomain::Int],
        vec![dec_goal.clone(), dec_rem],
        dec_goal,
    );
    NumericEdgeWitness::ConstantHalving {
        divisor,
        lower_bound: lower_bound.clone(),
        floor,
        decrease,
    }
}

/// Builds a grounded Gomory–Chvátal `LinearDecrease` witness for halving
/// `y = x div d` (`d >= 2`) under guard `x >= 1` (deriving `-x + y <= -1` from
/// `(d - 1) * (-x <= -1) + (-x + d*y <= 0)` tightened by `/ d`).
#[must_use]
pub fn build_halving_as_linear_decrease_witness(
    divisor: i64,
    lower_bound: &Int,
) -> NumericEdgeWitness {
    let guard_lb = lower_bound.add(&Int::one());
    let floor = direct_entailment_witness(
        vec![VarDomain::Int],
        vec![floor_goal_ineq(&guard_lb)],
        floor_goal_ineq(lower_bound),
    );
    let d_int = Int::from(divisor.max(2));
    let w1 = d_int.sub(&Int::one());
    let p_guard = floor_goal_ineq(&Int::one());
    let p_div = LinearIneq {
        terms: vec![
            LinearTerm {
                var: 0,
                coeff: Int::from(-1),
            },
            LinearTerm {
                var: 1,
                coeff: d_int.clone(),
            },
        ],
        bound: Int::zero(),
    };
    let dec_problem = LinearProblem {
        domains: vec![VarDomain::Int, VarDomain::Int],
        premises: vec![p_guard, p_div],
        goal: Some(diff_goal_ineq(Int::from(-1))),
    };
    let dec_cert = FarkasCert {
        steps: vec![
            FarkasStep::Premise(0),
            FarkasStep::Premise(1),
            FarkasStep::Combine(Combine {
                w1,
                r1: 0,
                w2: Int::one(),
                r2: 1,
                divisor: Some(d_int),
            }),
            FarkasStep::NegatedGoal,
            FarkasStep::add_scaled(Int::one(), 2, Int::one(), 3),
        ],
    };
    NumericEdgeWitness::LinearDecrease {
        lower_bound: lower_bound.clone(),
        floor,
        decrease: LinearObligationWitness {
            problem: dec_problem,
            cert: dec_cert,
        },
    }
}

/// Builds a grounded 3-opcode Farkas witness for weak numeric preservation
/// `x >= lower_bound` (from guard `x >= guard_lb`) and `y = x - delta` (`delta >= 0`).
#[must_use]
pub fn build_weak_non_increase_witness(
    lower_bound: &Int,
    guard_lb: &Int,
    delta: &Int,
) -> NumericEdgeWitness {
    let floor = direct_entailment_witness(
        vec![VarDomain::Int],
        vec![floor_goal_ineq(guard_lb)],
        floor_goal_ineq(lower_bound),
    );
    let ni_hi = diff_goal_ineq(delta.neg());
    let ni_lo = LinearIneq {
        terms: vec![
            LinearTerm {
                var: 0,
                coeff: Int::one(),
            },
            LinearTerm {
                var: 1,
                coeff: Int::from(-1),
            },
        ],
        bound: delta.clone(),
    };
    let non_increase = direct_entailment_witness(
        vec![VarDomain::Int, VarDomain::Int],
        vec![ni_hi, ni_lo],
        diff_goal_ineq(Int::zero()),
    );
    NumericEdgeWitness::WeakNonIncrease {
        lower_bound: lower_bound.clone(),
        floor,
        non_increase,
    }
}

/// Legacy ungrounded linear-decrease helper (supplies the goal itself as sole
/// premise; rejected fail-closed by [`crate::verify_termination_cert`]).
#[must_use]
pub fn build_linear_decrease_witness(lower_bound: &Int, step: &Int) -> NumericEdgeWitness {
    let fg = floor_goal_ineq(lower_bound);
    let floor = direct_entailment_witness(vec![VarDomain::Int], vec![fg.clone()], fg);
    let decrease = direct_entailment_witness(
        vec![VarDomain::Int, VarDomain::Int],
        vec![diff_goal_ineq(step.neg())],
        diff_goal_ineq(Int::from(-1)),
    );
    NumericEdgeWitness::LinearDecrease {
        lower_bound: lower_bound.clone(),
        floor,
        decrease,
    }
}

/// Legacy ungrounded halving helper (supplies the goal itself as sole premise;
/// rejected fail-closed by [`crate::verify_termination_cert`]).
#[must_use]
pub fn build_constant_halving_witness(divisor: i64) -> NumericEdgeWitness {
    build_constant_halving_witness_with_floor(divisor, &Int::one())
}

/// Legacy ungrounded halving helper with explicit floor (supplies the goal
/// itself as sole premise; rejected fail-closed by [`crate::verify_termination_cert`]).
#[must_use]
pub fn build_constant_halving_witness_with_floor(
    divisor: i64,
    lower_bound: &Int,
) -> NumericEdgeWitness {
    let fg = floor_goal_ineq(lower_bound);
    let floor = direct_entailment_witness(vec![VarDomain::Int], vec![fg.clone()], fg);
    let dg = LinearIneq {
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
    let decrease =
        direct_entailment_witness(vec![VarDomain::Int, VarDomain::Int], vec![dg.clone()], dg);
    NumericEdgeWitness::ConstantHalving {
        divisor,
        lower_bound: lower_bound.clone(),
        floor,
        decrease,
    }
}

/// Legacy ungrounded measure-floor helper (supplies the goal itself as sole
/// premise; rejected fail-closed by [`crate::verify_termination_cert`]).
#[must_use]
pub fn build_measure_floor_witness(
    measure: &AffineMeasure,
    param_count: u32,
) -> LinearObligationWitness {
    let goal = build_measure_floor_goal(measure);
    direct_entailment_witness(
        vec![VarDomain::Int; param_count as usize],
        vec![goal.clone()],
        goal,
    )
}

/// Legacy ungrounded measure-decrease helper (supplies the goal itself as sole
/// premise; rejected fail-closed by [`crate::verify_termination_cert`]).
#[must_use]
pub fn build_measure_decrease_witness(
    caller_m: &AffineMeasure,
    caller_params: u32,
    callee_m: &AffineMeasure,
    callee_params: u32,
) -> LinearObligationWitness {
    let goal = build_measure_decrease_goal(caller_m, caller_params, 0, callee_m)
        .unwrap_or_else(|_| LinearIneq::from_pairs(&[], -1));
    let total_vars = (caller_params as usize).saturating_add(callee_params as usize);
    direct_entailment_witness(vec![VarDomain::Int; total_vars], vec![goal.clone()], goal)
}

fn direct_entailment_witness(
    domains: Vec<VarDomain>,
    premises: Vec<LinearIneq>,
    goal: LinearIneq,
) -> LinearObligationWitness {
    let problem = LinearProblem {
        domains,
        premises,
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

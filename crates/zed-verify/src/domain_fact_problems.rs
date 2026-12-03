//! Canonical [`LinearProblem`] builders and exact arbitrary-precision interval
//! arithmetic backing [`super::domain_fact`] binding verification.

use zed_num::Int;
use zed_zir::{PrimOp, ValueId, ZirModule};

use crate::linear::{LinearIneq, LinearProblem, LinearTerm, VarDomain};

use super::domain_fact::sound_int_bounds;

pub(crate) fn derived_arith_bounds(
    module: &ZirModule,
    op: PrimOp,
    inputs: &[ValueId],
) -> Option<(Int, Int)> {
    let (Some(a_lo), Some(a_hi)) = sound_int_bounds(module, *inputs.first()?)? else {
        return None;
    };
    match op {
        PrimOp::Neg => return Some((a_hi.neg(), a_lo.neg())),
        PrimOp::Abs => {
            return Some(if !a_lo.is_negative() {
                (a_lo, a_hi)
            } else if !a_hi.is_positive() {
                (a_hi.neg(), a_lo.neg())
            } else {
                (Int::zero(), a_lo.neg().max(a_hi))
            });
        }
        _ => {}
    }
    let (Some(b_lo), Some(b_hi)) = sound_int_bounds(module, *inputs.get(1)?)? else {
        return None;
    };
    match op {
        PrimOp::Add => Some((a_lo.add(&b_lo), a_hi.add(&b_hi))),
        PrimOp::Sub => Some((a_lo.sub(&b_hi), a_hi.sub(&b_lo))),
        PrimOp::Mul => {
            let c0 = a_lo.mul(&b_lo);
            let c1 = a_lo.mul(&b_hi);
            let c2 = a_hi.mul(&b_lo);
            let c3 = a_hi.mul(&b_hi);
            let lo = c0.clone().min(c1.clone()).min(c2.clone()).min(c3.clone());
            let hi = c0.max(c1).max(c2).max(c3);
            Some((lo, hi))
        }
        PrimOp::Div | PrimOp::Mod => {
            if !b_lo.is_positive() && !b_hi.is_negative() {
                return None;
            }
            if op == PrimOp::Mod {
                let bound = b_lo.abs().max(b_hi.abs()).sub(&Int::one());
                return Some((bound.neg(), bound));
            }
            let max_abs_a = a_lo.abs().max(a_hi.abs());
            let min_abs_b = b_lo.abs().min(b_hi.abs());
            let q_max = max_abs_a.div_floor(&min_abs_b).ok().unwrap_or(Int::zero());
            Some((q_max.neg(), q_max))
        }
        _ => None,
    }
}

fn single_var_ineq(var: u32, coeff: i64, bound: Int) -> LinearIneq {
    LinearIneq {
        terms: vec![LinearTerm {
            var,
            coeff: Int::from(coeff),
        }],
        bound,
    }
}

pub(crate) fn bounds_check_problem(lo: &Int, hi: &Int, len: &Int) -> LinearProblem {
    LinearProblem {
        domains: vec![VarDomain::Int],
        premises: vec![
            single_var_ineq(0, 1, hi.clone()),
            single_var_ineq(0, -1, lo.neg()),
        ],
        goal: Some(single_var_ineq(0, 1, len.sub(&Int::one()))),
    }
}

pub(crate) fn slice_bounds_problem(
    s_lo: &Int,
    s_hi: &Int,
    e_lo: &Int,
    e_hi: &Int,
    len: &Int,
) -> LinearProblem {
    LinearProblem {
        domains: vec![VarDomain::Int, VarDomain::Int],
        premises: vec![
            single_var_ineq(0, 1, s_hi.clone()),
            single_var_ineq(0, -1, s_lo.neg()),
            single_var_ineq(1, 1, e_hi.clone()),
            single_var_ineq(1, -1, e_lo.neg()),
        ],
        goal: Some(single_var_ineq(1, 1, len.clone())),
    }
}

pub(crate) fn overflow_check_problem(
    out_lo: &Int,
    out_hi: &Int,
    check_upper: bool,
) -> LinearProblem {
    let goal = if check_upper {
        single_var_ineq(0, 1, Int::from(i64::MAX))
    } else {
        single_var_ineq(0, -1, Int::from(i64::MIN).neg())
    };
    LinearProblem {
        domains: vec![VarDomain::Int],
        premises: vec![
            single_var_ineq(0, 1, out_hi.clone()),
            single_var_ineq(0, -1, out_lo.neg()),
        ],
        goal: Some(goal),
    }
}

fn cong_terms(modulus: &Int) -> (Vec<LinearTerm>, Vec<LinearTerm>) {
    let pos = vec![
        LinearTerm {
            var: 0,
            coeff: Int::one(),
        },
        LinearTerm {
            var: 1,
            coeff: modulus.neg(),
        },
    ];
    let neg = vec![
        LinearTerm {
            var: 0,
            coeff: Int::from(-1),
        },
        LinearTerm {
            var: 1,
            coeff: modulus.clone(),
        },
    ];
    (pos, neg)
}

pub(crate) fn congruence_mod_problem(rem: &Int, modulus: &Int) -> LinearProblem {
    let (pos, neg) = cong_terms(modulus);
    LinearProblem {
        domains: vec![VarDomain::Int, VarDomain::Int],
        premises: vec![
            LinearIneq {
                terms: pos.clone(),
                bound: rem.clone(),
            },
            LinearIneq {
                terms: neg,
                bound: rem.neg(),
            },
        ],
        goal: Some(LinearIneq {
            terms: pos,
            bound: rem.clone(),
        }),
    }
}

pub(crate) fn congruence_neq_problem(rem: &Int, modulus: &Int, c: &Int) -> LinearProblem {
    let (pos, neg) = cong_terms(modulus);
    LinearProblem {
        domains: vec![VarDomain::Int, VarDomain::Int],
        premises: vec![
            LinearIneq {
                terms: pos,
                bound: rem.clone(),
            },
            LinearIneq {
                terms: neg,
                bound: rem.neg(),
            },
            single_var_ineq(0, 1, c.clone()),
        ],
        goal: Some(single_var_ineq(0, 1, c.sub(&Int::one()))),
    }
}

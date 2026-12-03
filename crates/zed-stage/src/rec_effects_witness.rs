//! Grounded non-tautological 3-opcode Farkas witness synthesis from
//! AST-extracted guards, loop bounds, and call-argument affine models.

use zed_check::{DescentOrigin, SizeRel};
use zed_hash::FastHashMap;
use zed_num::Int;
use zed_verify::termination::{
    build_guarded_halving_witness, build_guarded_linear_decrease_witness,
    build_halving_as_linear_decrease_witness, build_weak_non_increase_witness,
};
use zed_verify::{
    AffineMeasure, FarkasCert, FarkasStep, LinearIneq, LinearObligationWitness, LinearProblem,
    LinearTerm, NumericEdgeWitness, VarDomain,
};

use super::CallSiteFacts;
use crate::rec_effects_ast::LoopVarInfo;

/// Synthesizes a grounded non-tautological [`NumericEdgeWitness`] for one call
/// slot `(src_param -> dst_param)` from AST-extracted guards and call arguments.
pub(crate) fn build_call_numeric_witness(
    facts: &CallSiteFacts,
    src_param: u32,
    dst_param: u32,
    rel: SizeRel,
    origin: DescentOrigin,
    floor_lb: &Int,
) -> Option<NumericEdgeWitness> {
    let guard_lb = facts.param_lbs.get(&src_param)?;
    if guard_lb <= floor_lb {
        return None;
    }
    let dst = dst_param as usize;
    match (rel, origin) {
        (SizeRel::Strict, DescentOrigin::NumericDiff) => {
            let aff = facts.arg_affines.get(dst)?.as_ref()?;
            let [(v, c)] = aff.terms.as_slice() else {
                return None;
            };
            if *v != src_param || c != &Int::one() || !aff.constant.is_negative() {
                return None;
            }
            let step = aff.constant.neg();
            Some(build_guarded_linear_decrease_witness(
                floor_lb, guard_lb, &step,
            ))
        }
        (SizeRel::Strict, DescentOrigin::NumericDiv(d)) if d >= 2 => {
            let (p, div_d) = (*facts.arg_divs.get(dst)?)?;
            if p != src_param || div_d != d || floor_lb < &Int::one() {
                return None;
            }
            Some(build_guarded_halving_witness(d, floor_lb, guard_lb))
        }
        (SizeRel::Weak, DescentOrigin::NumericDiff | DescentOrigin::NumericDiv(_)) => {
            if let Some(Some(aff)) = facts.arg_affines.get(dst)
                && let [(v, c)] = aff.terms.as_slice()
                && *v == src_param
                && c == &Int::one()
                && !aff.constant.is_positive()
            {
                let delta = aff.constant.neg();
                return Some(build_weak_non_increase_witness(floor_lb, guard_lb, &delta));
            }
            if let Some(Some((p, d))) = facts.arg_divs.get(dst)
                && *p == src_param
                && *d >= 2
                && guard_lb >= &Int::one()
            {
                if floor_lb >= &Int::one() {
                    return Some(build_guarded_halving_witness(*d, floor_lb, guard_lb));
                }
                return Some(build_halving_as_linear_decrease_witness(*d, floor_lb));
            }
            None
        }
        _ => None,
    }
}

/// Synthesizes a grounded `(floor_bound, NumericEdgeWitness)` for a numeric
/// `Expr::Loop` variant directly from its extracted `while` guard & update.
pub(crate) fn build_loop_numeric_witness(info: &LoopVarInfo) -> Option<(Int, NumericEdgeWitness)> {
    let guard_lb = info.guard_lb.as_ref()?;
    if let Some(d) = info.halving_divisor {
        if guard_lb >= &Int::from(2) {
            return Some((
                Int::one(),
                build_guarded_halving_witness(d, &Int::one(), guard_lb),
            ));
        }
        if guard_lb >= &Int::one() {
            return Some((
                Int::zero(),
                build_halving_as_linear_decrease_witness(d, &Int::zero()),
            ));
        }
        return None;
    }
    let step = info.linear_step.as_ref()?;
    if !step.is_positive() {
        return None;
    }
    let floor_lb = guard_lb.sub(&Int::one());
    Some((
        floor_lb.clone(),
        build_guarded_linear_decrease_witness(&floor_lb, guard_lb, step),
    ))
}

/// Synthesizes grounded non-tautological `(floor, decrease)` Farkas witnesses
/// for an explicit `@measure(e)` / `@decreases(e)` call site.
pub(crate) fn build_measure_witnesses_for_call(
    facts: &CallSiteFacts,
    caller_m: &AffineMeasure,
    caller_params: u32,
    callee_m: &AffineMeasure,
    callee_params: u32,
) -> Option<(LinearObligationWitness, LinearObligationWitness)> {
    let total_vars = caller_params.checked_add(callee_params)? as usize;
    let floor = derive_measure_floor(facts, caller_m, caller_params)?;
    let decrease = derive_measure_decrease(facts, caller_m, caller_params, callee_m, total_vars)?;
    Some((floor, decrease))
}

fn derive_measure_floor(
    facts: &CallSiteFacts,
    measure: &AffineMeasure,
    param_count: u32,
) -> Option<LinearObligationWitness> {
    let goal = LinearIneq {
        terms: measure
            .terms
            .iter()
            .map(|(v, c)| LinearTerm {
                var: *v,
                coeff: c.neg(),
            })
            .collect(),
        bound: measure.constant.clone(),
    };
    if let Some(g) = facts
        .guards
        .iter()
        .find(|g| g.terms == goal.terms && g.bound < goal.bound)
    {
        return Some(LinearObligationWitness {
            problem: LinearProblem {
                domains: vec![VarDomain::Int; param_count as usize],
                premises: vec![g.clone()],
                goal: Some(goal),
            },
            cert: FarkasCert {
                steps: vec![
                    FarkasStep::Premise(0),
                    FarkasStep::NegatedGoal,
                    FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
                ],
            },
        });
    }
    if measure.terms.is_empty() {
        return None;
    }
    let mut premises = Vec::new();
    let mut weights = Vec::new();
    let mut sum_bound = Int::zero();
    for (var, coeff) in &measure.terms {
        let (target_coeff, weight) = if coeff.is_positive() {
            (Int::from(-1), coeff.clone())
        } else {
            (Int::one(), coeff.neg())
        };
        let best = facts
            .guards
            .iter()
            .filter(
                |g| matches!(g.terms.as_slice(), [t] if t.var == *var && t.coeff == target_coeff),
            )
            .min_by(|a, b| a.bound.cmp(&b.bound))?;
        sum_bound = sum_bound.add(&best.bound.mul(&weight));
        premises.push(best.clone());
        weights.push(weight);
    }
    if sum_bound > goal.bound || (premises.len() == 1 && sum_bound == goal.bound) {
        return None;
    }
    Some(LinearObligationWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int; param_count as usize],
            premises,
            goal: Some(goal),
        },
        cert: build_weighted_combination_cert(&weights),
    })
}

fn measure_decrease_goal(
    caller_m: &AffineMeasure,
    caller_params: u32,
    callee_m: &AffineMeasure,
) -> Option<LinearIneq> {
    let mut terms = Vec::with_capacity(caller_m.terms.len() + callee_m.terms.len());
    for (v, c) in &caller_m.terms {
        terms.push(LinearTerm {
            var: *v,
            coeff: c.neg(),
        });
    }
    for (v, c) in &callee_m.terms {
        let var = caller_params.checked_add(*v)?;
        terms.push(LinearTerm {
            var,
            coeff: c.clone(),
        });
    }
    Some(LinearIneq {
        terms,
        bound: caller_m.constant.sub(&callee_m.constant).sub(&Int::one()),
    })
}

fn derive_measure_decrease(
    facts: &CallSiteFacts,
    caller_m: &AffineMeasure,
    caller_params: u32,
    callee_m: &AffineMeasure,
    total_vars: usize,
) -> Option<LinearObligationWitness> {
    if callee_m.terms.is_empty() {
        return None;
    }
    let goal = measure_decrease_goal(caller_m, caller_params, callee_m)?;
    let mut premises = Vec::new();
    let mut cited_weights: Vec<(u32, Int)> = Vec::new();
    let mut sub_x: FastHashMap<u32, Int> = FastHashMap::default();
    let mut sum_bound = Int::zero();
    for (dst_var, dst_coeff) in &callee_m.terms {
        let arg = facts.arg_affines.get(*dst_var as usize)?.as_ref()?;
        let y_var = caller_params + *dst_var;
        let (hi, lo) = build_arg_eq_pair(y_var, arg);
        let hi_idx = premises.len() as u32;
        premises.push(hi);
        let lo_idx = premises.len() as u32;
        premises.push(lo);
        let (use_idx, weight, sign) = if dst_coeff.is_positive() {
            (hi_idx, dst_coeff.clone(), Int::one())
        } else {
            (lo_idx, dst_coeff.neg(), Int::from(-1))
        };
        cited_weights.push((use_idx, weight));
        for (xv, xc) in &arg.terms {
            let contrib = xc.mul(dst_coeff).neg();
            let next = sub_x
                .get(xv)
                .map_or_else(|| contrib.clone(), |old| old.add(&contrib));
            if next.is_zero() {
                sub_x.remove(xv);
            } else {
                sub_x.insert(*xv, next);
            }
        }
        sum_bound = sum_bound.add(&arg.constant.mul(&sign).mul(&dst_coeff.abs()));
    }
    let expected_x: FastHashMap<u32, Int> = caller_m
        .terms
        .iter()
        .map(|(xv, xc)| (*xv, xc.neg()))
        .collect();
    if sub_x != expected_x || sum_bound > goal.bound {
        return None;
    }
    Some(LinearObligationWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int; total_vars],
            premises,
            goal: Some(goal),
        },
        cert: build_indexed_combination_cert(&cited_weights),
    })
}

fn build_arg_eq_pair(y_var: u32, arg: &AffineMeasure) -> (LinearIneq, LinearIneq) {
    let mut hi_terms: Vec<LinearTerm> = arg
        .terms
        .iter()
        .map(|(v, c)| LinearTerm {
            var: *v,
            coeff: c.neg(),
        })
        .collect();
    hi_terms.push(LinearTerm {
        var: y_var,
        coeff: Int::one(),
    });
    let mut lo_terms: Vec<LinearTerm> = arg
        .terms
        .iter()
        .map(|(v, c)| LinearTerm {
            var: *v,
            coeff: c.clone(),
        })
        .collect();
    lo_terms.push(LinearTerm {
        var: y_var,
        coeff: Int::from(-1),
    });
    (
        LinearIneq {
            terms: hi_terms,
            bound: arg.constant.clone(),
        },
        LinearIneq {
            terms: lo_terms,
            bound: arg.constant.neg(),
        },
    )
}

fn build_weighted_combination_cert(weights: &[Int]) -> FarkasCert {
    let pairs: Vec<(u32, Int)> = weights
        .iter()
        .enumerate()
        .map(|(i, w)| (i as u32, w.clone()))
        .collect();
    build_indexed_combination_cert(&pairs)
}

fn build_indexed_combination_cert(pairs: &[(u32, Int)]) -> FarkasCert {
    let mut steps = Vec::with_capacity(pairs.len() * 2 + 2);
    let (p0, w0) = &pairs[0];
    steps.push(FarkasStep::Premise(*p0));
    let mut cur_row = 0u32;
    let mut cur_w = w0.clone();
    for (p_idx, w) in pairs.iter().skip(1) {
        let pr = steps.len() as u32;
        steps.push(FarkasStep::Premise(*p_idx));
        let comb = steps.len() as u32;
        steps.push(FarkasStep::add_scaled(cur_w, cur_row, w.clone(), pr));
        cur_row = comb;
        cur_w = Int::one();
    }
    let ng = steps.len() as u32;
    steps.push(FarkasStep::NegatedGoal);
    steps.push(FarkasStep::add_scaled(cur_w, cur_row, Int::one(), ng));
    FarkasCert { steps }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_facts(lb: i64) -> CallSiteFacts {
        let mut param_lbs = FastHashMap::default();
        param_lbs.insert(0, Int::from(lb));
        CallSiteFacts {
            guards: vec![LinearIneq::from_pairs(&[(0, -1)], -lb)],
            param_lbs,
            arg_affines: vec![None],
            arg_divs: vec![Some((0, 2))],
        }
    }

    fn aff1(v: u32, c: i64, k: i64) -> AffineMeasure {
        AffineMeasure {
            terms: vec![(v, Int::from(c))],
            constant: Int::from(k),
        }
    }

    #[test]
    fn witness_call_and_loop_fail_closed_paths() {
        let (z, o) = (Int::zero(), Int::one());
        let (s_d, w_d) = (SizeRel::Strict, SizeRel::Weak);
        let (diff, div2, div1) = (
            DescentOrigin::NumericDiff,
            DescentOrigin::NumericDiv(2),
            DescentOrigin::NumericDiv(1),
        );
        let mut f_div = mk_facts(3);
        let mut ok = build_call_numeric_witness(&CallSiteFacts::default(), 0, 0, s_d, diff, &z)
            .is_none()
            & build_call_numeric_witness(&mk_facts(0), 0, 0, s_d, diff, &z).is_none()
            & build_call_numeric_witness(&f_div, 0, 0, s_d, diff, &z).is_none()
            & build_call_numeric_witness(&f_div, 0, 0, s_d, div2, &z).is_none()
            & build_call_numeric_witness(&f_div, 0, 0, s_d, div1, &o).is_none()
            & build_call_numeric_witness(&f_div, 0, 0, s_d, DescentOrigin::NumericDiv(3), &o)
                .is_none()
            & build_call_numeric_witness(&f_div, 0, 0, w_d, div2, &o).is_some()
            & matches!(
                build_call_numeric_witness(&f_div, 0, 0, w_d, div2, &z),
                Some(NumericEdgeWitness::LinearDecrease { .. })
            )
            & build_call_numeric_witness(&f_div, 0, 0, s_d, DescentOrigin::StructuralSubterm, &z)
                .is_none()
            & build_call_numeric_witness(&f_div, 0, 5, s_d, diff, &z).is_none()
            & build_call_numeric_witness(&f_div, 0, 5, s_d, div2, &o).is_none();
        f_div.arg_divs = vec![Some((0, 1))];
        ok &= build_call_numeric_witness(&f_div, 0, 0, w_d, div2, &z).is_none();
        ok &= build_call_numeric_witness(&mk_facts(0), 0, 0, w_d, div2, &Int::from(-1)).is_none();

        let mut f_aff = mk_facts(2);
        f_aff.param_lbs.insert(1, Int::from(3));
        f_aff.arg_divs = vec![None];
        ok &= build_call_numeric_witness(&f_aff, 0, 0, s_d, div2, &o).is_none();
        let two_t = AffineMeasure {
            terms: vec![(0, o.clone()), (1, o.clone())],
            constant: Int::from(-1),
        };
        for a in [two_t, aff1(0, 1, 1), aff1(0, 2, -1), aff1(1, 1, -1)] {
            f_aff.arg_affines = vec![Some(a)];
            ok &= build_call_numeric_witness(&f_aff, 0, 0, s_d, diff, &z).is_none();
            ok &= build_call_numeric_witness(&f_aff, 0, 0, w_d, diff, &z).is_none();
        }
        f_aff.arg_affines = vec![None];
        f_aff.arg_divs = vec![Some((0, 2))];
        ok &= build_call_numeric_witness(&f_aff, 1, 0, s_d, div2, &o).is_none();
        ok &= build_call_numeric_witness(&f_aff, 1, 0, w_d, div2, &o).is_none();

        let mk_lv = |g, s, d| LoopVarInfo {
            guard_lb: g,
            linear_step: s,
            halving_divisor: d,
        };
        ok &= build_loop_numeric_witness(&LoopVarInfo::default()).is_none()
            & build_loop_numeric_witness(&mk_lv(Some(o.clone()), None, None)).is_none()
            & build_loop_numeric_witness(&mk_lv(Some(Int::from(2)), None, Some(2))).is_some()
            & build_loop_numeric_witness(&mk_lv(Some(z.clone()), None, Some(2))).is_none()
            & build_loop_numeric_witness(&mk_lv(Some(o), Some(z), None)).is_none();
        assert!(ok);
    }

    #[test]
    fn witness_measure_fail_closed_paths() {
        let f_div = mk_facts(3);
        let empty_m = AffineMeasure {
            terms: Vec::new(),
            constant: Int::zero(),
        };
        let (m_x, m_y5) = (aff1(0, 1, 0), aff1(5, 1, 0));
        let mut f_inc = mk_facts(2);
        f_inc.arg_affines = vec![Some(aff1(0, 1, 1))];
        let mut f_cancel = CallSiteFacts {
            guards: vec![
                LinearIneq::from_pairs(&[(0, -1)], -2),
                LinearIneq::from_pairs(&[(1, -1)], -1),
            ],
            param_lbs: FastHashMap::default(),
            arg_affines: vec![Some(aff1(0, 1, -1)), Some(aff1(0, -1, 0))],
            arg_divs: vec![None, None],
        };
        let m_xy = AffineMeasure {
            terms: vec![(0, Int::one()), (1, Int::one())],
            constant: Int::zero(),
        };
        let mut ok = build_measure_witnesses_for_call(&f_div, &empty_m, 1, &empty_m, 1).is_none()
            & build_measure_witnesses_for_call(&f_div, &m_x, 1, &empty_m, 1).is_none()
            & build_measure_witnesses_for_call(&f_div, &m_x, u32::MAX, &m_x, 1).is_none()
            & measure_decrease_goal(&m_x, u32::MAX, &m_y5).is_none()
            & derive_measure_decrease(&f_div, &m_x, u32::MAX - 2, &m_y5, 1).is_none()
            & build_measure_witnesses_for_call(&f_div, &m_x, 1, &m_y5, 6).is_none()
            & build_measure_witnesses_for_call(&CallSiteFacts::default(), &m_x, 1, &m_x, 1)
                .is_none()
            & build_measure_witnesses_for_call(&mk_facts(0), &m_x, 1, &m_x, 1).is_none()
            & build_measure_witnesses_for_call(&mk_facts(2), &m_x, 1, &m_x, 1).is_none()
            & build_measure_witnesses_for_call(&f_inc, &m_x, 1, &m_x, 1).is_none()
            & build_measure_witnesses_for_call(&f_cancel, &m_xy, 2, &m_xy, 2).is_none();
        f_cancel.guards = vec![LinearIneq::from_pairs(&[(0, -1)], 1)];
        ok &= build_measure_witnesses_for_call(&f_cancel, &m_x, 1, &m_x, 1).is_none();
        assert!(ok);
    }
}

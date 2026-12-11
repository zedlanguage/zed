//! Greatest-fixpoint inductive `EdgeFact` bound preservation across SCCs.

#[path = "termination_zir_bounds_ext.rs"]
mod ext;

pub(crate) use self::ext::{
    ParamBoundReq, collect_member_required_bounds, find_uncertified_bound_violations,
    verify_member_ext_callees,
};

use zed_hash::FastHashMap;
use zed_num::Int;
use zed_zir::{ValueId, ZirModule};

use crate::linear::{LinearIneq, LinearTerm};
use crate::termination_zir_arith::domain_int_bounds;
use crate::termination_zir_ineq::FlatArg;
use crate::termination_zir_walk::{ReturnVal, ZirCallSite, ZirMemberFacts};

/// Surviving inductive parameter/return bounds for one SCC.
pub(crate) struct ResolvedSccBounds {
    pub(crate) cand_lo: FastHashMap<(u32, u32), Int>,
    pub(crate) cand_hi: FastHashMap<(u32, u32), Int>,
    pub(crate) cand_ret_lo: FastHashMap<u32, Int>,
}

/// Extracts candidate `(lo, hi)` bounds from a value's `EdgeFact` across
/// intervals, singleton congruences, and finite sets.
pub(crate) fn extract_edge_fact_interval(
    module: &ZirModule,
    vid: ValueId,
) -> (Option<Int>, Option<Int>) {
    let Some(dom) = module.edge_fact(vid).and_then(|ef| ef.domain.as_ref()) else {
        return (None, None);
    };
    domain_int_bounds(dom)
}

/// Runs a greatest-fixpoint inductive preservation check over all candidate
/// `EdgeFact` parameter/return bounds across the SCC, materializes verified
/// guards on every intra-SCC call site, and flags `@preallocated` arithmetic
/// whose relied-on parameter bounds failed inductive preservation.
pub(crate) fn resolve_inductive_bounds(facts: &mut [ZirMemberFacts]) -> ResolvedSccBounds {
    let mut cand_lo: FastHashMap<(u32, u32), Int> = FastHashMap::default();
    let mut cand_hi: FastHashMap<(u32, u32), Int> = FastHashMap::default();
    let mut cand_ret_lo: FastHashMap<u32, Int> = FastHashMap::default();
    let mut total_calls = 0usize;
    for (u, f) in facts.iter().enumerate() {
        let u32_u = u as u32;
        total_calls += f.intra_calls.len();
        for (&p, lo) in &f.param_cand_lo {
            cand_lo.insert((u32_u, p), lo.clone());
        }
        for (&p, hi) in &f.param_cand_hi {
            cand_hi.insert((u32_u, p), hi.clone());
        }
        if let Some(rlo) = &f.ret_cand_lo {
            cand_ret_lo.insert(u32_u, rlo.clone());
        }
    }

    if total_calls > 0 {
        run_inductive_gfp(facts, &mut cand_lo, &mut cand_hi, &mut cand_ret_lo);
    }

    for (u, f) in facts.iter_mut().enumerate() {
        let u32_u = u as u32;
        for &dep_p in &f.i64_arith_param_deps {
            if !cand_lo.contains_key(&(u32_u, dep_p)) || !cand_hi.contains_key(&(u32_u, dep_p)) {
                f.has_bigint_arith_alloc = true;
            }
        }
        for site in &mut f.intra_calls {
            materialize_site_guards(u32_u, site, &cand_lo, &cand_hi);
        }
    }
    ResolvedSccBounds {
        cand_lo,
        cand_hi,
        cand_ret_lo,
    }
}

fn run_inductive_gfp(
    facts: &[ZirMemberFacts],
    cand_lo: &mut FastHashMap<(u32, u32), Int>,
    cand_hi: &mut FastHashMap<(u32, u32), Int>,
    cand_ret_lo: &mut FastHashMap<u32, Int>,
) {
    let mut changed = true;
    while changed {
        changed = false;
        let lo_keys: Vec<(u32, u32)> = cand_lo.keys().copied().collect();
        for key in lo_keys {
            if let Some(req_lo) = cand_lo.get(&key)
                && !all_calls_preserve_lo(facts, key, req_lo, cand_lo, cand_hi, cand_ret_lo)
            {
                cand_lo.remove(&key);
                changed = true;
            }
        }
        let hi_keys: Vec<(u32, u32)> = cand_hi.keys().copied().collect();
        for key in hi_keys {
            if let Some(req_hi) = cand_hi.get(&key)
                && !all_calls_preserve_hi(facts, key, req_hi, cand_lo, cand_hi)
            {
                cand_hi.remove(&key);
                changed = true;
            }
        }
        let ret_keys: Vec<u32> = cand_ret_lo.keys().copied().collect();
        for u in ret_keys {
            if let Some(req_lo) = cand_ret_lo.get(&u)
                && !all_returns_preserve_lo(
                    u,
                    &facts[u as usize],
                    req_lo,
                    cand_lo,
                    cand_hi,
                    cand_ret_lo,
                )
            {
                cand_ret_lo.remove(&u);
                changed = true;
            }
        }
    }
}

fn all_calls_preserve_lo(
    facts: &[ZirMemberFacts],
    target: (u32, u32),
    req_lo: &Int,
    cand_lo: &FastHashMap<(u32, u32), Int>,
    cand_hi: &FastHashMap<(u32, u32), Int>,
    cand_ret_lo: &FastHashMap<u32, Int>,
) -> bool {
    let (callee, dst_p) = target;
    for (u, f) in facts.iter().enumerate() {
        for site in &f.intra_calls {
            if site.callee != callee {
                continue;
            }
            let (lbs, ubs) = caller_param_bounds(
                u as u32,
                &site.explicit_guards,
                &site.raw_neq_guards,
                cand_lo,
                cand_hi,
            );
            let Some(Some(arg)) = site.args.get(dst_p as usize) else {
                return false;
            };
            let Some(arg_lo) = eval_arg_lb(arg, &lbs, &ubs, cand_ret_lo) else {
                return false;
            };
            if arg_lo < *req_lo {
                return false;
            }
        }
    }
    true
}

fn all_calls_preserve_hi(
    facts: &[ZirMemberFacts],
    target: (u32, u32),
    req_hi: &Int,
    cand_lo: &FastHashMap<(u32, u32), Int>,
    cand_hi: &FastHashMap<(u32, u32), Int>,
) -> bool {
    let (callee, dst_p) = target;
    for (u, f) in facts.iter().enumerate() {
        for site in &f.intra_calls {
            if site.callee != callee {
                continue;
            }
            let (lbs, ubs) = caller_param_bounds(
                u as u32,
                &site.explicit_guards,
                &site.raw_neq_guards,
                cand_lo,
                cand_hi,
            );
            let Some(Some(arg)) = site.args.get(dst_p as usize) else {
                return false;
            };
            let Some(arg_hi) = eval_arg_ub(arg, &lbs, &ubs) else {
                return false;
            };
            if arg_hi > *req_hi {
                return false;
            }
        }
    }
    true
}

fn all_returns_preserve_lo(
    u: u32,
    f: &ZirMemberFacts,
    req_lo: &Int,
    cand_lo: &FastHashMap<(u32, u32), Int>,
    cand_hi: &FastHashMap<(u32, u32), Int>,
    cand_ret_lo: &FastHashMap<u32, Int>,
) -> bool {
    if f.return_vals.is_empty() {
        return false;
    }
    for rv in &f.return_vals {
        match rv {
            ReturnVal::Unknown => return false,
            ReturnVal::IntraCall(callee) => {
                if !cand_ret_lo.get(callee).is_some_and(|lo| lo >= req_lo) {
                    return false;
                }
            }
            ReturnVal::Expr {
                arg,
                explicit_guards,
                raw_neq_guards,
            } => {
                let (lbs, ubs) =
                    caller_param_bounds(u, explicit_guards, raw_neq_guards, cand_lo, cand_hi);
                let Some(val_lo) = eval_arg_lb(arg, &lbs, &ubs, cand_ret_lo) else {
                    return false;
                };
                if val_lo < *req_lo {
                    return false;
                }
            }
        }
    }
    true
}

pub(super) fn caller_param_bounds(
    u: u32,
    explicit_guards: &[LinearIneq],
    raw_neq_guards: &[(u32, Int)],
    cand_lo: &FastHashMap<(u32, u32), Int>,
    cand_hi: &FastHashMap<(u32, u32), Int>,
) -> (FastHashMap<u32, Int>, FastHashMap<u32, Int>) {
    let mut lbs: FastHashMap<u32, Int> = FastHashMap::default();
    let mut ubs: FastHashMap<u32, Int> = FastHashMap::default();
    for (&(m, p), lo) in cand_lo {
        if m == u {
            lbs.insert(p, lo.clone());
        }
    }
    for (&(m, p), hi) in cand_hi {
        if m == u {
            ubs.insert(p, hi.clone());
        }
    }
    for g in explicit_guards {
        if let [t] = g.terms.as_slice() {
            if t.coeff == Int::from(-1) {
                tighten_lb(&mut lbs, t.var, g.bound.neg());
            } else if t.coeff == Int::one() {
                tighten_ub(&mut ubs, t.var, g.bound.clone());
            }
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for (var, target) in raw_neq_guards {
            if lbs.get(var) == Some(target) {
                tighten_lb(&mut lbs, *var, target.add(&Int::one()));
                changed = true;
            }
            if ubs.get(var) == Some(target) {
                tighten_ub(&mut ubs, *var, target.sub(&Int::one()));
                changed = true;
            }
        }
    }
    (lbs, ubs)
}

fn tighten_lb(lbs: &mut FastHashMap<u32, Int>, var: u32, cand: Int) {
    lbs.entry(var)
        .and_modify(|cur| {
            if cand > *cur {
                *cur = cand.clone();
            }
        })
        .or_insert(cand);
}

fn tighten_ub(ubs: &mut FastHashMap<u32, Int>, var: u32, cand: Int) {
    ubs.entry(var)
        .and_modify(|cur| {
            if cand < *cur {
                *cur = cand.clone();
            }
        })
        .or_insert(cand);
}

pub(super) fn eval_arg_lb(
    arg: &FlatArg,
    lbs: &FastHashMap<u32, Int>,
    ubs: &FastHashMap<u32, Int>,
    cand_ret_lo: &FastHashMap<u32, Int>,
) -> Option<Int> {
    match arg {
        FlatArg::Param(p) => lbs.get(p).cloned(),
        FlatArg::CallResult(callee) => cand_ret_lo.get(callee).cloned(),
        FlatArg::DivParam { param, divisor } if *divisor >= 2 => {
            let lb = lbs.get(param)?;
            (*lb >= Int::zero())
                .then(|| lb.div_euclid(&Int::from(*divisor)).ok())
                .flatten()
        }
        FlatArg::Affine(map, c) => {
            let mut sum = c.clone();
            for (var, coeff) in map {
                let bound = if *coeff > Int::zero() {
                    lbs.get(var)?
                } else {
                    ubs.get(var)?
                };
                sum = sum.add(&coeff.mul(bound));
            }
            Some(sum)
        }
        _ => None,
    }
}

pub(super) fn eval_arg_ub(
    arg: &FlatArg,
    lbs: &FastHashMap<u32, Int>,
    ubs: &FastHashMap<u32, Int>,
) -> Option<Int> {
    match arg {
        FlatArg::Param(p) => ubs.get(p).cloned(),
        FlatArg::DivParam { param, divisor } if *divisor >= 2 => {
            let ub = ubs.get(param)?;
            (*ub >= Int::zero())
                .then(|| ub.div_euclid(&Int::from(*divisor)).ok())
                .flatten()
        }
        FlatArg::Affine(map, c) => {
            let mut sum = c.clone();
            for (var, coeff) in map {
                let bound = if *coeff > Int::zero() {
                    ubs.get(var)?
                } else {
                    lbs.get(var)?
                };
                sum = sum.add(&coeff.mul(bound));
            }
            Some(sum)
        }
        _ => None,
    }
}

fn materialize_site_guards(
    u: u32,
    site: &mut ZirCallSite,
    cand_lo: &FastHashMap<(u32, u32), Int>,
    cand_hi: &FastHashMap<(u32, u32), Int>,
) {
    let mut guards = site.explicit_guards.clone();
    let (lbs, ubs) = caller_param_bounds(
        u,
        &site.explicit_guards,
        &site.raw_neq_guards,
        cand_lo,
        cand_hi,
    );
    for (&(m, p), lo) in cand_lo {
        if m == u {
            guards.push(LinearIneq {
                terms: vec![LinearTerm {
                    var: p,
                    coeff: Int::from(-1),
                }],
                bound: lo.neg(),
            });
        }
    }
    for (&(m, p), hi) in cand_hi {
        if m == u {
            guards.push(LinearIneq {
                terms: vec![LinearTerm {
                    var: p,
                    coeff: Int::one(),
                }],
                bound: hi.clone(),
            });
        }
    }
    for (var, target) in &site.raw_neq_guards {
        let lb = target.add(&Int::one());
        if cand_lo.get(&(u, *var)) == Some(target) && lbs.get(var).is_some_and(|cur| *cur >= lb) {
            guards.push(LinearIneq {
                terms: vec![LinearTerm {
                    var: *var,
                    coeff: Int::from(-1),
                }],
                bound: lb.neg(),
            });
        }
        let ub = target.sub(&Int::one());
        if cand_hi.get(&(u, *var)) == Some(target) && ubs.get(var).is_some_and(|cur| *cur <= ub) {
            guards.push(LinearIneq {
                terms: vec![LinearTerm {
                    var: *var,
                    coeff: Int::one(),
                }],
                bound: ub,
            });
        }
    }
    site.guards = guards;
}

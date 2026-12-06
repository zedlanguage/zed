//! Deterministic `O(log |v|)` integer halving shrinker, `O(n log n)` collection
//! halving shrinker, and domain-constrained assignment shrinking (`design/04-06 §3`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_num::Int;

use crate::discharge::expr_util::eval_implication;
use crate::discharge::types::{BinderDomain, ObligationBinder};
use crate::proof_kernel::{ProofExpr, ProofVal};

/// Deterministic `O(log |v|)` integer halving shrinker toward `0`.
///
/// `still_fails` returns `true` iff the candidate integer still falsifies the
/// obligation. Never uses linear decrement.
pub fn shrink_int_halving(initial: &Int, mut still_fails: impl FnMut(&Int) -> bool) -> (Int, u32) {
    shrink_int_toward(initial, &Int::zero(), &mut still_fails)
}

/// Deterministic `O(log |initial - target|)` integer halving shrinker toward `target`.
pub(super) fn shrink_int_toward(
    initial: &Int,
    target: &Int,
    still_fails: &mut dyn FnMut(&Int) -> bool,
) -> (Int, u32) {
    let mut best = initial.clone();
    let mut steps = 0u32;
    if best == *target {
        return (best, 0);
    }
    steps += 1;
    if still_fails(target) {
        return (target.clone(), steps);
    }
    let two = Int::from(2);
    let mut lo = target.clone();
    loop {
        let diff = best.sub(&lo);
        if diff.abs() <= Int::one() {
            break;
        }
        let Ok(half) = diff.div_euclid(&two) else {
            break;
        };
        let mid = lo.add(&half);
        if mid == lo || mid == best {
            break;
        }
        steps += 1;
        if still_fails(&mid) {
            best = mid;
        } else {
            lo = mid;
        }
    }
    (best, steps)
}

/// Deterministic `O(n log n)` collection halving shrinker (`design/04-06 §3` Rung 7).
///
/// Drops second half, then first half, then middle-half and quarters — NEVER
/// quadratic single-element deletion.
pub fn shrink_collection_halving<T: Clone>(
    initial: &[T],
    mut still_fails: impl FnMut(&[T]) -> bool,
) -> (Vec<T>, u32) {
    shrink_collection_halving_dyn(initial, &mut still_fails)
}

fn shrink_collection_halving_dyn<T: Clone>(
    initial: &[T],
    still_fails: &mut dyn FnMut(&[T]) -> bool,
) -> (Vec<T>, u32) {
    let mut cur = initial.to_vec();
    let mut steps = 0u32;
    if cur.is_empty() {
        return (cur, 0);
    }
    steps += 1;
    if still_fails(&[]) {
        return (Vec::new(), steps);
    }

    while cur.len() > 1 {
        let mid = cur.len() / 2;
        steps += 1;
        if still_fails(&cur[..mid]) {
            cur.truncate(mid);
            continue;
        }
        steps += 1;
        if still_fails(&cur[mid..]) {
            cur = cur[mid..].to_vec();
            continue;
        }
        if cur.len() >= 4 {
            let mut shrunk = false;
            let q = cur.len() / 4;
            let ranges = [
                (q, 3 * q),
                (0, q),
                (q, 2 * q),
                (2 * q, 3 * q),
                (3 * q, cur.len()),
            ];
            for (lo, hi) in ranges {
                let mut cand = Vec::with_capacity(cur.len() - (hi - lo));
                cand.extend_from_slice(&cur[..lo]);
                cand.extend_from_slice(&cur[hi..]);
                steps += 1;
                if still_fails(&cand) {
                    cur = cand;
                    shrunk = true;
                    break;
                }
            }
            if shrunk {
                continue;
            }
        } else if cur.len() == 3 {
            let pairs = [
                vec![cur[0].clone(), cur[1].clone()],
                vec![cur[0].clone(), cur[2].clone()],
                vec![cur[1].clone(), cur[2].clone()],
            ];
            let mut shrunk = false;
            for cand in pairs {
                steps += 1;
                if still_fails(&cand) {
                    cur = cand;
                    shrunk = true;
                    break;
                }
            }
            if shrunk {
                continue;
            }
        }
        break;
    }
    (cur, steps)
}

/// Shrinks a counterexample assignment strictly within each binder's declared [`BinderDomain`].
pub(super) fn shrink_assignment(
    binders: &[ObligationBinder],
    initial: &[(SymId, ProofVal)],
    premises: &[ProofExpr],
    goal: &ProofExpr,
) -> (Vec<(SymId, ProofVal)>, u32) {
    let mut current = initial.to_vec();
    let mut total_steps = 0u32;
    for i in 0..current.len() {
        let Some(binder) = binders.get(i) else {
            break;
        };
        let (shrunk, s) = shrink_single_slot(i, &binder.domain, &current, premises, goal);
        current[i].1 = shrunk;
        total_steps += s;
    }
    (current, total_steps)
}

fn eval_with_override(
    current: &[(SymId, ProofVal)],
    slot: usize,
    cand: ProofVal,
    premises: &[ProofExpr],
    goal: &ProofExpr,
) -> bool {
    let mut env = FastHashMap::default();
    for (j, (k, v)) in current.iter().enumerate() {
        if j == slot {
            env.insert(*k, cand.clone());
        } else {
            env.insert(*k, v.clone());
        }
    }
    matches!(eval_implication(premises, goal, &env), Ok(false))
}

fn shrink_single_slot(
    slot: usize,
    dom: &BinderDomain,
    current: &[(SymId, ProofVal)],
    premises: &[ProofExpr],
    goal: &ProofExpr,
) -> (ProofVal, u32) {
    let cur_val = &current[slot].1;
    match (dom, cur_val) {
        (BinderDomain::Int, ProofVal::Int(n)) => {
            let (shrunk, s) = shrink_int_halving(n, |cand| {
                eval_with_override(current, slot, ProofVal::Int(cand.clone()), premises, goal)
            });
            (ProofVal::Int(shrunk), s)
        }
        (BinderDomain::IntRange { lo, hi }, ProofVal::Int(n)) => {
            let zero = Int::zero();
            let target = if zero < *lo {
                lo.clone()
            } else if zero > *hi {
                hi.clone()
            } else {
                zero
            };
            let (shrunk, s) = shrink_int_toward(n, &target, &mut |cand| {
                cand >= lo
                    && cand <= hi
                    && eval_with_override(
                        current,
                        slot,
                        ProofVal::Int(cand.clone()),
                        premises,
                        goal,
                    )
            });
            (ProofVal::Int(shrunk), s)
        }
        (BinderDomain::FiniteVals(vals), v) => {
            let mut steps = 0u32;
            for cand in vals {
                if cand == v {
                    break;
                }
                steps += 1;
                if eval_with_override(current, slot, cand.clone(), premises, goal) {
                    return (cand.clone(), steps);
                }
            }
            (v.clone(), steps)
        }
        (BinderDomain::Tuple(elem_doms), ProofVal::Tuple(elems))
            if elem_doms.len() == elems.len() =>
        {
            shrink_tuple_in_domain(slot, elem_doms, elems, current, premises, goal)
        }
        (_, other) => (other.clone(), 0),
    }
}

fn shrink_tuple_in_domain(
    slot: usize,
    elem_doms: &[BinderDomain],
    elems: &[ProofVal],
    current: &[(SymId, ProofVal)],
    premises: &[ProofExpr],
    goal: &ProofExpr,
) -> (ProofVal, u32) {
    let mut best = elems.to_vec();
    let mut steps = 0u32;
    for k in 0..best.len() {
        let target = match (&elem_doms[k], &best[k]) {
            (BinderDomain::Int, ProofVal::Int(_)) => Some((Int::zero(), None)),
            (BinderDomain::IntRange { lo, hi }, ProofVal::Int(_)) => {
                let z = Int::zero();
                let t = if z < *lo {
                    lo.clone()
                } else if z > *hi {
                    hi.clone()
                } else {
                    z
                };
                Some((t, Some((lo, hi))))
            }
            _ => None,
        };
        if let (Some((t, bounds)), ProofVal::Int(cur_n)) = (target, &best[k]) {
            let start_n = cur_n.clone();
            let (shrunk, s) = shrink_int_toward(&start_n, &t, &mut |cand| {
                if let Some((lo, hi)) = bounds
                    && (cand < lo || cand > hi)
                {
                    return false;
                }
                let mut tuple_cand = best.clone();
                tuple_cand[k] = ProofVal::Int(cand.clone());
                eval_with_override(current, slot, ProofVal::Tuple(tuple_cand), premises, goal)
            });
            best[k] = ProofVal::Int(shrunk);
            steps += s;
        }
    }
    (ProofVal::Tuple(best), steps)
}

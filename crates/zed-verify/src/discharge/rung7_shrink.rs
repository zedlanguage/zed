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
    if let (BinderDomain::Tuple(elem_doms), ProofVal::Tuple(elems)) = (dom, cur_val)
        && elem_doms.len() == elems.len()
    {
        return shrink_tuple_in_domain(slot, elem_doms, elems, current, premises, goal);
    }
    shrink_val_with_test(dom, cur_val, &mut |cand| {
        eval_with_override(current, slot, cand, premises, goal)
    })
}

fn shrink_val_with_test(
    dom: &BinderDomain,
    cur: &ProofVal,
    still_fails: &mut dyn FnMut(ProofVal) -> bool,
) -> (ProofVal, u32) {
    match (dom, cur) {
        (BinderDomain::Int, ProofVal::Int(n)) => {
            let (shrunk, s) = shrink_int_toward(n, &Int::zero(), &mut |c| {
                still_fails(ProofVal::Int(c.clone()))
            });
            (ProofVal::Int(shrunk), s)
        }
        (BinderDomain::IntRange { lo, hi }, ProofVal::Int(n)) => {
            let z = Int::zero();
            let target = if z < *lo {
                lo.clone()
            } else if z > *hi {
                hi.clone()
            } else {
                z
            };
            let (shrunk, s) = shrink_int_toward(n, &target, &mut |c| {
                c >= lo && c <= hi && still_fails(ProofVal::Int(c.clone()))
            });
            (ProofVal::Int(shrunk), s)
        }
        (BinderDomain::Bool, ProofVal::Bool(true)) => {
            if still_fails(ProofVal::Bool(false)) {
                (ProofVal::Bool(false), 1)
            } else {
                (ProofVal::Bool(true), 1)
            }
        }
        (BinderDomain::FiniteAtoms(atoms), ProofVal::Atom(cur_atom)) => {
            let mut steps = 0u32;
            for &cand in atoms {
                if cand == *cur_atom {
                    break;
                }
                steps += 1;
                if still_fails(ProofVal::Atom(cand)) {
                    return (ProofVal::Atom(cand), steps);
                }
            }
            (ProofVal::Atom(*cur_atom), steps)
        }
        (BinderDomain::FiniteVals(vals), v) => {
            let mut steps = 0u32;
            for cand in vals {
                if cand == v {
                    break;
                }
                steps += 1;
                if still_fails(cand.clone()) {
                    return (cand.clone(), steps);
                }
            }
            (v.clone(), steps)
        }
        (_, other) => (other.clone(), 0),
    }
}

fn replace_tuple_path(root: &ProofVal, path: &[usize], replacement: ProofVal) -> ProofVal {
    let mut frames: Vec<(Vec<ProofVal>, usize)> = Vec::with_capacity(path.len());
    let mut cur = root;
    for &idx in path {
        if let ProofVal::Tuple(elems) = cur {
            frames.push((elems.clone(), idx));
            cur = &elems[idx];
        } else {
            return replacement;
        }
    }
    let mut acc = replacement;
    while let Some((mut elems, idx)) = frames.pop() {
        elems[idx] = acc;
        acc = ProofVal::Tuple(elems);
    }
    acc
}

fn shrink_tuple_in_domain(
    slot: usize,
    elem_doms: &[BinderDomain],
    elems: &[ProofVal],
    current: &[(SymId, ProofVal)],
    premises: &[ProofExpr],
    goal: &ProofExpr,
) -> (ProofVal, u32) {
    let mut root = ProofVal::Tuple(elems.to_vec());
    let mut steps = 0u32;
    let mut paths: Vec<(Vec<usize>, &BinderDomain)> = Vec::new();
    let mut work: Vec<(Vec<usize>, &BinderDomain, &ProofVal)> = Vec::new();
    for k in (0..elems.len()).rev() {
        work.push((vec![k], &elem_doms[k], &elems[k]));
    }
    while let Some((path, dom, val)) = work.pop() {
        if let (BinderDomain::Tuple(sub_doms), ProofVal::Tuple(sub_vals)) = (dom, val)
            && sub_doms.len() == sub_vals.len()
        {
            for k in (0..sub_vals.len()).rev() {
                let mut child_path = path.clone();
                child_path.push(k);
                work.push((child_path, &sub_doms[k], &sub_vals[k]));
            }
        } else {
            paths.push((path, dom));
        }
    }
    for (path, dom) in paths {
        let mut leaf = &root;
        for &idx in &path {
            if let ProofVal::Tuple(xs) = leaf {
                leaf = &xs[idx];
            }
        }
        let cur_leaf = leaf.clone();
        let snapshot = root.clone();
        let (shrunk, s) = shrink_val_with_test(dom, &cur_leaf, &mut |cand| {
            let next_root = replace_tuple_path(&snapshot, &path, cand);
            eval_with_override(current, slot, next_root, premises, goal)
        });
        root = replace_tuple_path(&root, &path, shrunk);
        steps += s;
    }
    (root, steps)
}

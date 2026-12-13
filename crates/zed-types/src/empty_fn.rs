//! Iterative semantic emptiness scheduling for `Fn` clauses (`O(N + M)` shared-
//! negative arity/parameter indexing for flat unions + handoff to
//! `empty_fn_multi` for overloaded positive arrow intersections).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::empty::EmptyGoal;
pub(crate) use crate::empty_fn_multi::{FnWorkState, step_fn_work};
use crate::empty_tuple::{CoordSpec, NegBox, TupleWorkState};
use crate::error::TypeRefusal;

/// Iterative state machine checking `(⋃ pos_arrows) \ (⋃ neg_arrows) == ∅`
/// in `O(N + M)` space (storing `neg_by_arity` and `neg_by_params` ONCE instead
/// of cloning negatives per positive arrow).
#[derive(Clone, Debug)]
pub(crate) struct FnDisjState {
    pos_arrows: Vec<TypeId>,
    neg_by_arity: FastHashMap<usize, Vec<TypeId>>,
    neg_by_params: FastHashMap<Box<[TypeId]>, Vec<TypeId>>,
    pos_idx: usize,
    phase: FnDisjPhase,
}

#[derive(Clone, Debug)]
enum FnDisjPhase {
    StartPos,
    AwaitFastRet { fast_idx: usize },
    AwaitSelfEmpty,
    AwaitFallbackNeg { neg_idx: usize },
}

/// Schedules emptiness checks for a `Fn` clause (`O(N + M)` on flat unions).
pub(crate) fn schedule_fn_clause(
    arena: &TypeArena,
    pos_conj: &[TypeId],
    pos_disj: &[TypeId],
    neg: &[TypeId],
    out: &mut Vec<EmptyGoal>,
) -> bool {
    if pos_conj.is_empty() && pos_disj.is_empty() {
        return false;
    }
    let mut neg_set = FastHashSet::default();
    let mut neg_by_arity: FastHashMap<usize, Vec<TypeId>> = FastHashMap::default();
    let mut neg_by_params: FastHashMap<Box<[TypeId]>, Vec<TypeId>> = FastHashMap::default();
    for &n in neg {
        neg_set.insert(n);
        if let Some(TypeNode::Fn { params, ret }) = arena.get(n) {
            neg_by_arity.entry(params.len()).or_default().push(n);
            neg_by_params.entry(params.clone()).or_default().push(*ret);
        }
    }
    if !pos_conj.is_empty() {
        return schedule_fn_conj(arena, pos_conj, &neg_by_arity, out);
    }
    let remaining: Vec<TypeId> = pos_disj
        .iter()
        .copied()
        .filter(|p| !neg_set.contains(p) && matches!(arena.get(*p), Some(TypeNode::Fn { .. })))
        .collect();
    if !remaining.is_empty() {
        out.push(EmptyGoal::FnDisj(Box::new(FnDisjState {
            pos_arrows: remaining,
            neg_by_arity,
            neg_by_params,
            pos_idx: 0,
            phase: FnDisjPhase::StartPos,
        })));
    }
    true
}

/// Executes one non-recursive step of [`FnDisjState`].
pub(crate) fn step_fn_disj(
    arena: &TypeArena,
    mut state: FnDisjState,
    stack: &mut Vec<EmptyGoal>,
    vals: &mut Vec<bool>,
) -> Result<(), TypeRefusal> {
    let phase = std::mem::replace(&mut state.phase, FnDisjPhase::StartPos);
    match phase {
        FnDisjPhase::StartPos => step_disj_start(arena, state, stack, vals),
        FnDisjPhase::AwaitFastRet { fast_idx } => {
            if crate::empty::pop_answer(vals)? {
                state.pos_idx += 1;
                return step_disj_start(arena, state, stack, vals);
            }
            step_disj_try_fast(arena, state, fast_idx + 1, stack)
        }
        FnDisjPhase::AwaitSelfEmpty => {
            if crate::empty::pop_answer(vals)? {
                state.pos_idx += 1;
                return step_disj_start(arena, state, stack, vals);
            }
            step_disj_try_fallback(arena, state, 0, stack, vals)
        }
        FnDisjPhase::AwaitFallbackNeg { neg_idx } => {
            if crate::empty::pop_answer(vals)? {
                state.pos_idx += 1;
                return step_disj_start(arena, state, stack, vals);
            }
            step_disj_try_fallback(arena, state, neg_idx + 1, stack, vals)
        }
    }
}

fn step_disj_start(
    arena: &TypeArena,
    state: FnDisjState,
    stack: &mut Vec<EmptyGoal>,
    vals: &mut Vec<bool>,
) -> Result<(), TypeRefusal> {
    if state.pos_idx < state.pos_arrows.len() {
        return step_disj_try_fast(arena, state, 0, stack);
    }
    vals.push(true);
    Ok(())
}

fn positive_arrow<'a>(
    arena: &'a TypeArena,
    state: &FnDisjState,
) -> Result<(&'a [TypeId], TypeId), TypeRefusal> {
    match state
        .pos_arrows
        .get(state.pos_idx)
        .and_then(|&id| arena.get(id))
    {
        Some(TypeNode::Fn { params, ret }) => Ok((params, *ret)),
        _ => Err(TypeRefusal::compound_dnf_cross_product(
            "invalid positive arrow",
        )),
    }
}

fn step_disj_try_fast(
    arena: &TypeArena,
    mut state: FnDisjState,
    fast_idx: usize,
    stack: &mut Vec<EmptyGoal>,
) -> Result<(), TypeRefusal> {
    let (params, ret) = positive_arrow(arena, &state)?;
    if let Some(rets) = state.neg_by_params.get(params)
        && let Some(&r2) = rets.get(fast_idx)
    {
        state.phase = FnDisjPhase::AwaitFastRet { fast_idx };
        stack.push(EmptyGoal::FnDisj(Box::new(state)));
        stack.push(EmptyGoal::Subtype(ret, r2));
        return Ok(());
    }
    let self_empty = arrow_self_empty_goal(params, ret);
    state.phase = FnDisjPhase::AwaitSelfEmpty;
    stack.push(EmptyGoal::FnDisj(Box::new(state)));
    stack.push(self_empty);
    Ok(())
}

fn step_disj_try_fallback(
    arena: &TypeArena,
    mut state: FnDisjState,
    mut neg_idx: usize,
    stack: &mut Vec<EmptyGoal>,
    vals: &mut Vec<bool>,
) -> Result<(), TypeRefusal> {
    let (params, ret) = positive_arrow(arena, &state)?;
    let neg_k = state
        .neg_by_arity
        .get(&params.len())
        .map_or(&[][..], Vec::as_slice);
    while let Some(&n) = neg_k.get(neg_idx) {
        if let Some(TypeNode::Fn {
            params: q_params,
            ret: r2,
        }) = arena.get(n)
            && q_params.as_ref() != params
        {
            let goal = arrow_sub_goal(params, ret, q_params, *r2);
            state.phase = FnDisjPhase::AwaitFallbackNeg { neg_idx };
            stack.push(EmptyGoal::FnDisj(Box::new(state)));
            stack.push(goal);
            return Ok(());
        }
        neg_idx += 1;
    }
    vals.push(false);
    Ok(())
}

fn schedule_fn_conj(
    arena: &TypeArena,
    pos_conj: &[TypeId],
    neg_by_arity: &FastHashMap<usize, Vec<TypeId>>,
    out: &mut Vec<EmptyGoal>,
) -> bool {
    let mut arity: Option<usize> = None;
    let mut arrows: Vec<(Vec<TypeId>, TypeId)> = Vec::with_capacity(pos_conj.len());
    for &p in pos_conj {
        let Some(TypeNode::Fn { params, ret }) = arena.get(p) else {
            return true;
        };
        match arity {
            None => arity = Some(params.len()),
            Some(k) if k != params.len() => return true,
            Some(_) => {}
        }
        arrows.push((params.to_vec(), *ret));
    }
    let Some(k) = arity else {
        return true;
    };
    let neg_k = neg_by_arity.get(&k).map_or(&[][..], Vec::as_slice);
    if arrows.len() == 1 {
        let (params, ret) = &arrows[0];
        out.push(single_arrow_goal(arena, params, *ret, neg_k));
        return true;
    }
    let neg_arrows: Vec<(Vec<TypeId>, TypeId)> = neg_k
        .iter()
        .filter_map(|&n| match arena.get(n) {
            Some(TypeNode::Fn { params, ret }) if params.len() == k => {
                Some((params.to_vec(), *ret))
            }
            _ => None,
        })
        .collect();
    let mut or_goals: Vec<EmptyGoal> = arrows
        .iter()
        .map(|(ps, r)| arrow_self_empty_goal(ps, *r))
        .collect();
    or_goals.push(EmptyGoal::FnWork(Box::new(FnWorkState::new(
        arrows, neg_arrows,
    ))));
    or_goals.reverse();
    out.push(EmptyGoal::Any {
        pending: or_goals,
        memo: None,
    });
    true
}

fn single_arrow_goal(
    arena: &TypeArena,
    params: &[TypeId],
    ret: TypeId,
    neg_k: &[TypeId],
) -> EmptyGoal {
    let mut or_goals: Vec<EmptyGoal> = Vec::with_capacity(neg_k.len() + 1);
    or_goals.push(arrow_self_empty_goal(params, ret));
    for &n in neg_k {
        if let Some(TypeNode::Fn {
            params: q_params,
            ret: r2,
        }) = arena.get(n)
        {
            or_goals.push(arrow_sub_goal(params, ret, q_params, *r2));
        }
    }
    or_goals.reverse();
    EmptyGoal::Any {
        pending: or_goals,
        memo: None,
    }
}

pub(crate) fn params_empty_goal(params: &[TypeId]) -> EmptyGoal {
    let pending = params
        .iter()
        .rev()
        .map(|&p| EmptyGoal::EmptyType(p))
        .collect();
    EmptyGoal::Any {
        pending,
        memo: None,
    }
}

fn arrow_self_empty_goal(params: &[TypeId], ret: TypeId) -> EmptyGoal {
    EmptyGoal::All {
        pending: vec![
            EmptyGoal::Negate(Box::new(params_empty_goal(params))),
            EmptyGoal::EmptyType(ret),
        ],
        memo: None,
    }
}

fn arrow_sub_goal(p1: &[TypeId], r1: TypeId, p2: &[TypeId], r2: TypeId) -> EmptyGoal {
    if p1.len() <= 1 {
        let mut and_parts = Vec::with_capacity(p1.len() + 1);
        for (&a, &b) in p1.iter().zip(p2.iter()).rev() {
            and_parts.push(EmptyGoal::Subtype(b, a));
        }
        and_parts.push(EmptyGoal::Subtype(r1, r2));
        return EmptyGoal::All {
            pending: and_parts,
            memo: None,
        };
    }
    let dom_ok = EmptyGoal::Any {
        pending: vec![params_sub_goal(p2, p1), params_empty_goal(p2)],
        memo: None,
    };
    EmptyGoal::All {
        pending: vec![dom_ok, EmptyGoal::Subtype(r1, r2)],
        memo: None,
    }
}

/// Checks codomain coverage when a negative arrow's parameter domain is empty
/// (`design/04-01 §2.4`: open permission `U = _` always enforces `R1 <: R2`).
pub(crate) fn empty_domain_ret_goal(
    pos_arrows: &[(Vec<TypeId>, TypeId)],
    overlapping_pairs: &[(usize, usize)],
    neg_ret: TypeId,
) -> EmptyGoal {
    let mut or_goals: Vec<EmptyGoal> = pos_arrows
        .iter()
        .map(|&(_, r)| EmptyGoal::Subtype(r, neg_ret))
        .collect();
    for &(i, j) in overlapping_pairs {
        or_goals.push(EmptyGoal::ConjDiff {
            pos: vec![pos_arrows[i].1, pos_arrows[j].1],
            neg: vec![neg_ret],
        });
    }
    if !overlapping_pairs.is_empty() && pos_arrows.len() >= 3 {
        let all_rets: Vec<TypeId> = pos_arrows.iter().map(|&(_, r)| r).collect();
        let all_overlap = EmptyGoal::Negate(Box::new(params_all_disjoint_goal(pos_arrows)));
        or_goals.push(EmptyGoal::All {
            pending: vec![
                EmptyGoal::ConjDiff {
                    pos: all_rets,
                    neg: vec![neg_ret],
                },
                all_overlap,
            ],
            memo: None,
        });
    }
    or_goals.reverse();
    EmptyGoal::Any {
        pending: or_goals,
        memo: None,
    }
}

pub(crate) fn fast_params_carrier_disjoint(arena: &TypeArena, a: &[TypeId], b: &[TypeId]) -> bool {
    a.iter()
        .zip(b.iter())
        .any(|(&x, &y)| !arena.carriers(x).intersects(arena.carriers(y)))
}

pub(crate) fn params_disjoint_goal(a: &[TypeId], b: &[TypeId]) -> EmptyGoal {
    let pending = a
        .iter()
        .zip(b.iter())
        .rev()
        .map(|(&x, &y)| EmptyGoal::ConjDiff {
            pos: vec![x, y],
            neg: Vec::new(),
        })
        .collect();
    EmptyGoal::Any {
        pending,
        memo: None,
    }
}

pub(crate) fn params_all_disjoint_goal(pos_arrows: &[(Vec<TypeId>, TypeId)]) -> EmptyGoal {
    let arity = pos_arrows.first().map_or(0, |(ps, _)| ps.len());
    let pending = (0..arity)
        .rev()
        .map(|coord| EmptyGoal::ConjDiff {
            pos: pos_arrows.iter().map(|(ps, _)| ps[coord]).collect(),
            neg: Vec::new(),
        })
        .collect();
    EmptyGoal::Any {
        pending,
        memo: None,
    }
}

pub(crate) fn params_sub_goal(sub: &[TypeId], sup: &[TypeId]) -> EmptyGoal {
    let pending = sub
        .iter()
        .zip(sup.iter())
        .rev()
        .map(|(&x, &y)| EmptyGoal::Subtype(x, y))
        .collect();
    EmptyGoal::All {
        pending,
        memo: None,
    }
}

pub(crate) fn params_covered_by_union(
    q: &[TypeId],
    pos_arrows: &[(Vec<TypeId>, TypeId)],
) -> EmptyGoal {
    if q.is_empty() {
        return EmptyGoal::All {
            pending: Vec::new(),
            memo: None,
        };
    }
    if q.len() == 1 {
        let neg: Vec<TypeId> = pos_arrows.iter().map(|(ps, _)| ps[0]).collect();
        return EmptyGoal::ConjDiff {
            pos: vec![q[0]],
            neg,
        };
    }
    let coords = q
        .iter()
        .map(|&t| CoordSpec {
            pos: vec![t],
            neg: Vec::new(),
        })
        .collect();
    let boxes = pos_arrows
        .iter()
        .map(|(ps, _)| NegBox {
            coords: ps.iter().map(|&t| vec![t]).collect(),
        })
        .collect();
    EmptyGoal::TupleWork(Box::new(TupleWorkState::new_for_params(
        q.len(),
        coords,
        boxes,
    )))
}

#[cfg(test)]
mod invariant_tests {
    use super::*;

    #[test]
    fn malformed_arrow_does_not_prove_emptiness() {
        let arena = TypeArena::new();
        let state = FnDisjState {
            pos_arrows: vec![arena.bool_ty],
            neg_by_arity: FastHashMap::default(),
            neg_by_params: FastHashMap::default(),
            pos_idx: 0,
            phase: FnDisjPhase::StartPos,
        };
        let mut vals = Vec::new();
        let err = step_fn_disj(&arena, state, &mut Vec::new(), &mut vals).unwrap_err();
        assert_eq!(err.reason, "invalid positive arrow");
        assert!(vals.is_empty());
    }
}

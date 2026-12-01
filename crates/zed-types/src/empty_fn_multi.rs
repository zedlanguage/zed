//! Iterative state machine for overloaded positive arrow intersections (`p >= 2`)
//! subtracted by negative arrows.

use crate::arena::{TypeArena, TypeId};
use crate::empty::EmptyGoal;
use crate::empty_fn::{
    empty_domain_ret_goal, fast_params_carrier_disjoint, params_all_disjoint_goal,
    params_covered_by_union, params_disjoint_goal, params_empty_goal, params_sub_goal,
};
use crate::error::TypeRefusal;

/// Explicit state machine for overloaded positive arrow intersections (`p >= 2`)
/// subtracted by negative arrows `neg_arrows`.
#[derive(Clone, Debug)]
pub(crate) struct FnWorkState {
    pos_arrows: Vec<(Vec<TypeId>, TypeId)>,
    neg_arrows: Vec<(Vec<TypeId>, TypeId)>,
    has_overlap: bool,
    unresolved_multi_overlap: bool,
    phase: FnPhase,
}

impl FnWorkState {
    #[must_use]
    pub(crate) fn new(
        pos_arrows: Vec<(Vec<TypeId>, TypeId)>,
        neg_arrows: Vec<(Vec<TypeId>, TypeId)>,
    ) -> Self {
        Self {
            pos_arrows,
            neg_arrows,
            has_overlap: false,
            unresolved_multi_overlap: false,
            phase: FnPhase::CheckPairConflict {
                i: 0,
                j: 1,
                awaiting_dom: false,
            },
        }
    }
}

#[derive(Clone, Debug)]
enum FnPhase {
    CheckPairConflict {
        i: usize,
        j: usize,
        awaiting_dom: bool,
    },
    AwaitAllRetEmpty,
    AwaitAllDomDisjoint,
    CheckNegArrow {
        neg_idx: usize,
        step: NegArrowStep,
    },
}

#[derive(Clone, Debug)]
enum NegArrowStep {
    Start,
    AwaitDomainEmpty,
    AwaitDomainCover,
    FindActive {
        pos_idx: usize,
        active: Vec<usize>,
    },
    CheckAllRet {
        active: Vec<usize>,
        idx: usize,
    },
    CheckDisjoint {
        active: Vec<usize>,
        a: usize,
        b: usize,
    },
    CheckFullOverlap {
        active: Vec<usize>,
        idx: usize,
    },
    AwaitInterRet,
}

/// Executes one non-recursive step of [`FnWorkState`].
pub(crate) fn step_fn_work(
    arena: &TypeArena,
    mut state: FnWorkState,
    stack: &mut Vec<EmptyGoal>,
    vals: &mut Vec<bool>,
) -> Result<(), TypeRefusal> {
    let phase = std::mem::replace(
        &mut state.phase,
        FnPhase::CheckNegArrow {
            neg_idx: 0,
            step: NegArrowStep::Start,
        },
    );
    match phase {
        FnPhase::CheckPairConflict { i, j, awaiting_dom } => {
            step_pair_conflict(arena, state, i, j, awaiting_dom, stack, vals)
        }
        FnPhase::AwaitAllRetEmpty => step_all_ret_empty(state, stack, vals),
        FnPhase::AwaitAllDomDisjoint => step_all_dom_disjoint(state, stack, vals),
        FnPhase::CheckNegArrow { neg_idx, step } => {
            step_neg_arrow(arena, state, neg_idx, step, stack, vals)
        }
    }
}

/// Pairwise domain-conflict check across overloaded positive arrow intersections.
///
/// Rule 4 complexity: entered ONLY for multi-arrow intersections (`pos_conj.len() >= 2`;
/// flat arrow unions use `O(N + M)` [`crate::empty_fn::FnDisjState`]). Checking
/// disjointness among `k` arbitrary semantic parameter sets has an `Ω(k^2)` lower
/// bound in general; `fast_params_carrier_disjoint` skips carrier-disjoint pairs
/// in `O(1)` without scheduling `ConjDiff` goals.
fn step_pair_conflict(
    arena: &TypeArena,
    mut state: FnWorkState,
    mut i: usize,
    mut j: usize,
    awaiting_dom: bool,
    stack: &mut Vec<EmptyGoal>,
    vals: &mut Vec<bool>,
) -> Result<(), TypeRefusal> {
    if !awaiting_dom {
        while i + 1 < state.pos_arrows.len() {
            if j >= state.pos_arrows.len() {
                i += 1;
                j = i + 1;
                continue;
            }
            if fast_params_carrier_disjoint(arena, &state.pos_arrows[i].0, &state.pos_arrows[j].0) {
                j += 1;
                continue;
            }
            let dis = params_disjoint_goal(&state.pos_arrows[i].0, &state.pos_arrows[j].0);
            state.phase = FnPhase::CheckPairConflict {
                i,
                j,
                awaiting_dom: true,
            };
            stack.push(EmptyGoal::FnWork(Box::new(state)));
            stack.push(dis);
            return Ok(());
        }
        return finish_pair_conflicts(state, stack, vals);
    }
    if vals.pop().unwrap_or(true) {
        state.phase = FnPhase::CheckPairConflict {
            i,
            j: j + 1,
            awaiting_dom: false,
        };
        stack.push(EmptyGoal::FnWork(Box::new(state)));
        return Ok(());
    }
    state.has_overlap = true;
    let ret_disjoint = EmptyGoal::ConjDiff {
        pos: vec![state.pos_arrows[i].1, state.pos_arrows[j].1],
        neg: Vec::new(),
    };
    state.phase = FnPhase::CheckPairConflict {
        i,
        j: j + 1,
        awaiting_dom: false,
    };
    stack.push(EmptyGoal::Any {
        pending: vec![EmptyGoal::FnWork(Box::new(state)), ret_disjoint],
        memo: None,
    });
    Ok(())
}

fn finish_pair_conflicts(
    mut state: FnWorkState,
    stack: &mut Vec<EmptyGoal>,
    vals: &mut Vec<bool>,
) -> Result<(), TypeRefusal> {
    if state.pos_arrows.len() < 3 || !state.has_overlap {
        return start_neg_arrows(state, 0, stack, vals);
    }
    let all_rets: Vec<TypeId> = state.pos_arrows.iter().map(|&(_, r)| r).collect();
    state.phase = FnPhase::AwaitAllRetEmpty;
    stack.push(EmptyGoal::FnWork(Box::new(state)));
    stack.push(EmptyGoal::ConjDiff {
        pos: all_rets,
        neg: Vec::new(),
    });
    Ok(())
}

fn step_all_ret_empty(
    mut state: FnWorkState,
    stack: &mut Vec<EmptyGoal>,
    vals: &mut Vec<bool>,
) -> Result<(), TypeRefusal> {
    if !vals.pop().unwrap_or(false) {
        return start_neg_arrows(state, 0, stack, vals);
    }
    let all_dom_disjoint = params_all_disjoint_goal(&state.pos_arrows);
    state.phase = FnPhase::AwaitAllDomDisjoint;
    stack.push(EmptyGoal::FnWork(Box::new(state)));
    stack.push(all_dom_disjoint);
    Ok(())
}

fn step_all_dom_disjoint(
    mut state: FnWorkState,
    stack: &mut Vec<EmptyGoal>,
    vals: &mut Vec<bool>,
) -> Result<(), TypeRefusal> {
    if !vals.pop().unwrap_or(true) {
        vals.push(true);
        return Ok(());
    }
    if state.pos_arrows.len() >= 4 {
        state.unresolved_multi_overlap = true;
    }
    start_neg_arrows(state, 0, stack, vals)
}

fn start_neg_arrows(
    mut state: FnWorkState,
    neg_idx: usize,
    stack: &mut Vec<EmptyGoal>,
    vals: &mut Vec<bool>,
) -> Result<(), TypeRefusal> {
    if neg_idx >= state.neg_arrows.len() {
        if state.unresolved_multi_overlap {
            return Err(TypeRefusal::overlapping_arrow_intersection(
                state.pos_arrows.len(),
            ));
        }
        vals.push(false);
        return Ok(());
    }
    state.phase = FnPhase::CheckNegArrow {
        neg_idx,
        step: NegArrowStep::Start,
    };
    stack.push(EmptyGoal::FnWork(Box::new(state)));
    Ok(())
}

fn step_neg_arrow(
    arena: &TypeArena,
    state: FnWorkState,
    neg_idx: usize,
    step: NegArrowStep,
    stack: &mut Vec<EmptyGoal>,
    vals: &mut Vec<bool>,
) -> Result<(), TypeRefusal> {
    match step {
        NegArrowStep::Start => {
            let q_empty = params_empty_goal(&state.neg_arrows[neg_idx].0);
            push_neg_step(
                state,
                neg_idx,
                NegArrowStep::AwaitDomainEmpty,
                q_empty,
                stack,
            )
        }
        NegArrowStep::AwaitDomainEmpty => {
            if vals.pop().unwrap_or(false) {
                let g = empty_domain_ret_goal(
                    &state.pos_arrows,
                    state.has_overlap,
                    state.neg_arrows[neg_idx].1,
                );
                return push_neg_step(state, neg_idx, NegArrowStep::AwaitInterRet, g, stack);
            }
            let cover = params_covered_by_union(&state.neg_arrows[neg_idx].0, &state.pos_arrows);
            push_neg_step(state, neg_idx, NegArrowStep::AwaitDomainCover, cover, stack)
        }
        NegArrowStep::AwaitDomainCover => {
            if !vals.pop().unwrap_or(false) {
                return start_neg_arrows(state, neg_idx + 1, stack, vals);
            }
            let dis = params_disjoint_goal(&state.neg_arrows[neg_idx].0, &state.pos_arrows[0].0);
            let next = NegArrowStep::FindActive {
                pos_idx: 0,
                active: Vec::new(),
            };
            push_neg_step(state, neg_idx, next, dis, stack)
        }
        NegArrowStep::FindActive { pos_idx, active } => {
            step_find_active(state, neg_idx, pos_idx, active, stack, vals)
        }
        NegArrowStep::CheckAllRet { active, idx } => {
            step_check_ret(state, neg_idx, active, idx, stack, vals)
        }
        NegArrowStep::CheckDisjoint { active, a, b } => {
            step_check_disjoint(arena, state, neg_idx, active, (a, b), stack, vals)
        }
        NegArrowStep::CheckFullOverlap { active, idx } => {
            step_check_overlap(state, neg_idx, active, idx, stack, vals)
        }
        NegArrowStep::AwaitInterRet => {
            if vals.pop().unwrap_or(false) {
                vals.push(true);
                Ok(())
            } else {
                start_neg_arrows(state, neg_idx + 1, stack, vals)
            }
        }
    }
}

fn push_neg_step(
    mut state: FnWorkState,
    neg_idx: usize,
    next: NegArrowStep,
    goal: EmptyGoal,
    stack: &mut Vec<EmptyGoal>,
) -> Result<(), TypeRefusal> {
    state.phase = FnPhase::CheckNegArrow {
        neg_idx,
        step: next,
    };
    stack.push(EmptyGoal::FnWork(Box::new(state)));
    stack.push(goal);
    Ok(())
}

fn step_find_active(
    state: FnWorkState,
    neg_idx: usize,
    pos_idx: usize,
    mut active: Vec<usize>,
    stack: &mut Vec<EmptyGoal>,
    vals: &mut Vec<bool>,
) -> Result<(), TypeRefusal> {
    if !vals.pop().unwrap_or(true) {
        active.push(pos_idx);
    }
    let next = pos_idx + 1;
    if next < state.pos_arrows.len() {
        let dis = params_disjoint_goal(&state.neg_arrows[neg_idx].0, &state.pos_arrows[next].0);
        return push_neg_step(
            state,
            neg_idx,
            NegArrowStep::FindActive {
                pos_idx: next,
                active,
            },
            dis,
            stack,
        );
    }
    if active.is_empty() {
        let g = empty_domain_ret_goal(
            &state.pos_arrows,
            state.has_overlap,
            state.neg_arrows[neg_idx].1,
        );
        return push_neg_step(state, neg_idx, NegArrowStep::AwaitInterRet, g, stack);
    }
    let sub_ret = EmptyGoal::Subtype(state.pos_arrows[active[0]].1, state.neg_arrows[neg_idx].1);
    push_neg_step(
        state,
        neg_idx,
        NegArrowStep::CheckAllRet { active, idx: 0 },
        sub_ret,
        stack,
    )
}

fn step_check_ret(
    state: FnWorkState,
    neg_idx: usize,
    active: Vec<usize>,
    idx: usize,
    stack: &mut Vec<EmptyGoal>,
    vals: &mut Vec<bool>,
) -> Result<(), TypeRefusal> {
    if vals.pop().unwrap_or(false) {
        let next = idx + 1;
        if next < active.len() {
            let sub_ret = EmptyGoal::Subtype(
                state.pos_arrows[active[next]].1,
                state.neg_arrows[neg_idx].1,
            );
            return push_neg_step(
                state,
                neg_idx,
                NegArrowStep::CheckAllRet { active, idx: next },
                sub_ret,
                stack,
            );
        }
        vals.push(true);
        return Ok(());
    }
    if active.len() <= 1 {
        return start_neg_arrows(state, neg_idx + 1, stack, vals);
    }
    let dis = params_disjoint_goal(
        &state.pos_arrows[active[0]].0,
        &state.pos_arrows[active[1]].0,
    );
    push_neg_step(
        state,
        neg_idx,
        NegArrowStep::CheckDisjoint { active, a: 0, b: 1 },
        dis,
        stack,
    )
}

/// Verifies pairwise domain disjointness among active overloaded arrows covering
/// `neg_arrows[neg_idx]`. Rule 4 complexity: `active` is a subset of the
/// single-intersection overload set (`k = |pos_conj|`), with `O(1)` carrier-mask
/// short-circuiting before scheduling semantic `ConjDiff` goals.
fn step_check_disjoint(
    arena: &TypeArena,
    state: FnWorkState,
    neg_idx: usize,
    active: Vec<usize>,
    (mut a, mut b): (usize, usize),
    stack: &mut Vec<EmptyGoal>,
    vals: &mut Vec<bool>,
) -> Result<(), TypeRefusal> {
    if vals.pop().unwrap_or(false) {
        loop {
            if b + 1 < active.len() {
                b += 1;
            } else {
                a += 1;
                b = a + 1;
            }
            if a + 1 >= active.len() {
                return start_neg_arrows(state, neg_idx + 1, stack, vals);
            }
            if !fast_params_carrier_disjoint(
                arena,
                &state.pos_arrows[active[a]].0,
                &state.pos_arrows[active[b]].0,
            ) {
                break;
            }
        }
        let dis = params_disjoint_goal(
            &state.pos_arrows[active[a]].0,
            &state.pos_arrows[active[b]].0,
        );
        return push_neg_step(
            state,
            neg_idx,
            NegArrowStep::CheckDisjoint { active, a, b },
            dis,
            stack,
        );
    }
    let sub = params_sub_goal(&state.neg_arrows[neg_idx].0, &state.pos_arrows[active[0]].0);
    push_neg_step(
        state,
        neg_idx,
        NegArrowStep::CheckFullOverlap { active, idx: 0 },
        sub,
        stack,
    )
}

fn step_check_overlap(
    state: FnWorkState,
    neg_idx: usize,
    active: Vec<usize>,
    idx: usize,
    stack: &mut Vec<EmptyGoal>,
    vals: &mut Vec<bool>,
) -> Result<(), TypeRefusal> {
    if !vals.pop().unwrap_or(false) {
        return Err(TypeRefusal::overlapping_arrow_intersection(active.len()));
    }
    let next = idx + 1;
    if next < active.len() {
        let sub = params_sub_goal(
            &state.neg_arrows[neg_idx].0,
            &state.pos_arrows[active[next]].0,
        );
        return push_neg_step(
            state,
            neg_idx,
            NegArrowStep::CheckFullOverlap { active, idx: next },
            sub,
            stack,
        );
    }
    let pos_rets: Vec<TypeId> = active.iter().map(|&i| state.pos_arrows[i].1).collect();
    let goal = EmptyGoal::ConjDiff {
        pos: pos_rets,
        neg: vec![state.neg_arrows[neg_idx].1],
    };
    push_neg_step(state, neg_idx, NegArrowStep::AwaitInterRet, goal, stack)
}

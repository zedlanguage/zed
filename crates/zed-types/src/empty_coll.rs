//! Iterative semantic emptiness rules for covariant `Array` types (including
//! exact length-0/length-1 covers, the `[T; n] <: Fn([int[0..<n]], T)` bridge,
//! conservative refusal propagation under negation, and shared interval indices).

use zed_domains::{Bound, IntDomain};
use zed_hash::{FastHashMap, FastHashSet};
use zed_num::{DEFAULT_CRT_MAX_BITS, Int};

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::arena_repr::{clip_int_domain_ge, nonneg_int_domain};
use crate::empty::{EmptyGoal, pop_answer};
use crate::empty_fast::{FnParamLen, classify_fn_param_len};
use crate::error::TypeRefusal;
use crate::int_set::int_diff_is_empty;

/// Iterative worklist state for filtered array length-partition cover checks
/// across overlapping negative arrays and unary functions.
#[derive(Clone, Debug)]
pub(crate) struct ArrayPartitionState {
    all_pos_elems: Vec<TypeId>,
    pos_len_ge2: IntDomain,
    min_k: Int,
    candidates: Vec<(TypeId, IntDomain)>,
    pending_len: Option<IntDomain>,
    covered_lens: Vec<IntDomain>,
    partial_neg_count: usize,
    needs_conservative_if_uncovered: bool,
}

/// Evaluates one step of an [`ArrayPartitionState`] worklist goal.
pub(crate) fn step_array_partition(
    mut st: ArrayPartitionState,
    stack: &mut Vec<EmptyGoal>,
    vals: &mut Vec<bool>,
) -> Result<(), TypeRefusal> {
    if let Some(cand_len) = st.pending_len.take() {
        if pop_answer(vals)? {
            st.covered_lens.push(cand_len);
        } else {
            st.partial_neg_count += 1;
        }
    }
    if let Some((cand_elem, cand_len)) = st.candidates.pop() {
        let goal = elem_covered_goal(&st.all_pos_elems, cand_elem);
        st.pending_len = Some(cand_len);
        stack.push(EmptyGoal::ArrayPartition(Box::new(st)));
        stack.push(goal);
        return Ok(());
    }
    if !st.covered_lens.is_empty()
        && int_diff_is_empty(std::slice::from_ref(&st.pos_len_ge2), &st.covered_lens)?
    {
        vals.push(true);
        return Ok(());
    }
    let partial_exceeds = Int::from(st.partial_neg_count as u64) > st.min_k;
    if st.needs_conservative_if_uncovered || partial_exceeds {
        stack.push(EmptyGoal::ConservativeFalse(
            "multi-negative array disjunction cover",
        ));
    } else {
        vals.push(false);
    }
    Ok(())
}

#[derive(Clone)]
struct ArrayParts {
    elem: TypeId,
    len: IntDomain,
}

#[derive(Clone, Copy)]
struct UnaryFnParts {
    param: TypeId,
    ret: TypeId,
}

/// Schedules emptiness checks for an `Array` (`[T]` / `[T; len]`) clause.
pub(crate) fn schedule_array_clause(
    arena: &TypeArena,
    pos_conj: &[TypeId],
    pos_disj: &[TypeId],
    neg: &[TypeId],
    out: &mut Vec<EmptyGoal>,
) -> Result<bool, TypeRefusal> {
    let is_universe = pos_conj.is_empty() && pos_disj.is_empty();
    let has_arr = |&p: &TypeId| matches!(arena.get(p), Some(TypeNode::Array { .. }));
    if !is_universe && !pos_conj.iter().chain(pos_disj).any(has_arr) {
        return Ok(true);
    }
    let neg_arrs: Vec<_> = neg
        .iter()
        .filter_map(|&n| extract_array(arena, n))
        .collect();
    let neg_fns: Vec<_> = neg
        .iter()
        .filter_map(|&n| extract_unary_fn(arena, n))
        .collect();
    if is_universe {
        let univ = [ArrayParts {
            elem: arena.any,
            len: nonneg_int_domain(),
        }];
        return schedule_array_conj(arena, &univ, &[], &neg_arrs, &neg_fns, out);
    }
    let neg_set: FastHashSet<TypeId> = neg.iter().copied().collect();
    if !pos_conj.is_empty() {
        let pos_arrs: Vec<_> = pos_conj
            .iter()
            .filter_map(|&p| extract_array(arena, p))
            .collect();
        let pos_fns: Vec<_> = pos_conj
            .iter()
            .filter_map(|&p| extract_unary_fn(arena, p))
            .collect();
        return schedule_array_conj(arena, &pos_arrs, &pos_fns, &neg_arrs, &neg_fns, out);
    }
    schedule_array_disj(arena, pos_disj, &neg_set, &neg_arrs, &neg_fns, out)
}

fn schedule_array_disj(
    arena: &TypeArena,
    pos_disj: &[TypeId],
    neg_set: &FastHashSet<TypeId>,
    neg_arrs: &[ArrayParts],
    neg_fns: &[UnaryFnParts],
    out: &mut Vec<EmptyGoal>,
) -> Result<bool, TypeRefusal> {
    let mut exact_len_negs: FastHashMap<Int, Vec<usize>> = FastHashMap::default();
    let mut general_negs: Vec<usize> = Vec::new();
    for (idx, n) in neg_arrs.iter().enumerate() {
        if let Some(k) = n.len.interval().as_singleton() {
            exact_len_negs.entry(k.clone()).or_default().push(idx);
        } else {
            general_negs.push(idx);
        }
    }
    let mut filtered_negs: Vec<ArrayParts> = Vec::new();
    for &p in pos_disj {
        if neg_set.contains(&p) {
            continue;
        }
        if let Some(ap) = extract_array(arena, p) {
            let neg_slice: &[ArrayParts] = if let Some(k) = ap.len.interval().as_singleton() {
                filtered_negs.clear();
                if let Some(idxs) = exact_len_negs.get(k) {
                    filtered_negs.extend(idxs.iter().map(|&i| neg_arrs[i].clone()));
                }
                filtered_negs.extend(general_negs.iter().map(|&i| neg_arrs[i].clone()));
                &filtered_negs
            } else {
                neg_arrs
            };
            if !schedule_array_conj(arena, &[ap], &[], neg_slice, neg_fns, out)? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

fn schedule_array_conj(
    arena: &TypeArena,
    pos_arrs: &[ArrayParts],
    pos_fns: &[UnaryFnParts],
    neg_arrs: &[ArrayParts],
    neg_fns: &[UnaryFnParts],
    out: &mut Vec<EmptyGoal>,
) -> Result<bool, TypeRefusal> {
    let Some(mut pos_len) = meet_array_lens(pos_arrs)? else {
        return Ok(true);
    };
    for nf in neg_fns {
        if classify_fn_param_len(arena, nf.param)? == FnParamLen::Empty {
            return Ok(true);
        }
    }
    let (mut exact_pos_fns, mut inexact_pos_fns) = (Vec::new(), Vec::new());
    for pf in pos_fns {
        match classify_fn_param_len(arena, pf.param)? {
            FnParamLen::Empty => {}
            FnParamLen::ExactMinLen(min_len) => {
                let Some(clipped) = clip_int_domain_ge(&pos_len, min_len) else {
                    return Ok(true);
                };
                pos_len = clipped;
                exact_pos_fns.push(*pf);
            }
            FnParamLen::Impossible => return Ok(true),
            FnParamLen::Inexact => inexact_pos_fns.push(*pf),
        }
    }
    let arr_pos_elems: Vec<TypeId> = pos_arrs.iter().map(|a| a.elem).collect();
    if pos_len.contains(&Int::zero()) && !push_len0_check(&inexact_pos_fns, neg_arrs, neg_fns, out)
    {
        return Ok(false);
    }
    if pos_len.contains(&Int::one()) {
        let len1: Vec<_> = arr_pos_elems
            .iter()
            .copied()
            .chain(exact_pos_fns.iter().map(|f| f.ret))
            .collect();
        if !len1.contains(&arena.never) {
            push_len1_check(&len1, &inexact_pos_fns, neg_arrs, neg_fns, out);
        }
    }
    let Some(pos_len_ge2) = clip_int_domain_ge(&pos_len, Int::from(2i64)) else {
        return Ok(true);
    };
    if arr_pos_elems.contains(&arena.never) {
        return Ok(true);
    }
    push_len_ge2_check(
        arena,
        &arr_pos_elems,
        pos_len_ge2,
        (&exact_pos_fns, &inexact_pos_fns),
        (neg_arrs, neg_fns),
        out,
    )?;
    Ok(true)
}

fn push_len0_check(
    pos_fns: &[UnaryFnParts],
    neg_arrs: &[ArrayParts],
    neg_fns: &[UnaryFnParts],
    out: &mut Vec<EmptyGoal>,
) -> bool {
    if neg_arrs.iter().any(|n| n.len.contains(&Int::zero())) {
        return true;
    }
    let mut or_goals: Vec<EmptyGoal> = Vec::with_capacity(pos_fns.len() + neg_fns.len());
    for pf in pos_fns {
        or_goals.push(EmptyGoal::Negate(Box::new(EmptyGoal::EmptyType(pf.param))));
    }
    for nf in neg_fns {
        or_goals.push(EmptyGoal::EmptyType(nf.param));
    }
    if or_goals.is_empty() {
        return false;
    }
    push_any_rev(or_goals, out);
    true
}

fn push_len1_check(
    all_pos_elems: &[TypeId],
    pos_fns: &[UnaryFnParts],
    neg_arrs: &[ArrayParts],
    neg_fns: &[UnaryFnParts],
    out: &mut Vec<EmptyGoal>,
) {
    let one = Int::one();
    let len1_neg_elems: Vec<_> = neg_arrs
        .iter()
        .filter(|n| n.len.contains(&one))
        .map(|n| n.elem)
        .collect();
    if pos_fns.is_empty() && neg_fns.is_empty() {
        out.push(EmptyGoal::ConjDiff {
            pos: all_pos_elems.to_vec(),
            neg: len1_neg_elems,
        });
        return;
    }
    let mut or_goals: Vec<EmptyGoal> = Vec::new();
    for pf in pos_fns {
        or_goals.push(EmptyGoal::Negate(Box::new(EmptyGoal::IntSubBound {
            ty: pf.param,
            hi: Some(Int::zero()),
        })));
    }
    or_goals.push(EmptyGoal::ConjDiff {
        pos: all_pos_elems.to_vec(),
        neg: len1_neg_elems.clone(),
    });
    for nf in neg_fns {
        let mut neg_with_fn = len1_neg_elems.clone();
        neg_with_fn.push(nf.ret);
        or_goals.push(EmptyGoal::All {
            pending: vec![
                EmptyGoal::ConjDiff {
                    pos: all_pos_elems.to_vec(),
                    neg: neg_with_fn,
                },
                EmptyGoal::IntSubBound {
                    ty: nf.param,
                    hi: Some(Int::zero()),
                },
            ],
            memo: None,
        });
    }
    if neg_fns.len() > 1 {
        or_goals.push(EmptyGoal::ConservativeFalse(
            "multi-negative length-1 array callable cover",
        ));
    }
    push_any_rev(or_goals, out);
}

fn push_len_ge2_check(
    arena: &TypeArena,
    all_pos_elems: &[TypeId],
    pos_len_ge2: IntDomain,
    (exact_pos_fns, inexact_pos_fns): (&[UnaryFnParts], &[UnaryFnParts]),
    (neg_arrs, neg_fns): (&[ArrayParts], &[UnaryFnParts]),
    out: &mut Vec<EmptyGoal>,
) -> Result<(), TypeRefusal> {
    let mut or_goals: Vec<EmptyGoal> = Vec::new();
    or_goals.push(if all_pos_elems.len() == 1 {
        EmptyGoal::EmptyType(all_pos_elems[0])
    } else {
        EmptyGoal::ConjDiff {
            pos: all_pos_elems.to_vec(),
            neg: Vec::new(),
        }
    });
    for pf in exact_pos_fns {
        let pos = all_pos_elems.iter().copied().chain([pf.ret]).collect();
        or_goals.push(EmptyGoal::ConjDiff {
            pos,
            neg: Vec::new(),
        });
    }
    let max_idx = match pos_len_ge2.interval().hi() {
        Some(Bound::Finite(hi)) => Some(hi.sub(&Int::one())),
        _ => None,
    };
    for pf in inexact_pos_fns {
        or_goals.push(EmptyGoal::Negate(Box::new(EmptyGoal::IntSubBound {
            ty: pf.param,
            hi: max_idx.clone(),
        })));
    }
    let min_k = match pos_len_ge2.interval().lo() {
        Some(Bound::Finite(lo)) => lo.clone(),
        _ => Int::from(2i64),
    };
    let (mut part_cands, base_partial, had_inexact_neg) = collect_len_ge2_negs(
        arena,
        all_pos_elems,
        &pos_len_ge2,
        &min_k,
        neg_arrs,
        neg_fns,
        &mut or_goals,
    )?;
    let non_singleton = pos_len_ge2.interval().as_singleton().is_none();
    let has_active_negs = base_partial > 0 || !part_cands.is_empty();
    let needs_conservative =
        non_singleton && (had_inexact_neg || (!inexact_pos_fns.is_empty() && has_active_negs));
    if !part_cands.is_empty() {
        part_cands.reverse();
        or_goals.push(EmptyGoal::ArrayPartition(Box::new(ArrayPartitionState {
            all_pos_elems: all_pos_elems.to_vec(),
            pos_len_ge2,
            min_k,
            candidates: part_cands,
            pending_len: None,
            covered_lens: Vec::new(),
            partial_neg_count: base_partial,
            needs_conservative_if_uncovered: needs_conservative,
        })));
    } else if needs_conservative || Int::from(base_partial as u64) > min_k {
        or_goals.push(EmptyGoal::ConservativeFalse(
            "multi-negative array disjunction cover",
        ));
    }
    push_any_rev(or_goals, out);
    Ok(())
}

type NegCandSummary = (Vec<(TypeId, IntDomain)>, usize, bool);

fn collect_len_ge2_negs(
    arena: &TypeArena,
    all_pos_elems: &[TypeId],
    pos_len_ge2: &IntDomain,
    min_k: &Int,
    neg_arrs: &[ArrayParts],
    neg_fns: &[UnaryFnParts],
    or_goals: &mut Vec<EmptyGoal>,
) -> Result<NegCandSummary, TypeRefusal> {
    let mut part_cands: Vec<(TypeId, IntDomain)> = Vec::new();
    let mut base_partial = 0usize;
    let mut had_inexact_neg = false;
    for neg in neg_arrs {
        if pos_len_ge2.is_subset_of(&neg.len) {
            or_goals.push(elem_covered_goal(all_pos_elems, neg.elem));
            base_partial += 1;
        } else if pos_len_ge2.meet(&neg.len, DEFAULT_CRT_MAX_BITS)?.is_some() {
            part_cands.push((neg.elem, neg.len.clone()));
        }
    }
    let min_idx = min_k.sub(&Int::one());
    let two = Int::from(2i64);
    for nf in neg_fns {
        match classify_fn_param_len(arena, nf.param)? {
            FnParamLen::ExactMinLen(min_req) => {
                let eff_min = if min_req < two { two.clone() } else { min_req };
                let nf_len = clip_int_domain_ge(&nonneg_int_domain(), eff_min)
                    .unwrap_or_else(nonneg_int_domain);
                if pos_len_ge2.is_subset_of(&nf_len) {
                    or_goals.push(elem_covered_goal(all_pos_elems, nf.ret));
                    base_partial += 1;
                } else if pos_len_ge2.meet(&nf_len, DEFAULT_CRT_MAX_BITS)?.is_some() {
                    part_cands.push((nf.ret, nf_len));
                }
            }
            FnParamLen::Empty | FnParamLen::Impossible => {}
            FnParamLen::Inexact => {
                or_goals.push(EmptyGoal::All {
                    pending: vec![
                        elem_covered_goal(all_pos_elems, nf.ret),
                        EmptyGoal::IntSubBound {
                            ty: nf.param,
                            hi: Some(min_idx.clone()),
                        },
                    ],
                    memo: None,
                });
                base_partial += 1;
                had_inexact_neg = true;
            }
        }
    }
    Ok((part_cands, base_partial, had_inexact_neg))
}

fn extract_array(arena: &TypeArena, id: TypeId) -> Option<ArrayParts> {
    match arena.get(id) {
        Some(TypeNode::Array { elem, len }) => Some(ArrayParts {
            elem: *elem,
            len: len.clone().unwrap_or_else(nonneg_int_domain),
        }),
        _ => None,
    }
}

fn extract_unary_fn(arena: &TypeArena, id: TypeId) -> Option<UnaryFnParts> {
    match arena.get(id) {
        Some(TypeNode::Fn { params, ret }) if params.len() == 1 => Some(UnaryFnParts {
            param: params[0],
            ret: *ret,
        }),
        _ => None,
    }
}

fn meet_array_lens(pos_arrs: &[ArrayParts]) -> Result<Option<IntDomain>, TypeRefusal> {
    let Some((first, rest)) = pos_arrs.split_first() else {
        return Ok(Some(nonneg_int_domain()));
    };
    let mut acc = first.len.clone();
    for arr in rest {
        let Some(next) = acc.meet(&arr.len, DEFAULT_CRT_MAX_BITS)? else {
            return Ok(None);
        };
        acc = next;
    }
    Ok(Some(acc))
}

pub(crate) fn elem_covered_goal(pos_elems: &[TypeId], neg_elem: TypeId) -> EmptyGoal {
    if pos_elems.len() == 1 {
        EmptyGoal::Subtype(pos_elems[0], neg_elem)
    } else {
        EmptyGoal::ConjDiff {
            pos: pos_elems.to_vec(),
            neg: vec![neg_elem],
        }
    }
}

pub(crate) fn coll_covered_goal(pos_elems: &[TypeId], neg_elems: &[TypeId]) -> EmptyGoal {
    let pending = neg_elems
        .iter()
        .rev()
        .map(|&f| elem_covered_goal(pos_elems, f))
        .collect();
    EmptyGoal::Any {
        pending,
        memo: None,
    }
}

fn push_any_rev(mut pending: Vec<EmptyGoal>, out: &mut Vec<EmptyGoal>) {
    pending.reverse();
    out.push(EmptyGoal::Any {
        pending,
        memo: None,
    });
}

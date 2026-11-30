//! Iterative semantic emptiness rules for covariant collections (`Array` with
//! optional length refinements, `Set(T)`, and `Range(T)` with finiteness).

use zed_domains::{Bound, Congruence, IntDomain, Interval};
use zed_hash::{FastHashMap, FastHashSet};
use zed_num::{DEFAULT_CRT_MAX_BITS, Int};

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::arena_repr::nonneg_int_domain;
use crate::coll_rules::is_finite_type;
use crate::empty::EmptyGoal;
use crate::error::TypeRefusal;
use crate::int_set::int_diff_is_empty;

#[derive(Clone)]
struct ArrayParts {
    elem: TypeId,
    len: IntDomain,
}

#[derive(Clone, Copy)]
struct RangeParts {
    elem: TypeId,
    finite: bool,
}

/// Schedules emptiness checks for an `Array` (`[T]` / `[T; len]`) clause.
pub(crate) fn schedule_array_clause(
    arena: &TypeArena,
    pos_conj: &[TypeId],
    pos_disj: &[TypeId],
    neg: &[TypeId],
    out: &mut Vec<EmptyGoal>,
) -> Result<bool, TypeRefusal> {
    let neg_arrs: Vec<ArrayParts> = neg
        .iter()
        .filter_map(|&n| extract_array(arena, n))
        .collect();
    if pos_conj.is_empty() && pos_disj.is_empty() {
        return Ok(schedule_universe_minus_arrays(arena, &neg_arrs, out));
    }
    let neg_set: FastHashSet<TypeId> = neg.iter().copied().collect();
    if !pos_conj.is_empty() {
        let pos_arrs: Vec<ArrayParts> = pos_conj
            .iter()
            .filter_map(|&p| extract_array(arena, p))
            .collect();
        return schedule_array_conj(arena, &pos_arrs, &neg_arrs, out);
    }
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
                &neg_arrs
            };
            if !schedule_array_conj(arena, &[ap], neg_slice, out)? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

fn schedule_universe_minus_arrays(
    arena: &TypeArena,
    neg_arrs: &[ArrayParts],
    out: &mut Vec<EmptyGoal>,
) -> bool {
    let full_len = nonneg_int_domain();
    let pending: Vec<EmptyGoal> = neg_arrs
        .iter()
        .rev()
        .filter(|a| full_len.is_subset_of(&a.len))
        .map(|a| EmptyGoal::Subtype(arena.any, a.elem))
        .collect();
    if pending.is_empty() {
        return false;
    }
    out.push(EmptyGoal::Any {
        pending,
        memo: None,
    });
    true
}

fn schedule_array_conj(
    arena: &TypeArena,
    pos_arrs: &[ArrayParts],
    neg_arrs: &[ArrayParts],
    out: &mut Vec<EmptyGoal>,
) -> Result<bool, TypeRefusal> {
    let Some(pos_len) = meet_array_lens(pos_arrs)? else {
        return Ok(true);
    };
    let pos_elems: Vec<TypeId> = pos_arrs.iter().map(|a| a.elem).collect();
    let zero = Int::zero();
    if pos_len.contains(&zero) && !neg_arrs.iter().any(|n| n.len.contains(&zero)) {
        return Ok(false);
    }
    let Some(pos_len_ge1) = intersect_pos_len(&pos_len)? else {
        return Ok(true);
    };
    if pos_elems.contains(&arena.never) {
        return Ok(true);
    }
    let mut or_goals: Vec<EmptyGoal> = Vec::new();
    // If `⋂ pos_elems == ∅`, no non-empty array inhabits this conjunction.
    or_goals.push(if pos_elems.len() == 1 {
        EmptyGoal::EmptyType(pos_elems[0])
    } else {
        EmptyGoal::ConjDiff {
            pos: pos_elems.clone(),
            neg: Vec::new(),
        }
    });
    // Single negative covering all positive lengths `pos_len_ge1`.
    for neg in neg_arrs {
        if pos_len_ge1.is_subset_of(&neg.len) {
            or_goals.push(elem_covered_goal(&pos_elems, neg.elem));
        }
    }
    // Length-partitioned cover: `pos_len_ge1 \ ⋃ neg_i.len == ∅` and every
    // overlapping negative arm covers `pos_elems`.
    let mut overlapping: Vec<&ArrayParts> = Vec::new();
    for n in neg_arrs {
        if pos_len_ge1.meet(&n.len, DEFAULT_CRT_MAX_BITS)?.is_some() {
            overlapping.push(n);
        }
    }
    if overlapping.len() > 1 {
        let neg_lens: Vec<IntDomain> = overlapping.iter().map(|n| n.len.clone()).collect();
        if int_diff_is_empty(&[pos_len_ge1], &neg_lens)? {
            let pending: Vec<EmptyGoal> = overlapping
                .iter()
                .rev()
                .map(|n| elem_covered_goal(&pos_elems, n.elem))
                .collect();
            or_goals.push(EmptyGoal::All {
                pending,
                memo: None,
            });
        }
    }
    or_goals.reverse();
    out.push(EmptyGoal::Any {
        pending: or_goals,
        memo: None,
    });
    Ok(true)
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

fn meet_array_lens(pos_arrs: &[ArrayParts]) -> Result<Option<IntDomain>, TypeRefusal> {
    let mut acc = nonneg_int_domain();
    for arr in pos_arrs {
        let Some(next) = acc.meet(&arr.len, DEFAULT_CRT_MAX_BITS)? else {
            return Ok(None);
        };
        acc = next;
    }
    Ok(Some(acc))
}

fn intersect_pos_len(dom: &IntDomain) -> Result<Option<IntDomain>, TypeRefusal> {
    let ge1 = IntDomain::reduce(
        Interval::closed(Bound::Finite(Int::one()), Bound::PosInf),
        Congruence::top(),
        None,
    )
    .unwrap_or_else(IntDomain::top);
    Ok(dom.meet(&ge1, DEFAULT_CRT_MAX_BITS)?)
}

/// Schedules emptiness checks for a `Set(T)` clause.
pub(crate) fn schedule_set_clause(
    arena: &TypeArena,
    pos_conj: &[TypeId],
    pos_disj: &[TypeId],
    neg: &[TypeId],
    out: &mut Vec<EmptyGoal>,
) -> bool {
    let neg_elems: Vec<TypeId> = neg
        .iter()
        .filter_map(|&n| match arena.get(n) {
            Some(TypeNode::Set(e)) => Some(*e),
            _ => None,
        })
        .collect();
    if neg_elems.is_empty() {
        return false;
    }
    if pos_conj.is_empty() && pos_disj.is_empty() {
        let pending = neg_elems
            .iter()
            .rev()
            .map(|&f| EmptyGoal::Subtype(arena.any, f))
            .collect();
        out.push(EmptyGoal::Any {
            pending,
            memo: None,
        });
        return true;
    }
    let neg_set: FastHashSet<TypeId> = neg.iter().copied().collect();
    if !pos_conj.is_empty() {
        let pos_elems: Vec<TypeId> = pos_conj
            .iter()
            .filter_map(|&p| match arena.get(p) {
                Some(TypeNode::Set(e)) => Some(*e),
                _ => None,
            })
            .collect();
        out.push(coll_covered_goal(&pos_elems, &neg_elems));
        return true;
    }
    let mut int_entries: Vec<(Bound, Bound, usize)> = Vec::new();
    let mut has_general_neg = false;
    for (idx, &f) in neg_elems.iter().enumerate() {
        if let Some((lo, hi)) = pure_int_bounds(arena, f) {
            int_entries.push((lo, hi, idx));
        } else {
            has_general_neg = true;
        }
    }
    let int_index = PureIntCoverIndex::new(int_entries);
    for &p in pos_disj {
        if neg_set.contains(&p) {
            continue;
        }
        if let Some(TypeNode::Set(elem)) = arena.get(p) {
            if let Some((lo, hi)) = pure_int_bounds(arena, *elem) {
                if int_index.any_covering(&lo, &hi) {
                    continue;
                }
                if !has_general_neg {
                    return false;
                }
            }
            out.push(coll_covered_goal(&[*elem], &neg_elems));
        }
    }
    true
}

/// Schedules emptiness checks for a `Range(T)` clause.
pub(crate) fn schedule_range_clause(
    arena: &TypeArena,
    pos_conj: &[TypeId],
    pos_disj: &[TypeId],
    neg: &[TypeId],
    out: &mut Vec<EmptyGoal>,
) -> bool {
    let neg_ranges: Vec<RangeParts> = neg
        .iter()
        .filter_map(|&n| extract_range(arena, n))
        .collect();
    if neg_ranges.is_empty() {
        return false;
    }
    if pos_conj.is_empty() && pos_disj.is_empty() {
        let pending: Vec<EmptyGoal> = neg_ranges
            .iter()
            .rev()
            .filter(|r| !r.finite)
            .map(|r| EmptyGoal::Subtype(arena.any, r.elem))
            .collect();
        if pending.is_empty() {
            return false;
        }
        out.push(EmptyGoal::Any {
            pending,
            memo: None,
        });
        return true;
    }
    let neg_set: FastHashSet<TypeId> = neg.iter().copied().collect();
    if !pos_conj.is_empty() {
        let pos_ranges: Vec<RangeParts> = pos_conj
            .iter()
            .filter_map(|&p| extract_range(arena, p))
            .collect();
        let pos_elems: Vec<TypeId> = pos_ranges.iter().map(|r| r.elem).collect();
        let pos_finite = pos_ranges
            .iter()
            .any(|r| r.finite || is_finite_type(arena, r.elem));
        return push_range_covered(&pos_elems, pos_finite, &neg_ranges, out);
    }
    for &p in pos_disj {
        if neg_set.contains(&p) {
            continue;
        }
        if let Some(rp) = extract_range(arena, p) {
            let pos_finite = rp.finite || is_finite_type(arena, rp.elem);
            if !push_range_covered(&[rp.elem], pos_finite, &neg_ranges, out) {
                return false;
            }
        }
    }
    true
}

fn push_range_covered(
    pos_elems: &[TypeId],
    pos_finite: bool,
    neg_ranges: &[RangeParts],
    out: &mut Vec<EmptyGoal>,
) -> bool {
    let matching_negs: Vec<TypeId> = neg_ranges
        .iter()
        .filter(|n| !n.finite || pos_finite)
        .map(|n| n.elem)
        .collect();
    if matching_negs.is_empty() {
        return false;
    }
    out.push(coll_covered_goal(pos_elems, &matching_negs));
    true
}

fn extract_range(arena: &TypeArena, id: TypeId) -> Option<RangeParts> {
    match arena.get(id) {
        Some(TypeNode::Range { elem, finite }) => Some(RangeParts {
            elem: *elem,
            finite: *finite,
        }),
        _ => None,
    }
}

fn elem_covered_goal(pos_elems: &[TypeId], neg_elem: TypeId) -> EmptyGoal {
    if pos_elems.len() == 1 {
        EmptyGoal::Subtype(pos_elems[0], neg_elem)
    } else {
        EmptyGoal::ConjDiff {
            pos: pos_elems.to_vec(),
            neg: vec![neg_elem],
        }
    }
}

fn coll_covered_goal(pos_elems: &[TypeId], neg_elems: &[TypeId]) -> EmptyGoal {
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

/// Extracts inclusive `(lo, hi)` bounds for a pure contiguous integer interval
/// (`congruence().is_top() && finite_set().is_none()`).
pub(crate) fn pure_int_bounds(arena: &TypeArena, ty: TypeId) -> Option<(Bound, Bound)> {
    let Some(TypeNode::Int(dom)) = arena.get(ty) else {
        return None;
    };
    if !dom.congruence().is_top() || dom.finite_set().is_some() {
        return None;
    }
    match dom.interval() {
        Interval::Empty => None,
        Interval::Range { lo, hi } => Some((lo.clone(), hi.clone())),
    }
}

/// Static max-`hi` segment tree indexing pure integer intervals `(lo, hi, idx)`
/// sorted by `lo` so covering-interval queries run in `O(log N + k log N)`.
pub(crate) struct PureIntCoverIndex {
    entries: Vec<(Bound, Bound, usize)>,
    size: usize,
    max_hi: Vec<Bound>,
}

impl PureIntCoverIndex {
    pub(crate) fn new(mut entries: Vec<(Bound, Bound, usize)>) -> Self {
        if entries.is_empty() {
            return Self {
                entries,
                size: 0,
                max_hi: Vec::new(),
            };
        }
        entries.sort_by(|a, b| a.0.cmp(&b.0));
        let size = entries.len().next_power_of_two();
        let mut max_hi = vec![Bound::NegInf; 2 * size];
        for (i, e) in entries.iter().enumerate() {
            max_hi[size + i] = e.1.clone();
        }
        for i in (1..size).rev() {
            let (l, r) = (&max_hi[2 * i], &max_hi[2 * i + 1]);
            max_hi[i] = if l >= r { l.clone() } else { r.clone() };
        }
        Self {
            entries,
            size,
            max_hi,
        }
    }

    pub(crate) fn any_covering(&self, lo: &Bound, hi: &Bound) -> bool {
        if self.size == 0 {
            return false;
        }
        let upper = self.entries.partition_point(|e| e.0 <= *lo);
        if upper == 0 {
            return false;
        }
        let mut stack = vec![(1usize, 0usize, self.size)];
        while let Some((node, l, r)) = stack.pop() {
            if l >= upper || self.max_hi[node] < *hi {
                continue;
            }
            if r - l == 1 {
                return true;
            }
            let mid = (l + r) / 2;
            if mid < upper {
                stack.push((2 * node + 1, mid, r));
            }
            stack.push((2 * node, l, mid));
        }
        false
    }

    pub(crate) fn collect_covering(&self, lo: &Bound, hi: &Bound, out: &mut Vec<usize>) {
        out.clear();
        if self.size == 0 {
            return;
        }
        let upper = self.entries.partition_point(|e| e.0 <= *lo);
        if upper == 0 {
            return;
        }
        let mut stack = vec![(1usize, 0usize, self.size)];
        while let Some((node, l, r)) = stack.pop() {
            if l >= upper || self.max_hi[node] < *hi {
                continue;
            }
            if r - l == 1 {
                out.push(self.entries[l].2);
                continue;
            }
            let mid = (l + r) / 2;
            if mid < upper {
                stack.push((2 * node + 1, mid, r));
            }
            stack.push((2 * node, l, mid));
        }
    }
}

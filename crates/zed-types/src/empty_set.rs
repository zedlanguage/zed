//! Iterative semantic emptiness rules for `Set(T)` (including self-map
//! `Morphism`/`Fn` intersections and subtyping per `design/04-01 §4.3`) and
//! `Range(T)` with finiteness monotonicity.

use zed_domains::Bound;
use zed_hash::FastHashSet;

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::coll_rules::is_provably_infinite_domain;
use crate::empty::EmptyGoal;
use crate::empty_coll::{coll_covered_goal, elem_covered_goal};
use crate::empty_fast::{
    ConjFiniteness, PureIntCoverIndex, classify_conj_finiteness, pure_int_bounds,
};

#[derive(Clone, Copy)]
struct SetConstraint {
    guarantee: TypeId,
    bound_a: TypeId,
    bound_b: Option<TypeId>,
    finite: bool,
}

impl SetConstraint {
    fn from_set(arena: &TypeArena, elem: TypeId) -> Self {
        Self {
            guarantee: arena.never,
            bound_a: elem,
            bound_b: None,
            finite: false,
        }
    }
}

#[derive(Clone, Copy)]
struct RangeParts {
    elem: TypeId,
    finite: bool,
}

fn extract_set_constraint(arena: &TypeArena, id: TypeId) -> Option<SetConstraint> {
    match arena.get(id)? {
        TypeNode::Set(elem) => Some(SetConstraint::from_set(arena, *elem)),
        TypeNode::Morphism {
            guarantee,
            permission,
            val,
            finite,
        } => Some(SetConstraint {
            guarantee: *guarantee,
            bound_a: *permission,
            bound_b: Some(*val),
            finite: *finite,
        }),
        TypeNode::Fn { params, ret } if params.len() == 1 => Some(SetConstraint {
            guarantee: params[0],
            bound_a: *ret,
            bound_b: None,
            finite: false,
        }),
        _ => None,
    }
}

/// Schedules emptiness checks for a `Set(T)` clause (including cross-carrier
/// `Set(T) & (T -> T)` and `Set(T) <: (T ->? T)` / `Fn` rules).
pub(crate) fn schedule_set_clause(
    arena: &TypeArena,
    pos_conj: &[TypeId],
    pos_disj: &[TypeId],
    neg: &[TypeId],
    out: &mut Vec<EmptyGoal>,
) -> bool {
    let is_universe = pos_conj.is_empty() && pos_disj.is_empty();
    if !is_universe
        && !pos_conj
            .iter()
            .chain(pos_disj.iter())
            .any(|&p| matches!(arena.get(p), Some(TypeNode::Set(_))))
    {
        return true;
    }
    let neg_cons: Vec<SetConstraint> = neg
        .iter()
        .filter_map(|&n| extract_set_constraint(arena, n))
        .collect();
    if is_universe {
        return schedule_universe_minus_sets(arena, &neg_cons, out);
    }
    if !pos_conj.is_empty() {
        let pos_cons: Vec<SetConstraint> = pos_conj
            .iter()
            .filter_map(|&p| extract_set_constraint(arena, p))
            .collect();
        out.push(set_conj_goal(arena, &pos_cons, &neg_cons));
        return true;
    }
    if neg_cons.is_empty() {
        return false;
    }
    let neg_set: FastHashSet<TypeId> = neg.iter().copied().collect();
    let all_pure_set_negs = neg
        .iter()
        .all(|&n| matches!(arena.get(n), Some(TypeNode::Set(_))));
    if all_pure_set_negs {
        return schedule_pure_set_disj(arena, pos_disj, &neg_set, &neg_cons, out);
    }
    for &p in pos_disj {
        if neg_set.contains(&p) {
            continue;
        }
        if let Some(TypeNode::Set(elem)) = arena.get(p) {
            out.push(set_conj_goal(
                arena,
                &[SetConstraint::from_set(arena, *elem)],
                &neg_cons,
            ));
        }
    }
    true
}

fn schedule_universe_minus_sets(
    arena: &TypeArena,
    neg_cons: &[SetConstraint],
    out: &mut Vec<EmptyGoal>,
) -> bool {
    let pending: Vec<EmptyGoal> = neg_cons
        .iter()
        .rev()
        .filter(|n| !n.finite)
        .map(|n| {
            let mut parts = vec![
                EmptyGoal::Subtype(arena.any, n.bound_a),
                EmptyGoal::EmptyType(n.guarantee),
            ];
            if let Some(b) = n.bound_b {
                parts.push(EmptyGoal::Subtype(arena.any, b));
            }
            EmptyGoal::All {
                pending: parts,
                memo: None,
            }
        })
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

fn schedule_pure_set_disj(
    arena: &TypeArena,
    pos_disj: &[TypeId],
    neg_set: &FastHashSet<TypeId>,
    neg_cons: &[SetConstraint],
    out: &mut Vec<EmptyGoal>,
) -> bool {
    let neg_elems: Vec<TypeId> = neg_cons.iter().map(|n| n.bound_a).collect();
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

fn set_conj_goal(
    arena: &TypeArena,
    pos_cons: &[SetConstraint],
    neg_cons: &[SetConstraint],
) -> EmptyGoal {
    let mut ls: Vec<TypeId> = pos_cons
        .iter()
        .map(|c| c.guarantee)
        .filter(|&l| l != arena.never)
        .collect();
    ls.sort_unstable();
    ls.dedup();
    let mut us: Vec<TypeId> = Vec::with_capacity(pos_cons.len() * 2);
    for c in pos_cons {
        us.push(c.bound_a);
        if let Some(b) = c.bound_b {
            us.push(b);
        }
    }
    us.sort_unstable();
    us.dedup();
    let explicit_finite = pos_cons.iter().any(|c| c.finite);
    if explicit_finite && ls.iter().any(|&l| is_provably_infinite_domain(arena, l)) {
        return EmptyGoal::All {
            pending: Vec::new(),
            memo: None,
        };
    }
    let pos_fin = classify_conj_finiteness(arena, explicit_finite, &us);
    let mut or_goals: Vec<EmptyGoal> = Vec::new();
    for &li in &ls {
        for &uj in &us {
            if li != uj {
                or_goals.push(EmptyGoal::Negate(Box::new(EmptyGoal::Subtype(li, uj))));
            }
        }
    }
    for &n in neg_cons {
        or_goals.push(set_sub_goal(&ls, &us, pos_fin, n));
    }
    if neg_cons.len() > 1 && neg_cons.iter().any(|n| n.guarantee != arena.never) {
        or_goals.push(EmptyGoal::ConservativeFalse(
            "multi-negative set-morphism disjunction cover",
        ));
    }
    or_goals.reverse();
    EmptyGoal::Any {
        pending: or_goals,
        memo: None,
    }
}

fn set_sub_goal(
    ls: &[TypeId],
    us: &[TypeId],
    pos_fin: ConjFiniteness,
    n: SetConstraint,
) -> EmptyGoal {
    let all_l_empty: Vec<EmptyGoal> = ls.iter().rev().map(|&l| EmptyGoal::EmptyType(l)).collect();
    let empty_set_only = EmptyGoal::All {
        pending: vec![
            EmptyGoal::EmptyType(n.guarantee),
            EmptyGoal::ConjDiff {
                pos: us.to_vec(),
                neg: Vec::new(),
            },
            EmptyGoal::All {
                pending: all_l_empty,
                memo: None,
            },
        ],
        memo: None,
    };
    if n.finite && pos_fin == ConjFiniteness::ProvablyInfinite {
        return empty_set_only;
    }
    let guar_ok = if ls.is_empty() {
        EmptyGoal::EmptyType(n.guarantee)
    } else {
        EmptyGoal::ConjDiff {
            pos: vec![n.guarantee],
            neg: ls.to_vec(),
        }
    };
    let mut general_parts = Vec::with_capacity(4);
    if n.finite && pos_fin == ConjFiniteness::Unknown {
        general_parts.push(EmptyGoal::ConservativeFalse(
            "unproven finite-domain set-morphism cover",
        ));
    }
    general_parts.push(elem_covered_goal(us, n.bound_a));
    general_parts.push(guar_ok);
    if let Some(b) = n.bound_b {
        general_parts.push(elem_covered_goal(us, b));
    }
    EmptyGoal::Any {
        pending: vec![
            EmptyGoal::All {
                pending: general_parts,
                memo: None,
            },
            empty_set_only,
        ],
        memo: None,
    }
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
        let explicit_finite = pos_ranges.iter().any(|r| r.finite);
        let pos_fin = classify_conj_finiteness(arena, explicit_finite, &pos_elems);
        return push_range_covered(&pos_elems, pos_fin, &neg_ranges, out);
    }
    for &p in pos_disj {
        if neg_set.contains(&p) {
            continue;
        }
        if let Some(rp) = extract_range(arena, p) {
            let pos_fin = classify_conj_finiteness(arena, rp.finite, &[rp.elem]);
            if !push_range_covered(&[rp.elem], pos_fin, &neg_ranges, out) {
                return false;
            }
        }
    }
    true
}

fn push_range_covered(
    pos_elems: &[TypeId],
    pos_fin: ConjFiniteness,
    neg_ranges: &[RangeParts],
    out: &mut Vec<EmptyGoal>,
) -> bool {
    let mut pending: Vec<EmptyGoal> = Vec::new();
    for n in neg_ranges {
        if !n.finite || pos_fin == ConjFiniteness::ProvablyFinite {
            pending.push(elem_covered_goal(pos_elems, n.elem));
        } else if pos_fin == ConjFiniteness::Unknown {
            pending.push(EmptyGoal::All {
                pending: vec![
                    EmptyGoal::ConservativeFalse("unproven finite-domain range cover"),
                    elem_covered_goal(pos_elems, n.elem),
                ],
                memo: None,
            });
        }
    }
    if pending.is_empty() {
        return false;
    }
    if pending.len() > 1 {
        pending.push(EmptyGoal::ConservativeFalse(
            "multi-negative range disjunction cover",
        ));
    }
    pending.reverse();
    out.push(EmptyGoal::Any {
        pending,
        memo: None,
    });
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

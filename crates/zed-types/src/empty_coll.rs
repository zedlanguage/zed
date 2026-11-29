//! Iterative semantic emptiness rules for covariant collections (`Array`, `Set`)
//! and morphisms (`K -> V` exact and `K ->? V` partial).

use zed_hash::FastHashSet;

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::empty::EmptyGoal;

/// Unary covariant collection kind (`Array` or `Set`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CollKind {
    Array,
    Set,
}

/// Schedules emptiness checks for an `Array` or `Set` clause.
pub(crate) fn schedule_coll_clause(
    arena: &TypeArena,
    kind: CollKind,
    pos_conj: &[TypeId],
    pos_disj: &[TypeId],
    neg: &[TypeId],
    out: &mut Vec<EmptyGoal>,
) -> bool {
    let neg_elems: Vec<TypeId> = neg
        .iter()
        .filter_map(|&n| extract_coll_elem(arena, kind, n))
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
            .filter_map(|&p| extract_coll_elem(arena, kind, p))
            .collect();
        out.push(coll_covered_goal(pos_elems, &neg_elems));
        return true;
    }
    for &p in pos_disj {
        if neg_set.contains(&p) {
            continue;
        }
        if let Some(elem) = extract_coll_elem(arena, kind, p) {
            out.push(coll_covered_goal(vec![elem], &neg_elems));
        }
    }
    true
}

fn extract_coll_elem(arena: &TypeArena, kind: CollKind, id: TypeId) -> Option<TypeId> {
    match (kind, arena.get(id)?) {
        (CollKind::Array, TypeNode::Array(e)) | (CollKind::Set, TypeNode::Set(e)) => Some(*e),
        _ => None,
    }
}

fn coll_covered_goal(pos_elems: Vec<TypeId>, neg_elems: &[TypeId]) -> EmptyGoal {
    let pending = neg_elems
        .iter()
        .rev()
        .map(|&f| {
            if pos_elems.len() == 1 {
                EmptyGoal::Subtype(pos_elems[0], f)
            } else {
                EmptyGoal::ConjDiff {
                    pos: pos_elems.clone(),
                    neg: vec![f],
                }
            }
        })
        .collect();
    EmptyGoal::Any {
        pending,
        memo: None,
    }
}

/// Schedules emptiness checks for a `Morphism` (`K -> V` / `K ->? V`) clause.
pub(crate) fn schedule_map_clause(
    arena: &TypeArena,
    pos_conj: &[TypeId],
    pos_disj: &[TypeId],
    neg: &[TypeId],
    out: &mut Vec<EmptyGoal>,
) -> bool {
    let neg_maps: Vec<(TypeId, TypeId, bool)> = neg
        .iter()
        .filter_map(|&n| extract_morphism(arena, n))
        .collect();
    if pos_conj.is_empty() && pos_disj.is_empty() {
        let pending: Vec<EmptyGoal> = neg_maps
            .iter()
            .rev()
            .filter(|&&(_, _, partial)| partial)
            .map(|&(k, v, _)| EmptyGoal::All {
                pending: vec![
                    EmptyGoal::Subtype(arena.any, v),
                    EmptyGoal::Subtype(arena.any, k),
                ],
                memo: None,
            })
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
        let pos_maps: Vec<(TypeId, TypeId, bool)> = pos_conj
            .iter()
            .filter_map(|&p| extract_morphism(arena, p))
            .collect();
        out.push(map_conj_goal(&pos_maps, &neg_maps));
        return true;
    }
    for &p in pos_disj {
        if neg_set.contains(&p) {
            continue;
        }
        if let Some((key, val, partial)) = extract_morphism(arena, p) {
            out.push(map_single_goal(key, val, partial, &neg_maps));
        }
    }
    true
}

fn extract_morphism(arena: &TypeArena, id: TypeId) -> Option<(TypeId, TypeId, bool)> {
    match arena.get(id)? {
        TypeNode::Morphism { key, val, partial } => Some((*key, *val, *partial)),
        _ => None,
    }
}

fn map_single_goal(
    k1: TypeId,
    v1: TypeId,
    p1: bool,
    neg_maps: &[(TypeId, TypeId, bool)],
) -> EmptyGoal {
    let mut or_goals: Vec<EmptyGoal> = Vec::with_capacity(neg_maps.len() + 1);
    if !p1 {
        or_goals.push(EmptyGoal::All {
            pending: vec![
                EmptyGoal::EmptyType(v1),
                EmptyGoal::Negate(Box::new(EmptyGoal::EmptyType(k1))),
            ],
            memo: None,
        });
    }
    for &(k2, v2, p2) in neg_maps {
        or_goals.push(map_sub_goal(k1, v1, p1, k2, v2, p2));
    }
    or_goals.reverse();
    EmptyGoal::Any {
        pending: or_goals,
        memo: None,
    }
}

fn map_sub_goal(k1: TypeId, v1: TypeId, p1: bool, k2: TypeId, v2: TypeId, p2: bool) -> EmptyGoal {
    let val_or_empty = EmptyGoal::Any {
        pending: vec![EmptyGoal::Subtype(v1, v2), EmptyGoal::EmptyType(k1)],
        memo: None,
    };
    match (p1, p2) {
        (false, false) => EmptyGoal::All {
            pending: vec![
                val_or_empty,
                EmptyGoal::Subtype(k2, k1),
                EmptyGoal::Subtype(k1, k2),
            ],
            memo: None,
        },
        (false, true) => EmptyGoal::All {
            pending: vec![val_or_empty, EmptyGoal::Subtype(k1, k2)],
            memo: None,
        },
        (true, true) => EmptyGoal::Any {
            pending: vec![
                EmptyGoal::All {
                    pending: vec![val_or_empty, EmptyGoal::Subtype(k1, k2)],
                    memo: None,
                },
                EmptyGoal::EmptyType(v1),
            ],
            memo: None,
        },
        (true, false) => EmptyGoal::All {
            pending: vec![
                EmptyGoal::Any {
                    pending: vec![EmptyGoal::EmptyType(v1), EmptyGoal::EmptyType(k1)],
                    memo: None,
                },
                EmptyGoal::EmptyType(k2),
            ],
            memo: None,
        },
    }
}

fn map_conj_goal(
    pos_maps: &[(TypeId, TypeId, bool)],
    neg_maps: &[(TypeId, TypeId, bool)],
) -> EmptyGoal {
    if pos_maps.len() == 1 {
        let (k, v, p) = pos_maps[0];
        return map_single_goal(k, v, p, neg_maps);
    }
    let exact_keys: Vec<TypeId> = pos_maps
        .iter()
        .filter(|&&(_, _, partial)| !partial)
        .map(|&(k, _, _)| k)
        .collect();
    let all_keys: Vec<TypeId> = pos_maps.iter().map(|&(k, _, _)| k).collect();
    let all_vals: Vec<TypeId> = pos_maps.iter().map(|&(_, v, _)| v).collect();
    let mut or_goals: Vec<EmptyGoal> = Vec::new();
    if let Some(&ke) = exact_keys.first() {
        push_exact_conj_conflicts(ke, &exact_keys[1..], &all_keys, &all_vals, &mut or_goals);
    }
    for &(k2, v2, p2) in neg_maps {
        if let Some(goal) = map_conj_sub_goal(
            exact_keys.first().copied(),
            &all_keys,
            &all_vals,
            k2,
            v2,
            p2,
        ) {
            or_goals.push(goal);
        }
    }
    or_goals.reverse();
    EmptyGoal::Any {
        pending: or_goals,
        memo: None,
    }
}

fn push_exact_conj_conflicts(
    ke: TypeId,
    other_exact: &[TypeId],
    all_keys: &[TypeId],
    all_vals: &[TypeId],
    out: &mut Vec<EmptyGoal>,
) {
    for &ko in other_exact {
        out.push(EmptyGoal::Negate(Box::new(EmptyGoal::Subtype(ke, ko))));
        out.push(EmptyGoal::Negate(Box::new(EmptyGoal::Subtype(ko, ke))));
    }
    for &ku in all_keys {
        out.push(EmptyGoal::Negate(Box::new(EmptyGoal::Subtype(ke, ku))));
    }
    out.push(EmptyGoal::All {
        pending: vec![
            EmptyGoal::ConjDiff {
                pos: all_vals.to_vec(),
                neg: Vec::new(),
            },
            EmptyGoal::Negate(Box::new(EmptyGoal::EmptyType(ke))),
        ],
        memo: None,
    });
}

fn map_conj_sub_goal(
    exact_key: Option<TypeId>,
    all_keys: &[TypeId],
    all_vals: &[TypeId],
    k2: TypeId,
    v2: TypeId,
    p2: bool,
) -> Option<EmptyGoal> {
    if let Some(ke) = exact_key {
        let key_ok = if p2 {
            EmptyGoal::Subtype(ke, k2)
        } else {
            EmptyGoal::All {
                pending: vec![EmptyGoal::Subtype(k2, ke), EmptyGoal::Subtype(ke, k2)],
                memo: None,
            }
        };
        let val_ok = EmptyGoal::Any {
            pending: vec![
                EmptyGoal::ConjDiff {
                    pos: all_vals.to_vec(),
                    neg: vec![v2],
                },
                EmptyGoal::EmptyType(ke),
            ],
            memo: None,
        };
        return Some(EmptyGoal::All {
            pending: vec![val_ok, key_ok],
            memo: None,
        });
    }
    let empty_domain = EmptyGoal::Any {
        pending: vec![
            EmptyGoal::ConjDiff {
                pos: all_vals.to_vec(),
                neg: Vec::new(),
            },
            EmptyGoal::ConjDiff {
                pos: all_keys.to_vec(),
                neg: Vec::new(),
            },
        ],
        memo: None,
    };
    if !p2 {
        return Some(EmptyGoal::All {
            pending: vec![empty_domain, EmptyGoal::EmptyType(k2)],
            memo: None,
        });
    }
    Some(EmptyGoal::Any {
        pending: vec![
            EmptyGoal::All {
                pending: vec![
                    EmptyGoal::ConjDiff {
                        pos: all_vals.to_vec(),
                        neg: vec![v2],
                    },
                    EmptyGoal::ConjDiff {
                        pos: all_keys.to_vec(),
                        neg: vec![k2],
                    },
                ],
                memo: None,
            },
            empty_domain,
        ],
        memo: None,
    })
}

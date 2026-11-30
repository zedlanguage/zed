//! Iterative semantic emptiness and subtyping rules for two-bound morphisms
//! `(L .. U) -> V` and finite maps `Map(K, V)`.

use zed_hash::FastHashSet;

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::coll_rules::{is_finite_type, is_provably_infinite_domain};
use crate::empty::EmptyGoal;
use crate::empty_coll::{PureIntCoverIndex, pure_int_bounds};

#[derive(Clone, Copy)]
struct MorphParts {
    guarantee: TypeId,
    permission: TypeId,
    val: TypeId,
    finite: bool,
}

/// Schedules emptiness checks for a `Morphism` / `Map` DNF clause.
pub(crate) fn schedule_map_clause(
    arena: &TypeArena,
    pos_conj: &[TypeId],
    pos_disj: &[TypeId],
    neg: &[TypeId],
    out: &mut Vec<EmptyGoal>,
) -> bool {
    let neg_maps: Vec<MorphParts> = neg
        .iter()
        .filter_map(|&n| extract_morphism(arena, n))
        .collect();
    if pos_conj.is_empty() && pos_disj.is_empty() {
        return schedule_universe_minus_maps(arena, &neg_maps, out);
    }
    let neg_set: FastHashSet<TypeId> = neg.iter().copied().collect();
    if !pos_conj.is_empty() {
        let pos_maps: Vec<MorphParts> = pos_conj
            .iter()
            .filter_map(|&p| extract_morphism(arena, p))
            .collect();
        out.push(map_conj_goal(arena, &pos_maps, &neg_maps));
        return true;
    }
    let mut int_entries = Vec::new();
    let mut other_negs: Vec<MorphParts> = Vec::new();
    let mut rep_guar_never: Option<MorphParts> = None;
    for (idx, &nm) in neg_maps.iter().enumerate() {
        if nm.guarantee == arena.never {
            if rep_guar_never.is_none() {
                rep_guar_never = Some(nm);
            }
            if let Some((lo, hi)) = pure_int_bounds(arena, nm.permission) {
                int_entries.push((lo, hi, idx));
                continue;
            }
        }
        other_negs.push(nm);
    }
    let has_other_guar_never = other_negs.iter().any(|nm| nm.guarantee == arena.never);
    let int_index = PureIntCoverIndex::new(int_entries);
    let mut hits = Vec::new();
    let mut filtered_negs = Vec::new();
    for &p in pos_disj {
        if neg_set.contains(&p) {
            continue;
        }
        if let Some(mp) = extract_morphism(arena, p) {
            let neg_slice: &[MorphParts] = if mp.guarantee == arena.never
                && let Some((lo, hi)) = pure_int_bounds(arena, mp.permission)
            {
                int_index.collect_covering(&lo, &hi, &mut hits);
                filtered_negs.clear();
                filtered_negs.extend(hits.iter().map(|&i| neg_maps[i]));
                filtered_negs.extend(other_negs.iter().copied());
                if hits.is_empty()
                    && !has_other_guar_never
                    && let Some(rep) = rep_guar_never
                {
                    filtered_negs.push(rep);
                }
                &filtered_negs
            } else {
                &neg_maps
            };
            out.push(map_single_goal(arena, mp, neg_slice));
        }
    }
    true
}

fn schedule_universe_minus_maps(
    arena: &TypeArena,
    neg_maps: &[MorphParts],
    out: &mut Vec<EmptyGoal>,
) -> bool {
    let pending: Vec<EmptyGoal> = neg_maps
        .iter()
        .rev()
        .filter(|m| !m.finite)
        .map(|m| EmptyGoal::All {
            pending: vec![
                EmptyGoal::Subtype(arena.any, m.val),
                EmptyGoal::Subtype(arena.any, m.permission),
                EmptyGoal::EmptyType(m.guarantee),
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
    true
}

fn extract_morphism(arena: &TypeArena, id: TypeId) -> Option<MorphParts> {
    match arena.get(id)? {
        TypeNode::Morphism {
            guarantee,
            permission,
            val,
            finite,
        } => Some(MorphParts {
            guarantee: *guarantee,
            permission: *permission,
            val: *val,
            finite: *finite,
        }),
        _ => None,
    }
}

fn map_single_goal(arena: &TypeArena, p: MorphParts, neg_maps: &[MorphParts]) -> EmptyGoal {
    let mut or_goals: Vec<EmptyGoal> = Vec::with_capacity(neg_maps.len() + 3);
    // 1. Self-emptiness of `M(L1, U1, V1, f1)`:
    //    (a) `L1` not subset of `U1`
    or_goals.push(EmptyGoal::Negate(Box::new(EmptyGoal::Subtype(
        p.guarantee,
        p.permission,
    ))));
    //    (b) `V1` empty while `L1` non-empty
    or_goals.push(EmptyGoal::All {
        pending: vec![
            EmptyGoal::EmptyType(p.val),
            EmptyGoal::Negate(Box::new(EmptyGoal::EmptyType(p.guarantee))),
        ],
        memo: None,
    });
    //    (c) `finite` requested while `L1` is provably infinite
    if p.finite && is_provably_infinite_domain(arena, p.guarantee) {
        return EmptyGoal::All {
            pending: Vec::new(),
            memo: None,
        };
    }
    // 2. Covered by one of the negative morphisms:
    for &n in neg_maps {
        or_goals.push(map_sub_goal(arena, p, n));
    }
    or_goals.reverse();
    EmptyGoal::Any {
        pending: or_goals,
        memo: None,
    }
}

fn map_sub_goal(arena: &TypeArena, p: MorphParts, n: MorphParts) -> EmptyGoal {
    // Empty-map singleton case: `L1 == never && (U1 == never || V1 == never)`
    // is covered iff `L2 == never`.
    let empty_map_only = EmptyGoal::All {
        pending: vec![
            EmptyGoal::EmptyType(n.guarantee),
            EmptyGoal::Any {
                pending: vec![
                    EmptyGoal::EmptyType(p.val),
                    EmptyGoal::EmptyType(p.permission),
                ],
                memo: None,
            },
            EmptyGoal::EmptyType(p.guarantee),
        ],
        memo: None,
    };

    let finite_ok = !n.finite || p.finite || is_finite_type(arena, p.permission);
    if !finite_ok {
        return empty_map_only;
    }

    let general = EmptyGoal::All {
        pending: vec![
            EmptyGoal::Subtype(p.val, n.val),
            EmptyGoal::Subtype(p.permission, n.permission),
            EmptyGoal::Subtype(n.guarantee, p.guarantee),
        ],
        memo: None,
    };
    EmptyGoal::Any {
        pending: vec![general, empty_map_only],
        memo: None,
    }
}

fn map_conj_goal(arena: &TypeArena, pos_maps: &[MorphParts], neg_maps: &[MorphParts]) -> EmptyGoal {
    if pos_maps.len() == 1 {
        return map_single_goal(arena, pos_maps[0], neg_maps);
    }
    // Exact closure under finite intersection:
    // ⋂ M(L_i, U_i, V_i, f_i) = M(⋃ L_i, ⋂ U_i, ⋂ V_i, ⋁ f_i).
    let ls: Vec<TypeId> = pos_maps.iter().map(|m| m.guarantee).collect();
    let us: Vec<TypeId> = pos_maps.iter().map(|m| m.permission).collect();
    let vs: Vec<TypeId> = pos_maps.iter().map(|m| m.val).collect();
    let pos_finite = pos_maps.iter().any(|m| m.finite);

    if pos_finite && ls.iter().any(|&l| is_provably_infinite_domain(arena, l)) {
        return EmptyGoal::All {
            pending: Vec::new(),
            memo: None,
        };
    }

    let mut or_goals: Vec<EmptyGoal> = Vec::new();
    // (a) `(⋃ L_i) ⊄ (⋂ U_j)` iff `∃ i, j: L_i ⊄ U_j`.
    // Filter trivial `L_i == never` (all `Map(K, V)` types) and `U_j == any`,
    // then deduplicate before checking pairs. Rule 4 complexity: for `Map`
    // intersections `ls_uniq` is empty (`0` goals); for `k` distinct non-trivial
    // two-bound morphisms without arena mutation, checking `∀ i, j: L_i <: U_j`
    // has an exact `|ls_uniq| * |us_uniq|` lower bound over incomparable sets.
    let mut ls_uniq: Vec<TypeId> = ls.iter().copied().filter(|&l| l != arena.never).collect();
    let mut us_uniq: Vec<TypeId> = us.iter().copied().filter(|&u| u != arena.any).collect();
    ls_uniq.sort_unstable();
    ls_uniq.dedup();
    us_uniq.sort_unstable();
    us_uniq.dedup();
    for &li in &ls_uniq {
        for &uj in &us_uniq {
            if li != uj {
                or_goals.push(EmptyGoal::Negate(Box::new(EmptyGoal::Subtype(li, uj))));
            }
        }
    }
    // (b) `(⋂ V_i) == ∅` while `(⋃ L_i) != ∅`
    let any_l_nonempty: Vec<EmptyGoal> = ls
        .iter()
        .rev()
        .map(|&l| EmptyGoal::Negate(Box::new(EmptyGoal::EmptyType(l))))
        .collect();
    or_goals.push(EmptyGoal::All {
        pending: vec![
            EmptyGoal::ConjDiff {
                pos: vs.clone(),
                neg: Vec::new(),
            },
            EmptyGoal::Any {
                pending: any_l_nonempty,
                memo: None,
            },
        ],
        memo: None,
    });

    let u_conj_finite = us.iter().any(|&u| is_finite_type(arena, u));
    for &n in neg_maps {
        or_goals.push(map_conj_sub_goal(
            &ls,
            &us,
            &vs,
            pos_finite || u_conj_finite,
            n,
        ));
    }
    or_goals.reverse();
    EmptyGoal::Any {
        pending: or_goals,
        memo: None,
    }
}

fn map_conj_sub_goal(
    ls: &[TypeId],
    us: &[TypeId],
    vs: &[TypeId],
    pos_is_finite: bool,
    n: MorphParts,
) -> EmptyGoal {
    let all_l_empty: Vec<EmptyGoal> = ls.iter().rev().map(|&l| EmptyGoal::EmptyType(l)).collect();
    let empty_map_only = EmptyGoal::All {
        pending: vec![
            EmptyGoal::EmptyType(n.guarantee),
            EmptyGoal::Any {
                pending: vec![
                    EmptyGoal::ConjDiff {
                        pos: vs.to_vec(),
                        neg: Vec::new(),
                    },
                    EmptyGoal::ConjDiff {
                        pos: us.to_vec(),
                        neg: Vec::new(),
                    },
                ],
                memo: None,
            },
            EmptyGoal::All {
                pending: all_l_empty,
                memo: None,
            },
        ],
        memo: None,
    };
    if n.finite && !pos_is_finite {
        return empty_map_only;
    }
    let general = EmptyGoal::All {
        pending: vec![
            EmptyGoal::ConjDiff {
                pos: vs.to_vec(),
                neg: vec![n.val],
            },
            EmptyGoal::ConjDiff {
                pos: us.to_vec(),
                neg: vec![n.permission],
            },
            EmptyGoal::ConjDiff {
                pos: vec![n.guarantee],
                neg: ls.to_vec(),
            },
        ],
        memo: None,
    };
    EmptyGoal::Any {
        pending: vec![general, empty_map_only],
        memo: None,
    }
}

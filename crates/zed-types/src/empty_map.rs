//! Iterative semantic emptiness and subtyping rules for two-bound morphisms
//! `(L .. U) -> V` and finite maps `Map(K, V)`.

use zed_hash::FastHashSet;

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::coll_rules::is_provably_infinite_domain;
use crate::empty::EmptyGoal;
use crate::empty_fast::{
    ConjFiniteness, PureIntCoverIndex, classify_conj_finiteness, pure_int_bounds,
};

#[derive(Clone, Copy)]
struct MorphParts {
    guarantee: TypeId,
    permission: TypeId,
    val: TypeId,
    finite: bool,
    bimap: bool,
    inv_guarantee: TypeId,
}

/// Schedules emptiness checks for a `Morphism` / `Map` DNF clause (including
/// the collection-to-callable bridge `Morphism(L, U, V) <: Fn([P], R)`).
pub(crate) fn schedule_map_clause(
    arena: &TypeArena,
    pos_conj: &[TypeId],
    pos_disj: &[TypeId],
    neg: &[TypeId],
    out: &mut Vec<EmptyGoal>,
) -> bool {
    let is_universe = pos_conj.is_empty() && pos_disj.is_empty();
    if !is_universe
        && !pos_conj.iter().chain(pos_disj.iter()).any(|&p| {
            matches!(
                arena.get(p),
                Some(TypeNode::Morphism { .. } | TypeNode::BiMap { .. })
            )
        })
    {
        return true;
    }
    let neg_maps: Vec<MorphParts> = neg
        .iter()
        .filter_map(|&n| extract_morphism(arena, n))
        .collect();
    if is_universe {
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
    schedule_disj_maps(arena, pos_disj, &neg_maps, &neg_set, out);
    true
}

fn schedule_disj_maps(
    arena: &TypeArena,
    pos_disj: &[TypeId],
    neg_maps: &[MorphParts],
    neg_set: &FastHashSet<TypeId>,
    out: &mut Vec<EmptyGoal>,
) {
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
    let has_nonempty_guar = other_negs.iter().any(|nm| nm.guarantee != arena.never);
    let int_index = PureIntCoverIndex::new(int_entries);
    let (mut hits, mut filtered_negs) = (Vec::new(), Vec::new());
    for &p in pos_disj {
        if neg_set.contains(&p)
            || !matches!(
                arena.get(p),
                Some(TypeNode::Morphism { .. } | TypeNode::BiMap { .. })
            )
        {
            continue;
        }
        if let Some(mp) = extract_morphism(arena, p) {
            let neg_slice: &[MorphParts] = if !has_nonempty_guar
                && mp.guarantee == arena.never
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
                neg_maps
            };
            out.push(map_single_goal(arena, mp, neg_slice));
        }
    }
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
            bimap: false,
            inv_guarantee: arena.never,
        }),
        TypeNode::BiMap { key, val, total } => Some(MorphParts {
            guarantee: if *total { *key } else { arena.never },
            permission: *key,
            val: *val,
            finite: true,
            bimap: true,
            inv_guarantee: if *total { *val } else { arena.never },
        }),
        TypeNode::Fn { params, ret } if params.len() == 1 => Some(MorphParts {
            guarantee: params[0],
            permission: arena.any,
            val: *ret,
            finite: false,
            bimap: false,
            inv_guarantee: arena.never,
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
    //    (b) `V1` empty while `L1` non-empty (and symmetrically `K1` empty while `inv_L1` non-empty).
    or_goals.push(EmptyGoal::All {
        pending: vec![
            EmptyGoal::Negate(Box::new(EmptyGoal::EmptyType(p.guarantee))),
            EmptyGoal::EmptyType(p.val),
        ],
        memo: None,
    });
    if p.bimap {
        or_goals.push(EmptyGoal::All {
            pending: vec![
                EmptyGoal::Negate(Box::new(EmptyGoal::EmptyType(p.inv_guarantee))),
                EmptyGoal::EmptyType(p.permission),
            ],
            memo: None,
        });
    }
    //    (c) `finite` requested while `L1` (or `inv_L1` for total BiMap) is provably infinite
    if p.finite
        && (is_provably_infinite_domain(arena, p.guarantee)
            || (p.bimap && is_provably_infinite_domain(arena, p.inv_guarantee)))
    {
        return EmptyGoal::All {
            pending: Vec::new(),
            memo: None,
        };
    }
    // 2. Covered by one of the negative morphisms:
    for &n in neg_maps {
        or_goals.push(map_sub_goal(arena, p, n));
    }
    if neg_maps.len() > 1 {
        or_goals.push(EmptyGoal::ConservativeFalse(
            "multi-negative morphism disjunction cover",
        ));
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
            EmptyGoal::EmptyType(n.inv_guarantee),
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

    if n.bimap && !p.bimap {
        return empty_map_only;
    }
    let pos_fin = classify_conj_finiteness(arena, p.finite, &[p.permission]);
    if n.finite && pos_fin == ConjFiniteness::ProvablyInfinite {
        return empty_map_only;
    }

    let mut general_parts = Vec::with_capacity(5);
    if n.bimap {
        general_parts.push(EmptyGoal::Subtype(n.inv_guarantee, p.inv_guarantee));
    }
    if n.finite && pos_fin == ConjFiniteness::Unknown {
        general_parts.push(EmptyGoal::ConservativeFalse(
            "unproven finite-domain morphism cover",
        ));
    }
    general_parts.push(EmptyGoal::Subtype(p.val, n.val));
    general_parts.push(EmptyGoal::Subtype(p.permission, n.permission));
    general_parts.push(EmptyGoal::Subtype(n.guarantee, p.guarantee));
    let general = EmptyGoal::All {
        pending: general_parts,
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
    let inv_ls: Vec<TypeId> = pos_maps.iter().map(|m| m.inv_guarantee).collect();
    let pos_finite = pos_maps.iter().any(|m| m.finite);
    let pos_bimap = pos_maps.iter().any(|m| m.bimap);

    let inf_l = ls.iter().any(|&l| is_provably_infinite_domain(arena, l));
    let inf_inv = pos_bimap
        && inv_ls
            .iter()
            .any(|&il| is_provably_infinite_domain(arena, il));
    if pos_finite && (inf_l || inf_inv) {
        return EmptyGoal::All {
            pending: Vec::new(),
            memo: None,
        };
    }
    let mut or_goals: Vec<EmptyGoal> = Vec::new();
    // (a) `(⋃ L_i) ⊄ (⋂ U_j)` iff `∃ i, j: L_i ⊄ U_j` (deduplicated non-trivial pairs).
    let mut ls_u: Vec<TypeId> = ls.iter().copied().filter(|&l| l != arena.never).collect();
    let mut us_u: Vec<TypeId> = us.iter().copied().filter(|&u| u != arena.any).collect();
    ls_u.sort_unstable();
    ls_u.dedup();
    us_u.sort_unstable();
    us_u.dedup();
    for &li in &ls_u {
        for &uj in &us_u {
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
            EmptyGoal::Any {
                pending: any_l_nonempty,
                memo: None,
            },
            EmptyGoal::ConjDiff {
                pos: vs.clone(),
                neg: Vec::new(),
            },
        ],
        memo: None,
    });

    let pos_fin = classify_conj_finiteness(arena, pos_finite, &us);
    for &n in neg_maps {
        or_goals.push(map_conj_sub_goal(
            &ls, &us, &vs, &inv_ls, pos_bimap, pos_fin, n,
        ));
    }
    if neg_maps.len() > 1 {
        or_goals.push(EmptyGoal::ConservativeFalse(
            "multi-negative morphism disjunction cover",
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
    inv_ls: &[TypeId],
    pos_bimap: bool,
    pos_fin: ConjFiniteness,
    n: MorphParts,
) -> EmptyGoal {
    let all_l_empty: Vec<EmptyGoal> = ls.iter().rev().map(|&l| EmptyGoal::EmptyType(l)).collect();
    let all_inv_empty: Vec<EmptyGoal> = inv_ls
        .iter()
        .rev()
        .map(|&il| EmptyGoal::EmptyType(il))
        .collect();
    let empty_map_only = EmptyGoal::All {
        pending: vec![
            EmptyGoal::EmptyType(n.inv_guarantee),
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
                pending: all_inv_empty,
                memo: None,
            },
            EmptyGoal::All {
                pending: all_l_empty,
                memo: None,
            },
        ],
        memo: None,
    };
    if (n.bimap && !pos_bimap) || (n.finite && pos_fin == ConjFiniteness::ProvablyInfinite) {
        return empty_map_only;
    }
    let mut general_parts = Vec::with_capacity(5);
    if n.bimap {
        general_parts.push(EmptyGoal::ConjDiff {
            pos: vec![n.inv_guarantee],
            neg: inv_ls.to_vec(),
        });
    }
    if n.finite && pos_fin == ConjFiniteness::Unknown {
        general_parts.push(EmptyGoal::ConservativeFalse(
            "unproven finite-domain morphism conjunction cover",
        ));
    }
    general_parts.push(EmptyGoal::ConjDiff {
        pos: vs.to_vec(),
        neg: vec![n.val],
    });
    general_parts.push(EmptyGoal::ConjDiff {
        pos: us.to_vec(),
        neg: vec![n.permission],
    });
    general_parts.push(EmptyGoal::ConjDiff {
        pos: vec![n.guarantee],
        neg: ls.to_vec(),
    });
    let general = EmptyGoal::All {
        pending: general_parts,
        memo: None,
    };
    EmptyGoal::Any {
        pending: vec![general, empty_map_only],
        memo: None,
    }
}

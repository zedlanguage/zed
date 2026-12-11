//! Tuple orchestration (Catalog Entries 2, 3, 4, 7-unpack, and 8-linear) with
//! `O(1)` coordinate-index lookup and `O(d)` single-coordinate component product.

use std::collections::BTreeMap;

use zed_hash::{FastHashMap, FastHashSet};
use zed_num::Int;

use crate::injective::affine::{AffineRow, check_full_column_rank_affine};
use crate::injective::eval::verify_collision_pair;
use crate::injective::{
    CatalogEntry, CheckMode, CollisionCounterexample, EdgeInvertibility,
    INJECTIVITY_CATALOG_VERSION, InjectivityOutcome, InjectivityWitness, KeyDomain, KeyExpr,
    WitnessDetail, WitnessVal, check_expr_for_active, dropped_or_refuse, expr_depends_on_value,
    referenced_active_coords, wrap_singleton_tuple_outcome,
};

/// Orchestrates Entries 2, 7-unpack, 4-residue, 3-component-product, and 8-affine
/// on a tuple key expression.
pub(crate) fn check_tuple_expr(
    expr: &KeyExpr,
    domains: &[KeyDomain],
    active: &[u32],
    mode: CheckMode,
) -> InjectivityOutcome {
    let mut flat = Vec::new();
    flatten_tuple(expr, &mut flat);

    let mut coord_to_active = vec![usize::MAX; domains.len()];
    for (pos, &c) in active.iter().enumerate() {
        if let Some(slot) = coord_to_active.get_mut(c as usize) {
            *slot = pos;
        }
    }

    if let Some(outcome) = try_tuple_permute(&flat, active, &coord_to_active) {
        return outcome;
    }
    if let [single] = flat.as_slice() {
        let sub = check_expr_for_active(single, domains, active, mode);
        return wrap_singleton_tuple_outcome(expr, sub);
    }
    if let Some(outcome) = try_euclidean_unpack(&flat, domains, active) {
        return outcome;
    }
    let elem_coords: Vec<Vec<u32>> = flat
        .iter()
        .map(|e| referenced_active_coords(e, active))
        .collect();
    if flat.len() >= 2
        && let Some(outcome) = try_single_residue(&flat, &elem_coords, domains, active)
    {
        return outcome;
    }
    if let Some(outcome) = try_component_product(
        expr,
        &flat,
        &elem_coords,
        domains,
        active,
        &coord_to_active,
        mode,
    ) {
        return outcome;
    }
    if let Some(outcome) =
        try_tuple_affine_rank(expr, &flat, domains, active, &coord_to_active, mode)
    {
        return outcome;
    }
    dropped_or_refuse(expr, domains, active, CatalogEntry::TuplePermute, mode)
}

fn flatten_tuple<'a>(expr: &'a KeyExpr, out: &mut Vec<&'a KeyExpr>) {
    let mut stack = vec![expr];
    while let Some(cur) = stack.pop() {
        if let KeyExpr::Tuple(elems) = cur {
            for e in elems.iter().rev() {
                stack.push(e);
            }
        } else {
            out.push(cur);
        }
    }
}

fn try_tuple_permute(
    flat: &[&KeyExpr],
    active: &[u32],
    coord_to_active: &[usize],
) -> Option<InjectivityOutcome> {
    let mut order = Vec::with_capacity(flat.len());
    let mut seen = vec![false; active.len()];
    let mut seen_count = 0usize;
    for elem in flat {
        let KeyExpr::Coord(c) = elem else {
            return None;
        };
        order.push(*c);
        let pos = coord_to_active
            .get(*c as usize)
            .copied()
            .unwrap_or(usize::MAX);
        if pos != usize::MAX && !seen[pos] {
            seen[pos] = true;
            seen_count += 1;
        }
    }
    if seen_count != active.len() {
        return None;
    }
    let is_bijection = order.len() == active.len();
    Some(InjectivityOutcome::Proven(InjectivityWitness {
        catalog_version: INJECTIVITY_CATALOG_VERSION,
        entry: CatalogEntry::TuplePermute,
        invertibility: if is_bijection {
            EdgeInvertibility::Bijective
        } else {
            EdgeInvertibility::Injective
        },
        requires_collision_atom: false,
        sub_witnesses: Vec::new(),
        detail: WitnessDetail::Permutation { order },
    }))
}

fn try_euclidean_unpack(
    flat: &[&KeyExpr],
    domains: &[KeyDomain],
    active: &[u32],
) -> Option<InjectivityOutcome> {
    if !active
        .iter()
        .all(|&c| matches!(domains[c as usize], KeyDomain::Int(_)))
    {
        return None;
    }
    let mut mods_by_key: FastHashMap<(&Int, &KeyExpr), usize> = FastHashMap::default();
    for (j, ej) in flat.iter().enumerate() {
        if let KeyExpr::Mod { inner, modulus } = ej
            && modulus.is_positive()
        {
            mods_by_key.entry((modulus, inner.as_ref())).or_insert(j);
        }
    }
    if mods_by_key.is_empty() {
        return None;
    }
    let mut checked_inners: FastHashSet<&KeyExpr> = FastHashSet::default();
    for ei in flat {
        let KeyExpr::Div {
            inner: d_in,
            divisor,
        } = ei
        else {
            continue;
        };
        if !mods_by_key.contains_key(&(divisor, d_in.as_ref())) {
            continue;
        }
        if !checked_inners.insert(d_in.as_ref()) {
            continue;
        }
        if let InjectivityOutcome::Proven(sub) =
            check_expr_for_active(d_in, domains, active, CheckMode::ProveOnly)
        {
            let unpack = InjectivityWitness {
                catalog_version: INJECTIVITY_CATALOG_VERSION,
                entry: CatalogEntry::EuclideanPackUnpack,
                invertibility: sub.invertibility,
                requires_collision_atom: sub.requires_collision_atom,
                sub_witnesses: vec![sub],
                detail: WitnessDetail::EuclideanUnpack {
                    divisor: divisor.clone(),
                },
            };
            return Some(InjectivityOutcome::Proven(if flat.len() == 2 {
                unpack
            } else {
                wrap_residue(unpack, flat)
            }));
        }
    }
    None
}

fn try_single_residue(
    flat: &[&KeyExpr],
    elem_coords: &[Vec<u32>],
    domains: &[KeyDomain],
    active: &[u32],
) -> Option<InjectivityOutcome> {
    for (idx, elem) in flat.iter().enumerate() {
        if matches!(elem, KeyExpr::Opaque { .. }) || elem_coords[idx].len() < active.len() {
            continue;
        }
        if let InjectivityOutcome::Proven(sub) =
            check_expr_for_active(elem, domains, active, CheckMode::ProveOnly)
        {
            return Some(InjectivityOutcome::Proven(wrap_residue(sub, flat)));
        }
    }
    None
}

struct ComponentPartitions {
    single_elems: Vec<Vec<usize>>,
    multi_groups: BTreeMap<Vec<u32>, Vec<usize>>,
    coord_elem_count: Vec<usize>,
}

fn partition_component_groups(
    flat: &[&KeyExpr],
    elem_coords: &[Vec<u32>],
    active_len: usize,
    coord_to_active: &[usize],
) -> ComponentPartitions {
    let mut single_elems: Vec<Vec<usize>> = vec![Vec::new(); active_len];
    let mut multi_groups: BTreeMap<Vec<u32>, Vec<usize>> = BTreeMap::new();
    let mut coord_elem_count = vec![0usize; active_len];

    for (idx, coords) in elem_coords.iter().enumerate() {
        for &c in coords {
            let pos = coord_to_active[c as usize];
            coord_elem_count[pos] += 1;
        }
        if matches!(flat[idx], KeyExpr::Opaque { .. })
            || coords.is_empty()
            || coords.len() >= active_len
        {
            continue;
        }
        if coords.len() == 1 {
            single_elems[coord_to_active[coords[0] as usize]].push(idx);
        } else {
            multi_groups.entry(coords.clone()).or_default().push(idx);
        }
    }
    ComponentPartitions {
        single_elems,
        multi_groups,
        coord_elem_count,
    }
}

fn try_component_product(
    expr: &KeyExpr,
    flat: &[&KeyExpr],
    elem_coords: &[Vec<u32>],
    domains: &[KeyDomain],
    active: &[u32],
    coord_to_active: &[usize],
    mode: CheckMode,
) -> Option<InjectivityOutcome> {
    let parts = partition_component_groups(flat, elem_coords, active.len(), coord_to_active);
    let mut covered = vec![false; active.len()];
    let mut used_elems = vec![false; flat.len()];
    let mut chosen = Vec::new();

    for (pos, indices) in parts.single_elems.iter().enumerate() {
        if indices.is_empty() {
            continue;
        }
        let group = [active[pos]];
        let isolated = parts.coord_elem_count[pos] == 1;
        if let Some(col) = try_group_elems(
            expr,
            flat,
            indices,
            &group,
            isolated,
            domains,
            coord_to_active,
            mode,
            &mut covered,
            &mut used_elems,
            &mut chosen,
        ) {
            return Some(InjectivityOutcome::Collision(col));
        }
    }

    for (group_coords, indices) in &parts.multi_groups {
        if !group_coords
            .iter()
            .all(|c| !covered[coord_to_active[*c as usize]])
        {
            continue;
        }
        let isolated = group_coords
            .iter()
            .all(|c| parts.coord_elem_count[coord_to_active[*c as usize]] == 1);
        if let Some(col) = try_group_elems(
            expr,
            flat,
            indices,
            group_coords,
            isolated,
            domains,
            coord_to_active,
            mode,
            &mut covered,
            &mut used_elems,
            &mut chosen,
        ) {
            return Some(InjectivityOutcome::Collision(col));
        }
    }
    finalize_component_product(chosen, &covered, &used_elems, flat)
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal component-group witness accumulator mutating coverage slices in place"
)]
fn try_group_elems(
    expr: &KeyExpr,
    flat: &[&KeyExpr],
    indices: &[usize],
    group_coords: &[u32],
    isolated: bool,
    domains: &[KeyDomain],
    coord_to_active: &[usize],
    mode: CheckMode,
    covered: &mut [bool],
    used_elems: &mut [bool],
    chosen: &mut Vec<InjectivityWitness>,
) -> Option<CollisionCounterexample> {
    let sub_mode = if isolated && mode.wants_collision() {
        CheckMode::Full
    } else {
        CheckMode::ProveOnly
    };
    for &ei in indices {
        match check_expr_for_active(flat[ei], domains, group_coords, sub_mode) {
            InjectivityOutcome::Proven(w) => {
                for &c in group_coords {
                    covered[coord_to_active[c as usize]] = true;
                }
                used_elems[ei] = true;
                chosen.push(w);
                return None;
            }
            InjectivityOutcome::Collision(col) => {
                if isolated && let Some(lifted) = lift_component_collision(expr, &col) {
                    return Some(lifted);
                }
            }
            InjectivityOutcome::Refused(_) => {}
        }
    }
    None
}

fn finalize_component_product(
    chosen: Vec<InjectivityWitness>,
    covered: &[bool],
    used_elems: &[bool],
    flat: &[&KeyExpr],
) -> Option<InjectivityOutcome> {
    if chosen.len() < 2 || !covered.iter().all(|&b| b) {
        return None;
    }
    let mut inv = EdgeInvertibility::Bijective;
    let mut req_atom = false;
    for w in &chosen {
        inv = inv.meet(w.invertibility);
        req_atom |= w.requires_collision_atom;
    }
    let prod = InjectivityWitness {
        catalog_version: INJECTIVITY_CATALOG_VERSION,
        entry: CatalogEntry::ComponentProduct,
        invertibility: inv,
        requires_collision_atom: req_atom,
        detail: WitnessDetail::ComponentProduct {
            groups: chosen.len(),
        },
        sub_witnesses: chosen,
    };
    Some(InjectivityOutcome::Proven(
        if used_elems.iter().all(|&u| u) {
            prod
        } else {
            wrap_residue(prod, flat)
        },
    ))
}

fn lift_component_collision(
    full_expr: &KeyExpr,
    col: &CollisionCounterexample,
) -> Option<CollisionCounterexample> {
    let k1 = match &col.first_key {
        WitnessVal::Tuple(v) => v.clone(),
        other => vec![other.clone()],
    };
    let k2 = match &col.second_key {
        WitnessVal::Tuple(v) => v.clone(),
        other => vec![other.clone()],
    };
    verify_collision_pair(full_expr, k1, k2, col.nearest_entry, &col.reason)
}

fn try_tuple_affine_rank(
    expr: &KeyExpr,
    flat: &[&KeyExpr],
    domains: &[KeyDomain],
    active: &[u32],
    coord_to_active: &[usize],
    mode: CheckMode,
) -> Option<InjectivityOutcome> {
    if !active
        .iter()
        .all(|&c| matches!(domains[c as usize], KeyDomain::Int(_)))
    {
        return None;
    }
    let mut rows = Vec::new();
    let mut non_linear = 0usize;
    for elem in flat {
        if let Some(row) = to_affine_row(elem, coord_to_active) {
            rows.push(row);
        } else {
            non_linear += 1;
        }
    }
    if rows.is_empty() {
        return None;
    }
    let rank_mode = if non_linear == 0 {
        mode
    } else {
        CheckMode::ProveOnly
    };
    match check_full_column_rank_affine(expr, &rows, active, domains, rank_mode) {
        InjectivityOutcome::Proven(w) => Some(InjectivityOutcome::Proven(if non_linear == 0 {
            w
        } else {
            wrap_residue(w, flat)
        })),
        InjectivityOutcome::Collision(c) if non_linear == 0 => {
            Some(InjectivityOutcome::Collision(c))
        }
        InjectivityOutcome::Refused(r) if non_linear == 0 => Some(InjectivityOutcome::Refused(r)),
        _ => None,
    }
}

fn to_affine_row(elem: &KeyExpr, coord_to_active: &[usize]) -> Option<AffineRow> {
    match elem {
        KeyExpr::Coord(c) => {
            let &pos = coord_to_active.get(*c as usize)?;
            if pos == usize::MAX {
                Some(AffineRow { terms: Vec::new() })
            } else {
                Some(AffineRow {
                    terms: vec![(pos, Int::one())],
                })
            }
        }
        KeyExpr::ConstInt(_) => Some(AffineRow { terms: Vec::new() }),
        KeyExpr::IntLinear { terms, .. } => {
            let mut merged: BTreeMap<usize, Int> = BTreeMap::new();
            for (c, coeff) in terms {
                let pos = coord_to_active
                    .get(*c as usize)
                    .copied()
                    .unwrap_or(usize::MAX);
                if pos != usize::MAX {
                    let entry = merged.entry(pos).or_insert_with(Int::zero);
                    *entry = entry.add(coeff);
                }
            }
            let out = merged.into_iter().filter(|(_, v)| !v.is_zero()).collect();
            Some(AffineRow { terms: out })
        }
        _ => None,
    }
}

fn wrap_residue(sub: InjectivityWitness, flat: &[&KeyExpr]) -> InjectivityWitness {
    let has_value_dep = flat.iter().any(|e| expr_depends_on_value(e));
    let inv = if has_value_dep {
        EdgeInvertibility::Backlinked
    } else {
        sub.invertibility.meet(EdgeInvertibility::Injective)
    };
    InjectivityWitness {
        catalog_version: INJECTIVITY_CATALOG_VERSION,
        entry: CatalogEntry::WideningResidue,
        invertibility: inv,
        requires_collision_atom: sub.requires_collision_atom,
        sub_witnesses: vec![sub],
        detail: WitnessDetail::Residue {
            output_arity: flat.len(),
        },
    }
}

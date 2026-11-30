//! Exact semantic emptiness reduction for open and closed structural records
//! (`Carrier::Struct`).
//!
//! Uses the exact open-record reduction theorem (an open positive record `P` is
//! covered by `⋃_j N_j` iff it is covered by the open `N_j` whose required
//! fields are a subset of `dom(P)`), partitions `dom(P)` into unmentioned fields
//! (checked for non-emptiness only) and active fields (reduced directly to
//! [`TupleWorkState`] with omitted open-negative fields mapped to `any`).

use std::cmp::Ordering;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::empty::EmptyGoal;
use crate::empty_tuple::{CoordSpec, NegBox, TupleWorkState};
use crate::record::{RecordField, RecordType};

/// Schedules semantic emptiness checks for a structural-record [`crate::CompoundClause`].
///
/// Returns `false` immediately when the clause is proven non-empty in `O(1)`.
pub(crate) fn schedule_record_clause(
    arena: &TypeArena,
    pos_conj: &[TypeId],
    pos_disj: &[TypeId],
    neg: &[TypeId],
    out: &mut Vec<EmptyGoal>,
) -> bool {
    let neg_recs: Vec<&RecordType> = neg
        .iter()
        .filter_map(|&id| match arena.get(id) {
            Some(TypeNode::Record(r)) => Some(r),
            _ => None,
        })
        .collect();
    if pos_conj.is_empty() && pos_disj.is_empty() {
        // Universe `{..} \ (⋃ neg)`: empty iff `{..}` appears in `neg`.
        return neg_recs.iter().any(|r| r.is_any_struct());
    }
    let neg_set: FastHashSet<TypeId> = neg.iter().copied().collect();
    if !pos_conj.is_empty() {
        return schedule_positive_conj(arena, pos_conj, &neg_set, &neg_recs, out);
    }
    for &p in pos_disj {
        if neg_set.contains(&p) {
            continue;
        }
        let Some(TypeNode::Record(rec)) = arena.get(p) else {
            continue;
        };
        let fields: Vec<(SymId, CoordSpec)> = rec
            .fields
            .iter()
            .map(|f| {
                (
                    f.name,
                    CoordSpec {
                        pos: vec![f.ty],
                        neg: Vec::new(),
                    },
                )
            })
            .collect();
        if !schedule_single_record(arena, &fields, rec.open, &neg_recs, out) {
            return false;
        }
    }
    true
}

fn schedule_positive_conj(
    arena: &TypeArena,
    pos_conj: &[TypeId],
    neg_set: &FastHashSet<TypeId>,
    neg_recs: &[&RecordType],
    out: &mut Vec<EmptyGoal>,
) -> bool {
    for &p in pos_conj {
        if neg_set.contains(&p) {
            return true;
        }
    }
    let Some((fields, open)) = merge_pos_conj_records(arena, pos_conj) else {
        return true;
    };
    schedule_single_record(arena, &fields, open, neg_recs, out)
}

fn merge_pos_conj_records(
    arena: &TypeArena,
    pos_conj: &[TypeId],
) -> Option<(Vec<(SymId, CoordSpec)>, bool)> {
    let mut open = true;
    let mut closed_keys: Option<&[RecordField]> = None;
    let mut map: FastHashMap<SymId, Vec<TypeId>> = FastHashMap::default();
    for &p in pos_conj {
        let Some(TypeNode::Record(rec)) = arena.get(p) else {
            return None;
        };
        if !rec.open {
            if let Some(prev) = closed_keys
                && !same_field_names(prev, &rec.fields)
            {
                return None;
            }
            closed_keys = Some(&rec.fields);
            open = false;
        }
        for f in &rec.fields {
            map.entry(f.name).or_default().push(f.ty);
        }
    }
    if let Some(exact) = closed_keys
        && map.len() != exact.len()
    {
        return None;
    }
    let mut fields: Vec<(SymId, CoordSpec)> = map
        .into_iter()
        .map(|(name, pos)| {
            (
                name,
                CoordSpec {
                    pos,
                    neg: Vec::new(),
                },
            )
        })
        .collect();
    fields.sort_unstable_by_key(|(name, _)| *name);
    Some((fields, open))
}

fn schedule_single_record(
    arena: &TypeArena,
    pos_fields: &[(SymId, CoordSpec)],
    pos_open: bool,
    neg_recs: &[&RecordType],
    out: &mut Vec<EmptyGoal>,
) -> bool {
    let pos_names: Vec<SymId> = pos_fields.iter().map(|(n, _)| *n).collect();
    let surviving: Vec<&RecordType> = neg_recs
        .iter()
        .copied()
        .filter(|n| neg_can_cover(n, &pos_names, pos_open))
        .collect();

    let mut active_names: FastHashSet<SymId> = FastHashSet::default();
    for n in &surviving {
        for f in &n.fields {
            active_names.insert(f.name);
        }
    }

    let mut unmentioned_checks: Vec<EmptyGoal> = Vec::new();
    let mut active_fields: Vec<(SymId, CoordSpec)> = Vec::new();
    for (name, spec) in pos_fields {
        if active_names.contains(name) {
            active_fields.push((*name, spec.clone()));
        } else {
            unmentioned_checks.push(coord_spec_empty_goal(spec));
        }
    }

    if active_fields.is_empty() {
        if !surviving.is_empty() {
            return true;
        }
        if unmentioned_checks.is_empty() {
            return false;
        }
        unmentioned_checks.reverse();
        out.push(EmptyGoal::Any {
            pending: unmentioned_checks,
            memo: None,
        });
        return true;
    }

    let boxes: Vec<NegBox> = surviving
        .iter()
        .map(|n| NegBox {
            coords: active_fields
                .iter()
                .map(|(name, _)| vec![n.field(*name).unwrap_or(arena.any)])
                .collect(),
        })
        .collect();
    let coords: Vec<CoordSpec> = active_fields.into_iter().map(|(_, s)| s).collect();
    let work = EmptyGoal::TupleWork(Box::new(TupleWorkState::new_for_params(
        coords.len(),
        coords,
        boxes,
    )));
    if unmentioned_checks.is_empty() {
        out.push(work);
    } else {
        let mut any_goals = Vec::with_capacity(unmentioned_checks.len() + 1);
        any_goals.push(work);
        any_goals.extend(unmentioned_checks.into_iter().rev());
        out.push(EmptyGoal::Any {
            pending: any_goals,
            memo: None,
        });
    }
    true
}

fn neg_can_cover(neg: &RecordType, pos_names: &[SymId], pos_open: bool) -> bool {
    if pos_open {
        neg.open && field_names_subset(&neg.fields, pos_names)
    } else if neg.open {
        field_names_subset(&neg.fields, pos_names)
    } else {
        neg.fields.len() == pos_names.len() && field_names_subset(&neg.fields, pos_names)
    }
}

fn same_field_names(a: &[RecordField], b: &[RecordField]) -> bool {
    a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x.name == y.name)
}

fn field_names_subset(sub: &[RecordField], sup_sorted: &[SymId]) -> bool {
    let (mut i, mut j) = (0usize, 0usize);
    while i < sub.len() && j < sup_sorted.len() {
        match sub[i].name.cmp(&sup_sorted[j]) {
            Ordering::Equal => {
                i += 1;
                j += 1;
            }
            Ordering::Greater => j += 1,
            Ordering::Less => return false,
        }
    }
    i == sub.len()
}

fn coord_spec_empty_goal(spec: &CoordSpec) -> EmptyGoal {
    if spec.pos.len() == 1 && spec.neg.is_empty() {
        EmptyGoal::EmptyType(spec.pos[0])
    } else {
        EmptyGoal::ConjDiff {
            pos: spec.pos.clone(),
            neg: spec.neg.clone(),
        }
    }
}

//! Iterative field projection, batch functional `with`-update, and guaranteed
//! field-set queries over canonical structural record types, unions, diffs,
//! and narrowed intersections.

use std::cmp::Ordering;

use zed_hash::FastHashMap;
use zed_intern::SymId;

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::record::{RecordField, RecordType, intersect_records};

/// Iteratively projects the semantic type of `field` from a record type (or
/// union/intersection of record types) in `O(V + E)` with DAG memoization.
/// Returns `None` when `field` is not guaranteed present on every non-empty branch.
#[must_use]
pub fn record_field_type(arena: &mut TypeArena, root: TypeId, field: SymId) -> Option<TypeId> {
    enum Step {
        Enter(TypeId),
        SaveMemo(TypeId),
        FinishUnion(usize),
        FinishInter(usize),
    }
    let mut work = vec![Step::Enter(root)];
    let mut vals: Vec<Option<TypeId>> = Vec::new();
    let mut memo: FastHashMap<TypeId, Option<TypeId>> = FastHashMap::default();
    let never = arena.never;
    while let Some(step) = work.pop() {
        match step {
            Step::SaveMemo(id) => {
                if let Some(&v) = vals.last() {
                    memo.insert(id, v);
                }
            }
            Step::Enter(id) => {
                if let Some(&cached) = memo.get(&id) {
                    vals.push(cached);
                    continue;
                }
                work.push(Step::SaveMemo(id));
                let mut is_mu = false;
                match arena.get(id)? {
                    TypeNode::Record(rec) => vals.push(rec.field(field)),
                    TypeNode::Union(arms) => {
                        let live_len = arms.iter().filter(|&&a| a != never).count();
                        if live_len == 0 {
                            vals.push(None);
                        } else {
                            work.push(Step::FinishUnion(live_len));
                            for &a in arms.iter().rev() {
                                if a != never {
                                    work.push(Step::Enter(a));
                                }
                            }
                        }
                    }
                    TypeNode::Inter(arms) => {
                        work.push(Step::FinishInter(arms.len()));
                        for &a in arms.iter().rev() {
                            work.push(Step::Enter(a));
                        }
                    }
                    TypeNode::Diff(lhs, _) => work.push(Step::Enter(*lhs)),
                    TypeNode::Mu { .. } => is_mu = true,
                    _ => vals.push(None),
                }
                if is_mu {
                    if let Some(unfolded) = arena.unfolded_mu(id) {
                        work.push(Step::Enter(unfolded));
                    } else {
                        vals.push(None);
                    }
                }
            }
            Step::FinishUnion(n) => {
                let start = vals.len().saturating_sub(n);
                let mut parts = Vec::with_capacity(n);
                let mut ok = true;
                for v in vals.drain(start..) {
                    match v {
                        Some(t) => parts.push(t),
                        None => ok = false,
                    }
                }
                vals.push((ok && !parts.is_empty()).then(|| arena.union(parts)));
            }
            Step::FinishInter(n) => {
                let start = vals.len().saturating_sub(n);
                let parts: Vec<TypeId> = vals.drain(start..).flatten().collect();
                vals.push((!parts.is_empty()).then(|| arena.inter(parts)));
            }
        }
    }
    vals.pop().flatten()
}

/// Iteratively applies a single functional record update `root with { field = new_ty }`,
/// preserving unmodified field types/refinements and open/closed width semantics.
///
/// Returns `None` when `root` does not guarantee `field` on every branch.
#[must_use]
pub fn record_with_field(
    arena: &mut TypeArena,
    root: TypeId,
    field: SymId,
    new_ty: TypeId,
) -> Option<TypeId> {
    record_with_fields(arena, root, &[(field, new_ty)])
}

enum WithStep {
    Enter(TypeId),
    SaveMemo(TypeId),
    FinishUnion(usize),
    FinishInter(usize),
}

/// Iteratively applies a batch of functional record updates
/// `root with { f1 = t1, ..., fk = tk }` in `O((V + E) + (|fields| + k) log k)` time,
/// handling open/closed records, unions, diffs, and narrowed intersections.
///
/// Returns `None` when any updated field is not guaranteed on every branch.
#[must_use]
pub fn record_with_fields(
    arena: &mut TypeArena,
    root: TypeId,
    updates: &[(SymId, TypeId)],
) -> Option<TypeId> {
    if updates.is_empty() {
        return Some(root);
    }
    let mut sorted: Vec<(SymId, TypeId)> = updates.to_vec();
    sorted.sort_by_key(|(s, _)| *s);
    sorted.dedup_by_key(|(s, _)| *s);

    let guaranteed = record_fields(arena, root)?;
    if !sorted
        .iter()
        .all(|(s, _)| guaranteed.binary_search_by_key(s, |f| f.name).is_ok())
    {
        return None;
    }

    let mut work = vec![WithStep::Enter(root)];
    let mut vals: Vec<Option<TypeId>> = Vec::new();
    let mut memo: FastHashMap<TypeId, Option<TypeId>> = FastHashMap::default();
    while let Some(step) = work.pop() {
        match step {
            WithStep::SaveMemo(id) => {
                if let Some(&v) = vals.last() {
                    memo.insert(id, v);
                }
            }
            WithStep::Enter(id) => {
                if let Some(&cached) = memo.get(&id) {
                    vals.push(cached);
                    continue;
                }
                work.push(WithStep::SaveMemo(id));
                enter_with_node(arena, id, &sorted, &mut work, &mut vals);
            }
            WithStep::FinishUnion(n) => {
                let start = vals.len().saturating_sub(n);
                let mut parts = Vec::with_capacity(n);
                let mut ok = true;
                for v in vals.drain(start..) {
                    match v {
                        Some(t) => parts.push(t),
                        None => ok = false,
                    }
                }
                vals.push((ok && !parts.is_empty()).then(|| arena.union(parts)));
            }
            WithStep::FinishInter(n) => {
                let start = vals.len().saturating_sub(n);
                let parts: Vec<TypeId> = vals.drain(start..).flatten().collect();
                vals.push((!parts.is_empty()).then(|| arena.inter(parts)));
            }
        }
    }
    vals.pop().flatten()
}

fn enter_with_node(
    arena: &mut TypeArena,
    id: TypeId,
    sorted: &[(SymId, TypeId)],
    work: &mut Vec<WithStep>,
    vals: &mut Vec<Option<TypeId>>,
) {
    let Some(node) = arena.get(id).cloned() else {
        vals.push(None);
        return;
    };
    match node {
        TypeNode::Record(rec) => vals.push(update_single_record_batch(arena, &rec, sorted)),
        TypeNode::Union(arms) => {
            let live: Vec<TypeId> = arms.iter().copied().filter(|&a| a != arena.never).collect();
            if live.is_empty() {
                vals.push(None);
            } else {
                work.push(WithStep::FinishUnion(live.len()));
                for a in live.into_iter().rev() {
                    work.push(WithStep::Enter(a));
                }
            }
        }
        TypeNode::Inter(arms) => {
            let pos_arms: Vec<TypeId> = arms
                .iter()
                .copied()
                .filter(|&a| !matches!(arena.get(a), Some(TypeNode::Neg(_))))
                .collect();
            let all_direct_recs = !pos_arms.is_empty()
                && pos_arms
                    .iter()
                    .all(|&a| matches!(arena.get(a), Some(TypeNode::Record(_))));
            if all_direct_recs {
                let merged = merge_inter_records(arena, &pos_arms);
                vals.push(merged.and_then(|r| update_single_record_batch(arena, &r, sorted)));
            } else if pos_arms.is_empty() {
                vals.push(None);
            } else {
                work.push(WithStep::FinishInter(pos_arms.len()));
                for a in pos_arms.into_iter().rev() {
                    work.push(WithStep::Enter(a));
                }
            }
        }
        TypeNode::Diff(lhs, _) => work.push(WithStep::Enter(lhs)),
        TypeNode::Mu { .. } => {
            if let Some(unfolded) = arena.unfolded_mu(id) {
                work.push(WithStep::Enter(unfolded));
            } else {
                vals.push(None);
            }
        }
        _ => vals.push(None),
    }
}

fn update_single_record_batch(
    arena: &mut TypeArena,
    rec: &RecordType,
    sorted_updates: &[(SymId, TypeId)],
) -> Option<TypeId> {
    let mut updated: Vec<(SymId, TypeId)> = Vec::with_capacity(rec.fields.len());
    let (mut i, mut j) = (0usize, 0usize);
    while i < rec.fields.len() && j < sorted_updates.len() {
        let rf = rec.fields[i];
        let (uf, uty) = sorted_updates[j];
        match rf.name.cmp(&uf) {
            Ordering::Less => {
                updated.push((rf.name, rf.ty));
                i += 1;
            }
            Ordering::Equal => {
                updated.push((rf.name, uty));
                i += 1;
                j += 1;
            }
            Ordering::Greater => {
                if !rec.open {
                    return None;
                }
                j += 1;
            }
        }
    }
    if !rec.open && j < sorted_updates.len() {
        return None;
    }
    for rf in &rec.fields[i..] {
        updated.push((rf.name, rf.ty));
    }
    Some(if rec.open {
        arena.record(updated)
    } else {
        arena.closed_record(updated)
    })
}

fn merge_inter_records(arena: &mut TypeArena, arms: &[TypeId]) -> Option<RecordType> {
    let recs: Vec<RecordType> = arms
        .iter()
        .filter_map(|&a| match arena.get(a) {
            Some(TypeNode::Record(r)) => Some(r.clone()),
            _ => None,
        })
        .collect();
    (!recs.is_empty())
        .then(|| intersect_records(arena, &recs))
        .flatten()
}

/// Iteratively collects the sorted list of fields guaranteed on `root` in
/// `O(V + E)` with DAG memoization, or `None` if `root` is not a record (or
/// union/intersection of records).
#[must_use]
pub fn record_fields(arena: &mut TypeArena, root: TypeId) -> Option<Vec<RecordField>> {
    enum Step {
        Enter(TypeId),
        SaveMemo(TypeId),
        FinishUnion(usize),
        FinishInter(usize),
    }
    let mut work = vec![Step::Enter(root)];
    let mut vals: Vec<Option<Vec<RecordField>>> = Vec::new();
    let mut memo: FastHashMap<TypeId, Option<Vec<RecordField>>> = FastHashMap::default();
    while let Some(step) = work.pop() {
        match step {
            Step::SaveMemo(id) => {
                if let Some(v) = vals.last() {
                    memo.insert(id, v.clone());
                }
            }
            Step::Enter(id) => {
                if let Some(cached) = memo.get(&id) {
                    vals.push(cached.clone());
                    continue;
                }
                work.push(Step::SaveMemo(id));
                match arena.get(id)?.clone() {
                    TypeNode::Record(rec) => vals.push(Some(rec.fields.to_vec())),
                    TypeNode::Union(arms) => {
                        let live: Vec<TypeId> =
                            arms.iter().copied().filter(|&a| a != arena.never).collect();
                        if live.is_empty() {
                            vals.push(None);
                        } else {
                            work.push(Step::FinishUnion(live.len()));
                            for a in live.into_iter().rev() {
                                work.push(Step::Enter(a));
                            }
                        }
                    }
                    TypeNode::Inter(arms) => {
                        work.push(Step::FinishInter(arms.len()));
                        for &a in arms.iter().rev() {
                            work.push(Step::Enter(a));
                        }
                    }
                    TypeNode::Diff(lhs, _) => work.push(Step::Enter(lhs)),
                    TypeNode::Mu { .. } => {
                        if let Some(unfolded) = arena.unfolded_mu(id) {
                            work.push(Step::Enter(unfolded));
                        } else {
                            vals.push(None);
                        }
                    }
                    _ => vals.push(None),
                }
            }
            Step::FinishUnion(n) => {
                let start = vals.len().saturating_sub(n);
                let items: Vec<_> = vals.drain(start..).collect();
                vals.push(merge_union_field_sets(arena, items));
            }
            Step::FinishInter(n) => {
                let start = vals.len().saturating_sub(n);
                let acc = vals
                    .drain(start..)
                    .flatten()
                    .reduce(|prev, fs| union_inter_fields(arena, &prev, &fs));
                vals.push(acc);
            }
        }
    }
    vals.pop().flatten()
}

fn merge_union_field_sets(
    arena: &mut TypeArena,
    items: Vec<Option<Vec<RecordField>>>,
) -> Option<Vec<RecordField>> {
    let mut acc: Option<Vec<RecordField>> = None;
    for item in items {
        let fs = item?;
        acc = Some(match acc {
            None => fs,
            Some(prev) => intersect_common_fields(arena, &prev, &fs),
        });
    }
    acc
}

fn union_inter_fields(
    arena: &mut TypeArena,
    a: &[RecordField],
    b: &[RecordField],
) -> Vec<RecordField> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0usize, 0usize);
    while i < a.len() && j < b.len() {
        match a[i].name.cmp(&b[j].name) {
            Ordering::Equal => {
                let ty = arena.inter([a[i].ty, b[j].ty]);
                out.push(RecordField {
                    name: a[i].name,
                    ty,
                });
                i += 1;
                j += 1;
            }
            Ordering::Less => {
                out.push(a[i]);
                i += 1;
            }
            Ordering::Greater => {
                out.push(b[j]);
                j += 1;
            }
        }
    }
    out.extend_from_slice(&a[i..]);
    out.extend_from_slice(&b[j..]);
    out
}

fn intersect_common_fields(
    arena: &mut TypeArena,
    a: &[RecordField],
    b: &[RecordField],
) -> Vec<RecordField> {
    let mut out = Vec::new();
    let (mut i, mut j) = (0usize, 0usize);
    while i < a.len() && j < b.len() {
        match a[i].name.cmp(&b[j].name) {
            Ordering::Equal => {
                let ty = arena.union([a[i].ty, b[j].ty]);
                out.push(RecordField {
                    name: a[i].name,
                    ty,
                });
                i += 1;
                j += 1;
            }
            Ordering::Less => i += 1,
            Ordering::Greater => j += 1,
        }
    }
    out
}

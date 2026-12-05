//! Iterative field projection, batch functional `with`-update, and guaranteed
//! field-set queries over canonical structural record types, unions, diffs,
//! and narrowed intersections.

use std::cmp::Ordering;

use zed_intern::SymId;

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::record::{RecordField, RecordType, intersect_records};

/// Iteratively projects the semantic type of `field` from a record type (or
/// union/intersection of record types). Returns `None` when `field` is not
/// guaranteed present on every non-empty branch.
#[must_use]
pub fn record_field_type(arena: &mut TypeArena, root: TypeId, field: SymId) -> Option<TypeId> {
    enum Step {
        Enter(TypeId),
        FinishUnion(usize),
        FinishInter(usize),
    }
    let mut work = vec![Step::Enter(root)];
    let mut vals: Vec<Option<TypeId>> = Vec::new();
    let never = arena.never;
    while let Some(step) = work.pop() {
        match step {
            Step::Enter(id) => {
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
    FinishUnion(usize),
    FinishInter(usize),
}

/// Iteratively applies a batch of functional record updates
/// `root with { f1 = t1, ..., fk = tk }` in `O((|fields| + k) log k)` time,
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
    sorted.sort_unstable_by_key(|(s, _)| *s);
    sorted.dedup_by_key(|(s, _)| *s);

    let mut work = vec![WithStep::Enter(root)];
    let mut vals: Vec<Option<TypeId>> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            WithStep::Enter(id) => {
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
            Ordering::Greater => return None,
        }
    }
    if j < sorted_updates.len() {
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

/// Iteratively collects the sorted list of fields guaranteed on `root`, or
/// `None` if `root` is not a record (or union/intersection of records).
#[must_use]
pub fn record_fields(arena: &mut TypeArena, root: TypeId) -> Option<Vec<RecordField>> {
    enum Step {
        Enter(TypeId),
        FinishUnion(usize),
        FinishInter(usize),
    }
    let mut work = vec![Step::Enter(root)];
    let mut vals: Vec<Option<Vec<RecordField>>> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            Step::Enter(id) => match arena.get(id)?.clone() {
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
            },
            Step::FinishUnion(n) => {
                let start = vals.len().saturating_sub(n);
                let mut acc: Option<Vec<RecordField>> = None;
                let mut ok = true;
                for item in vals.drain(start..) {
                    match item {
                        Some(fs) => {
                            acc = Some(match acc {
                                None => fs,
                                Some(prev) => intersect_common_fields(arena, &prev, &fs),
                            });
                        }
                        None => ok = false,
                    }
                }
                vals.push(if ok { acc } else { None });
            }
            Step::FinishInter(n) => {
                let start = vals.len().saturating_sub(n);
                let mut acc: Option<Vec<RecordField>> = None;
                for fs in vals.drain(start..).flatten() {
                    acc = Some(match acc {
                        None => fs,
                        Some(prev) => union_inter_fields(arena, &prev, &fs),
                    });
                }
                vals.push(acc);
            }
        }
    }
    vals.pop().flatten()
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

#[cfg(test)]
mod tests {
    use zed_intern::SymId;
    use zed_num::Int;

    use crate::{TypeArena, record_field_type, record_fields, record_with_fields};

    #[test]
    fn record_ops_narrowed_union_inter_closed_and_edge_cases() {
        let mut arena = TypeArena::new();
        let (x, y, z) = (SymId(1), SymId(2), SymId(3));
        let (it, bt, st) = (arena.int_ty, arena.bool_ty, arena.str_ty);
        let (rx, ry) = (arena.record([(x, it)]), arena.record([(y, bt)]));
        let r_xy = arena.record([(x, it), (y, it)]);
        let r_xz = arena.record([(x, it), (z, bt)]);
        let zero = arena.int_singleton(Int::zero());
        let one = arena.int_singleton(Int::one());
        let r0 = arena.record([(x, zero)]);
        let neg_x0 = arena.neg(r0);
        let union_r = arena.union([r_xy, r_xz]);
        let narrowed = arena.inter([union_r, neg_x0]);
        let upd = record_with_fields(&mut arena, narrowed, &[(x, one)]);
        assert_eq!(
            upd.and_then(|t| record_field_type(&mut arena, t, x)),
            Some(one)
        );
        assert_eq!(
            record_fields(&mut arena, narrowed).map(|v| v.len()),
            Some(1)
        );
        assert_eq!(record_with_fields(&mut arena, r_xy, &[]), Some(r_xy));
        assert_eq!(
            record_with_fields(&mut arena, r_xy, &[(x, one), (z, bt)]),
            None
        );
        let inter_direct = arena.inter([rx, ry]);
        let bi = record_with_fields(&mut arena, inter_direct, &[(x, one), (y, bt)]);
        assert_eq!(
            bi.and_then(|t| record_field_type(&mut arena, t, x)),
            Some(one)
        );
        assert_eq!(
            bi.and_then(|t| record_field_type(&mut arena, t, y)),
            Some(bt)
        );
        let r_a = arena.record([(x, it), (y, bt)]);
        let r_b = arena.record([(x, one), (z, st)]);
        let ua = arena.union([r_a, r_xy]);
        let ub = arena.union([r_b, r_xz]);
        let i_ab = arena.inter([ua, ub]);
        let i_ba = arena.inter([ub, ua]);
        assert!(record_fields(&mut arena, i_ab).is_some());
        assert!(record_fields(&mut arena, i_ba).is_some());
        let closed_x = arena.closed_record([(x, it)]);
        let closed_xy = arena.closed_record([(x, it), (y, bt)]);
        assert_eq!(arena.inter([closed_x, r_b]), arena.never);
        let i_c = arena.inter([closed_xy, rx]);
        assert!(record_fields(&mut arena, i_c).is_some());
        let u_yx = arena.union([ry, r_xy]);
        assert_eq!(record_fields(&mut arena, u_yx).map(|v| v.len()), Some(1));
        let ny = arena.neg(ry);
        let only_neg = arena.inter([neg_x0, ny]);
        assert_eq!(record_with_fields(&mut arena, only_neg, &[(x, one)]), None);
        let ax = arena.atom(x);
        let u_ax = arena.union([ax]);
        assert_eq!(record_with_fields(&mut arena, u_ax, &[(x, one)]), None);
        let u_mix = arena.union([r_xy, it]);
        assert_eq!(record_fields(&mut arena, u_mix), None);
        let i_mix = arena.inter([it, neg_x0]);
        assert_eq!(record_field_type(&mut arena, i_mix, x), None);
        // Exercise `intersect_two_records` `Greater` (open + closed) and trailing `lhs` fields.
        let mut a2 = TypeArena::new();
        let (it2, bt2) = (a2.int_ty, a2.bool_ty);
        let ry_first = a2.record([(y, bt2)]);
        let cy_first = a2.closed_record([(y, bt2)]);
        let rxy_first = a2.record([(x, it2), (y, bt2)]);
        let rx_after = a2.record([(x, it2)]);
        assert_eq!(a2.inter([ry_first, rxy_first]), rxy_first);
        assert_eq!(a2.inter([cy_first, rxy_first]), a2.never);
        assert_eq!(a2.inter([rxy_first, rx_after]), rxy_first);
    }
}

//! Type-directed iterative conversion from `zed-kernel` [`Value`] to standalone
//! `zed-rt` [`OwnedWord`] preserving exact runtime container tags (`PSet` vs
//! `PMap`, `PVecRoot` vs `Tuple`) for canonical differential oracle parity.

use std::fmt::Write as _;

use zed_codegen::rt_owned;
use zed_hash::FastHashSet;
use zed_intern::SymId;
use zed_kernel::Value;
use zed_rt::{OwnedWord, RtContext};
use zed_types::{TypeArena, TypeId, TypeNode};

use crate::value_codec::kernel_to_word;
use crate::{DriverError, rt_err};

enum TypedFinish {
    Seq { is_array: bool, len: usize },
    Set(usize),
    Map(usize),
    Record(Vec<u32>),
    Atom(u32, usize),
}

enum TypedTask<'a> {
    Enter(&'a Value, Option<TypeId>),
    Finish(TypedFinish),
}

/// Converts `val` into a linear [`OwnedWord`] handle guided by its checked semantic
/// type `ty` inside `arena`, using a strictly iterative explicit stack.
pub(crate) fn kernel_to_word_typed(
    ctx: &mut RtContext,
    val: &Value,
    ty: Option<TypeId>,
    arena: &TypeArena,
) -> Result<(OwnedWord, bool), DriverError> {
    let mut exact = true;
    let mut work = vec![TypedTask::Enter(val, ty)];
    let mut vals: Vec<OwnedWord> = Vec::new();
    while let Some(task) = work.pop() {
        let step = match task {
            TypedTask::Enter(v, tid) => {
                enter_typed(ctx, v, tid, arena, &mut exact, &mut work, &mut vals)
            }
            TypedTask::Finish(fin) => finish_typed(ctx, fin, &mut vals),
        };
        if let Err(err) = step {
            release_words(ctx, vals);
            return Err(err);
        }
    }
    Ok((vals.pop().unwrap_or_else(OwnedWord::unit), exact))
}

fn enter_typed<'a>(
    ctx: &mut RtContext,
    val: &'a Value,
    ty: Option<TypeId>,
    arena: &TypeArena,
    exact: &mut bool,
    work: &mut Vec<TypedTask<'a>>,
    vals: &mut Vec<OwnedWord>,
) -> Result<(), DriverError> {
    match val {
        Value::Tuple(xs) => {
            let (is_array, elem_tys) = match classify_seq_type(ty, Some(xs.len()), arena) {
                SeqKind::Array(elem_ty) => (true, vec![elem_ty; xs.len()]),
                SeqKind::Tuple(elems) => (false, elems),
                SeqKind::Ambiguous => {
                    *exact = false;
                    (false, vec![None; xs.len()])
                }
            };
            work.push(TypedTask::Finish(TypedFinish::Seq {
                is_array,
                len: xs.len(),
            }));
            for (v, ety) in xs.iter().zip(elem_tys).rev() {
                work.push(TypedTask::Enter(v, ety));
            }
        }
        Value::Family(entries) => match classify_family_type(ty, arena) {
            FamilyKind::Set(elem_ty) if !entries.iter().any(|(k, v)| v.is_atom() && k != v) => {
                work.push(TypedTask::Finish(TypedFinish::Set(entries.len())));
                for k in entries.keys().rev() {
                    work.push(TypedTask::Enter(k, elem_ty));
                }
            }
            kind => {
                let (k_ty, v_ty) = match kind {
                    FamilyKind::Set(e) => (e, None),
                    FamilyKind::Map(k, v) => (k, v),
                    FamilyKind::Ambiguous => {
                        *exact = false;
                        (None, None)
                    }
                };
                work.push(TypedTask::Finish(TypedFinish::Map(entries.len())));
                for (k, v) in entries.iter().rev() {
                    work.push(TypedTask::Enter(v, v_ty));
                    work.push(TypedTask::Enter(k, k_ty));
                }
            }
        },
        Value::Record(fields) => {
            let keys: Vec<u32> = fields.keys().map(|k| k.0).collect();
            work.push(TypedTask::Finish(TypedFinish::Record(keys)));
            for (&k, v) in fields.iter().rev() {
                let fty = ty.and_then(|t| lookup_record_field_ty(arena, t, k));
                work.push(TypedTask::Enter(v, fty));
            }
        }
        Value::Atom { name, payload } if !payload.is_empty() => {
            let pty = ty.and_then(|t| lookup_atom_payload_ty(arena, t, *name));
            let elem_tys: Vec<Option<TypeId>> = if payload.len() == 1 {
                vec![pty]
            } else {
                match classify_seq_type(pty, Some(payload.len()), arena) {
                    SeqKind::Tuple(elems) => elems,
                    _ => vec![None; payload.len()],
                }
            };
            work.push(TypedTask::Finish(TypedFinish::Atom(name.0, payload.len())));
            for (v, ety) in payload.iter().zip(elem_tys).rev() {
                work.push(TypedTask::Enter(v, ety));
            }
        }
        _ => vals.push(kernel_to_word(ctx, val)?),
    }
    Ok(())
}

fn finish_typed(
    ctx: &mut RtContext,
    fin: TypedFinish,
    vals: &mut Vec<OwnedWord>,
) -> Result<(), DriverError> {
    let n = match &fin {
        TypedFinish::Seq { len, .. } | TypedFinish::Set(len) | TypedFinish::Atom(_, len) => *len,
        TypedFinish::Map(p) => p.saturating_mul(2),
        TypedFinish::Record(k) => k.len(),
    };
    let items: Vec<OwnedWord> = vals.drain(vals.len().saturating_sub(n)..).collect();
    let out = match fin {
        TypedFinish::Seq { is_array, .. } => {
            let refs: Vec<_> = items.iter().collect();
            if is_array {
                ctx.heap.alloc_pvec_owned(&refs)
            } else {
                ctx.heap.alloc_tuple_owned(&refs)
            }
        }
        TypedFinish::Set(_) => {
            let refs: Vec<_> = items.iter().collect();
            ctx.heap.alloc_pset_owned(&refs)
        }
        TypedFinish::Map(_) => {
            let refs: Vec<_> = items
                .as_chunks::<2>()
                .0
                .iter()
                .map(|[k, v]| (k, v))
                .collect();
            ctx.heap.alloc_pmap_owned(&refs)
        }
        TypedFinish::Record(keys) => {
            let refs: Vec<_> = keys.iter().copied().zip(items.iter()).collect();
            ctx.heap.alloc_record_owned(&refs)
        }
        TypedFinish::Atom(tag, _) => {
            let refs: Vec<_> = items.iter().collect();
            rt_owned::encode_atom_payload_owned(ctx, tag, &refs)
        }
    };
    release_words(ctx, items);
    vals.push(out.map_err(rt_err)?);
    Ok(())
}

pub(crate) enum SeqKind {
    Array(Option<TypeId>),
    Tuple(Vec<Option<TypeId>>),
    Ambiguous,
}

/// Classifies a static type for sequence conversion and canonical wire
/// normalization, optionally filtering tuple union branches to `exact_len`.
pub(crate) fn classify_seq_type(
    ty: Option<TypeId>,
    exact_len: Option<usize>,
    arena: &TypeArena,
) -> SeqKind {
    let Some(tid) = ty else {
        return SeqKind::Ambiguous;
    };
    let (mut has_arr, mut arr_elem) = (false, None);
    let (mut has_tup, mut slots): (bool, Vec<Option<Option<TypeId>>>) = (false, Vec::new());
    let mut saw_any = false;
    visit_type_nodes(arena, tid, |node| {
        match node {
            TypeNode::Array { elem, .. } => {
                has_arr = true;
                merge_slot_ty(&mut arr_elem, *elem);
            }
            TypeNode::Tuple(elems) if exact_len.is_none_or(|n| elems.len() == n) => {
                has_tup = true;
                if slots.len() < elems.len() {
                    slots.resize(elems.len(), None);
                }
                for (idx, &et) in elems.iter().enumerate() {
                    merge_slot_ty(&mut slots[idx], et);
                }
            }
            _ if is_wildcard_or_bool(node) => saw_any = true,
            _ => {}
        }
        true
    });
    if saw_any || (has_arr && has_tup) || (!has_arr && !has_tup) {
        SeqKind::Ambiguous
    } else if has_arr {
        SeqKind::Array(arr_elem.flatten())
    } else {
        SeqKind::Tuple(slots.into_iter().map(Option::flatten).collect())
    }
}

fn is_wildcard_or_bool(node: &TypeNode) -> bool {
    matches!(
        node,
        TypeNode::Any
            | TypeNode::Neg(_)
            | TypeNode::Inter(_)
            | TypeNode::Diff(_, _)
            | TypeNode::MuVar(_)
    )
}

fn merge_slot_ty(slot: &mut Option<Option<TypeId>>, ty: TypeId) {
    *slot = match *slot {
        None => Some(Some(ty)),
        Some(Some(prev)) if prev == ty => Some(Some(prev)),
        Some(_) => Some(None),
    };
}

fn merge_unique(found: &mut Option<TypeId>, conflict: &mut bool, ty: TypeId) -> bool {
    match *found {
        None => *found = Some(ty),
        Some(prev) if prev == ty => {}
        Some(_) => {
            *conflict = true;
            return false;
        }
    }
    true
}

fn visit_type_nodes(arena: &TypeArena, root: TypeId, mut visit: impl FnMut(&TypeNode) -> bool) {
    let (mut stack, mut seen) = (vec![root], FastHashSet::default());
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur) {
            continue;
        }
        match arena.get(cur) {
            Some(TypeNode::Union(members)) => stack.extend(members.iter().copied()),
            Some(TypeNode::Mu { body, .. }) => stack.push(*body),
            Some(node) if !visit(node) => return,
            _ => {}
        }
    }
}

/// Returns `true` when `ty` contains `Any` or an unexpanded boolean connective
/// (`Neg`/`Inter`/`Diff`) across unions/`Mu`.
pub(crate) fn type_contains_any(ty: Option<TypeId>, arena: &TypeArena) -> bool {
    let Some(tid) = ty else {
        return true;
    };
    let mut found = false;
    visit_type_nodes(arena, tid, |node| {
        if is_wildcard_or_bool(node) {
            found = true;
            return false;
        }
        true
    });
    found
}

pub(crate) enum FamilyKind {
    Set(Option<TypeId>),
    Map(Option<TypeId>, Option<TypeId>),
    Ambiguous,
}

pub(crate) fn classify_family_type(ty: Option<TypeId>, arena: &TypeArena) -> FamilyKind {
    let Some(tid) = ty else {
        return FamilyKind::Ambiguous;
    };
    let (mut has_set, mut set_elem) = (false, None);
    let (mut has_map, mut map_k, mut map_v) = (false, None, None);
    let mut saw_any = false;
    visit_type_nodes(arena, tid, |node| {
        match node {
            TypeNode::Set(elem) => {
                has_set = true;
                merge_slot_ty(&mut set_elem, *elem);
            }
            TypeNode::Morphism {
                permission, val, ..
            } => {
                has_map = true;
                merge_slot_ty(&mut map_k, *permission);
                merge_slot_ty(&mut map_v, *val);
            }
            _ if is_wildcard_or_bool(node) => saw_any = true,
            _ => {}
        }
        true
    });
    if saw_any || (has_set && has_map) || (!has_set && !has_map) {
        FamilyKind::Ambiguous
    } else if has_set {
        FamilyKind::Set(set_elem.flatten())
    } else {
        FamilyKind::Map(map_k.flatten(), map_v.flatten())
    }
}

pub(crate) fn lookup_record_field_ty(
    arena: &TypeArena,
    root: TypeId,
    field: SymId,
) -> Option<TypeId> {
    let (mut found, mut conflict) = (None, false);
    visit_type_nodes(arena, root, |node| {
        match node {
            TypeNode::Record(rec) => match rec.field(field) {
                Some(fty) => return merge_unique(&mut found, &mut conflict, fty),
                None if rec.open => {
                    conflict = true;
                    return false;
                }
                None => {}
            },
            _ if is_wildcard_or_bool(node) => {
                conflict = true;
                return false;
            }
            _ => {}
        }
        true
    });
    (!conflict).then_some(found).flatten()
}

pub(crate) fn lookup_atom_payload_ty(
    arena: &TypeArena,
    root: TypeId,
    tag: SymId,
) -> Option<TypeId> {
    let (mut found, mut conflict) = (None, false);
    visit_type_nodes(arena, root, |node| {
        match node {
            TypeNode::AtomPayload { tag: t, payload } if *t == tag => {
                return merge_unique(&mut found, &mut conflict, *payload);
            }
            TypeNode::AnyAtom => {
                conflict = true;
                return false;
            }
            _ if is_wildcard_or_bool(node) => {
                conflict = true;
                return false;
            }
            _ => {}
        }
        true
    });
    (!conflict).then_some(found).flatten()
}

fn release_words(ctx: &mut RtContext, words: Vec<OwnedWord>) {
    for w in words {
        let _ = ctx.heap.release(w);
    }
}

/// Returns `true` iff two [`Value`]s are bit-for-bit identical (`-0.0 != +0.0`,
/// canonical `NaN == NaN`), using a strictly iterative explicit worklist.
#[must_use]
pub fn values_bit_identical(lhs: &Value, rhs: &Value) -> bool {
    let mut stack = vec![(lhs, rhs)];
    while let Some((a, b)) = stack.pop() {
        let ok = match (a, b) {
            (Value::F64(x), Value::F64(y)) => x.get().to_bits() == y.get().to_bits(),
            (Value::Tuple(xs), Value::Tuple(ys)) => push_pair_slice(&mut stack, xs, ys),
            (
                Value::Atom {
                    name: na,
                    payload: pa,
                },
                Value::Atom {
                    name: nb,
                    payload: pb,
                },
            ) => na == nb && push_pair_slice(&mut stack, pa, pb),
            (Value::Record(xs), Value::Record(ys)) => {
                xs.len() == ys.len()
                    && xs.iter().zip(ys.iter()).all(|((kx, vx), (ky, vy))| {
                        let same = kx == ky;
                        if same {
                            stack.push((vx, vy));
                        }
                        same
                    })
            }
            (Value::Family(xs), Value::Family(ys)) => {
                xs.len() == ys.len() && {
                    for ((kx, vx), (ky, vy)) in xs.iter().zip(ys.iter()) {
                        stack.push((kx, ky));
                        stack.push((vx, vy));
                    }
                    true
                }
            }
            _ => a == b,
        };
        if !ok {
            return false;
        }
    }
    true
}

fn push_pair_slice<'a>(
    stack: &mut Vec<(&'a Value, &'a Value)>,
    xs: &'a [Value],
    ys: &'a [Value],
) -> bool {
    if xs.len() != ys.len() {
        return false;
    }
    stack.extend(xs.iter().zip(ys.iter()));
    true
}

pub(crate) fn write_interval_set_surface(ivs: &[zed_rt::RtInterval], out: &mut String) {
    out.push_str("IntervalSet([");
    for (i, iv) in ivs.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "{}..={}", iv.lo, iv.hi);
    }
    out.push_str("])");
}

pub(crate) fn write_bytes_surface(bytes: &[u8], out: &mut String) {
    out.push_str("Bytes(");
    for (i, &b) in bytes.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "{b}");
    }
    out.push(')');
}

pub(crate) fn write_range_surface(b: zed_rt::RangeBody, out: &mut String) {
    let _ = if (b.flags & zed_rt::RANGE_FLAG_OPEN) != 0 {
        write!(out, "{}..", b.start)
    } else if (b.flags & zed_rt::RANGE_FLAG_INCLUSIVE) != 0 {
        write!(out, "{}..={}", b.start, b.end)
    } else {
        write!(out, "{}..<{}", b.start, b.end)
    };
    if b.step != 1 {
        let _ = write!(out, " by {}", b.step);
    }
}

pub(crate) fn decode_range_body(b: zed_rt::RangeBody) -> Result<zed_kernel::IntRange, DriverError> {
    if b.step != 1 {
        return Err(DriverError::Runtime(format!(
            "cannot decode stepped runtime range (step={}) into unit-step kernel IntRange",
            b.step
        )));
    }
    let s = zed_num::Int::from(b.start);
    Ok(if (b.flags & zed_rt::RANGE_FLAG_OPEN) != 0 {
        zed_kernel::IntRange::open(s)
    } else if (b.flags & zed_rt::RANGE_FLAG_INCLUSIVE) != 0 {
        zed_kernel::IntRange::closed(s, zed_num::Int::from(b.end))
    } else {
        zed_kernel::IntRange::half_open(s, zed_num::Int::from(b.end))
    })
}

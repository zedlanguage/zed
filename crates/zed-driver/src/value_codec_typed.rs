//! Type-directed conversion from `zed-kernel` [`Value`] to standalone `zed-rt`
//! [`Word`] preserving exact runtime container tags (`PSet` vs `PMap`,
//! `PVecRoot` vs `Tuple`) for canonical differential oracle parity.

use std::collections::BTreeMap;

use zed_codegen::rt_owned;
use zed_intern::SymId;
use zed_kernel::Value;
use zed_rt::{OwnedWord, RtContext};
use zed_types::{TypeArena, TypeId, TypeNode};

use crate::value_codec::kernel_to_word;
use crate::{DriverError, rt_err};

/// Converts `val` into a linear [`OwnedWord`] handle guided by its checked semantic
/// type `ty` inside `arena`. Returns `(word, exact_tags)` where `exact_tags` is
/// `true` iff every container carrier (`Set` vs `Map`, `Array` vs `Tuple`) was
/// uniquely determined by `ty`.
pub(crate) fn kernel_to_word_typed(
    ctx: &mut RtContext,
    val: &Value,
    ty: Option<TypeId>,
    arena: &TypeArena,
) -> Result<(OwnedWord, bool), DriverError> {
    let mut exact = true;
    let word = convert_val(ctx, val, ty, arena, &mut exact)?;
    Ok((word, exact))
}

fn convert_val(
    ctx: &mut RtContext,
    val: &Value,
    ty: Option<TypeId>,
    arena: &TypeArena,
    exact: &mut bool,
) -> Result<OwnedWord, DriverError> {
    match val {
        Value::Tuple(xs) => convert_seq(ctx, xs, ty, arena, exact),
        Value::Family(entries) => convert_family(ctx, entries, ty, arena, exact),
        Value::Record(fields) => convert_record(ctx, fields, ty, arena, exact),
        Value::Atom { name, payload } => convert_atom(ctx, *name, payload, ty, arena, exact),
        _ => kernel_to_word(ctx, val),
    }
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
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        match arena.get(cur) {
            Some(TypeNode::Union(members)) => stack.extend(members.iter().copied()),
            Some(TypeNode::Mu { body, .. }) => stack.push(*body),
            Some(node) => {
                if !visit(node) {
                    return;
                }
            }
            None => {}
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

fn convert_seq(
    ctx: &mut RtContext,
    xs: &[Value],
    ty: Option<TypeId>,
    arena: &TypeArena,
    exact: &mut bool,
) -> Result<OwnedWord, DriverError> {
    let kind = classify_seq_type(ty, Some(xs.len()), arena);
    let (is_array, elem_tys) = match kind {
        SeqKind::Array(elem_ty) => (true, vec![elem_ty; xs.len()]),
        SeqKind::Tuple(elems) => (false, elems),
        SeqKind::Ambiguous => {
            *exact = false;
            (false, vec![None; xs.len()])
        }
    };
    let mut items = Vec::with_capacity(xs.len());
    for (v, ety) in xs.iter().zip(elem_tys) {
        match convert_val(ctx, v, ety, arena, exact) {
            Ok(w) => items.push(w),
            Err(err) => {
                release_words(ctx, items);
                return Err(err);
            }
        }
    }
    let refs: Vec<&OwnedWord> = items.iter().collect();
    let out = if is_array {
        ctx.heap.alloc_pvec_owned(&refs)
    } else {
        ctx.heap.alloc_tuple_owned(&refs)
    };
    release_words(ctx, items);
    out.map_err(rt_err)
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

fn convert_family(
    ctx: &mut RtContext,
    entries: &BTreeMap<Value, Value>,
    ty: Option<TypeId>,
    arena: &TypeArena,
    exact: &mut bool,
) -> Result<OwnedWord, DriverError> {
    match classify_family_type(ty, arena) {
        FamilyKind::Set(elem_ty) => {
            if entries.iter().any(|(k, v)| v.is_atom() && k != v) {
                return convert_map_entries(ctx, entries, elem_ty, None, arena, exact);
            }
            let mut items = Vec::with_capacity(entries.len());
            for k in entries.keys() {
                match convert_val(ctx, k, elem_ty, arena, exact) {
                    Ok(w) => items.push(w),
                    Err(err) => {
                        release_words(ctx, items);
                        return Err(err);
                    }
                }
            }
            let refs: Vec<&OwnedWord> = items.iter().collect();
            let out = ctx.heap.alloc_pset_owned(&refs);
            release_words(ctx, items);
            out.map_err(rt_err)
        }
        FamilyKind::Map(k_ty, v_ty) => convert_map_entries(ctx, entries, k_ty, v_ty, arena, exact),
        FamilyKind::Ambiguous => {
            *exact = false;
            convert_map_entries(ctx, entries, None, None, arena, exact)
        }
    }
}

fn convert_map_entries(
    ctx: &mut RtContext,
    entries: &BTreeMap<Value, Value>,
    k_ty: Option<TypeId>,
    v_ty: Option<TypeId>,
    arena: &TypeArena,
    exact: &mut bool,
) -> Result<OwnedWord, DriverError> {
    let mut pairs = Vec::with_capacity(entries.len());
    for (k, v) in entries {
        let kw = match convert_val(ctx, k, k_ty, arena, exact) {
            Ok(w) => w,
            Err(err) => {
                release_pairs(ctx, pairs);
                return Err(err);
            }
        };
        let vw = match convert_val(ctx, v, v_ty, arena, exact) {
            Ok(w) => w,
            Err(err) => {
                let _ = ctx.heap.release(kw);
                release_pairs(ctx, pairs);
                return Err(err);
            }
        };
        pairs.push((kw, vw));
    }
    let refs: Vec<(&OwnedWord, &OwnedWord)> = pairs.iter().map(|(k, v)| (k, v)).collect();
    let out = ctx.heap.alloc_pmap_owned(&refs);
    release_pairs(ctx, pairs);
    out.map_err(rt_err)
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

fn convert_record(
    ctx: &mut RtContext,
    fields: &BTreeMap<SymId, Value>,
    ty: Option<TypeId>,
    arena: &TypeArena,
    exact: &mut bool,
) -> Result<OwnedWord, DriverError> {
    let mut pairs = Vec::with_capacity(fields.len());
    for (&k, v) in fields {
        let fty = ty.and_then(|t| lookup_record_field_ty(arena, t, k));
        match convert_val(ctx, v, fty, arena, exact) {
            Ok(w) => pairs.push((k.0, w)),
            Err(err) => {
                for (_, prev) in pairs {
                    let _ = ctx.heap.release(prev);
                }
                return Err(err);
            }
        }
    }
    let refs: Vec<(u32, &OwnedWord)> = pairs.iter().map(|(k, v)| (*k, v)).collect();
    let out = ctx.heap.alloc_record_owned(&refs);
    for (_, w) in pairs {
        let _ = ctx.heap.release(w);
    }
    out.map_err(rt_err)
}

fn convert_atom(
    ctx: &mut RtContext,
    name: SymId,
    payload: &[Value],
    ty: Option<TypeId>,
    arena: &TypeArena,
    exact: &mut bool,
) -> Result<OwnedWord, DriverError> {
    if payload.is_empty() {
        return Ok(OwnedWord::atom(name.0));
    }
    let pty = ty.and_then(|t| lookup_atom_payload_ty(arena, t, name));
    let mut items = Vec::with_capacity(payload.len());
    let elem_tys: Vec<Option<TypeId>> = if payload.len() == 1 {
        vec![pty]
    } else {
        match classify_seq_type(pty, Some(payload.len()), arena) {
            SeqKind::Tuple(elems) => elems,
            _ => vec![None; payload.len()],
        }
    };
    for (v, ety) in payload.iter().zip(elem_tys) {
        match convert_val(ctx, v, ety, arena, exact) {
            Ok(w) => items.push(w),
            Err(err) => {
                release_words(ctx, items);
                return Err(err);
            }
        }
    }
    let refs: Vec<&OwnedWord> = items.iter().collect();
    let out = rt_owned::encode_atom_payload_owned(ctx, name.0, &refs);
    release_words(ctx, items);
    out.map_err(rt_err)
}

fn release_words(ctx: &mut RtContext, words: Vec<OwnedWord>) {
    for w in words {
        let _ = ctx.heap.release(w);
    }
}

fn release_pairs(ctx: &mut RtContext, pairs: Vec<(OwnedWord, OwnedWord)>) {
    for (k, v) in pairs {
        let _ = ctx.heap.release(k);
        let _ = ctx.heap.release(v);
    }
}

fn values_all_identical(xs: &[Value], ys: &[Value]) -> bool {
    xs.len() == ys.len()
        && xs
            .iter()
            .zip(ys.iter())
            .all(|(x, y)| values_bit_identical(x, y))
}

/// Returns `true` iff two [`Value`]s are bit-for-bit identical, checking exact
/// IEEE-754 `f64::to_bits()` (`-0.0 != +0.0`, canonical `NaN == NaN`).
#[must_use]
pub fn values_bit_identical(lhs: &Value, rhs: &Value) -> bool {
    match (lhs, rhs) {
        (Value::F64(a), Value::F64(b)) => a.get().to_bits() == b.get().to_bits(),
        (Value::Tuple(xs), Value::Tuple(ys)) => values_all_identical(xs, ys),
        (Value::Record(xs), Value::Record(ys)) => {
            xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys.iter())
                    .all(|((kx, vx), (ky, vy))| kx == ky && values_bit_identical(vx, vy))
        }
        (Value::Family(xs), Value::Family(ys)) => {
            xs.len() == ys.len()
                && xs.iter().zip(ys.iter()).all(|((kx, vx), (ky, vy))| {
                    values_bit_identical(kx, ky) && values_bit_identical(vx, vy)
                })
        }
        (
            Value::Atom {
                name: na,
                payload: pa,
            },
            Value::Atom {
                name: nb,
                payload: pb,
            },
        ) => na == nb && values_all_identical(pa, pb),
        _ => lhs == rhs,
    }
}

pub(crate) fn write_interval_set_surface(ivs: &[zed_rt::RtInterval], out: &mut String) {
    use std::fmt::Write as _;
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
    use std::fmt::Write as _;
    out.push_str("Bytes(");
    for (i, &b) in bytes.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "{b}");
    }
    out.push(')');
}

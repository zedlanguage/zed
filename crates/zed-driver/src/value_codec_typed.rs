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

enum SeqKind {
    Array(Option<TypeId>),
    Tuple(Vec<Option<TypeId>>),
    Ambiguous,
}

fn classify_seq_type(ty: Option<TypeId>, len: usize, arena: &TypeArena) -> SeqKind {
    let Some(tid) = ty else {
        return SeqKind::Ambiguous;
    };
    let mut has_arr = false;
    let mut arr_elem: Option<TypeId> = None;
    let mut has_tup = false;
    let mut tup_elems: Option<Vec<Option<TypeId>>> = None;
    let mut saw_any = false;
    let mut stack = vec![tid];
    while let Some(cur) = stack.pop() {
        match arena.get(cur) {
            Some(TypeNode::Array { elem, .. }) => {
                has_arr = true;
                arr_elem = match arr_elem {
                    None => Some(*elem),
                    Some(prev) if prev == *elem => Some(prev),
                    Some(_) => None,
                };
            }
            Some(TypeNode::Tuple(elems)) if elems.len() == len => {
                has_tup = true;
                let mapped: Vec<Option<TypeId>> = elems.iter().copied().map(Some).collect();
                tup_elems = match tup_elems {
                    None => Some(mapped),
                    Some(prev) if prev == mapped => Some(prev),
                    Some(_) => Some(vec![None; len]),
                };
            }
            Some(TypeNode::Union(members)) => stack.extend(members.iter().copied()),
            Some(TypeNode::Any) => saw_any = true,
            _ => {}
        }
    }
    if saw_any || (has_arr && has_tup) || (!has_arr && !has_tup) {
        SeqKind::Ambiguous
    } else if has_arr {
        SeqKind::Array(arr_elem)
    } else if let Some(elems) = tup_elems {
        SeqKind::Tuple(elems)
    } else {
        SeqKind::Ambiguous
    }
}

fn convert_seq(
    ctx: &mut RtContext,
    xs: &[Value],
    ty: Option<TypeId>,
    arena: &TypeArena,
    exact: &mut bool,
) -> Result<OwnedWord, DriverError> {
    let kind = classify_seq_type(ty, xs.len(), arena);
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

enum FamilyKind {
    Set(Option<TypeId>),
    Map(Option<TypeId>, Option<TypeId>),
    Ambiguous,
}

fn classify_family_type(ty: Option<TypeId>, arena: &TypeArena) -> FamilyKind {
    let Some(tid) = ty else {
        return FamilyKind::Ambiguous;
    };
    let mut has_set = false;
    let mut set_elem: Option<TypeId> = None;
    let mut has_map = false;
    let mut map_kv: Option<(Option<TypeId>, Option<TypeId>)> = None;
    let mut saw_any = false;
    let mut stack = vec![tid];
    while let Some(cur) = stack.pop() {
        match arena.get(cur) {
            Some(TypeNode::Set(elem)) => {
                has_set = true;
                set_elem = match set_elem {
                    None => Some(*elem),
                    Some(prev) if prev == *elem => Some(prev),
                    Some(_) => None,
                };
            }
            Some(TypeNode::Morphism {
                permission, val, ..
            }) => {
                has_map = true;
                let pair = (Some(*permission), Some(*val));
                map_kv = match map_kv {
                    None => Some(pair),
                    Some(prev) if prev == pair => Some(prev),
                    Some(_) => Some((None, None)),
                };
            }
            Some(TypeNode::Union(members)) => stack.extend(members.iter().copied()),
            Some(TypeNode::Any) => saw_any = true,
            _ => {}
        }
    }
    if saw_any || (has_set && has_map) || (!has_set && !has_map) {
        FamilyKind::Ambiguous
    } else if has_set {
        FamilyKind::Set(set_elem)
    } else {
        let (k, v) = map_kv.unwrap_or((None, None));
        FamilyKind::Map(k, v)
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

fn lookup_record_field_ty(arena: &TypeArena, root: TypeId, field: SymId) -> Option<TypeId> {
    let mut found: Option<TypeId> = None;
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        match arena.get(cur) {
            Some(TypeNode::Record(rec)) => {
                if let Some(f) = rec.fields.iter().find(|f| f.name == field) {
                    found = match found {
                        None => Some(f.ty),
                        Some(prev) if prev == f.ty => Some(prev),
                        Some(_) => return None,
                    };
                }
            }
            Some(TypeNode::Union(members)) => stack.extend(members.iter().copied()),
            _ => {}
        }
    }
    found
}

fn lookup_atom_payload_ty(arena: &TypeArena, root: TypeId, tag: SymId) -> Option<TypeId> {
    let mut found: Option<TypeId> = None;
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        match arena.get(cur) {
            Some(TypeNode::AtomPayload { tag: t, payload }) if *t == tag => {
                found = match found {
                    None => Some(*payload),
                    Some(prev) if prev == *payload => Some(prev),
                    Some(_) => return None,
                };
            }
            Some(TypeNode::Union(members)) => stack.extend(members.iter().copied()),
            _ => {}
        }
    }
    found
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
        match classify_seq_type(pty, payload.len(), arena) {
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

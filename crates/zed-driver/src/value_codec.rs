//! Shared, zero-duplication conversion and canonical formatting between
//! `zed-kernel` [`Value`]s and standalone `zed-rt` [`Word`]s.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use zed_codegen::{rt_arith, rt_cmp, rt_shims};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_num::CanonF64;
use zed_rt::{ObjTag, RecordField, RtContext, Word};

use crate::{DriverError, rt_err};

/// Converts a reference-kernel [`Value`] into an owned runtime [`Word`] in `ctx`.
///
/// Caller is responsible for releasing the returned [`Word`] via `ctx.heap.dec_rc`.
pub fn kernel_to_word(ctx: &mut RtContext, val: &Value) -> Result<Word, DriverError> {
    match val {
        Value::Unit => Ok(Word::unit()),
        Value::Bool(b) => Ok(Word::bool(*b)),
        Value::Int(n) => Ok(rt_arith::int_to_word(ctx, n)),
        Value::Rat(r) => Ok(rt_arith::rat_to_word(ctx, r)),
        Value::F64(f) => Ok(Word::f64(f.get())),
        Value::Str(s) => ctx.heap.alloc_rope_str(s).map_err(rt_err),
        Value::Atom { name, payload } => atom_to_word(ctx, *name, payload),
        Value::Tuple(xs) => seq_to_tuple_word(ctx, xs),
        Value::Record(fields) => record_to_word(ctx, fields),
        other => Err(DriverError::Runtime(format!(
            "unsupported kernel value conversion: {other:?}"
        ))),
    }
}

fn atom_to_word(ctx: &mut RtContext, name: SymId, payload: &[Value]) -> Result<Word, DriverError> {
    match payload {
        [] => Ok(Word::atom(name.0)),
        [single] => {
            let pw = kernel_to_word(ctx, single)?;
            let out = ctx.heap.alloc_atom_payload(name.0, pw);
            let _ = ctx.heap.dec_rc(pw);
            out.map_err(rt_err)
        }
        many => {
            let tup = seq_to_tuple_word(ctx, many)?;
            let out = ctx.heap.alloc_atom_payload(name.0, tup);
            let _ = ctx.heap.dec_rc(tup);
            out.map_err(rt_err)
        }
    }
}

fn seq_to_tuple_word(ctx: &mut RtContext, xs: &[Value]) -> Result<Word, DriverError> {
    let mut items = Vec::with_capacity(xs.len());
    for v in xs {
        match kernel_to_word(ctx, v) {
            Ok(w) => items.push(w),
            Err(err) => {
                for prev in items {
                    let _ = ctx.heap.dec_rc(prev);
                }
                return Err(err);
            }
        }
    }
    let out = ctx.heap.alloc_tuple(&items);
    for w in items {
        let _ = ctx.heap.dec_rc(w);
    }
    out.map_err(rt_err)
}

fn record_to_word(
    ctx: &mut RtContext,
    fields: &BTreeMap<SymId, Value>,
) -> Result<Word, DriverError> {
    let mut pairs: Vec<(u32, Word)> = Vec::with_capacity(fields.len());
    for (&k, v) in fields {
        match kernel_to_word(ctx, v) {
            Ok(w) => pairs.push((k.0, w)),
            Err(err) => {
                for (_, prev) in pairs {
                    let _ = ctx.heap.dec_rc(prev);
                }
                return Err(err);
            }
        }
    }
    let out = ctx.heap.alloc_record(&pairs);
    for (_, w) in pairs {
        let _ = ctx.heap.dec_rc(w);
    }
    out.map_err(rt_err)
}

/// Converts a live runtime [`Word`] back into a [`zed_kernel::Value`] without
/// altering reference counts.
pub fn word_to_kernel(ctx: &RtContext, word: Word) -> Result<Value, DriverError> {
    if word.is_unit() {
        return Ok(Value::Unit);
    }
    if let Some(b) = word.as_bool() {
        return Ok(Value::Bool(b));
    }
    if let Some(n) = rt_arith::word_to_int(ctx, word) {
        return Ok(Value::Int(n));
    }
    if let Some(f) = word.as_f64() {
        return Ok(Value::F64(CanonF64::new(f)));
    }
    if let Some(r) = rt_arith::word_to_rat(ctx, word) {
        return Ok(Value::Rat(r));
    }
    if let Some(id) = word.as_atom() {
        return Ok(Value::atom(SymId(id)));
    }
    if let Some(id) = rt_shims::user_atom_id_of(ctx, word) {
        let (_, pay) = ctx.heap.atom_payload_parts(word).map_err(rt_err)?;
        return Ok(Value::Atom {
            name: SymId(id),
            payload: vec![word_to_kernel(ctx, pay)?],
        });
    }
    heap_word_to_kernel(ctx, word)
}

fn heap_word_to_kernel(ctx: &RtContext, word: Word) -> Result<Value, DriverError> {
    let hdr = ctx.heap.header(word).map_err(rt_err)?;
    match hdr.tag {
        ObjTag::RopeLeaf | ObjTag::RopeConcat => ctx
            .heap
            .rope_to_string(word)
            .map(Value::Str)
            .map_err(rt_err),
        ObjTag::Tuple => decode_word_seq(ctx, ctx.heap.tuple_items(word).map_err(rt_err)?),
        ObjTag::Array => decode_word_seq(ctx, ctx.heap.array_items(word).map_err(rt_err)?),
        ObjTag::Record => decode_record_fields(ctx, ctx.heap.record_fields(word).map_err(rt_err)?),
        other => Err(DriverError::Runtime(format!(
            "cannot decode runtime heap tag {other:?} into kernel value"
        ))),
    }
}

fn decode_word_seq(ctx: &RtContext, xs: &[Word]) -> Result<Value, DriverError> {
    let mut vals = Vec::with_capacity(xs.len());
    for &w in xs {
        vals.push(word_to_kernel(ctx, w)?);
    }
    Ok(Value::Tuple(vals))
}

fn decode_record_fields(ctx: &RtContext, fields: &[RecordField]) -> Result<Value, DriverError> {
    let mut map = BTreeMap::new();
    for f in fields {
        map.insert(SymId(f.key), word_to_kernel(ctx, f.value)?);
    }
    Ok(Value::Record(map))
}

/// Formats `word` in the exact canonical wire representation shared with AOT
/// executables (`zed-codegen::rt_cmp::format_word_canonical`), preserving
/// exact IEEE-754 bit patterns (`-0.0`, `+0.0`, canonical quiet `NaN`).
#[must_use]
pub fn format_word_canonical(ctx: &RtContext, word: Word) -> String {
    rt_cmp::format_word_canonical(ctx, word)
}

/// Formats `word` into human-readable Zed surface syntax using `interner` for
/// atom names (`#name`).
#[must_use]
pub fn format_word_surface(ctx: &RtContext, word: Word, interner: &Interner) -> String {
    let mut out = String::new();
    write_word_surface(ctx, word, interner, &mut out);
    out
}

fn write_word_surface(ctx: &RtContext, word: Word, interner: &Interner, out: &mut String) {
    if word.is_unit() {
        out.push_str("()");
        return;
    }
    if let Some(b) = word.as_bool() {
        out.push_str(if b { "true" } else { "false" });
        return;
    }
    if let Some(n) = rt_arith::word_to_int(ctx, word) {
        let _ = write!(out, "{n}");
        return;
    }
    if let Some(f) = word.as_f64() {
        let _ = write!(out, "{f}");
        return;
    }
    if let Some(r) = rt_arith::word_to_rat(ctx, word) {
        let _ = write!(out, "{}/{}r", r.num(), r.den());
        return;
    }
    if let Some(id) = word.as_atom() {
        write_atom_name(interner, id, out);
        return;
    }
    write_heap_surface(ctx, word, interner, out);
}

fn write_heap_surface(ctx: &RtContext, word: Word, interner: &Interner, out: &mut String) {
    if let Some(id) = rt_shims::user_atom_id_of(ctx, word)
        && let Ok((_, pay)) = ctx.heap.atom_payload_parts(word)
    {
        write_atom_name(interner, id, out);
        out.push('(');
        write_word_surface(ctx, pay, interner, out);
        out.push(')');
        return;
    }
    if ctx
        .heap
        .header(word)
        .is_ok_and(|h| matches!(h.tag, ObjTag::RopeLeaf | ObjTag::RopeConcat))
        && let Ok(s) = ctx.heap.rope_to_string(word)
    {
        let _ = write!(out, "{s:?}");
        return;
    }
    if let Ok(items) = ctx.heap.tuple_items(word) {
        write_seq_surface(ctx, items, '(', ')', interner, out);
        return;
    }
    if let Ok(items) = ctx.heap.array_items(word) {
        write_seq_surface(ctx, items, '[', ']', interner, out);
        return;
    }
    if let Ok(fields) = ctx.heap.record_fields(word) {
        write_record_surface(ctx, fields, interner, out);
        return;
    }
    out.push_str("<fn>");
}

fn write_record_surface(
    ctx: &RtContext,
    fields: &[RecordField],
    interner: &Interner,
    out: &mut String,
) {
    if fields.is_empty() {
        out.push_str("{}");
        return;
    }
    out.push_str("{ ");
    for (idx, f) in fields.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        if let Some(name) = interner.resolve(SymId(f.key)) {
            out.push_str(name);
        } else {
            let _ = write!(out, "f{}", f.key);
        }
        out.push_str(": ");
        write_word_surface(ctx, f.value, interner, out);
    }
    out.push_str(" }");
}

fn write_seq_surface(
    ctx: &RtContext,
    items: &[Word],
    open: char,
    close: char,
    interner: &Interner,
    out: &mut String,
) {
    out.push(open);
    for (idx, &item) in items.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        write_word_surface(ctx, item, interner, out);
    }
    out.push(close);
}

fn write_atom_name(interner: &Interner, id: u32, out: &mut String) {
    if let Some(name) = interner.resolve(SymId(id)) {
        let _ = write!(out, "#{name}");
    } else {
        let _ = write!(out, "#{id}");
    }
}

/// Returns `true` iff two [`Value`]s are bit-for-bit identical, checking exact
/// IEEE-754 `f64::to_bits()` (`-0.0 != +0.0`, canonical `NaN == NaN`).
#[must_use]
pub fn values_bit_identical(lhs: &Value, rhs: &Value) -> bool {
    match (lhs, rhs) {
        (Value::F64(a), Value::F64(b)) => a.get().to_bits() == b.get().to_bits(),
        (Value::Tuple(xs), Value::Tuple(ys)) => {
            xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys.iter())
                    .all(|(x, y)| values_bit_identical(x, y))
        }
        (Value::Record(xs), Value::Record(ys)) => {
            xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys.iter())
                    .all(|((kx, vx), (ky, vy))| kx == ky && values_bit_identical(vx, vy))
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
        ) => {
            na == nb
                && pa.len() == pb.len()
                && pa
                    .iter()
                    .zip(pb.iter())
                    .all(|(x, y)| values_bit_identical(x, y))
        }
        _ => lhs == rhs,
    }
}

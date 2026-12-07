//! Shared, zero-duplication conversion and canonical formatting between
//! `zed-kernel` [`Value`]s and standalone `zed-rt` [`OwnedWord`]s.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use zed_codegen::rt_owned;
use zed_intern::{Interner, SymId};
use zed_kernel::{IntRange, Value};
use zed_num::{CanonF64, Int};
use zed_rt::{ObjTag, OwnedWord, RANGE_FLAG_INCLUSIVE, RANGE_FLAG_OPEN, RtContext, WordRef};

use crate::{DriverError, rt_err};

/// Converts a reference-kernel [`Value`] into a linear [`OwnedWord`] handle in `ctx`.
///
/// Caller is responsible for releasing the returned handle via `ctx.heap.release`.
pub fn kernel_to_word(ctx: &mut RtContext, val: &Value) -> Result<OwnedWord, DriverError> {
    match val {
        Value::Unit => Ok(OwnedWord::unit()),
        Value::Bool(b) => Ok(OwnedWord::bool(*b)),
        Value::Int(n) => rt_owned::try_int_to_owned_word(ctx, n).map_err(rt_err),
        Value::Rat(r) => rt_owned::try_rat_to_owned_word(ctx, r).map_err(rt_err),
        Value::F64(f) => Ok(OwnedWord::f64(f.get())),
        Value::Str(s) => ctx.heap.alloc_rope_str_owned(s).map_err(rt_err),
        Value::Bytes(raw) => ctx.heap.alloc_bytes_owned(raw).map_err(rt_err),
        Value::Atom { name, payload } => atom_to_word(ctx, *name, payload),
        Value::Tuple(xs) => seq_to_tuple_word(ctx, xs),
        Value::Record(fields) => record_to_word(ctx, fields),
        Value::Range(r) => range_to_word(ctx, r),
        Value::IntervalSet(ivs) => ctx.heap.alloc_interval_set_owned(ivs).map_err(rt_err),
        Value::Family(entries) => family_to_word(ctx, entries),
        other => Err(DriverError::Runtime(format!(
            "unsupported kernel value conversion: {other:?}"
        ))),
    }
}

fn convert_val_slice(ctx: &mut RtContext, xs: &[Value]) -> Result<Vec<OwnedWord>, DriverError> {
    let mut items = Vec::with_capacity(xs.len());
    for v in xs {
        match kernel_to_word(ctx, v) {
            Ok(w) => items.push(w),
            Err(err) => {
                release_owned_words(ctx, items);
                return Err(err);
            }
        }
    }
    Ok(items)
}

fn atom_to_word(
    ctx: &mut RtContext,
    name: SymId,
    payload: &[Value],
) -> Result<OwnedWord, DriverError> {
    if payload.is_empty() {
        return Ok(OwnedWord::atom(name.0));
    }
    let items = convert_val_slice(ctx, payload)?;
    let refs: Vec<&OwnedWord> = items.iter().collect();
    let out = rt_owned::encode_atom_payload_owned(ctx, name.0, &refs);
    release_owned_words(ctx, items);
    out.map_err(rt_err)
}

fn seq_to_tuple_word(ctx: &mut RtContext, xs: &[Value]) -> Result<OwnedWord, DriverError> {
    let items = convert_val_slice(ctx, xs)?;
    let refs: Vec<&OwnedWord> = items.iter().collect();
    let out = ctx.heap.alloc_tuple_owned(&refs);
    release_owned_words(ctx, items);
    out.map_err(rt_err)
}

fn record_to_word(
    ctx: &mut RtContext,
    fields: &BTreeMap<SymId, Value>,
) -> Result<OwnedWord, DriverError> {
    let mut pairs: Vec<(u32, OwnedWord)> = Vec::with_capacity(fields.len());
    for (&k, v) in fields {
        match kernel_to_word(ctx, v) {
            Ok(w) => pairs.push((k.0, w)),
            Err(err) => {
                release_owned_words(ctx, pairs.into_iter().map(|(_, w)| w).collect());
                return Err(err);
            }
        }
    }
    let refs: Vec<(u32, &OwnedWord)> = pairs.iter().map(|(k, v)| (*k, v)).collect();
    let out = ctx.heap.alloc_record_owned(&refs);
    release_owned_words(ctx, pairs.into_iter().map(|(_, w)| w).collect());
    out.map_err(rt_err)
}

fn range_to_word(ctx: &mut RtContext, r: &IntRange) -> Result<OwnedWord, DriverError> {
    let start = r
        .start
        .to_i64()
        .ok_or_else(|| DriverError::Runtime("range start exceeds i64".to_owned()))?;
    match &r.end {
        None => ctx.heap.alloc_range_open_owned(start, 1).map_err(rt_err),
        Some(end_i) => {
            let end = end_i
                .to_i64()
                .ok_or_else(|| DriverError::Runtime("range end exceeds i64".to_owned()))?;
            ctx.heap
                .alloc_range_owned(start, end, 1, r.inclusive)
                .map_err(rt_err)
        }
    }
}

fn family_to_word(
    ctx: &mut RtContext,
    entries: &BTreeMap<Value, Value>,
) -> Result<OwnedWord, DriverError> {
    let mut pairs: Vec<(OwnedWord, OwnedWord)> = Vec::with_capacity(entries.len());
    for (k, v) in entries {
        let kw = match kernel_to_word(ctx, k) {
            Ok(w) => w,
            Err(err) => {
                release_word_pairs(ctx, pairs);
                return Err(err);
            }
        };
        let vw = match kernel_to_word(ctx, v) {
            Ok(w) => w,
            Err(err) => {
                let _ = ctx.heap.release(kw);
                release_word_pairs(ctx, pairs);
                return Err(err);
            }
        };
        pairs.push((kw, vw));
    }
    let refs: Vec<(&OwnedWord, &OwnedWord)> = pairs.iter().map(|(k, v)| (k, v)).collect();
    let out = ctx.heap.alloc_pmap_owned(&refs);
    release_word_pairs(ctx, pairs);
    out.map_err(rt_err)
}

fn release_owned_words(ctx: &mut RtContext, words: Vec<OwnedWord>) {
    for w in words {
        let _ = ctx.heap.release(w);
    }
}

fn release_word_pairs(ctx: &mut RtContext, pairs: Vec<(OwnedWord, OwnedWord)>) {
    for (k, v) in pairs {
        let _ = ctx.heap.release(k);
        let _ = ctx.heap.release(v);
    }
}

/// Converts a borrowed live [`WordRef`] back into a [`zed_kernel::Value`] without
/// altering reference counts.
pub fn word_to_kernel<'a>(ctx: &'a RtContext, word: WordRef<'a>) -> Result<Value, DriverError> {
    if word.is_unit() {
        return Ok(Value::Unit);
    }
    if let Some(b) = word.as_bool() {
        return Ok(Value::Bool(b));
    }
    if let Some(n) = rt_owned::word_ref_to_int(ctx, word) {
        return Ok(Value::Int(n));
    }
    if let Some(f) = word.as_f64() {
        return Ok(Value::F64(CanonF64::new(f)));
    }
    if let Some(r) = rt_owned::word_ref_to_rat(ctx, word) {
        return Ok(Value::Rat(r));
    }
    if let Some((id, payloads)) = rt_owned::decode_atom_payload_ref(ctx, word) {
        let mut decoded = Vec::with_capacity(payloads.len());
        for pw in payloads {
            decoded.push(word_to_kernel(ctx, pw)?);
        }
        return Ok(Value::Atom {
            name: SymId(id),
            payload: decoded,
        });
    }
    heap_word_to_kernel(ctx, word)
}

fn heap_word_to_kernel<'a>(ctx: &'a RtContext, word: WordRef<'a>) -> Result<Value, DriverError> {
    let hdr = ctx.heap.inspect_header(word).map_err(rt_err)?;
    match hdr.tag {
        ObjTag::RopeLeaf | ObjTag::RopeConcat => ctx
            .heap
            .inspect_rope_to_string(word)
            .map(Value::Str)
            .map_err(rt_err),
        ObjTag::Tuple => decode_word_seq(ctx, &ctx.heap.inspect_tuple_items(word).map_err(rt_err)?),
        ObjTag::Array => decode_word_seq(ctx, &ctx.heap.inspect_array_items(word).map_err(rt_err)?),
        ObjTag::PVecRoot => {
            decode_word_seq(ctx, &ctx.heap.inspect_pvec_items(word).map_err(rt_err)?)
        }
        ObjTag::PamSeq => {
            decode_word_seq(ctx, &ctx.heap.inspect_pam_seq_items(word).map_err(rt_err)?)
        }
        ObjTag::BytesSlice => Ok(Value::Bytes(
            ctx.heap.inspect_bytes(word).map_err(rt_err)?.to_vec(),
        )),
        ObjTag::Record => {
            decode_record_fields(ctx, &ctx.heap.inspect_record_fields(word).map_err(rt_err)?)
        }
        ObjTag::PMap => decode_pmap(ctx, &ctx.heap.inspect_pmap_entries(word).map_err(rt_err)?),
        ObjTag::PSet => decode_pset(ctx, &ctx.heap.inspect_pset_items(word).map_err(rt_err)?),
        ObjTag::Range => {
            let b = ctx.heap.inspect_range(word).map_err(rt_err)?;
            if b.step != 1 {
                return Err(DriverError::Runtime(format!(
                    "cannot decode stepped runtime range (step={}) into unit-step kernel IntRange",
                    b.step
                )));
            }
            let start = Int::from(b.start);
            let rng = if (b.flags & RANGE_FLAG_OPEN) != 0 {
                IntRange::open(start)
            } else if (b.flags & RANGE_FLAG_INCLUSIVE) != 0 {
                IntRange::closed(start, Int::from(b.end))
            } else {
                IntRange::half_open(start, Int::from(b.end))
            };
            Ok(Value::Range(rng))
        }
        ObjTag::IntervalSet => Ok(Value::IntervalSet(
            ctx.heap
                .inspect_interval_set(word)
                .map_err(rt_err)?
                .iter()
                .map(|iv| (iv.lo, iv.hi))
                .collect(),
        )),
        other => Err(DriverError::Runtime(format!(
            "cannot decode runtime heap tag {other:?} into kernel value"
        ))),
    }
}

fn decode_pmap<'a>(
    ctx: &'a RtContext,
    entries: &[(WordRef<'a>, WordRef<'a>)],
) -> Result<Value, DriverError> {
    let map = entries
        .iter()
        .map(|&(k, v)| Ok((word_to_kernel(ctx, k)?, word_to_kernel(ctx, v)?)))
        .collect::<Result<BTreeMap<_, _>, DriverError>>()?;
    Ok(Value::Family(map))
}

fn decode_pset<'a>(ctx: &'a RtContext, items: &[WordRef<'a>]) -> Result<Value, DriverError> {
    let map = items
        .iter()
        .map(|&w| {
            let v = word_to_kernel(ctx, w)?;
            Ok((v.clone(), v))
        })
        .collect::<Result<BTreeMap<_, _>, DriverError>>()?;
    Ok(Value::Family(map))
}

fn decode_word_seq<'a>(ctx: &'a RtContext, xs: &[WordRef<'a>]) -> Result<Value, DriverError> {
    Ok(Value::Tuple(
        xs.iter()
            .map(|&w| word_to_kernel(ctx, w))
            .collect::<Result<Vec<_>, _>>()?,
    ))
}

fn decode_record_fields<'a>(
    ctx: &'a RtContext,
    fields: &[(u32, WordRef<'a>)],
) -> Result<Value, DriverError> {
    let map = fields
        .iter()
        .map(|&(key, val)| Ok((SymId(key), word_to_kernel(ctx, val)?)))
        .collect::<Result<BTreeMap<_, _>, DriverError>>()?;
    Ok(Value::Record(map))
}

/// Formats `word` in the exact canonical wire representation shared with AOT
/// executables (`zed-codegen::rt_cmp::format_word_canonical`), preserving
/// exact IEEE-754 bit patterns (`-0.0`, `+0.0`, canonical quiet `NaN`).
#[must_use]
pub fn format_word_canonical<'a>(ctx: &'a RtContext, word: WordRef<'a>) -> String {
    rt_owned::format_word_ref_canonical(ctx, word)
        .unwrap_or_else(|_| "<invalid-heap-word>".to_owned())
}

pub(crate) fn format_owned_canonical(ctx: &RtContext, word: &OwnedWord) -> String {
    word.as_ref(&ctx.heap).map_or_else(
        |_| "<invalid-heap-word>".to_owned(),
        |r| format_word_canonical(ctx, r),
    )
}

pub(crate) fn surface_eq_and_format_owned(
    ctx: &RtContext,
    lhs: &OwnedWord,
    rhs: &OwnedWord,
    interner: &Interner,
) -> (bool, String, String) {
    let (Ok(lr), Ok(rr)) = (lhs.as_ref(&ctx.heap), rhs.as_ref(&ctx.heap)) else {
        let bad = "<invalid-heap-word>".to_owned();
        return (false, bad.clone(), bad);
    };
    let ok = rt_owned::word_ref_surface_eq(ctx, lr, rr).unwrap_or(false);
    let ls = format_word_surface(ctx, lr, interner);
    let rs = format_word_surface(ctx, rr, interner);
    (ok, ls, rs)
}

/// Formats `word` into human-readable Zed surface syntax using `interner` for
/// atom names (`#name`).
#[must_use]
pub fn format_word_surface<'a>(
    ctx: &'a RtContext,
    word: WordRef<'a>,
    interner: &Interner,
) -> String {
    let mut out = String::new();
    write_word_surface(ctx, word, interner, &mut out);
    out
}

fn write_word_surface<'a>(
    ctx: &'a RtContext,
    word: WordRef<'a>,
    interner: &Interner,
    out: &mut String,
) {
    if word.is_unit() {
        out.push_str("()");
    } else if let Some(b) = word.as_bool() {
        out.push_str(if b { "true" } else { "false" });
    } else if let Some(n) = rt_owned::word_ref_to_int(ctx, word) {
        let _ = write!(out, "{n}");
    } else if let Some(f) = word.as_f64() {
        let _ = write!(out, "{f}");
    } else if let Some(r) = rt_owned::word_ref_to_rat(ctx, word) {
        let _ = write!(out, "{}/{}r", r.num(), r.den());
    } else if let Some(id) = word.as_atom() {
        write_atom_name(interner, id, out);
    } else {
        write_heap_surface(ctx, word, interner, out);
    }
}

fn write_heap_surface<'a>(
    ctx: &'a RtContext,
    word: WordRef<'a>,
    interner: &Interner,
    out: &mut String,
) {
    if let Some((id, payloads)) = rt_owned::decode_atom_payload_ref(ctx, word) {
        write_atom_name(interner, id, out);
        if !payloads.is_empty() {
            write_seq_surface(ctx, &payloads, '(', ')', interner, out);
        }
        return;
    }
    if ctx
        .heap
        .inspect_header(word)
        .is_ok_and(|h| matches!(h.tag, ObjTag::RopeLeaf | ObjTag::RopeConcat))
        && let Ok(s) = ctx.heap.inspect_rope_to_string(word)
    {
        let _ = write!(out, "{s:?}");
        return;
    }
    if let Ok(items) = ctx.heap.inspect_tuple_items(word) {
        write_seq_surface(ctx, &items, '(', ')', interner, out);
        return;
    }
    if let Ok(items) = ctx
        .heap
        .inspect_pam_seq_items(word)
        .or_else(|_| ctx.heap.inspect_pvec_items(word))
        .or_else(|_| ctx.heap.inspect_array_items(word))
    {
        write_seq_surface(ctx, &items, '[', ']', interner, out);
        return;
    }
    if let Ok(bytes) = ctx.heap.inspect_bytes(word) {
        crate::value_codec_typed::write_bytes_surface(bytes, out);
        return;
    }
    if let Ok(entries) = ctx.heap.inspect_pmap_entries(word) {
        out.push_str("Map(");
        for (i, &(k, v)) in entries.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            out.push('(');
            write_word_surface(ctx, k, interner, out);
            out.push_str(", ");
            write_word_surface(ctx, v, interner, out);
            out.push(')');
        }
        out.push(')');
        return;
    }
    if let Ok(items) = ctx.heap.inspect_pset_items(word) {
        out.push_str("Set");
        write_seq_surface(ctx, &items, '(', ')', interner, out);
        return;
    }
    if let Ok(b) = ctx.heap.inspect_range(word) {
        write_range_surface(b, out);
        return;
    }
    if let Ok(ivs) = ctx.heap.inspect_interval_set(word) {
        crate::value_codec_typed::write_interval_set_surface(ivs, out);
        return;
    }
    if let Ok(fields) = ctx.heap.inspect_record_fields(word) {
        write_record_surface(ctx, &fields, interner, out);
        return;
    }
    out.push_str("<fn>");
}

fn write_range_surface(b: zed_rt::RangeBody, out: &mut String) {
    let _ = if (b.flags & RANGE_FLAG_OPEN) != 0 {
        write!(out, "{}..", b.start)
    } else if (b.flags & RANGE_FLAG_INCLUSIVE) != 0 {
        write!(out, "{}..={}", b.start, b.end)
    } else {
        write!(out, "{}..<{}", b.start, b.end)
    };
    if b.step != 1 {
        let _ = write!(out, " by {}", b.step);
    }
}

fn write_record_surface<'a>(
    ctx: &'a RtContext,
    fields: &[(u32, WordRef<'a>)],
    interner: &Interner,
    out: &mut String,
) {
    if fields.is_empty() {
        out.push_str("{}");
        return;
    }
    out.push_str("{ ");
    for (idx, &(key, value)) in fields.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        let _ = match interner.resolve(SymId(key)) {
            Some(name) => write!(out, "{name}: "),
            None => write!(out, "f{key}: "),
        };
        write_word_surface(ctx, value, interner, out);
    }
    out.push_str(" }");
}

fn write_seq_surface<'a>(
    ctx: &'a RtContext,
    items: &[WordRef<'a>],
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
    let _ = match interner.resolve(SymId(id)) {
        Some(name) => write!(out, "#{name}"),
        None => write!(out, "#{id}"),
    };
}

pub use crate::value_codec_typed::values_bit_identical;

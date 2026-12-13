//! Shared, zero-duplication iterative conversion and canonical formatting between
//! `zed-kernel` [`Value`]s and standalone `zed-rt` [`OwnedWord`]s.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use zed_codegen::rt_owned;
use zed_intern::{Interner, SymId};
use zed_kernel::{IntRange, Value};
use zed_num::CanonF64;
use zed_rt::{ObjTag, OwnedWord, RtContext, WordRef};

use crate::{DriverError, rt_err};

enum ToWordFinish {
    Atom(u32, usize),
    Tuple(usize),
    Record(Vec<u32>),
    Family(usize),
}

enum ToWordTask<'a> {
    Enter(&'a Value),
    Finish(ToWordFinish),
}

/// Converts a reference-kernel [`Value`] into a linear [`OwnedWord`] handle in `ctx`
/// using a strictly iterative explicit stack (stack-safe and leak-free on error).
///
/// Caller is responsible for releasing the returned handle via `ctx.heap.release`.
pub fn kernel_to_word(ctx: &mut RtContext, root: &Value) -> Result<OwnedWord, DriverError> {
    let mut work = vec![ToWordTask::Enter(root)];
    let mut vals: Vec<OwnedWord> = Vec::new();
    while let Some(task) = work.pop() {
        let step = match task {
            ToWordTask::Enter(val) => enter_kernel_to_word(ctx, val, &mut work, &mut vals),
            ToWordTask::Finish(fin) => finish_kernel_to_word(ctx, fin, &mut vals),
        };
        if let Err(err) = step {
            release_owned_words(ctx, vals);
            return Err(err);
        }
    }
    Ok(vals.pop().unwrap_or_else(OwnedWord::unit))
}

fn enter_kernel_to_word<'a>(
    ctx: &mut RtContext,
    val: &'a Value,
    work: &mut Vec<ToWordTask<'a>>,
    vals: &mut Vec<OwnedWord>,
) -> Result<(), DriverError> {
    match val {
        Value::Unit => vals.push(OwnedWord::unit()),
        Value::Bool(b) => vals.push(OwnedWord::bool(*b)),
        Value::Int(n) => vals.push(rt_owned::try_int_to_owned_word(ctx, n).map_err(rt_err)?),
        Value::Rat(r) => vals.push(rt_owned::try_rat_to_owned_word(ctx, r).map_err(rt_err)?),
        Value::F64(f) => vals.push(OwnedWord::f64(f.get())),
        Value::Str(s) => vals.push(ctx.heap.alloc_rope_str_owned(s).map_err(rt_err)?),
        Value::Bytes(raw) => vals.push(ctx.heap.alloc_bytes_owned(raw).map_err(rt_err)?),
        Value::Range(r) => vals.push(range_to_word(ctx, r)?),
        Value::IntervalSet(ivs) => {
            vals.push(ctx.heap.alloc_interval_set_owned(ivs).map_err(rt_err)?)
        }
        Value::Atom { name, payload } if payload.is_empty() => vals.push(OwnedWord::atom(name.0)),
        Value::Atom { name, payload } => {
            work.push(ToWordTask::Finish(ToWordFinish::Atom(
                name.0,
                payload.len(),
            )));
            work.extend(payload.iter().rev().map(ToWordTask::Enter));
        }
        Value::Tuple(xs) => {
            work.push(ToWordTask::Finish(ToWordFinish::Tuple(xs.len())));
            work.extend(xs.iter().rev().map(ToWordTask::Enter));
        }
        Value::Record(fields) => {
            let keys: Vec<u32> = fields.keys().map(|k| k.0).collect();
            work.push(ToWordTask::Finish(ToWordFinish::Record(keys)));
            work.extend(fields.values().rev().map(ToWordTask::Enter));
        }
        Value::Family(entries) => {
            work.push(ToWordTask::Finish(ToWordFinish::Family(entries.len())));
            for (k, v) in entries.iter().rev() {
                work.extend([ToWordTask::Enter(v), ToWordTask::Enter(k)]);
            }
        }
        other => {
            return Err(DriverError::Runtime(format!(
                "unsupported kernel value conversion: {other:?}"
            )));
        }
    }
    Ok(())
}

fn finish_kernel_to_word(
    ctx: &mut RtContext,
    fin: ToWordFinish,
    vals: &mut Vec<OwnedWord>,
) -> Result<(), DriverError> {
    let n = match &fin {
        ToWordFinish::Atom(_, l) | ToWordFinish::Tuple(l) => *l,
        ToWordFinish::Record(k) => k.len(),
        ToWordFinish::Family(p) => p.saturating_mul(2),
    };
    let items: Vec<OwnedWord> = vals.drain(vals.len().saturating_sub(n)..).collect();
    let out = match fin {
        ToWordFinish::Atom(tag, _) => {
            let refs: Vec<_> = items.iter().collect();
            rt_owned::encode_atom_payload_owned(ctx, tag, &refs)
        }
        ToWordFinish::Tuple(_) => {
            let refs: Vec<_> = items.iter().collect();
            ctx.heap.alloc_tuple_owned(&refs)
        }
        ToWordFinish::Record(keys) => {
            let refs: Vec<_> = keys.iter().copied().zip(items.iter()).collect();
            ctx.heap.alloc_record_owned(&refs)
        }
        ToWordFinish::Family(_) => {
            let refs: Vec<_> = items
                .as_chunks::<2>()
                .0
                .iter()
                .map(|[k, v]| (k, v))
                .collect();
            ctx.heap.alloc_pmap_owned(&refs)
        }
    };
    release_owned_words(ctx, items);
    vals.push(out.map_err(rt_err)?);
    Ok(())
}

fn range_to_word(ctx: &mut RtContext, r: &IntRange) -> Result<OwnedWord, DriverError> {
    let start = r
        .start
        .to_i64()
        .ok_or_else(|| DriverError::Runtime("range start exceeds i64".to_owned()))?;
    match &r.end {
        None => ctx.heap.alloc_range_open_owned(start, 1).map_err(rt_err),
        Some(e) => ctx
            .heap
            .alloc_range_owned(
                start,
                e.to_i64()
                    .ok_or_else(|| DriverError::Runtime("range end exceeds i64".to_owned()))?,
                1,
                r.inclusive,
            )
            .map_err(rt_err),
    }
}

fn release_owned_words(ctx: &mut RtContext, words: Vec<OwnedWord>) {
    words.into_iter().for_each(|w| _ = ctx.heap.release(w));
}

enum FromWordTask<'a> {
    Enter(WordRef<'a>),
    FinishAtom(u32, usize),
    FinishSeq(usize),
    FinishRecord(Vec<u32>),
    FinishPMap(usize),
    FinishPSet(usize),
}

/// Converts a borrowed live [`WordRef`] back into a [`zed_kernel::Value`] without
/// altering reference counts (strictly iterative, stack-safe on deep graphs).
pub fn word_to_kernel<'a>(ctx: &'a RtContext, root: WordRef<'a>) -> Result<Value, DriverError> {
    let mut work = vec![FromWordTask::Enter(root)];
    let mut vals: Vec<Value> = Vec::new();
    while let Some(task) = work.pop() {
        match task {
            FromWordTask::Enter(word) => enter_word_to_kernel(ctx, word, &mut work, &mut vals)?,
            FromWordTask::FinishAtom(id, len) => {
                let payload = vals.drain(vals.len().saturating_sub(len)..).collect();
                vals.push(Value::Atom {
                    name: SymId(id),
                    payload,
                });
            }
            FromWordTask::FinishSeq(len) => {
                let items = vals.drain(vals.len().saturating_sub(len)..).collect();
                vals.push(Value::Tuple(items));
            }
            FromWordTask::FinishRecord(keys) => {
                let start = vals.len().saturating_sub(keys.len());
                let map = keys
                    .into_iter()
                    .map(SymId)
                    .zip(vals.drain(start..))
                    .collect();
                vals.push(Value::Record(map));
            }
            FromWordTask::FinishPMap(pairs) => {
                let start = vals.len().saturating_sub(pairs.saturating_mul(2));
                let mut map = BTreeMap::new();
                let mut flat = vals.drain(start..);
                while let (Some(k), Some(v)) = (flat.next(), flat.next()) {
                    map.insert(k, v);
                }
                drop(flat);
                vals.push(Value::Family(map));
            }
            FromWordTask::FinishPSet(len) => {
                let start = vals.len().saturating_sub(len);
                let map = vals.drain(start..).map(|v| (v.clone(), v)).collect();
                vals.push(Value::Family(map));
            }
        }
    }
    Ok(vals.pop().unwrap_or(Value::Unit))
}

fn enter_word_to_kernel<'a>(
    ctx: &'a RtContext,
    word: WordRef<'a>,
    work: &mut Vec<FromWordTask<'a>>,
    vals: &mut Vec<Value>,
) -> Result<(), DriverError> {
    if word.is_unit() {
        vals.push(Value::Unit);
    } else if let Some(b) = word.as_bool() {
        vals.push(Value::Bool(b));
    } else if let Some(n) = rt_owned::word_ref_to_int(ctx, word) {
        vals.push(Value::Int(n));
    } else if let Some(f) = word.as_f64() {
        vals.push(Value::F64(CanonF64::new(f)));
    } else if let Some(r) = rt_owned::word_ref_to_rat(ctx, word) {
        vals.push(Value::Rat(r));
    } else if word.is_small_str() {
        vals.push(Value::Str(
            ctx.heap.inspect_rope_to_string(word).map_err(rt_err)?,
        ));
    } else if word.is_small_bytes() {
        vals.push(Value::Bytes(
            ctx.heap.inspect_bytes(word).map_err(rt_err)?.to_vec(),
        ));
    } else if let Some((id, payloads)) = rt_owned::decode_atom_payload_ref(ctx, word) {
        work.push(FromWordTask::FinishAtom(id, payloads.len()));
        work.extend(payloads.into_iter().rev().map(FromWordTask::Enter));
    } else {
        return enter_heap_word_to_kernel(ctx, word, work, vals);
    }
    Ok(())
}

fn enter_heap_word_to_kernel<'a>(
    ctx: &'a RtContext,
    word: WordRef<'a>,
    work: &mut Vec<FromWordTask<'a>>,
    vals: &mut Vec<Value>,
) -> Result<(), DriverError> {
    let hdr = ctx.heap.inspect_header(word).map_err(rt_err)?;
    match hdr.tag {
        ObjTag::RopeLeaf | ObjTag::RopeConcat => {
            vals.push(Value::Str(
                ctx.heap.inspect_rope_to_string(word).map_err(rt_err)?,
            ));
        }
        ObjTag::Tuple
        | ObjTag::Array
        | ObjTag::FlatI64
        | ObjTag::FlatF64
        | ObjTag::PVecRoot
        | ObjTag::PamSeq => {
            let xs = match hdr.tag {
                ObjTag::Tuple => ctx.heap.inspect_tuple_items(word).map_err(rt_err)?,
                ObjTag::Array => ctx.heap.inspect_array_items(word).map_err(rt_err)?,
                ObjTag::FlatI64 | ObjTag::FlatF64 => {
                    ctx.heap.inspect_flat_items(word).map_err(rt_err)?
                }
                ObjTag::PVecRoot => ctx.heap.inspect_pvec_items(word).map_err(rt_err)?,
                _ => ctx.heap.inspect_pam_seq_items(word).map_err(rt_err)?,
            };
            work.push(FromWordTask::FinishSeq(xs.len()));
            work.extend(xs.into_iter().rev().map(FromWordTask::Enter));
        }
        ObjTag::BytesSlice => {
            vals.push(Value::Bytes(
                ctx.heap.inspect_bytes(word).map_err(rt_err)?.to_vec(),
            ));
        }
        ObjTag::Record => {
            let fs = ctx.heap.inspect_record_fields(word).map_err(rt_err)?;
            work.push(FromWordTask::FinishRecord(
                fs.iter().map(|&(k, _)| k).collect(),
            ));
            work.extend(fs.into_iter().rev().map(|(_, v)| FromWordTask::Enter(v)));
        }
        ObjTag::PMap | ObjTag::FlatMap => {
            let es = ctx.heap.inspect_pmap_entries(word).map_err(rt_err)?;
            work.push(FromWordTask::FinishPMap(es.len()));
            for (k, v) in es.into_iter().rev() {
                work.extend([FromWordTask::Enter(v), FromWordTask::Enter(k)]);
            }
        }
        ObjTag::PSet => {
            let items = ctx.heap.inspect_pset_items(word).map_err(rt_err)?;
            work.push(FromWordTask::FinishPSet(items.len()));
            work.extend(items.into_iter().rev().map(FromWordTask::Enter));
        }
        ObjTag::Range => {
            vals.push(Value::Range(crate::value_codec_typed::decode_range_body(
                ctx.heap.inspect_range(word).map_err(rt_err)?,
            )?));
        }
        ObjTag::IntervalSet => {
            let ivs = ctx.heap.inspect_interval_set(word).map_err(rt_err)?;
            vals.push(Value::IntervalSet(
                ivs.iter().map(|iv| (iv.lo, iv.hi)).collect(),
            ));
        }
        other => {
            return Err(DriverError::Runtime(format!(
                "cannot decode runtime heap tag {other:?} into kernel value"
            )));
        }
    }
    Ok(())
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
    (
        rt_owned::word_ref_surface_eq(ctx, lr, rr).unwrap_or(false),
        format_word_surface(ctx, lr, interner),
        format_word_surface(ctx, rr, interner),
    )
}

enum FmtTask<'a> {
    Word(WordRef<'a>),
    Lit(&'static str),
    FieldKey(u32),
}

/// Formats `word` into human-readable Zed surface syntax using `interner` for
/// atom names (`#name`), using a strictly iterative explicit task stack.
#[must_use]
pub fn format_word_surface<'a>(
    ctx: &'a RtContext,
    word: WordRef<'a>,
    interner: &Interner,
) -> String {
    let mut out = String::new();
    let mut stack = vec![FmtTask::Word(word)];
    while let Some(task) = stack.pop() {
        match task {
            FmtTask::Lit(s) => out.push_str(s),
            FmtTask::FieldKey(key) => {
                let _ = match interner.resolve(SymId(key)) {
                    Some(name) => write!(out, "{name}: "),
                    None => write!(out, "f{key}: "),
                };
            }
            FmtTask::Word(w) => format_word_step(ctx, w, interner, &mut out, &mut stack),
        }
    }
    out
}

fn format_word_step<'a>(
    ctx: &'a RtContext,
    word: WordRef<'a>,
    interner: &Interner,
    out: &mut String,
    stack: &mut Vec<FmtTask<'a>>,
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
        let _ = match interner.resolve(SymId(id)) {
            Some(name) => write!(out, "#{name}"),
            None => write!(out, "#{id}"),
        };
    } else {
        format_heap_step(ctx, word, interner, out, stack);
    }
}

fn push_seq_tasks<'a>(
    items: &[WordRef<'a>],
    open: &'static str,
    close: &'static str,
    stack: &mut Vec<FmtTask<'a>>,
) {
    stack.push(FmtTask::Lit(close));
    for (idx, &item) in items.iter().enumerate().rev() {
        stack.push(FmtTask::Word(item));
        if idx > 0 {
            stack.push(FmtTask::Lit(", "));
        }
    }
    stack.push(FmtTask::Lit(open));
}

fn format_heap_step<'a>(
    ctx: &'a RtContext,
    word: WordRef<'a>,
    interner: &Interner,
    out: &mut String,
    stack: &mut Vec<FmtTask<'a>>,
) {
    if let Some((id, payloads)) = rt_owned::decode_atom_payload_ref(ctx, word) {
        let _ = match interner.resolve(SymId(id)) {
            Some(name) => write!(out, "#{name}"),
            None => write!(out, "#{id}"),
        };
        if !payloads.is_empty() {
            push_seq_tasks(&payloads, "(", ")", stack);
        }
        return;
    }
    if (word.is_small_str()
        || ctx
            .heap
            .inspect_header(word)
            .is_ok_and(|h| matches!(h.tag, ObjTag::RopeLeaf | ObjTag::RopeConcat)))
        && let Ok(s) = ctx.heap.inspect_rope_to_string(word)
    {
        let _ = write!(out, "{s:?}");
        return;
    }
    if let Ok(items) = ctx.heap.inspect_tuple_items(word) {
        push_seq_tasks(&items, "(", ")", stack);
    } else if let Ok(items) = ctx
        .heap
        .inspect_pam_seq_items(word)
        .or_else(|_| ctx.heap.inspect_flat_items(word))
        .or_else(|_| ctx.heap.inspect_pvec_items(word))
        .or_else(|_| ctx.heap.inspect_array_items(word))
    {
        push_seq_tasks(&items, "[", "]", stack);
    } else if let Ok(bytes) = ctx.heap.inspect_bytes(word) {
        crate::value_codec_typed::write_bytes_surface(&bytes, out);
    } else if let Ok(entries) = ctx.heap.inspect_pmap_entries(word) {
        stack.push(FmtTask::Lit(")"));
        for (i, &(k, v)) in entries.iter().enumerate().rev() {
            stack.extend([
                FmtTask::Lit(")"),
                FmtTask::Word(v),
                FmtTask::Lit(", "),
                FmtTask::Word(k),
                FmtTask::Lit(if i > 0 { ", (" } else { "(" }),
            ]);
        }
        stack.push(FmtTask::Lit("Map("));
    } else if let Ok(items) = ctx.heap.inspect_pset_items(word) {
        push_seq_tasks(&items, "Set(", ")", stack);
    } else if let Ok(b) = ctx.heap.inspect_range(word) {
        crate::value_codec_typed::write_range_surface(b, out);
    } else if let Ok(ivs) = ctx.heap.inspect_interval_set(word) {
        crate::value_codec_typed::write_interval_set_surface(ivs, out);
    } else if let Ok(fields) = ctx.heap.inspect_record_fields(word) {
        if fields.is_empty() {
            out.push_str("{}");
            return;
        }
        stack.push(FmtTask::Lit(" }"));
        for (idx, &(key, value)) in fields.iter().enumerate().rev() {
            stack.push(FmtTask::Word(value));
            stack.push(FmtTask::FieldKey(key));
            if idx > 0 {
                stack.push(FmtTask::Lit(", "));
            }
        }
        stack.push(FmtTask::Lit("{ "));
    } else {
        out.push_str("<fn>");
    }
}

pub use crate::value_codec_typed::values_bit_identical;

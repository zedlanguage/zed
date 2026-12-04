//! Iterative structural equality and IEEE-754 relational ordering over
//! runtime [`Word`]s matching `zed_kernel::surface_eq` and `zed_kernel::ieee_order`.

use std::cmp::Ordering;

use zed_rt::{ObjTag, RANGE_FLAG_INCLUSIVE, RANGE_FLAG_OPEN, RtContext, Word, tag};

use crate::abi_map::{AtomTable, INTERNAL_BYTES_TAG, INTERNAL_MULTI_PAYLOAD_TAG};
use crate::rt_arith::{word_to_int, word_to_rat};

/// Iterative IEEE-754 structural equality matching `zed_kernel::surface_eq`.
///
/// Inline scalar comparisons (`F64`, `Int`, `Bool`, `Unit`, `Atom`) execute with
/// **zero heap allocation**; the iterative worklist `Vec` is only allocated when
/// descending into compound heap containers.
///
/// # Safety
/// Any heap pointer reachable from `lhs` or `rhs` must point to a live object owned by `ctx.heap`.
#[expect(unsafe_code, reason = "unsafe-contract raw Word structural equality")]
#[must_use]
pub unsafe fn word_surface_eq(ctx: &RtContext, lhs: Word, rhs: Word) -> bool {
    let mut cur = Some((lhs, rhs));
    let mut stack: Vec<(Word, Word)> = Vec::new();
    while let Some((a, b)) = cur.take().or_else(|| stack.pop()) {
        if a.tag() == tag::F64 && b.tag() == tag::F64 {
            if f64::from_bits(a.payload_bits()) != f64::from_bits(b.payload_bits()) {
                return false;
            }
            continue;
        }
        if a.is_scalar() && b.is_scalar() {
            if a != b {
                return false;
            }
            continue;
        }
        // SAFETY: Caller guarantees `lhs`, `rhs`, and all nested heap words live in `ctx.heap`.
        if !unsafe { word_compound_eq_step(ctx, a, b, &mut stack) } {
            return false;
        }
    }
    true
}

#[expect(
    unsafe_code,
    reason = "compound raw Word equality inspection on RtHeap"
)]
unsafe fn word_compound_eq_step(
    ctx: &RtContext,
    a: Word,
    b: Word,
    stack: &mut Vec<(Word, Word)>,
) -> bool {
    // SAFETY: Caller guarantees `a` and `b` are live words belonging to `ctx.heap`.
    unsafe {
        if let (Some(x), Some(y)) = (word_to_int(ctx, a), word_to_int(ctx, b)) {
            return x == y;
        }
        if let (Some(x), Some(y)) = (word_to_rat(ctx, a), word_to_rat(ctx, b)) {
            return x == y;
        }
        if is_rope(ctx, a) && is_rope(ctx, b) {
            return ctx.heap.rope_to_string(a).ok() == ctx.heap.rope_to_string(b).ok();
        }
        if let (Ok(xs), Ok(ys)) = (ctx.heap.tuple_items(a), ctx.heap.tuple_items(b)) {
            return push_slice_pairs(xs, ys, stack);
        }
        if let (Some(xs), Some(ys)) = (seq_vec_items(ctx, a), seq_vec_items(ctx, b)) {
            return push_slice_pairs(&xs, &ys, stack);
        }
        if let (Ok(ba), Ok(bb)) = (ctx.heap.bytes_as_slice(a), ctx.heap.bytes_as_slice(b)) {
            return ba == bb;
        }
        if let (Ok(ka), Ok(kb)) = (ctx.heap.pset_to_vec(a), ctx.heap.pset_to_vec(b)) {
            return push_slice_pairs(&ka, &kb, stack);
        }
        if let (Some(ea), Some(eb)) = (self_map_entries(ctx, a), self_map_entries(ctx, b)) {
            if ea.len() != eb.len() {
                return false;
            }
            for ((ka, va), (kb, vb)) in ea.into_iter().zip(eb) {
                stack.push((ka, kb));
                stack.push((va, vb));
            }
            return true;
        }
        if let (Ok(ra), Ok(rb)) = (ctx.heap.range_body(a), ctx.heap.range_body(b)) {
            return ra == rb;
        }
        if let (Ok(xs), Ok(ys)) = (ctx.heap.record_fields(a), ctx.heap.record_fields(b)) {
            if xs.len() != ys.len() {
                return false;
            }
            for (fx, fy) in xs.iter().zip(ys.iter()) {
                if fx.key != fy.key {
                    return false;
                }
                stack.push((fx.value, fy.value));
            }
            return true;
        }
        if let (Ok((ia, pa)), Ok((ib, pb))) = (
            ctx.heap.atom_payload_parts(a),
            ctx.heap.atom_payload_parts(b),
        ) {
            if ia != ib {
                return false;
            }
            stack.push((pa, pb));
            return true;
        }
        false
    }
}

#[expect(unsafe_code, reason = "reading PMap/PSet entries from raw Word")]
unsafe fn self_map_entries(ctx: &RtContext, w: Word) -> Option<Vec<(Word, Word)>> {
    // SAFETY: Caller guarantees `w` is a live word belonging to `ctx.heap`.
    unsafe {
        if let Ok(entries) = ctx.heap.pmap_entries(w) {
            return Some(entries);
        }
        let keys = ctx.heap.pset_to_vec(w).ok()?;
        Some(keys.into_iter().map(|k| (k, k)).collect())
    }
}

#[expect(
    unsafe_code,
    reason = "reading PVec/Array sequence items from raw Word"
)]
unsafe fn seq_vec_items(ctx: &RtContext, word: Word) -> Option<Vec<Word>> {
    // SAFETY: Caller guarantees `word` is a live word belonging to `ctx.heap`.
    unsafe {
        match ctx.heap.header(word).ok()?.tag {
            ObjTag::PamSeq => ctx.heap.pam_seq_to_vec(word).ok(),
            ObjTag::PVecRoot => ctx.heap.pvec_to_vec(word).ok(),
            ObjTag::Array => ctx.heap.array_items(word).ok().map(<[Word]>::to_vec),
            _ => None,
        }
    }
}

fn push_slice_pairs(xs: &[Word], ys: &[Word], stack: &mut Vec<(Word, Word)>) -> bool {
    if xs.len() != ys.len() {
        return false;
    }
    stack.extend(xs.iter().copied().zip(ys.iter().copied()));
    true
}

/// Iterative IEEE-754 relational ordering matching `zed_kernel::ieee_order`.
///
/// Returns `None` on incompatible types, `Some(None)` on unordered NaN, or
/// `Some(Some(Ordering))` for comparable values. Inline scalar comparisons
/// (`Int`, `F64`, `Bool`) execute with **zero heap allocation**; the iterative
/// worklist `Vec` is only allocated when descending into `Tuple` elements.
///
/// # Safety
/// Any heap pointer reachable from `lhs` or `rhs` must point to a live object owned by `ctx.heap`.
#[expect(unsafe_code, reason = "unsafe-contract raw Word relational ordering")]
#[must_use]
pub unsafe fn word_ieee_order(ctx: &RtContext, lhs: Word, rhs: Word) -> Option<Option<Ordering>> {
    let mut cur = Some((lhs, rhs));
    let mut stack: Vec<(Word, Word)> = Vec::new();
    // SAFETY: Caller guarantees `lhs`, `rhs`, and all nested heap words live in `ctx.heap`.
    unsafe {
        while let Some((a, b)) = cur.take().or_else(|| stack.pop()) {
            if let (Some(x), Some(y)) = (a.as_int(), b.as_int()) {
                match x.cmp(&y) {
                    Ordering::Equal => continue,
                    ord => return Some(Some(ord)),
                }
            }
            if let (Some(x), Some(y)) = (a.as_f64(), b.as_f64()) {
                let Some(ord) = x.partial_cmp(&y) else {
                    return Some(None);
                };
                if ord != Ordering::Equal {
                    return Some(Some(ord));
                }
                continue;
            }
            if let (Some(x), Some(y)) = (a.as_bool(), b.as_bool()) {
                match x.cmp(&y) {
                    Ordering::Equal => continue,
                    ord => return Some(Some(ord)),
                }
            }
            if let (Some(x), Some(y)) = (word_to_int(ctx, a), word_to_int(ctx, b)) {
                match x.cmp(&y) {
                    Ordering::Equal => continue,
                    ord => return Some(Some(ord)),
                }
            }
            if let (Some(x), Some(y)) = (word_to_rat(ctx, a), word_to_rat(ctx, b)) {
                match x.cmp(&y) {
                    Ordering::Equal => continue,
                    ord => return Some(Some(ord)),
                }
            }
            if is_rope(ctx, a) && is_rope(ctx, b) {
                let (sa, sb) = (
                    ctx.heap.rope_to_string(a).ok()?,
                    ctx.heap.rope_to_string(b).ok()?,
                );
                match sa.cmp(&sb) {
                    Ordering::Equal => continue,
                    ord => return Some(Some(ord)),
                }
            }
            if let Some(ord) = cmp_bytes_pair(ctx, a, b) {
                match ord {
                    Ordering::Equal => continue,
                    ord => return Some(Some(ord)),
                }
            }
            if let (Ok(xs), Ok(ys)) = (ctx.heap.tuple_items(a), ctx.heap.tuple_items(b)) {
                if xs.len() != ys.len() {
                    return None;
                }
                for (&x, &y) in xs.iter().zip(ys.iter()).rev() {
                    stack.push((x, y));
                }
                continue;
            }
            return None;
        }
    }
    Some(Some(Ordering::Equal))
}

#[expect(
    unsafe_code,
    reason = "comparing raw Bytes words or byte-array payloads in RtHeap"
)]
unsafe fn cmp_bytes_pair(ctx: &RtContext, a: Word, b: Word) -> Option<Ordering> {
    // SAFETY: Caller guarantees `a` and `b` live in `ctx.heap`.
    unsafe {
        if let (Ok(ba), Ok(bb)) = (ctx.heap.bytes_as_slice(a), ctx.heap.bytes_as_slice(b)) {
            return Some(ba.cmp(bb));
        }
        if let (Some(ba), Some(bb)) = (word_bytes_items(ctx, a), word_bytes_items(ctx, b)) {
            for (&xa, &xb) in ba.iter().zip(bb.iter()) {
                match xa.as_int().cmp(&xb.as_int()) {
                    Ordering::Equal => {}
                    ord => return Some(ord),
                }
            }
            return Some(ba.len().cmp(&bb.len()));
        }
    }
    None
}

#[expect(
    unsafe_code,
    reason = "reading internal bytes payload array from raw Word"
)]
unsafe fn word_bytes_items(ctx: &RtContext, word: Word) -> Option<&[Word]> {
    // SAFETY: Caller guarantees `word` and its payload live in `ctx.heap`.
    unsafe {
        let (id, arr) = ctx.heap.atom_payload_parts(word).ok()?;
        if id != INTERNAL_BYTES_TAG {
            return None;
        }
        ctx.heap.array_items(arr).ok()
    }
}

enum FmtStep {
    Word(Word),
    Text(&'static str),
    FieldKey(u32),
}

/// Formats any runtime [`Word`] into a deterministic canonical string encoding
/// exact bit-level identity (distinguishing `-0.0` vs `+0.0`, canonical `NaN`,
/// `BigInt`, `Rat`, `Str`, `Bytes`, tuples, arrays, records, closures, and
/// failure atoms) using an explicit heap worklist (zero native stack recursion).
///
/// # Safety
/// Any heap pointer reachable from `word` must point to a live object owned by `ctx.heap`.
#[expect(unsafe_code, reason = "unsafe-contract raw Word canonical formatter")]
#[must_use]
pub unsafe fn format_word_canonical(ctx: &RtContext, word: Word) -> String {
    use std::fmt::Write as _;
    let mut out = String::new();
    let mut work = vec![FmtStep::Word(word)];
    while let Some(step) = work.pop() {
        match step {
            FmtStep::Text(s) => out.push_str(s),
            FmtStep::FieldKey(k) => {
                let _ = write!(out, "{k}");
            }
            // SAFETY: Caller guarantees `word` and all nested children live in `ctx.heap`.
            FmtStep::Word(w) => unsafe { format_one_word(ctx, w, &mut out, &mut work) },
        }
    }
    out
}

#[expect(unsafe_code, reason = "formatting raw Word step on RtHeap")]
unsafe fn format_one_word(ctx: &RtContext, word: Word, out: &mut String, work: &mut Vec<FmtStep>) {
    use std::fmt::Write as _;
    if word.is_unit() {
        out.push_str("unit");
        return;
    }
    if let Some(b) = word.as_bool() {
        out.push_str(if b { "bool:true" } else { "bool:false" });
        return;
    }
    // SAFETY: Caller guarantees `word` is a live word belonging to `ctx.heap`.
    if let Some(n) = unsafe { word_to_int(ctx, word) } {
        let _ = write!(out, "int:{n}");
        return;
    }
    if word.tag() == tag::F64 {
        let _ = write!(out, "f64:0x{:016x}", word.payload_bits());
        return;
    }
    if let Some(id) = word.as_atom() {
        let _ = write!(out, "atom:{id}");
        return;
    }
    // SAFETY: Caller guarantees `word` is a live heap word in `ctx.heap`.
    unsafe { format_heap_word_step(ctx, word, out, work) };
}

#[expect(unsafe_code, reason = "formatting raw heap Word container on RtHeap")]
unsafe fn format_heap_word_step(
    ctx: &RtContext,
    word: Word,
    out: &mut String,
    work: &mut Vec<FmtStep>,
) {
    use std::fmt::Write as _;
    // SAFETY: Caller guarantees `word` is a live heap word in `ctx.heap`.
    unsafe {
        if let Some(r) = word_to_rat(ctx, word) {
            let _ = write!(out, "rat:{}/{}", r.num(), r.den());
            return;
        }
        if format_coll_heap_step(ctx, word, out, work) {
            return;
        }
        if is_rope(ctx, word)
            && let Ok(s) = ctx.heap.rope_to_string(word)
        {
            let _ = write!(out, "str:{s:?}");
            return;
        }
        if let Ok(items) = ctx.heap.tuple_items(word) {
            out.push_str("tuple:(");
            push_seq_work(items, ")", work);
            return;
        }
        if let Some(items) = seq_vec_items(ctx, word) {
            out.push_str("array:[");
            push_seq_work(&items, "]", work);
            return;
        }
        if let Ok(fields) = ctx.heap.record_fields(word) {
            out.push_str("record:{");
            work.push(FmtStep::Text("}"));
            for (idx, f) in fields.iter().enumerate().rev() {
                work.push(FmtStep::Word(f.value));
                work.push(FmtStep::Text("="));
                work.push(FmtStep::FieldKey(f.key));
                if idx > 0 {
                    work.push(FmtStep::Text(","));
                }
            }
            return;
        }
        if let Ok((id, pay)) = ctx.heap.atom_payload_parts(word) {
            let _ = write!(out, "atom:{id}(");
            if let Ok((INTERNAL_MULTI_PAYLOAD_TAG, inner)) = ctx.heap.atom_payload_parts(pay)
                && let Ok(items) = ctx.heap.tuple_items(inner)
            {
                push_seq_work(items, ")", work);
            } else {
                work.push(FmtStep::Text(")"));
                work.push(FmtStep::Word(pay));
            }
            return;
        }
        out.push_str("closure");
    }
}

#[expect(unsafe_code, reason = "formatting raw collection Word on RtHeap")]
unsafe fn format_coll_heap_step(
    ctx: &RtContext,
    word: Word,
    out: &mut String,
    work: &mut Vec<FmtStep>,
) -> bool {
    use std::fmt::Write as _;
    // SAFETY: Caller guarantees `word` is a live heap word in `ctx.heap`.
    unsafe {
        if let Ok(bytes) = ctx.heap.bytes_as_slice(word) {
            out.push_str("bytes:[");
            for (i, &b) in bytes.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                let _ = write!(out, "{b}");
            }
            out.push(']');
            return true;
        }
        if let Some(bytes) = word_bytes_items(ctx, word) {
            out.push_str("bytes:[");
            for (i, w) in bytes.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                let _ = write!(out, "{}", w.as_int().unwrap_or(0));
            }
            out.push(']');
            return true;
        }
        if let Ok(entries) = ctx.heap.pmap_entries(word) {
            out.push_str("map:{");
            work.push(FmtStep::Text("}"));
            for (idx, (k, v)) in entries.into_iter().enumerate().rev() {
                work.push(FmtStep::Word(v));
                work.push(FmtStep::Text("=>"));
                work.push(FmtStep::Word(k));
                if idx > 0 {
                    work.push(FmtStep::Text(","));
                }
            }
            return true;
        }
        if let Ok(items) = ctx.heap.pset_to_vec(word) {
            out.push_str("set:{");
            push_seq_work(&items, "}", work);
            return true;
        }
        if let Ok(body) = ctx.heap.range_body(word) {
            if (body.flags & RANGE_FLAG_OPEN) != 0 {
                let _ = write!(out, "range:{}..", body.start);
            } else if (body.flags & RANGE_FLAG_INCLUSIVE) != 0 {
                let _ = write!(out, "range:{}..={}", body.start, body.end);
            } else {
                let _ = write!(out, "range:{}..<{}", body.start, body.end);
            }
            if body.step != 1 {
                let _ = write!(out, ":{}", body.step);
            }
            return true;
        }
        false
    }
}

fn push_seq_work(items: &[Word], close: &'static str, work: &mut Vec<FmtStep>) {
    work.push(FmtStep::Text(close));
    for (idx, &w) in items.iter().enumerate().rev() {
        work.push(FmtStep::Word(w));
        if idx > 0 {
            work.push(FmtStep::Text(","));
        }
    }
}

#[expect(unsafe_code, reason = "relational ordering on raw Words in RtHeap")]
pub(crate) unsafe fn eval_order_binary(
    ctx: &RtContext,
    op: u32,
    at: &AtomTable,
    a: Word,
    b: Word,
) -> Word {
    // SAFETY: Caller guarantees `a` and `b` are live words in `ctx.heap`.
    let Some(ord) = (unsafe { word_ieee_order(ctx, a, b) }) else {
        return Word::atom(at.type_mismatch);
    };
    let ans = match (op, ord) {
        (_, None) => false,
        (11, Some(Ordering::Less)) => true,
        (12, Some(Ordering::Less | Ordering::Equal)) => true,
        (13, Some(Ordering::Greater)) => true,
        (14, Some(Ordering::Greater | Ordering::Equal)) => true,
        _ => false,
    };
    Word::bool(ans)
}

#[expect(unsafe_code, reason = "checking Rope tag on raw Word in RtHeap")]
pub(crate) unsafe fn is_rope(ctx: &RtContext, w: Word) -> bool {
    // SAFETY: Caller guarantees `w` belongs to `ctx.heap`.
    unsafe { ctx.heap.header(w) }
        .is_ok_and(|h| matches!(h.tag, ObjTag::RopeLeaf | ObjTag::RopeConcat))
}

//! Iterative structural equality and IEEE-754 relational ordering over
//! runtime [`Word`]s matching `zed_kernel::surface_eq` and `zed_kernel::ieee_order`.

use std::cmp::Ordering;

use zed_rt::{ObjTag, RANGE_FLAG_INCLUSIVE, RANGE_FLAG_OPEN, RtContext, Word, tag};

use crate::abi_map::{INTERNAL_BYTES_TAG, INTERNAL_MULTI_PAYLOAD_TAG};
use crate::rt_arith::{is_rope, word_to_int, word_to_rat};

/// Iterative IEEE-754 structural equality matching `zed_kernel::surface_eq`.
///
/// Inline scalar comparisons (`F64`, `Int`, `Bool`, `Unit`, `Atom`) execute with
/// **zero heap allocation**; the iterative worklist `Vec` is only allocated when
/// descending into compound heap containers.
#[must_use]
pub fn word_surface_eq(ctx: &RtContext, lhs: Word, rhs: Word) -> bool {
    let mut cur = Some((lhs, rhs));
    let mut stack: Vec<(Word, Word)> = Vec::new();
    while let Some((a, b)) = cur.take().or_else(|| stack.pop()) {
        if a.tag == tag::F64 && b.tag == tag::F64 {
            if f64::from_bits(a.payload) != f64::from_bits(b.payload) {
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
        if !word_compound_eq_step(ctx, a, b, &mut stack) {
            return false;
        }
    }
    true
}

fn word_compound_eq_step(ctx: &RtContext, a: Word, b: Word, stack: &mut Vec<(Word, Word)>) -> bool {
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
    if let (Ok(ea), Ok(eb)) = (ctx.heap.pmap_entries(a), ctx.heap.pmap_entries(b)) {
        if ea.len() != eb.len() {
            return false;
        }
        for ((ka, va), (kb, vb)) in ea.into_iter().zip(eb) {
            stack.push((ka, kb));
            stack.push((va, vb));
        }
        return true;
    }
    if let (Ok(sa), Ok(sb)) = (ctx.heap.pset_to_vec(a), ctx.heap.pset_to_vec(b)) {
        return push_slice_pairs(&sa, &sb, stack);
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

fn seq_vec_items(ctx: &RtContext, word: Word) -> Option<Vec<Word>> {
    match ctx.heap.header(word).ok()?.tag {
        ObjTag::PVecRoot => ctx.heap.pvec_to_vec(word).ok(),
        ObjTag::Array => ctx.heap.array_items(word).ok().map(<[Word]>::to_vec),
        _ => None,
    }
}

fn push_slice_pairs(xs: &[Word], ys: &[Word], stack: &mut Vec<(Word, Word)>) -> bool {
    if xs.len() != ys.len() {
        return false;
    }
    for (&x, &y) in xs.iter().zip(ys.iter()) {
        stack.push((x, y));
    }
    true
}

/// Iterative IEEE-754 relational ordering matching `zed_kernel::ieee_order`.
///
/// Returns `None` on incompatible types, `Some(None)` on unordered NaN, or
/// `Some(Some(Ordering))` for comparable values. Inline scalar comparisons
/// (`Int`, `F64`, `Bool`) execute with **zero heap allocation**; the iterative
/// worklist `Vec` is only allocated when descending into `Tuple` elements.
#[must_use]
pub fn word_ieee_order(ctx: &RtContext, lhs: Word, rhs: Word) -> Option<Option<Ordering>> {
    let mut cur = Some((lhs, rhs));
    let mut stack: Vec<(Word, Word)> = Vec::new();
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
        if let (Ok(ba), Ok(bb)) = (ctx.heap.bytes_as_slice(a), ctx.heap.bytes_as_slice(b)) {
            match ba.cmp(bb) {
                Ordering::Equal => continue,
                ord => return Some(Some(ord)),
            }
        }
        if let (Some(ba), Some(bb)) = (word_bytes_items(ctx, a), word_bytes_items(ctx, b)) {
            for (&xa, &xb) in ba.iter().zip(bb.iter()) {
                match xa.as_int().cmp(&xb.as_int()) {
                    Ordering::Equal => {}
                    ord => return Some(Some(ord)),
                }
            }
            match ba.len().cmp(&bb.len()) {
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
    Some(Some(Ordering::Equal))
}

fn word_bytes_items(ctx: &RtContext, word: Word) -> Option<&[Word]> {
    let (id, arr) = ctx.heap.atom_payload_parts(word).ok()?;
    if id != INTERNAL_BYTES_TAG {
        return None;
    }
    ctx.heap.array_items(arr).ok()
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
#[must_use]
pub fn format_word_canonical(ctx: &RtContext, word: Word) -> String {
    use std::fmt::Write as _;
    let mut out = String::new();
    let mut work = vec![FmtStep::Word(word)];
    while let Some(step) = work.pop() {
        match step {
            FmtStep::Text(s) => out.push_str(s),
            FmtStep::FieldKey(k) => {
                let _ = write!(out, "{k}");
            }
            FmtStep::Word(w) => format_one_word(ctx, w, &mut out, &mut work),
        }
    }
    out
}

fn format_one_word(ctx: &RtContext, word: Word, out: &mut String, work: &mut Vec<FmtStep>) {
    use std::fmt::Write as _;
    if word.is_unit() {
        out.push_str("unit");
        return;
    }
    if let Some(b) = word.as_bool() {
        out.push_str(if b { "bool:true" } else { "bool:false" });
        return;
    }
    if let Some(n) = word_to_int(ctx, word) {
        let _ = write!(out, "int:{n}");
        return;
    }
    if word.tag == tag::F64 {
        let _ = write!(out, "f64:0x{:016x}", word.payload);
        return;
    }
    if let Some(id) = word.as_atom() {
        let _ = write!(out, "atom:{id}");
        return;
    }
    format_heap_word_step(ctx, word, out, work);
}

fn format_heap_word_step(ctx: &RtContext, word: Word, out: &mut String, work: &mut Vec<FmtStep>) {
    use std::fmt::Write as _;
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

fn format_coll_heap_step(
    ctx: &RtContext,
    word: Word,
    out: &mut String,
    work: &mut Vec<FmtStep>,
) -> bool {
    use std::fmt::Write as _;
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

fn push_seq_work(items: &[Word], close: &'static str, work: &mut Vec<FmtStep>) {
    work.push(FmtStep::Text(close));
    for (idx, &w) in items.iter().enumerate().rev() {
        work.push(FmtStep::Word(w));
        if idx > 0 {
            work.push(FmtStep::Text(","));
        }
    }
}

#[cfg(test)]
mod tests {
    use std::cmp::Ordering;

    use zed_rt::{RtContext, Word};

    use super::{format_word_canonical, word_ieee_order};
    use crate::abi_map::INTERNAL_BYTES_TAG;

    #[test]
    fn bytes_lexicographical_ordering_and_rat_oom_short_circuit() {
        let mut rt = RtContext::default();
        let make = |rt: &mut RtContext, xs: &[i64]| {
            let ws: Vec<Word> = xs.iter().copied().map(Word::int).collect();
            let arr = rt.heap.alloc_array(&ws).unwrap();
            let out = rt.heap.alloc_atom_payload(INTERNAL_BYTES_TAG, arr).unwrap();
            rt.heap.dec_rc(arr).unwrap();
            out
        };
        let b1 = make(&mut rt, &[1, 2]);
        let b2 = make(&mut rt, &[1, 3]);
        let b3 = make(&mut rt, &[1, 2, 0]);
        assert_eq!(format_word_canonical(&rt, b1), "bytes:[1,2]");
        assert_eq!(word_ieee_order(&rt, b1, b1), Some(Some(Ordering::Equal)));
        assert_eq!(word_ieee_order(&rt, b1, b2), Some(Some(Ordering::Less)));
        assert_eq!(word_ieee_order(&rt, b1, b3), Some(Some(Ordering::Less)));
        assert_eq!(word_ieee_order(&rt, b2, b3), Some(Some(Ordering::Greater)));
        for w in [b1, b2, b3] {
            rt.heap.dec_rc(w).unwrap();
        }
        assert_eq!(rt.heap.live_objects(), 0);

        let big_r = zed_num::Rat::new(
            zed_num::Int::from(i128::MAX).mul(&zed_num::Int::from(3)),
            zed_num::Int::from(i128::MAX)
                .mul(&zed_num::Int::from(5))
                .add(&zed_num::Int::from(1)),
        )
        .unwrap();
        let probe = crate::rt_arith::int_to_word(&mut rt, &big_r.num());
        let num_bytes = rt.heap.stats().live_bytes;
        rt.heap.dec_rc(probe).unwrap();
        let mut rt_num = RtContext::with_limits(64, 0);
        assert_eq!(
            crate::rt_arith::rat_to_word(&mut rt_num, &big_r),
            Word::atom(zed_rt::builtin_atom::ALLOC_FAILED)
        );
        let mut rt_den = RtContext::with_limits(64, num_bytes);
        assert_eq!(
            crate::rt_arith::rat_to_word(&mut rt_den, &big_r),
            Word::atom(zed_rt::builtin_atom::ALLOC_FAILED)
        );
        assert_eq!(rt_den.heap.live_objects(), 0);
    }
}

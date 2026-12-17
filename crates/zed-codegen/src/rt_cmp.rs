//! Iterative structural equality, IEEE-754 relational ordering, and canonical
//! formatting over runtime [`Word`]s matching `zed_kernel::surface_eq` and
//! `zed_kernel::ieee_order` (standalone-compatible with `libzed_aot_rt.a`).

use std::cmp::Ordering;
use std::fmt::Write as _;

use zed_num::CanonF64;
use zed_rt::{ObjTag, RANGE_FLAG_INCLUSIVE, RANGE_FLAG_OPEN, RtContext, Word, tag};

use crate::abi_map::{AtomTable, INTERNAL_BYTES_TAG, INTERNAL_MULTI_PAYLOAD_TAG};
use crate::rt_arith::{word_to_int, word_to_rat};

const MODE_VALUE: u8 = 0;
const MODE_KEY: u8 = 1;
const MODE_BOTH: u8 = 2;

#[inline]
fn hash_pair_key(a: Word, b: Word, mode: u8) -> usize {
    let mut h = a.tag().wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ a.payload_bits();
    h = h.rotate_left(17).wrapping_mul(0x517c_c1b7_2722_0a95) ^ b.tag();
    h = h.rotate_left(13).wrapping_mul(0xff51_afd7_ed55_8ccd) ^ b.payload_bits();
    h ^= u64::from(mode).wrapping_mul(0xc4ce_b9fe_1a85_ec53);
    (h ^ (h >> 33)).wrapping_mul(0xff51_afd7_ed55_8ccd) as usize
}

/// Open-addressed set for `O(1)` shared-DAG visited-pair memoization.
#[derive(Default)]
struct VisitedPairs {
    slots: Vec<Option<(Word, Word, u8)>>,
    len: usize,
}

impl VisitedPairs {
    fn insert(&mut self, a: Word, b: Word, mode: u8) -> bool {
        if self.len.saturating_mul(10) >= self.slots.len().saturating_mul(7) {
            let cap = (self.slots.len() * 2).max(16);
            let old = std::mem::replace(&mut self.slots, vec![None; cap]);
            let mask = cap - 1;
            for entry in old.into_iter().flatten() {
                let mut idx = hash_pair_key(entry.0, entry.1, entry.2) & mask;
                while self.slots[idx].is_some() {
                    idx = (idx + 1) & mask;
                }
                self.slots[idx] = Some(entry);
            }
        }
        let mask = self.slots.len() - 1;
        let mut idx = hash_pair_key(a, b, mode) & mask;
        while let Some(k) = self.slots[idx] {
            if k == (a, b, mode) {
                return false;
            }
            idx = (idx + 1) & mask;
        }
        self.slots[idx] = Some((a, b, mode));
        self.len += 1;
        true
    }
}

#[expect(unsafe_code, reason = "checking heap RC uniqueness on raw Word")]
#[inline]
unsafe fn is_shared_heap(ctx: &RtContext, w: Word) -> bool {
    // SAFETY: Caller guarantees any heap pointer `w` is live in `ctx.heap`.
    w.is_heap_ptr() && !unsafe { ctx.heap.is_unique(w) }
}

/// Iterative structural equality matching `zed_kernel::surface_eq`.
/// # Safety
/// Any heap pointer reachable from `lhs` or `rhs` must point to a live object owned by `ctx.heap`.
#[expect(unsafe_code, reason = "raw Word structural equality")]
#[must_use]
pub unsafe fn word_surface_eq(ctx: &RtContext, lhs: Word, rhs: Word) -> bool {
    let mut cur = Some((lhs, rhs, MODE_VALUE));
    let mut stack: Vec<(Word, Word, u8)> = Vec::new();
    let mut seen = VisitedPairs::default();
    while let Some((a, b, mode)) = cur.take().or_else(|| stack.pop()) {
        if a.tag() == tag::F64 && b.tag() == tag::F64 {
            let (fa, fb) = (
                f64::from_bits(a.payload_bits()),
                f64::from_bits(b.payload_bits()),
            );
            let eq = match mode {
                MODE_KEY => CanonF64::new(fa) == CanonF64::new(fb),
                MODE_BOTH => fa == fb && CanonF64::new(fa) == CanonF64::new(fb),
                _ => fa == fb,
            };
            if !eq {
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
        // SAFETY: Caller guarantees `lhs`, `rhs`, and nested heap words live in `ctx.heap`.
        let shared = unsafe { is_shared_heap(ctx, a) || is_shared_heap(ctx, b) };
        if shared && !seen.insert(a, b, mode) {
            continue;
        }
        // SAFETY: Caller guarantees `lhs`, `rhs`, and nested heap words live in `ctx.heap`.
        if !unsafe { word_compound_eq_step(ctx, a, b, mode, &mut stack) } {
            return false;
        }
    }
    true
}

#[expect(unsafe_code, reason = "compound raw Word equality on RtHeap")]
unsafe fn word_compound_eq_step(
    ctx: &RtContext,
    a: Word,
    b: Word,
    mode: u8,
    stack: &mut Vec<(Word, Word, u8)>,
) -> bool {
    // SAFETY: Caller guarantees `a` and `b` are live words in `ctx.heap`.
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
            return xs.len() == ys.len() && {
                stack.extend(xs.iter().zip(ys).map(|(&x, &y)| (x, y, mode)));
                true
            };
        }
        if let (Some(xs), Some(ys)) = (seq_vec_items(ctx, a), seq_vec_items(ctx, b)) {
            return xs.len() == ys.len() && {
                stack.extend(xs.iter().zip(&ys).map(|(&x, &y)| (x, y, mode)));
                true
            };
        }
        if let (Ok(ba), Ok(bb)) = (ctx.heap.bytes_as_slice(a), ctx.heap.bytes_as_slice(b)) {
            return ba == bb;
        }
        if let (Ok(ka), Ok(kb)) = (ctx.heap.pset_to_vec(a), ctx.heap.pset_to_vec(b)) {
            let em = if mode == MODE_KEY {
                MODE_KEY
            } else {
                MODE_BOTH
            };
            return ka.len() == kb.len() && {
                stack.extend(ka.into_iter().zip(kb).map(|(x, y)| (x, y, em)));
                true
            };
        }
        if let (Some(ea), Some(eb)) = (self_map_entries(ctx, a), self_map_entries(ctx, b)) {
            return ea.len() == eb.len() && {
                for ((ka, va), (kb, vb)) in ea.into_iter().zip(eb) {
                    stack.extend([(va, vb, mode), (ka, kb, MODE_KEY)]);
                }
                true
            };
        }
        if let (Ok(ra), Ok(rb)) = (ctx.heap.range_body(a), ctx.heap.range_body(b)) {
            return ra == rb;
        }
        if let (Ok(ia), Ok(ib)) = (
            ctx.heap.interval_set_slice(a),
            ctx.heap.interval_set_slice(b),
        ) {
            return ia == ib;
        }
        if let (Ok(xs), Ok(ys)) = (ctx.heap.record_fields(a), ctx.heap.record_fields(b)) {
            if xs.len() != ys.len() || xs.iter().zip(ys).any(|(x, y)| x.key != y.key) {
                return false;
            }
            stack.extend(xs.iter().zip(ys).map(|(x, y)| (x.value, y.value, mode)));
            return true;
        }
        if let (Ok((ia, pa)), Ok((ib, pb))) = (
            ctx.heap.atom_payload_parts(a),
            ctx.heap.atom_payload_parts(b),
        ) && ia == ib
        {
            stack.push((pa, pb, mode));
            return true;
        }
        false
    }
}

#[expect(unsafe_code, reason = "reading PMap/PSet entries from raw Word")]
unsafe fn self_map_entries(ctx: &RtContext, w: Word) -> Option<Vec<(Word, Word)>> {
    // SAFETY: Caller guarantees `w` is a live word in `ctx.heap`.
    unsafe {
        if let Ok(entries) = ctx.heap.pmap_entries(w) {
            return Some(entries);
        }
        let keys = ctx.heap.pset_to_vec(w).ok()?;
        Some(keys.into_iter().map(|k| (k, k)).collect())
    }
}

#[expect(unsafe_code, reason = "reading PVec/Array items from raw Word")]
unsafe fn seq_vec_items(ctx: &RtContext, word: Word) -> Option<Vec<Word>> {
    // SAFETY: Caller guarantees `word` is a live word in `ctx.heap`.
    unsafe {
        match ctx.heap.header(word).ok()?.tag {
            ObjTag::FlatI64 | ObjTag::FlatF64 => ctx.heap.flat_to_words(word).ok(),
            ObjTag::PamSeq => ctx.heap.pam_seq_to_vec(word).ok(),
            ObjTag::PVecRoot => ctx.heap.pvec_to_vec(word).ok(),
            ObjTag::Array => ctx.heap.array_items(word).ok().map(<[Word]>::to_vec),
            _ => None,
        }
    }
}

#[expect(unsafe_code, reason = "leaf scalar/string/bytes IEEE ordering")]
unsafe fn order_leaf_pair(ctx: &RtContext, a: Word, b: Word) -> Option<Option<Ordering>> {
    if let (Some(x), Some(y)) = (a.as_int(), b.as_int()) {
        return Some(Some(x.cmp(&y)));
    }
    if let (Some(x), Some(y)) = (a.as_f64(), b.as_f64()) {
        return Some(x.partial_cmp(&y));
    }
    if let (Some(x), Some(y)) = (a.as_bool(), b.as_bool()) {
        return Some(Some(x.cmp(&y)));
    }
    // SAFETY: Caller guarantees `a` and `b` live in `ctx.heap`.
    unsafe {
        if let (Some(x), Some(y)) = (word_to_int(ctx, a), word_to_int(ctx, b)) {
            return Some(Some(x.cmp(&y)));
        }
        if let (Some(x), Some(y)) = (word_to_rat(ctx, a), word_to_rat(ctx, b)) {
            return Some(Some(x.cmp(&y)));
        }
        if is_rope(ctx, a) && is_rope(ctx, b) {
            let sa = ctx.heap.rope_to_string(a).ok()?;
            let sb = ctx.heap.rope_to_string(b).ok()?;
            return Some(Some(sa.cmp(&sb)));
        }
        cmp_bytes_pair(ctx, a, b).map(Some)
    }
}

/// Iterative IEEE-754 relational ordering matching `zed_kernel::ieee_order`.
/// # Safety
/// Any heap pointer reachable from `lhs` or `rhs` must point to a live object owned by `ctx.heap`.
#[expect(unsafe_code, reason = "raw Word relational ordering")]
#[must_use]
pub unsafe fn word_ieee_order(ctx: &RtContext, lhs: Word, rhs: Word) -> Option<Option<Ordering>> {
    let (mut cur, mut stack, mut seen) = (Some((lhs, rhs)), Vec::new(), VisitedPairs::default());
    let (mut first_ord, mut saw_nan) = (None, false);
    // SAFETY: Caller guarantees `lhs`, `rhs`, and nested heap words live in `ctx.heap`.
    unsafe {
        while let Some((a, b)) = cur.take().or_else(|| stack.pop()) {
            if let Some(res) = order_leaf_pair(ctx, a, b) {
                if res.is_none() {
                    saw_nan = true;
                } else if res != Some(Ordering::Equal) && first_ord.is_none() {
                    first_ord = res;
                }
                continue;
            }
            if (is_shared_heap(ctx, a) || is_shared_heap(ctx, b)) && !seen.insert(a, b, MODE_VALUE)
            {
                continue;
            }
            let (Ok(xs), Ok(ys)) = (ctx.heap.tuple_items(a), ctx.heap.tuple_items(b)) else {
                return None;
            };
            (xs.len() == ys.len()).then_some(())?;
            stack.extend(xs.iter().copied().zip(ys.iter().copied()).rev());
        }
    }
    Some(if saw_nan {
        None
    } else {
        first_ord.or(Some(Ordering::Equal))
    })
}

#[expect(unsafe_code, reason = "comparing Bytes words in RtHeap")]
unsafe fn cmp_bytes_pair(ctx: &RtContext, a: Word, b: Word) -> Option<Ordering> {
    // SAFETY: Caller guarantees `a` and `b` live in `ctx.heap`.
    unsafe {
        if let (Ok(ba), Ok(bb)) = (ctx.heap.bytes_as_slice(a), ctx.heap.bytes_as_slice(b)) {
            return Some(ba.cmp(&bb));
        }
        let (ba, bb) = (word_bytes_items(ctx, a)?, word_bytes_items(ctx, b)?);
        for (&xa, &xb) in ba.iter().zip(bb.iter()) {
            let ord = xa.as_int().cmp(&xb.as_int());
            if ord != Ordering::Equal {
                return Some(ord);
            }
        }
        Some(ba.len().cmp(&bb.len()))
    }
}

#[expect(unsafe_code, reason = "reading internal bytes payload array")]
unsafe fn word_bytes_items(ctx: &RtContext, word: Word) -> Option<&[Word]> {
    // SAFETY: Caller guarantees `word` and its payload live in `ctx.heap`.
    unsafe {
        let (id, arr) = ctx.heap.atom_payload_parts(word).ok()?;
        (id == INTERNAL_BYTES_TAG)
            .then(|| ctx.heap.array_items(arr).ok())
            .flatten()
    }
}

enum FmtStep {
    Word(Word),
    Text(&'static str),
    FieldKey(u32),
}

/// Formats any runtime [`Word`] into a deterministic canonical string encoding
/// exact bit-level identity using an explicit heap worklist.
///
/// # Safety
/// Any heap pointer reachable from `word` must point to a live object owned by `ctx.heap`.
#[expect(unsafe_code, reason = "raw Word canonical formatter")]
#[must_use]
pub unsafe fn format_word_canonical(ctx: &RtContext, word: Word) -> String {
    let mut out = String::new();
    let mut work = vec![FmtStep::Word(word)];
    while let Some(step) = work.pop() {
        match step {
            FmtStep::Text(s) => out.push_str(s),
            FmtStep::FieldKey(k) => {
                let _ = write!(out, "{k}");
            }
            // SAFETY: Caller guarantees `word` and nested children live in `ctx.heap`.
            FmtStep::Word(w) => unsafe { format_one_word(ctx, w, &mut out, &mut work) },
        }
    }
    out
}

#[expect(unsafe_code, reason = "formatting raw Word step on RtHeap")]
unsafe fn format_one_word(ctx: &RtContext, word: Word, out: &mut String, work: &mut Vec<FmtStep>) {
    if word.is_unit() {
        out.push_str("unit");
    } else if let Some(b) = word.as_bool() {
        out.push_str(if b { "bool:true" } else { "bool:false" });
    // SAFETY: Caller guarantees `word` is a live word in `ctx.heap`.
    } else if let Some(n) = unsafe { word_to_int(ctx, word) } {
        let _ = write!(out, "int:{n}");
    } else if word.tag() == tag::F64 {
        let _ = write!(out, "f64:0x{:016x}", word.payload_bits());
    } else if let Some(id) = word.as_atom() {
        let _ = write!(out, "atom:{id}");
    } else {
        // SAFETY: Caller guarantees `word` is a live heap word in `ctx.heap`.
        unsafe { format_heap_word_step(ctx, word, out, work) };
    }
}

#[expect(unsafe_code, reason = "formatting raw heap Word on RtHeap")]
unsafe fn format_heap_word_step(
    ctx: &RtContext,
    word: Word,
    out: &mut String,
    work: &mut Vec<FmtStep>,
) {
    // SAFETY: Caller guarantees `word` is a live heap word in `ctx.heap`.
    unsafe {
        if let Some(r) = word_to_rat(ctx, word) {
            let _ = write!(out, "rat:{}/{}", r.num(), r.den());
        } else if format_coll_heap_step(ctx, word, out, work) {
        } else if is_rope(ctx, word)
            && let Ok(s) = ctx.heap.rope_to_string(word)
        {
            let _ = write!(out, "str:{s:?}");
        } else if let Ok(items) = ctx.heap.tuple_items(word) {
            out.push_str("tuple:(");
            push_seq_work(items, ")", work);
        } else if let Some(items) = seq_vec_items(ctx, word) {
            out.push_str("array:[");
            push_seq_work(&items, "]", work);
        } else if let Ok(fields) = ctx.heap.record_fields(word) {
            out.push_str("record:{");
            work.push(FmtStep::Text("}"));
            for (idx, f) in fields.iter().enumerate().rev() {
                work.extend([
                    FmtStep::Word(f.value),
                    FmtStep::Text("="),
                    FmtStep::FieldKey(f.key),
                ]);
                if idx > 0 {
                    work.push(FmtStep::Text(","));
                }
            }
        } else if let Ok((id, pay)) = ctx.heap.atom_payload_parts(word) {
            let _ = write!(out, "atom:{id}(");
            if let Ok((INTERNAL_MULTI_PAYLOAD_TAG, inner)) = ctx.heap.atom_payload_parts(pay)
                && let Ok(items) = ctx.heap.tuple_items(inner)
            {
                push_seq_work(items, ")", work);
            } else {
                work.extend([FmtStep::Text(")"), FmtStep::Word(pay)]);
            }
        } else {
            out.push_str("closure");
        }
    }
}

#[expect(unsafe_code, reason = "formatting collection Word on RtHeap")]
unsafe fn format_coll_heap_step(
    ctx: &RtContext,
    word: Word,
    out: &mut String,
    work: &mut Vec<FmtStep>,
) -> bool {
    // SAFETY: Caller guarantees `word` is a live heap word in `ctx.heap`.
    unsafe {
        if let Ok(bytes) = ctx.heap.bytes_as_slice(word) {
            crate::rt_coll_map::fmt_byte_list_canonical(bytes.iter().copied(), out);
        } else if let Some(bytes) = word_bytes_items(ctx, word) {
            crate::rt_coll_map::fmt_byte_list_canonical(
                bytes.iter().map(|w| w.as_int().unwrap_or(0)),
                out,
            );
        } else if let Ok(entries) = ctx.heap.pmap_entries(word) {
            out.push_str("map:{");
            work.push(FmtStep::Text("}"));
            for (idx, (k, v)) in entries.into_iter().enumerate().rev() {
                work.extend([FmtStep::Word(v), FmtStep::Text("=>"), FmtStep::Word(k)]);
                if idx > 0 {
                    work.push(FmtStep::Text(","));
                }
            }
        } else if let Ok(items) = ctx.heap.pset_to_vec(word) {
            out.push_str("set:{");
            push_seq_work(&items, "}", work);
        } else if let Ok(body) = ctx.heap.range_body(word) {
            if (body.flags & RANGE_FLAG_OPEN) != 0 {
                let _ = write!(out, "range:{}..", body.start);
            } else {
                let sep = if (body.flags & RANGE_FLAG_INCLUSIVE) != 0 {
                    "..="
                } else {
                    "..<"
                };
                let _ = write!(out, "range:{}{sep}{}", body.start, body.end);
            }
            if body.step != 1 {
                let _ = write!(out, ":{}", body.step);
            }
        } else if let Ok(ivs) = ctx.heap.interval_set_slice(word) {
            crate::rt_coll_map::fmt_interval_set_canonical(ivs, out);
        } else {
            return false;
        }
        true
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

#[expect(unsafe_code, reason = "relational ordering on raw Words")]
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
    Word::bool(matches!(
        (op, ord),
        (11, Some(Ordering::Less))
            | (12, Some(Ordering::Less | Ordering::Equal))
            | (13, Some(Ordering::Greater))
            | (14, Some(Ordering::Greater | Ordering::Equal))
    ))
}

#[expect(unsafe_code, reason = "checking Rope or SmallString tag on raw Word")]
pub(crate) unsafe fn is_rope(ctx: &RtContext, w: Word) -> bool {
    // SAFETY: Caller guarantees `w` belongs to `ctx.heap`.
    w.is_small_str()
        || unsafe { ctx.heap.header(w) }
            .is_ok_and(|h| matches!(h.tag, ObjTag::RopeLeaf | ObjTag::RopeConcat))
}

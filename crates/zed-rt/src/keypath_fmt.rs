//! Safe-Rust canonical keypath formatting matching `zed_kernel::KeyPath::show`
//! (`R3-02a/keypaths`).

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use crate::heap::{ObjTag, RtError, RtHeap};
use crate::heap_coll::{RANGE_FLAG_INCLUSIVE, RANGE_FLAG_OPEN};
use crate::word::Word;

/// Lowest reserved internal `ObjTag::AtomPayload` tag (`INTERNAL_INTERVAL_SET_TAG`).
pub(crate) const RESERVED_INTERNAL_ATOM_MIN: u32 = u32::MAX - 4;

/// Step kind tag: dynamic collection key value `KeyStep::Key(v)`.
pub(crate) const STEP_KEY: i64 = 0;
/// Step kind tag: positional rank `KeyStep::Rank(r)`.
pub(crate) const STEP_RANK: i64 = 1;
/// Step kind tag: record field label `KeyStep::Field(name)`.
pub(crate) const STEP_FIELD: i64 = 2;
/// Step kind tag: generation loop step `KeyStep::Gen(t)`.
pub(crate) const STEP_GEN: i64 = 3;
/// Step kind tag: static site rank `KeyStep::SiteRank(r)`.
pub(crate) const STEP_SITE_RANK: i64 = 4;
/// Step kind tag: explicit sequence key `KeyStep::SeqKey(k)`.
pub(crate) const STEP_SEQ_KEY: i64 = 5;

/// Returns `true` when `word` is a user-visible loose failure `#atom` (bare or payloaded).
#[must_use]
pub(crate) fn is_user_atom(heap: &RtHeap, word: Word) -> bool {
    word.as_atom().is_some()
        || heap
            .header_inner(word)
            .is_ok_and(|h| h.tag == ObjTag::AtomPayload && h.len < RESERVED_INTERNAL_ATOM_MIN)
}

/// Formats `(kind, value)` step pairs into canonical `KeyPath::show` notation (`"[...]"`).
pub(crate) fn format_keypath_steps(heap: &RtHeap, pairs: &[Word]) -> Result<String, RtError> {
    if !pairs.len().is_multiple_of(2) {
        return Err(RtError::OutOfBounds {
            index: pairs.len(),
            len: pairs.len(),
        });
    }
    let mut out = String::from("[");
    let mut idx = 0usize;
    while idx < pairs.len() {
        if idx > 0 {
            out.push_str(", ");
        }
        let kind = pairs[idx].as_int().ok_or_else(|| RtError::NotHeapPtr {
            tag: pairs[idx].tag(),
        })?;
        let arg = pairs[idx + 1];
        write_step_diag(&mut out, heap, kind, arg)?;
        idx += 2;
    }
    out.push(']');
    Ok(out)
}

fn write_step_diag(out: &mut String, heap: &RtHeap, kind: i64, arg: Word) -> Result<(), RtError> {
    match kind {
        STEP_KEY => format_word_diag(out, heap, arg),
        STEP_RANK => {
            let r = arg.as_int().unwrap_or(0);
            let _ = write!(out, "@{r}");
            Ok(())
        }
        STEP_FIELD => {
            out.push('.');
            let s = heap.rope_to_string_inner(arg)?;
            out.push_str(&s);
            Ok(())
        }
        STEP_GEN => {
            let t = arg.as_int().unwrap_or(0);
            let _ = write!(out, "gen({t})");
            Ok(())
        }
        STEP_SITE_RANK => {
            let r = arg.as_int().unwrap_or(0);
            let _ = write!(out, "site({r})");
            Ok(())
        }
        STEP_SEQ_KEY => {
            let k = arg.as_int().unwrap_or(0);
            let _ = write!(out, "seq({k})");
            Ok(())
        }
        _ => format_word_diag(out, heap, arg),
    }
}

enum FmtTask {
    Val(Word),
    Text(&'static str),
}

/// Iteratively formats a live [`Word`] in canonical diagnostic notation matching
/// `zed_kernel::KeyPath::show` / `format_value_diag`.
pub(crate) fn format_word_diag(out: &mut String, heap: &RtHeap, root: Word) -> Result<(), RtError> {
    let mut stack = vec![FmtTask::Val(root)];
    while let Some(task) = stack.pop() {
        match task {
            FmtTask::Text(s) => out.push_str(s),
            FmtTask::Val(w) => push_word_diag(out, heap, w, &mut stack)?,
        }
    }
    Ok(())
}

fn push_joined(
    out: &mut String,
    open: &'static str,
    close: &'static str,
    items: &[Word],
    stack: &mut Vec<FmtTask>,
) {
    out.push_str(open);
    stack.push(FmtTask::Text(close));
    for (i, &item) in items.iter().enumerate().rev() {
        stack.push(FmtTask::Val(item));
        if i > 0 {
            stack.push(FmtTask::Text(", "));
        }
    }
}

fn push_immediate_diag(out: &mut String, heap: &RtHeap, w: Word) -> Result<bool, RtError> {
    if w.is_unit() {
        out.push_str("()");
    } else if let Some(b) = w.as_bool() {
        out.push_str(if b { "true" } else { "false" });
    } else if let Some(n) = w.as_int() {
        let _ = write!(out, "{n}");
    } else if let Some(f) = w.as_f64() {
        let _ = write!(out, "{f}");
    } else if let Some(id) = w.as_atom() {
        let _ = write!(out, "#{id}");
    } else if w.is_small_str() {
        let s = heap.rope_to_string_inner(w)?;
        let _ = write!(out, "{s:?}");
    } else if w.is_small_bytes() {
        let _ = write!(out, "bytes({})", w.small_len());
    } else {
        return Ok(false);
    }
    Ok(true)
}

fn push_word_diag(
    out: &mut String,
    heap: &RtHeap,
    w: Word,
    stack: &mut Vec<FmtTask>,
) -> Result<(), RtError> {
    if push_immediate_diag(out, heap, w)? {
        return Ok(());
    }
    let hdr = heap.header_inner(w)?;
    match hdr.tag {
        ObjTag::RopeLeaf | ObjTag::RopeConcat => {
            let s = heap.rope_to_string_inner(w)?;
            let _ = write!(out, "{s:?}");
        }
        ObjTag::BytesBuf | ObjTag::BytesSlice => {
            let bs = heap.bytes_as_slice_inner(w)?;
            let _ = write!(out, "bytes({})", bs.len());
        }
        ObjTag::BigInt => {
            let (sign, limbs) = heap.bigint_parts_inner(w)?;
            format_bigint_decimal(out, sign, limbs);
        }
        ObjTag::Tuple => push_joined(out, "(", ")", heap.tuple_items_inner(w)?, stack),
        ObjTag::Array => push_joined(out, "(", ")", heap.array_items_inner(w)?, stack),
        ObjTag::FlatI64 | ObjTag::FlatF64 => {
            let items = heap.flat_to_words_inner(w)?;
            push_joined(out, "(", ")", &items, stack);
        }
        ObjTag::PVecRoot => {
            let items = heap.pvec_to_vec_inner(w)?;
            push_joined(out, "(", ")", &items, stack);
        }
        ObjTag::PamSeq => {
            let items = heap.pam_seq_to_vec_inner(w)?;
            push_joined(out, "(", ")", &items, stack);
        }
        ObjTag::PMap | ObjTag::FlatMap | ObjTag::PSet => {
            let len = if hdr.tag == ObjTag::PSet {
                heap.pset_len_inner(w)?
            } else {
                heap.pmap_len_inner(w)?
            };
            let _ = write!(out, "family({len})");
        }
        ObjTag::Range => format_range_diag(out, heap, w)?,
        ObjTag::AtomPayload => {
            let (tag_id, payload) = heap.atom_payload_parts_inner(w)?;
            let _ = write!(out, "#{tag_id}(");
            stack.push(FmtTask::Text(")"));
            stack.push(FmtTask::Val(payload));
        }
        ObjTag::Record => {
            let _ = write!(out, "record({})", hdr.len);
        }
        ObjTag::IntervalSet => {
            let _ = write!(out, "IntervalSet({})", hdr.len);
        }
        _ => {
            let _ = write!(out, "obj({})", hdr.tag as u8);
        }
    }
    Ok(())
}

fn format_range_diag(out: &mut String, heap: &RtHeap, w: Word) -> Result<(), RtError> {
    let body = heap.range_body_inner(w)?;
    if (body.flags & RANGE_FLAG_OPEN) != 0 {
        let _ = write!(out, "{}..", body.start);
    } else if (body.flags & RANGE_FLAG_INCLUSIVE) != 0 {
        let _ = write!(out, "{}..={}", body.start, body.end);
    } else {
        let _ = write!(out, "{}..<{}", body.start, body.end);
    }
    Ok(())
}

fn format_bigint_decimal(out: &mut String, sign: i8, limbs: &[u64]) {
    if sign == 0 || limbs.is_empty() {
        out.push('0');
        return;
    }
    if sign < 0 {
        out.push('-');
    }
    let mut mag = limbs.to_vec();
    let mut chunks = Vec::new();
    while let Some(pos) = mag.iter().rposition(|&x| x != 0) {
        mag.truncate(pos + 1);
        let mut rem = 0u128;
        for limb in mag.iter_mut().rev() {
            let cur = (rem << 64) | u128::from(*limb);
            *limb = (cur / 1_000_000_000) as u64;
            rem = cur % 1_000_000_000;
        }
        chunks.push(rem as u32);
    }
    if let Some((&top, rest)) = chunks.split_last() {
        let _ = write!(out, "{top}");
        for &c in rest.iter().rev() {
            let _ = write!(out, "{c:09}");
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn format_keypath_steps_covers_all_step_kinds_and_errors() {
        let heap = RtHeap::new();
        assert!(format_keypath_steps(&heap, &[Word::int(0)]).is_err());
        assert!(format_keypath_steps(&heap, &[Word::unit(), Word::int(0)]).is_err());
        assert!(format_keypath_steps(&heap, &[Word::int(STEP_FIELD), Word::int(0)]).is_err());
        let steps = [
            Word::int(STEP_KEY),
            Word::int(7),
            Word::int(STEP_RANK),
            Word::int(2),
            Word::int(STEP_GEN),
            Word::int(5),
            Word::int(STEP_SITE_RANK),
            Word::int(9),
            Word::int(99),
            Word::int(0),
        ];
        let rendered = format_keypath_steps(&heap, &steps).unwrap_or_default();
        assert_eq!(rendered, "[7, @2, gen(5), site(9), 0]");
        let mut out = String::new();
        assert!(format_word_diag(&mut out, &heap, Word::unit()).is_ok());
        assert!(format_word_diag(&mut out, &heap, Word::bool(true)).is_ok());
        assert!(format_word_diag(&mut out, &heap, Word::bool(false)).is_ok());
        assert!(format_word_diag(&mut out, &heap, Word::int(42)).is_ok());
        assert!(format_word_diag(&mut out, &heap, Word::f64(1.5)).is_ok());
        assert!(format_word_diag(&mut out, &heap, Word::atom(3)).is_ok());
        assert_eq!(out, "()truefalse421.5#3");
        let mut heap = RtHeap::new();
        let s_small = heap.alloc_rope_str("hi").ok().unwrap_or(Word::unit());
        let b_small = heap.alloc_bytes(b"ab").ok().unwrap_or(Word::unit());
        let mut out2 = String::new();
        assert!(format_word_diag(&mut out2, &heap, s_small).is_ok());
        assert!(format_word_diag(&mut out2, &heap, b_small).is_ok());
        assert_eq!(out2, "\"hi\"bytes(2)");
        assert_eq!(format_keypath_steps(&heap, &[]).ok().as_deref(), Some("[]"));
        let bi = heap.alloc_bigint(1, &[42]).ok().unwrap_or(Word::unit());
        let bi_neg = heap.alloc_bigint(-1, &[7]).ok().unwrap_or(Word::unit());
        let fi = heap.alloc_flat_i64(&[1, 2], 4).ok().unwrap_or(Word::unit());
        let mut out3 = String::new();
        assert!(format_word_diag(&mut out3, &heap, bi).is_ok());
        assert!(format_word_diag(&mut out3, &heap, bi_neg).is_ok());
        assert!(format_word_diag(&mut out3, &heap, fi).is_ok());
        assert_eq!(out3, "42-7(1, 2)");
    }
}

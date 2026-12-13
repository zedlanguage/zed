//! C ABI for applying one executable codec layer to a borrowed Zed value.

#![expect(
    unsafe_code,
    reason = "unmangled codec ABI with caller-owned live context and words"
)]

use crate::abi::ctx_mut;
use crate::codec_value::{CodecFailure, CodecValue, apply_codec};
use crate::{ObjTag, RtContext, RtError, RtHeap, Word, builtin_atom};

/// Lowest reserved internal `ObjTag::AtomPayload` tag (`INTERNAL_RESOURCE_TAG`).
/// Tags `>= RESERVED_INTERNAL_ATOM_MIN` encode internal runtime carriers (`Rat`,
/// legacy `Bytes`, multi-arg payload markers, `IntervalSet`, `PerceusResource`),
/// never user failure atoms.
const RESERVED_INTERNAL_ATOM_MIN: u32 = u32::MAX - 5;

/// Reserved multi-argument atom payload marker (`INTERNAL_MULTI_PAYLOAD_TAG`).
const INTERNAL_MULTI_PAYLOAD_TAG: u32 = u32::MAX - 3;

/// Applies a signed codec instruction. All input words are borrowed. The
/// result owns one reference, including on error-atom propagation.
///
/// # Safety
/// A non-null context must be exclusively borrowed. Heap-valued arguments
/// must be live words from that context.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_codec_apply(
    ctx: *mut RtContext,
    bad_encoding: u32,
    alloc_failed: u32,
    invalid: u32,
    op: Word,
    param: Word,
    input: Word,
) -> Word {
    // SAFETY: The caller supplies an exclusive context or null.
    let Some(ctx) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let heap = &mut ctx.heap;
    if input.as_atom().is_some()
        || heap
            .header_inner(input)
            .is_ok_and(|h| h.tag == ObjTag::AtomPayload && h.len < RESERVED_INTERNAL_ATOM_MIN)
    {
        return match heap.inc_rc_inner(input) {
            Ok(()) => input,
            Err(_) => Word::atom(alloc_failed),
        };
    }
    let (Some(op), Some(param)) = (op.as_int(), param.as_int()) else {
        return Word::atom(invalid);
    };
    if !crate::codec_value::valid_param(op, param) {
        return Word::atom(invalid);
    }
    let Some(v) = read(heap, input, 0) else {
        return Word::atom(invalid);
    };
    let result = apply_codec(op, param, v);
    match result {
        Ok(v) => write(heap, v),
        Err(e) => write_error(heap, bad_encoding, e),
    }
    .unwrap_or_else(|_| Word::atom(alloc_failed))
}

fn read_seq<'a>(heap: &'a RtHeap, words: &[Word], depth: u8) -> Option<Vec<CodecValue<'a>>> {
    words.iter().map(|&w| read(heap, w, depth + 1)).collect()
}

fn read(heap: &RtHeap, word: Word, depth: u8) -> Option<CodecValue<'_>> {
    if depth > 3 {
        return None;
    }
    if let Some(n) = word.as_int() {
        return Some(CodecValue::Int(n.into()));
    }
    if let Some(n) = word.as_f64() {
        return Some(CodecValue::Float(n));
    }
    if word.is_small_str() {
        return heap.rope_to_string_inner(word).ok().map(CodecValue::Text);
    }
    if word.is_small_bytes() {
        return heap
            .bytes_as_slice_inner(word)
            .ok()
            .map(|v| CodecValue::Bytes(v.to_vec().into()));
    }
    match heap.header_inner(word).ok()?.tag {
        ObjTag::BytesBuf | ObjTag::BytesSlice => {
            heap.bytes_as_slice_inner(word).ok().map(|v| match v {
                crate::bytes::BytesView::Borrowed(s) => CodecValue::Bytes(s.into()),
                crate::bytes::BytesView::Inline { .. } => CodecValue::Bytes(v.to_vec().into()),
            })
        }
        ObjTag::RopeLeaf | ObjTag::RopeConcat => {
            heap.rope_to_string_inner(word).ok().map(CodecValue::Text)
        }
        ObjTag::BigInt => match heap.bigint_parts_inner(word).ok()? {
            (_, []) => Some(CodecValue::Int(0)),
            (sign, [limb]) => Some(CodecValue::Int(i128::from(*limb) * i128::from(sign))),
            _ => None,
        },
        ObjTag::Tuple => Some(CodecValue::Tuple(read_seq(
            heap,
            heap.tuple_items_inner(word).ok()?,
            depth,
        )?)),
        ObjTag::FlatI64 => {
            let xs = heap.flat_i64_slice_inner(word).ok()?;
            if !xs.is_empty() && depth >= 3 {
                return None;
            }
            Some(CodecValue::List(
                xs.iter().map(|&n| CodecValue::Int(i128::from(n))).collect(),
            ))
        }
        ObjTag::FlatF64 => {
            let xs = heap.flat_f64_slice_inner(word).ok()?;
            if !xs.is_empty() && depth >= 3 {
                return None;
            }
            Some(CodecValue::List(
                xs.iter().map(|&f| CodecValue::Float(f)).collect(),
            ))
        }
        ObjTag::Array => Some(CodecValue::List(read_seq(
            heap,
            heap.array_items_inner(word).ok()?,
            depth,
        )?)),
        ObjTag::PVecRoot => Some(CodecValue::List(read_seq(
            heap,
            &heap.pvec_to_vec_inner(word).ok()?,
            depth,
        )?)),
        ObjTag::PamSeq => Some(CodecValue::List(read_seq(
            heap,
            &heap.pam_seq_to_vec_inner(word).ok()?,
            depth,
        )?)),
        _ => None,
    }
}

fn write(heap: &mut RtHeap, v: CodecValue<'_>) -> Result<Word, RtError> {
    match v {
        CodecValue::Int(n) => match i64::try_from(n) {
            Ok(i) => Ok(Word::int(i)),
            Err(_) => heap.alloc_bigint(n.signum() as i8, &[n.unsigned_abs() as u64]),
        },
        CodecValue::Float(n) => Ok(Word::f64(n)),
        CodecValue::Bytes(b) => heap.alloc_bytes(&b),
        CodecValue::Text(s) => heap.alloc_rope_str(&s),
        CodecValue::List(items) => write_items(heap, items, false),
        CodecValue::Tuple(items) => write_items(heap, items, true),
    }
}

fn write_items(
    heap: &mut RtHeap,
    values: Vec<CodecValue<'_>>,
    tuple: bool,
) -> Result<Word, RtError> {
    let mut words = Vec::with_capacity(values.len());
    let out = (|| {
        for v in values {
            words.push(write(heap, v)?);
        }
        if tuple {
            heap.alloc_tuple_inner(&words)
        } else {
            heap.alloc_pvec_inner(&words)
        }
    })();
    for w in words {
        let _ = heap.dec_rc_inner(w);
    }
    out
}

fn write_error(heap: &mut RtHeap, tag: u32, error: CodecFailure) -> Result<Word, RtError> {
    let tuple = write_items(
        heap,
        vec![
            CodecValue::Int(error.at.into()),
            CodecValue::Text(error.layer.into()),
            CodecValue::Text(error.why),
        ],
        true,
    )?;
    // Multi-argument atom payload marker (`INTERNAL_MULTI_PAYLOAD_TAG`).
    let marker = heap.alloc_atom_payload_inner(INTERNAL_MULTI_PAYLOAD_TAG, tuple);
    let _ = heap.dec_rc_inner(tuple);
    let marker = marker?;
    let out = heap.alloc_atom_payload_inner(tag, marker);
    let _ = heap.dec_rc_inner(marker);
    out
}

#[cfg(test)]
mod tests {
    use super::read;
    use crate::heap::RtHeap;

    #[test]
    fn read_enforces_depth_limit_on_flat_numeric_vectors() {
        let mut heap = RtHeap::new();
        let flat_i = heap.alloc_flat_i64(&[1], 1).expect("flat_i64");
        let flat_f = heap.alloc_flat_f64(&[1.5], 1).expect("flat_f64");
        let empty_i = heap.alloc_flat_i64(&[], 0).expect("empty_i64");
        let empty_f = heap.alloc_flat_f64(&[], 0).expect("empty_f64");
        assert!(read(&heap, flat_i, 2).is_some());
        assert!(read(&heap, flat_f, 2).is_some());
        assert!(read(&heap, flat_i, 3).is_none());
        assert!(read(&heap, flat_f, 3).is_none());
        assert!(read(&heap, empty_i, 3).is_some());
        assert!(read(&heap, empty_f, 3).is_some());
        for w in [flat_i, flat_f, empty_i, empty_f] {
            heap.dec_rc_inner(w).expect("dec_rc");
        }
        assert_eq!(heap.live_objects(), 0);
    }
}

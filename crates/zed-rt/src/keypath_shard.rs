//! Safe-Rust kernel-compatible BLAKE3 keypath prefix sharding and iterative
//! collection keypath enumeration (`R3-02a/keypaths`).

#![forbid(unsafe_code)]

use crate::heap::{ObjTag, RtError, RtHeap};
use crate::heap_coll::{RANGE_FLAG_INCLUSIVE, RANGE_FLAG_OPEN};
use crate::keypath_fmt::format_word_diag;
use crate::memo::{FactAddr, FactDomain, FactHasher, canonical_f64_key_bits};
use crate::word::Word;

/// Computes deterministic `KeyPath::shard_for_prefix` via `FactHasher(Value)` (`0xA1`).
pub(crate) fn compute_keypath_shard(
    heap: &RtHeap,
    kp: Word,
    prefix_len: usize,
    shard_count: u64,
) -> Result<u64, RtError> {
    if shard_count == 0 {
        return Ok(0);
    }
    if kp.is_scalar() {
        return hash_keypath_steps(heap, &[kp], prefix_len, shard_count);
    }
    match heap.header_inner(kp)?.tag {
        ObjTag::Tuple => {
            hash_keypath_steps(heap, heap.tuple_items_inner(kp)?, prefix_len, shard_count)
        }
        ObjTag::Array => {
            hash_keypath_steps(heap, heap.array_items_inner(kp)?, prefix_len, shard_count)
        }
        ObjTag::FlatI64 | ObjTag::FlatF64 => {
            let steps = heap.flat_to_words_inner(kp)?;
            hash_keypath_steps(heap, &steps, prefix_len, shard_count)
        }
        ObjTag::PVecRoot => {
            let steps = heap.pvec_to_vec_inner(kp)?;
            hash_keypath_steps(heap, &steps, prefix_len, shard_count)
        }
        ObjTag::PamSeq => {
            let steps = heap.pam_seq_to_vec_inner(kp)?;
            hash_keypath_steps(heap, &steps, prefix_len, shard_count)
        }
        _ => hash_keypath_steps(heap, &[kp], prefix_len, shard_count),
    }
}

fn hash_keypath_steps(
    heap: &RtHeap,
    steps: &[Word],
    prefix_len: usize,
    shard_count: u64,
) -> Result<u64, RtError> {
    let keep = prefix_len.min(steps.len());
    let mut h = FactHasher::new(FactDomain::Value);
    h.write_tag(0xA1);
    h.write_u64(keep as u64);
    for &step in &steps[..keep] {
        let d = hash_word_kernel_compat(heap, step)?;
        h.write_variant(0, |hh| hh.write_addr(d));
    }
    let digest = h.finish();
    Ok(digest.u64_prefix() % shard_count)
}

enum HashTask {
    Enter(Word),
    FinishSeq { tag: u8, count: usize },
    FinishFamily { count: usize },
}

/// Zero-allocation fast path for scalar words (`unit`, `bool`, `int`, `f64`, `atom`).
fn hash_scalar_word(w: Word) -> Option<FactAddr> {
    if w.is_unit() {
        let mut h = FactHasher::new(FactDomain::Value);
        h.write_tag(0);
        return Some(h.finish());
    }
    if let Some(b) = w.as_bool() {
        let mut h = FactHasher::new(FactDomain::Value);
        h.write_variant(1, |hh| hh.write_bool(b));
        return Some(h.finish());
    }
    if let Some(n) = w.as_int() {
        let mut h = FactHasher::new(FactDomain::Value);
        h.write_variant(2, |hh| hash_i64_canon(hh, n));
        return Some(h.finish());
    }
    if let Some(f) = w.as_f64() {
        let mut h = FactHasher::new(FactDomain::Value);
        h.write_variant(4, |hh| hh.write_u64(canonical_f64_key_bits(f)));
        return Some(h.finish());
    }
    if let Some(id) = w.as_atom() {
        let mut h = FactHasher::new(FactDomain::Value);
        h.write_tag(7);
        h.write_u32(id);
        h.write_u64(0);
        return Some(h.finish());
    }
    None
}

/// Iteratively computes the canonical BLAKE3 digest of `root` matching
/// `zed_kernel::keypath_hash::value_digest_iter` byte-for-byte.
fn hash_word_kernel_compat(heap: &RtHeap, root: Word) -> Result<FactAddr, RtError> {
    if let Some(d) = hash_scalar_word(root) {
        return Ok(d);
    }
    let mut work = vec![HashTask::Enter(root)];
    let mut results: Vec<FactAddr> = Vec::new();
    while let Some(task) = work.pop() {
        match task {
            HashTask::Enter(w) => enter_hash_word(heap, w, &mut work, &mut results)?,
            HashTask::FinishSeq { tag, count } => {
                let start = results.len().saturating_sub(count);
                let mut h = FactHasher::new(FactDomain::Value);
                h.write_tag(tag);
                h.write_u64(count as u64);
                for d in results.drain(start..) {
                    h.write_addr(d);
                }
                results.push(h.finish());
            }
            HashTask::FinishFamily { count } => {
                let start = results.len().saturating_sub(count * 2);
                let mut pairs: Vec<(FactAddr, FactAddr)> = Vec::with_capacity(count);
                let mut it = results.drain(start..);
                while let (Some(kd), Some(vd)) = (it.next(), it.next()) {
                    pairs.push((kd, vd));
                }
                drop(it);
                pairs.sort_unstable();
                let mut h = FactHasher::new(FactDomain::Value);
                h.write_tag(12);
                h.write_u64(pairs.len() as u64);
                for (kd, vd) in pairs {
                    h.write_addr(kd);
                    h.write_addr(vd);
                }
                results.push(h.finish());
            }
        }
    }
    Ok(results.pop().unwrap_or(FactAddr::ZERO))
}

fn enter_hash_word(
    heap: &RtHeap,
    w: Word,
    work: &mut Vec<HashTask>,
    results: &mut Vec<FactAddr>,
) -> Result<(), RtError> {
    if let Some(d) = hash_scalar_word(w) {
        results.push(d);
        return Ok(());
    }
    enter_hash_heap_word(heap, w, work, results)
}

fn enter_hash_heap_word(
    heap: &RtHeap,
    w: Word,
    work: &mut Vec<HashTask>,
    results: &mut Vec<FactAddr>,
) -> Result<(), RtError> {
    if w.is_small_str() {
        let s = heap.rope_to_string_inner(w)?;
        let mut h = FactHasher::new(FactDomain::Value);
        h.write_variant(5, |hh| hh.write_str(&s));
        results.push(h.finish());
        return Ok(());
    }
    if w.is_small_bytes() {
        let bs = heap.bytes_as_slice_inner(w)?;
        let mut h = FactHasher::new(FactDomain::Value);
        h.write_variant(6, |hh| hh.write_bytes(&bs));
        results.push(h.finish());
        return Ok(());
    }
    match heap.header_inner(w)?.tag {
        ObjTag::BigInt => {
            let (sign, limbs) = heap.bigint_parts_inner(w)?;
            let bytes = bigint_signed_bytes_le(sign, limbs);
            let mut h = FactHasher::new(FactDomain::Value);
            h.write_variant(2, |hh| hh.write_bytes(&bytes));
            results.push(h.finish());
        }
        ObjTag::RopeLeaf | ObjTag::RopeConcat => {
            let s = heap.rope_to_string_inner(w)?;
            let mut h = FactHasher::new(FactDomain::Value);
            h.write_variant(5, |hh| hh.write_str(&s));
            results.push(h.finish());
        }
        ObjTag::BytesBuf | ObjTag::BytesSlice => {
            let bs = heap.bytes_as_slice_inner(w)?;
            let mut h = FactHasher::new(FactDomain::Value);
            h.write_variant(6, |hh| hh.write_bytes(&bs));
            results.push(h.finish());
        }
        ObjTag::Tuple => push_seq_hash(heap.tuple_items_inner(w)?, work),
        ObjTag::Array => push_seq_hash(heap.array_items_inner(w)?, work),
        ObjTag::FlatI64 | ObjTag::FlatF64 => push_seq_hash(&heap.flat_to_words_inner(w)?, work),
        ObjTag::PVecRoot => push_seq_hash(&heap.pvec_to_vec_inner(w)?, work),
        ObjTag::PamSeq => push_seq_hash(&heap.pam_seq_to_vec_inner(w)?, work),
        ObjTag::PMap | ObjTag::FlatMap => {
            let entries = heap.pmap_entries_inner(w)?;
            work.push(HashTask::FinishFamily {
                count: entries.len(),
            });
            for (k, v) in entries.into_iter().rev() {
                work.push(HashTask::Enter(v));
                work.push(HashTask::Enter(k));
            }
        }
        ObjTag::PSet => {
            let items = heap.pset_to_vec_inner(w)?;
            work.push(HashTask::FinishFamily { count: items.len() });
            for item in items.into_iter().rev() {
                work.push(HashTask::Enter(item));
                work.push(HashTask::Enter(item));
            }
        }
        ObjTag::Range => results.push(hash_range_word(heap, w)?),
        _ => {
            let mut h = FactHasher::new(FactDomain::Value);
            h.write_tag(14);
            results.push(h.finish());
        }
    }
    Ok(())
}

fn hash_range_word(heap: &RtHeap, w: Word) -> Result<FactAddr, RtError> {
    let body = heap.range_body_inner(w)?;
    let mut h = FactHasher::new(FactDomain::Value);
    h.write_variant(11, |hh| {
        if (body.flags & RANGE_FLAG_OPEN) != 0 {
            hh.write_tag(1);
            hash_i64_canon(hh, body.start);
        } else {
            let last = if (body.flags & RANGE_FLAG_INCLUSIVE) != 0 {
                body.end
            } else {
                body.end.saturating_sub(1)
            };
            if body.start <= last {
                hh.write_tag(2);
                hash_i64_canon(hh, body.start);
                hash_i64_canon(hh, last);
            } else {
                hh.write_tag(0);
            }
        }
    });
    Ok(h.finish())
}

fn push_seq_hash(items: &[Word], work: &mut Vec<HashTask>) {
    work.push(HashTask::FinishSeq {
        tag: 8,
        count: items.len(),
    });
    for &item in items.iter().rev() {
        work.push(HashTask::Enter(item));
    }
}

fn hash_i64_canon(h: &mut FactHasher, small: i64) {
    let buf = small.to_le_bytes();
    let mut len = buf.len();
    if small >= 0 {
        while len > 1 && buf[len - 1] == 0 && (buf[len - 2] & 0x80) == 0 {
            len -= 1;
        }
    } else {
        while len > 1 && buf[len - 1] == 0xff && (buf[len - 2] & 0x80) != 0 {
            len -= 1;
        }
    }
    h.write_bytes(&buf[..len]);
}

fn bigint_signed_bytes_le(sign: i8, limbs: &[u64]) -> Vec<u8> {
    if sign == 0 || limbs.is_empty() {
        return vec![0];
    }
    let mut bytes = Vec::with_capacity(limbs.len() * 8 + 1);
    for &limb in limbs {
        bytes.extend_from_slice(&limb.to_le_bytes());
    }
    while bytes.len() > 1 && *bytes.last().unwrap_or(&0) == 0 {
        bytes.pop();
    }
    if sign > 0 {
        if bytes.last().is_some_and(|&b| (b & 0x80) != 0) {
            bytes.push(0);
        }
        return bytes;
    }
    let mut carry = 1u16;
    for b in &mut bytes {
        let sum = u16::from(!*b) + carry;
        *b = sum as u8;
        carry = sum >> 8;
    }
    // Because trailing zero magnitude bytes were stripped above (`bytes[last] >= 1`),
    // two's complement can only reach `bytes[last] == 0xff` via a carry out of `bytes[last-1]`,
    // which forces `bytes[last-1] == 0x00` (bit 7 clear); thus no high `0xff` byte is ever redundant.
    if bytes.last().is_some_and(|&b| (b & 0x80) == 0) {
        bytes.push(0xff);
    }
    bytes
}

/// Enumerates canonical sorted keypath strings of every entry in a flat or nested
/// collection (`PMap`, `PSet`, `PVec`, `Array`, `PamSeq`, or finite `Range`).
pub(crate) fn collect_keypath_entries(heap: &RtHeap, coll: Word) -> Result<Vec<String>, RtError> {
    if coll.is_scalar() {
        return Err(RtError::NotHeapPtr { tag: coll.tag() });
    }
    let tag = heap.header_inner(coll)?.tag;
    match tag {
        ObjTag::PMap | ObjTag::FlatMap => collect_nested_pmap_paths(heap, coll),
        ObjTag::PSet => {
            let items = heap.pset_to_vec_inner(coll)?;
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(format_word_path(heap, &[item])?);
            }
            Ok(out)
        }
        ObjTag::PVecRoot | ObjTag::Array | ObjTag::PamSeq | ObjTag::FlatI64 | ObjTag::FlatF64 => {
            let len = match tag {
                ObjTag::FlatI64 | ObjTag::FlatF64 => {
                    usize::try_from(heap.flat_len_inner(coll).unwrap_or(0)).unwrap_or(0)
                }
                ObjTag::PVecRoot => {
                    usize::try_from(heap.pvec_len_inner(coll).unwrap_or(0)).unwrap_or(0)
                }
                ObjTag::Array => heap.array_items_inner(coll).map_or(0, <[Word]>::len),
                _ => usize::try_from(heap.pam_seq_len_inner(coll).unwrap_or(0)).unwrap_or(0),
            };
            let mut out = Vec::with_capacity(len);
            for i in 0..len {
                out.push(format!("[{i}]"));
            }
            Ok(out)
        }
        ObjTag::Range => {
            if heap.range_is_open_inner(coll)? {
                return Err(RtError::InvalidRange {
                    reason: "open range has infinite keypaths",
                });
            }
            let iter = heap.range_iter_inner(coll)?;
            let mut out = Vec::new();
            for val in iter {
                out.push(format!("[{val}]"));
            }
            Ok(out)
        }
        other => Err(RtError::TagMismatch {
            expected: ObjTag::PMap,
            actual: other,
        }),
    }
}

fn collect_nested_pmap_paths(heap: &RtHeap, root: Word) -> Result<Vec<String>, RtError> {
    let mut out = Vec::new();
    let mut stack: Vec<(Vec<Word>, Option<Word>)> = vec![(Vec::new(), Some(root))];
    while let Some((prefix, maybe_map)) = stack.pop() {
        let Some(map_w) = maybe_map else {
            out.push(format_word_path(heap, &prefix)?);
            continue;
        };
        let entries = heap.pmap_entries_inner(map_w)?;
        if entries.is_empty() {
            if !prefix.is_empty() {
                out.push(format_word_path(heap, &prefix)?);
            }
            continue;
        }
        for (k, v) in entries.into_iter().rev() {
            let mut next = Vec::with_capacity(prefix.len() + 1);
            next.extend_from_slice(&prefix);
            next.push(k);
            let is_nested_map = !v.is_scalar()
                && heap
                    .header_inner(v)
                    .is_ok_and(|h| matches!(h.tag, ObjTag::PMap | ObjTag::FlatMap));
            stack.push((next, is_nested_map.then_some(v)));
        }
    }
    Ok(out)
}

fn format_word_path(heap: &RtHeap, keys: &[Word]) -> Result<String, RtError> {
    let mut out = String::from("[");
    for (idx, &k) in keys.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        format_word_diag(&mut out, heap, k)?;
    }
    out.push(']');
    Ok(out)
}

#[cfg(test)]
mod closure_tests {
    use super::*;
    #[test]
    fn compute_keypath_shard_covers_scalars_and_zero_shard_count() {
        let heap = RtHeap::new();
        assert_eq!(
            compute_keypath_shard(&heap, Word::int(1), 1, 0).ok(),
            Some(0)
        );
        assert!(compute_keypath_shard(&heap, Word::unit(), 1, 16).is_ok());
        assert!(compute_keypath_shard(&heap, Word::bool(true), 1, 16).is_ok());
        assert!(compute_keypath_shard(&heap, Word::bool(false), 1, 16).is_ok());
        assert!(compute_keypath_shard(&heap, Word::int(-99), 1, 16).is_ok());
        assert!(compute_keypath_shard(&heap, Word::int(0), 1, 16).is_ok());
        assert!(compute_keypath_shard(&heap, Word::f64(0.0), 1, 16).is_ok());
        assert!(compute_keypath_shard(&heap, Word::f64(-0.0), 1, 16).is_ok());
        assert!(compute_keypath_shard(&heap, Word::f64(f64::NAN), 1, 16).is_ok());
        assert!(compute_keypath_shard(&heap, Word::atom(12), 1, 16).is_ok());
        assert!(compute_keypath_shard(&heap, Word::f64(0.0), 1, 64).is_ok());
        assert!(compute_keypath_shard(&heap, Word::int(7), 0, 16).is_ok());
        assert!(collect_keypath_entries(&heap, Word::int(7)).is_err());
        let mut heap = RtHeap::new();
        let s_sm = heap.alloc_rope_str("abc").ok().unwrap_or(Word::unit());
        let b_sm = heap.alloc_bytes(b"xy").ok().unwrap_or(Word::unit());
        let bi_p = heap
            .alloc_bigint(1, &[123_456])
            .ok()
            .unwrap_or(Word::unit());
        let bi_n = heap
            .alloc_bigint(-1, &[123_456])
            .ok()
            .unwrap_or(Word::unit());
        assert!(compute_keypath_shard(&heap, s_sm, 1, 32).is_ok());
        assert!(compute_keypath_shard(&heap, b_sm, 1, 32).is_ok());
        assert!(compute_keypath_shard(&heap, bi_p, 1, 32).is_ok());
        assert!(compute_keypath_shard(&heap, bi_n, 1, 32).is_ok());
        assert!(compute_keypath_shard(&heap, s_sm, 4, 32).is_ok());
        assert!(compute_keypath_shard(&heap, b_sm, 4, 32).is_ok());
        let fi = heap
            .alloc_flat_i64(&[10, 20, 30], 4)
            .ok()
            .unwrap_or(Word::unit());
        let ff = heap
            .alloc_flat_f64(&[1.5, 2.5], 4)
            .ok()
            .unwrap_or(Word::unit());
        let ls = heap
            .alloc_rope_str("long-heap-rope-string-over-14-bytes")
            .ok()
            .unwrap_or(Word::unit());
        let lb = heap
            .alloc_bytes(b"long-heap-bytes-over-14-bytes")
            .ok()
            .unwrap_or(Word::unit());
        assert!(compute_keypath_shard(&heap, fi, 2, 32).is_ok());
        assert!(compute_keypath_shard(&heap, ff, 2, 32).is_ok());
        assert!(compute_keypath_shard(&heap, ls, 1, 32).is_ok());
        assert!(compute_keypath_shard(&heap, lb, 1, 32).is_ok());
        assert!(compute_keypath_shard(&heap, fi, 0, 32).is_ok());
        assert!(compute_keypath_shard(&heap, ff, 0, 32).is_ok());
        assert_eq!(
            collect_keypath_entries(&heap, fi).ok().map(|v| v.len()),
            Some(3)
        );
        assert_eq!(
            collect_keypath_entries(&heap, ff).ok().map(|v| v.len()),
            Some(2)
        );
        let _ = collect_keypath_entries(&heap, ls);
        let _ = collect_keypath_entries(&heap, lb);
        assert_eq!(compute_keypath_shard(&heap, fi, 1, 1).ok(), Some(0));
        assert_eq!(compute_keypath_shard(&heap, ff, 1, 1).ok(), Some(0));
        assert_eq!(compute_keypath_shard(&heap, ls, 1, 1).ok(), Some(0));
        assert_eq!(compute_keypath_shard(&heap, lb, 1, 1).ok(), Some(0));
        assert_eq!(compute_keypath_shard(&heap, bi_p, 1, 1).ok(), Some(0));
        assert_eq!(compute_keypath_shard(&heap, bi_n, 1, 1).ok(), Some(0));
        assert_eq!(compute_keypath_shard(&heap, s_sm, 1, 1).ok(), Some(0));
        assert_eq!(compute_keypath_shard(&heap, b_sm, 1, 1).ok(), Some(0));
        assert_eq!(
            compute_keypath_shard(&heap, Word::int(0), 1, 1).ok(),
            Some(0)
        );
        assert_eq!(
            compute_keypath_shard(&heap, Word::bool(true), 1, 1).ok(),
            Some(0)
        );
    }
}

//! Native C-ABI runtime shim `zed_jit_coll_part_win_owned` for Wave Q3
//! pattern collection, complement-narrowed `.partition`, `.partitionMap`,
//! `.whereMap`, `takeWhile`/`dropWhile`/`span`/`splitWhen`, `isSorted`,
//! `distinct`/`dedup`, and `frequencies`/`countsBy` (`design/03-03 §3.4.1`).
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both Cranelift JIT and the standalone `< 1 MB` `libzed_aot_rt.a` archive.

use std::cmp::Ordering;

use zed_rt::{ObjTag, RtContext, Word, builtin_atom};

use crate::abi_map::AtomTable;
use crate::rt_coll::or_rt_err;
use crate::rt_coll_part_win_dedup::{
    rt_counts, rt_dedup, rt_distinct, rt_is_sorted, rt_split_when,
};
use crate::rt_coll_part_win_seq::{
    release_words, rt_cpw_split_by, rt_cpw_subseq, rt_cpw_windows_chunks, word_obj_tag,
};
use crate::rt_join_seq::{cmp_words_canon, extract_sorted_kv_res, invoke_closure_borrowed};
use crate::rt_shims::{atoms_ref, ctx_mut, slice_from_raw};

pub(crate) const WHERE_MAP_1: i64 = 1;
pub(crate) const WHERE_MAP_2: i64 = 2;
pub(crate) const PARTITION_1: i64 = 3;
pub(crate) const PARTITION_2: i64 = 4;
pub(crate) const PARTITION_MAP_1: i64 = 5;
pub(crate) const PARTITION_MAP_2: i64 = 6;
pub(crate) const TAKE_WHILE_1: i64 = 7;
pub(crate) const TAKE_WHILE_2: i64 = 8;
pub(crate) const DROP_WHILE_1: i64 = 9;
pub(crate) const DROP_WHILE_2: i64 = 10;
pub(crate) const SPAN_1: i64 = 11;
pub(crate) const SPAN_2: i64 = 12;
pub(crate) const SPLIT_WHEN_1: i64 = 13;
pub(crate) const SPLIT_WHEN_2: i64 = 14;
pub(crate) const SPLIT_BY_ELEM: i64 = 15;
pub(crate) const SPLIT_BY_SUBSEQ: i64 = 16;
pub(crate) const STARTS_WITH: i64 = 17;
pub(crate) const ENDS_WITH: i64 = 18;
pub(crate) const CONTAINS_SUBSEQ: i64 = 19;
pub(crate) const INDEX_OF_SUBSEQ: i64 = 20;
pub(crate) const IS_SORTED: i64 = 21;
pub(crate) const IS_SORTED_BY_1: i64 = 22;
pub(crate) const IS_SORTED_BY_2: i64 = 23;
pub(crate) const WINDOWS: i64 = 24;
pub(crate) const CHUNKS: i64 = 25;
pub(crate) const CHUNKS_EXACT: i64 = 26;
pub(crate) const PAIRS: i64 = 27;
pub(crate) const DISTINCT: i64 = 28;
pub(crate) const DISTINCT_BY_1: i64 = 29;
pub(crate) const DISTINCT_BY_2: i64 = 30;
pub(crate) const DEDUP: i64 = 31;
pub(crate) const DEDUP_BY: i64 = 32;
pub(crate) const FREQUENCIES: i64 = 33;
pub(crate) const COUNTS_BY_1: i64 = 34;
pub(crate) const COUNTS_BY_2: i64 = 35;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum RtCollKind {
    Array,
    Map,
    Set,
    Bytes,
}

/// C-ABI entry point for `PrimOp::CollPartWin` (`args = [mode, recv, rest...]`).
#[expect(
    unsafe_code,
    reason = "C-ABI JIT/AOT shim for Wave Q3 collection query operations"
)]
pub(crate) unsafe extern "C" fn zed_jit_coll_part_win_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and `(ptr, len)` live borrowed words.
    unsafe {
        let (Some(c), at, Some(args)) = (ctx_mut(ctx), atoms_ref(atoms), slice_from_raw(ptr, len))
        else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if args.len() < 2 {
            return Word::atom(at.type_mismatch);
        }
        let Some(mode) = args[0].as_int() else {
            return Word::atom(at.type_mismatch);
        };
        let recv = args[1];
        if recv.is_atom() {
            let _ = c.heap.inc_rc(recv);
            return recv;
        }
        let rest = &args[2..];
        match mode {
            WHERE_MAP_1 | WHERE_MAP_2 if rest.len() >= 2 => {
                rt_where_map(c, at, mode == WHERE_MAP_2, recv, rest[0], rest[1])
            }
            PARTITION_1 | PARTITION_2 if !rest.is_empty() => {
                rt_partition(c, at, mode == PARTITION_2, recv, rest[0])
            }
            PARTITION_MAP_1 | PARTITION_MAP_2 if !rest.is_empty() => {
                rt_partition_map(c, at, mode == PARTITION_MAP_2, recv, rest[0], &rest[1..])
            }
            TAKE_WHILE_1 | TAKE_WHILE_2 | DROP_WHILE_1 | DROP_WHILE_2 | SPAN_1 | SPAN_2
                if !rest.is_empty() =>
            {
                rt_while_span(c, at, mode, recv, rest[0])
            }
            SPLIT_WHEN_1 | SPLIT_WHEN_2 if !rest.is_empty() => {
                rt_split_when(c, at, mode == SPLIT_WHEN_2, recv, rest[0])
            }
            SPLIT_BY_ELEM | SPLIT_BY_SUBSEQ if !rest.is_empty() => {
                rt_cpw_split_by(c, at, mode == SPLIT_BY_SUBSEQ, recv, rest[0])
            }
            STARTS_WITH | ENDS_WITH | CONTAINS_SUBSEQ | INDEX_OF_SUBSEQ if !rest.is_empty() => {
                rt_cpw_subseq(c, at, mode, recv, rest[0])
            }
            IS_SORTED | IS_SORTED_BY_1 | IS_SORTED_BY_2 => {
                rt_is_sorted(c, at, mode, recv, rest.first().copied())
            }
            WINDOWS | CHUNKS | CHUNKS_EXACT | PAIRS => {
                rt_cpw_windows_chunks(c, at, mode, recv, rest.first().copied())
            }
            DISTINCT | DISTINCT_BY_1 | DISTINCT_BY_2 => {
                rt_distinct(c, at, mode, recv, rest.first().copied())
            }
            DEDUP | DEDUP_BY => rt_dedup(c, at, mode, recv, rest.first().copied()),
            FREQUENCIES | COUNTS_BY_1 | COUNTS_BY_2 => {
                rt_counts(c, at, mode, recv, rest.first().copied())
            }
            _ => Word::atom(at.type_mismatch),
        }
    }
}

#[expect(unsafe_code, reason = "inspecting RtHeap collection tag")]
unsafe fn detect_kind(c: &RtContext, recv: Word) -> RtCollKind {
    // SAFETY: Caller guarantees `recv` is live in `c.heap`.
    unsafe {
        match word_obj_tag(c, recv) {
            Some(ObjTag::BytesBuf | ObjTag::BytesSlice) => RtCollKind::Bytes,
            Some(ObjTag::PMap | ObjTag::FlatMap) => RtCollKind::Map,
            Some(ObjTag::PSet) => RtCollKind::Set,
            _ => RtCollKind::Array,
        }
    }
}

#[expect(
    unsafe_code,
    reason = "extracting (k, v) pairs from live RtHeap collection"
)]
pub(crate) unsafe fn extract_kv_any(c: &RtContext, recv: Word) -> Result<Vec<(Word, Word)>, Word> {
    // SAFETY: Caller guarantees `recv` is live in `c.heap`.
    unsafe {
        if let Ok(bv) = c.heap.bytes_as_slice(recv) {
            return Ok(bv
                .iter()
                .enumerate()
                .map(|(i, &b)| {
                    (
                        Word::int(i64::try_from(i).unwrap_or(i64::MAX)),
                        Word::int(i64::from(b)),
                    )
                })
                .collect());
        }
        extract_sorted_kv_res(c, recv).map_err(|_| Word::atom(builtin_atom::TYPE_MISMATCH))
    }
}

#[expect(
    unsafe_code,
    reason = "building RtHeap collection from borrowed (k, v) pairs"
)]
pub(crate) unsafe fn rebuild_coll(
    c: &mut RtContext,
    at: &AtomTable,
    kind: RtCollKind,
    kvs: &[(Word, Word)],
) -> Word {
    // SAFETY: All words in `kvs` are live in `c.heap`.
    unsafe {
        match kind {
            RtCollKind::Map => or_rt_err(at, c.heap.alloc_pmap(kvs)),
            RtCollKind::Set => {
                let vals: Vec<Word> = kvs.iter().map(|&(_, v)| v).collect();
                or_rt_err(at, c.heap.alloc_pset(&vals))
            }
            RtCollKind::Bytes => {
                let bs: Vec<u8> = kvs
                    .iter()
                    .filter_map(|&(_, v)| v.as_int().and_then(|n| u8::try_from(n).ok()))
                    .collect();
                or_rt_err(at, c.heap.alloc_bytes(&bs))
            }
            RtCollKind::Array => {
                let vals: Vec<Word> = kvs.iter().map(|&(_, v)| v).collect();
                or_rt_err(at, c.heap.alloc_pvec(&vals))
            }
        }
    }
}

#[expect(unsafe_code, reason = "invoking 1-arg or 2-arg Zed callback closure")]
pub(crate) unsafe fn call_cb(
    c: &mut RtContext,
    at: &AtomTable,
    f: Word,
    two_arg: bool,
    k: Word,
    v: Word,
) -> Word {
    // SAFETY: Caller guarantees `f`, `k`, `v` are live borrowed words in `c.heap`.
    unsafe {
        if two_arg {
            invoke_closure_borrowed(c, at, f, &[k, v])
        } else {
            invoke_closure_borrowed(c, at, f, &[v])
        }
    }
}

#[expect(
    unsafe_code,
    reason = "fused single-pass whereMap / collect with exact RC cleanup"
)]
unsafe fn rt_where_map(
    c: &mut RtContext,
    at: &AtomTable,
    two_arg: bool,
    recv: Word,
    f: Word,
    skip: Word,
) -> Word {
    // SAFETY: Caller guarantees `recv`, `f`, `skip` are live borrowed words in `c.heap`.
    unsafe {
        let kind = detect_kind(c, recv);
        let out_kind = if kind == RtCollKind::Bytes {
            RtCollKind::Array
        } else {
            kind
        };
        let entries = match extract_kv_any(c, recv) {
            Ok(v) => v,
            Err(e) => return e,
        };
        let mut kept: Vec<(Word, Word)> = Vec::new();
        let mut owned_vals: Vec<Word> = Vec::new();
        for (k, v) in entries {
            let res = call_cb(c, at, f, two_arg, k, v);
            if cmp_words_canon(c, res, skip) == Ordering::Equal {
                let _ = c.heap.dec_rc(res);
            } else {
                kept.push((k, res));
                owned_vals.push(res);
            }
        }
        let out = rebuild_coll(c, at, out_kind, &kept);
        release_words(c, &owned_vals);
        out
    }
}

#[expect(
    unsafe_code,
    reason = "single-pass 2-way partition with exact RC cleanup"
)]
unsafe fn rt_partition(
    c: &mut RtContext,
    at: &AtomTable,
    two_arg: bool,
    recv: Word,
    p: Word,
) -> Word {
    // SAFETY: Caller guarantees `recv` and `p` are live borrowed words in `c.heap`.
    unsafe {
        let kind = detect_kind(c, recv);
        let entries = match extract_kv_any(c, recv) {
            Ok(v) => v,
            Err(e) => return e,
        };
        let mut yes: Vec<(Word, Word)> = Vec::new();
        let mut no: Vec<(Word, Word)> = Vec::new();
        for (k, v) in entries {
            let res = call_cb(c, at, p, two_arg, k, v);
            if res.is_atom() {
                return res;
            }
            let Some(b) = res.as_bool() else {
                let _ = c.heap.dec_rc(res);
                return Word::atom(at.type_mismatch);
            };
            if b {
                yes.push((k, v));
            } else {
                no.push((k, v));
            }
        }
        let a = rebuild_coll(c, at, kind, &yes);
        let b = rebuild_coll(c, at, kind, &no);
        let out = or_rt_err(at, c.heap.alloc_tuple(&[a, b]));
        let _ = c.heap.dec_rc(a);
        let _ = c.heap.dec_rc(b);
        out
    }
}

#[expect(
    unsafe_code,
    reason = "single-pass closed-atom-union partitionMap into Record"
)]
unsafe fn rt_partition_map(
    c: &mut RtContext,
    at: &AtomTable,
    two_arg: bool,
    recv: Word,
    f: Word,
    spec: &[Word],
) -> Word {
    // SAFETY: Caller guarantees `recv`, `f`, and `spec` are live borrowed words in `c.heap`.
    unsafe {
        let kind = detect_kind(c, recv);
        let out_kind = if kind == RtCollKind::Bytes {
            RtCollKind::Array
        } else {
            kind
        };
        let mut tag_specs: Vec<(u32, u32)> = Vec::with_capacity(spec.len() / 2);
        let mut idx = 0usize;
        while idx + 1 < spec.len() {
            let (Some(tag_id), Some(fk)) = (spec[idx].as_atom(), spec[idx + 1].as_int()) else {
                return Word::atom(at.type_mismatch);
            };
            tag_specs.push((tag_id, u32::try_from(fk).unwrap_or(0)));
            idx += 2;
        }
        let entries = match extract_kv_any(c, recv) {
            Ok(v) => v,
            Err(e) => return e,
        };
        let mut buckets: Vec<Vec<(Word, Word)>> = vec![Vec::new(); tag_specs.len()];
        let mut owned_res: Vec<Word> = Vec::new();
        for (k, v) in entries {
            let res = call_cb(c, at, f, two_arg, k, v);
            let (tag_id, item) = if let Some(bare) = res.as_atom() {
                (bare, res)
            } else if let Ok((tid, payload)) = c.heap.atom_payload_parts(res) {
                (tid, payload)
            } else {
                let _ = c.heap.dec_rc(res);
                release_words(c, &owned_res);
                return Word::atom(at.type_mismatch);
            };
            if let Some(pos) = tag_specs.iter().position(|&(t, _)| t == tag_id) {
                buckets[pos].push((k, item));
                owned_res.push(res);
            } else {
                let _ = c.heap.dec_rc(res);
            }
        }
        let mut fields: Vec<(u32, Word)> = Vec::with_capacity(tag_specs.len());
        let mut built_colls: Vec<Word> = Vec::with_capacity(tag_specs.len());
        for ((_, fk), bkt) in tag_specs.iter().zip(&buckets) {
            let col = rebuild_coll(c, at, out_kind, bkt);
            fields.push((*fk, col));
            built_colls.push(col);
        }
        let out = or_rt_err(at, c.heap.alloc_record(&fields));
        release_words(c, &built_colls);
        release_words(c, &owned_res);
        out
    }
}

#[expect(
    unsafe_code,
    reason = "takeWhile/dropWhile/span with O(k) lazy open Range support"
)]
unsafe fn rt_while_span(c: &mut RtContext, at: &AtomTable, mode: i64, recv: Word, p: Word) -> Word {
    // SAFETY: Caller guarantees `recv` and `p` are live borrowed words in `c.heap`.
    unsafe {
        let two_arg = matches!(mode, TAKE_WHILE_2 | DROP_WHILE_2 | SPAN_2);
        if c.heap.range_is_open(recv).unwrap_or(false)
            && let Ok(body) = c.heap.range_body(recv)
        {
            return rt_open_range_while_span(c, at, mode, two_arg, body.start, p);
        }
        let is_bytes = c.heap.bytes_len(recv).is_ok();
        let entries = match extract_kv_any(c, recv) {
            Ok(v) => v,
            Err(e) => return e,
        };
        let mut split_at = entries.len();
        for (idx, &(k, v)) in entries.iter().enumerate() {
            let res = call_cb(c, at, p, two_arg, k, v);
            if res.is_atom() {
                return res;
            }
            let Some(b) = res.as_bool() else {
                let _ = c.heap.dec_rc(res);
                return Word::atom(at.type_mismatch);
            };
            if !b {
                split_at = idx;
                break;
            }
        }
        if is_bytes {
            let len = entries.len();
            return match mode {
                TAKE_WHILE_1 | TAKE_WHILE_2 => or_rt_err(at, c.heap.bytes_slice(recv, 0, split_at)),
                DROP_WHILE_1 | DROP_WHILE_2 => {
                    or_rt_err(at, c.heap.bytes_slice(recv, split_at, len))
                }
                _ => {
                    let a = or_rt_err(at, c.heap.bytes_slice(recv, 0, split_at));
                    let b = or_rt_err(at, c.heap.bytes_slice(recv, split_at, len));
                    let out = or_rt_err(at, c.heap.alloc_tuple(&[a, b]));
                    let _ = c.heap.dec_rc(a);
                    let _ = c.heap.dec_rc(b);
                    out
                }
            };
        }
        let (pref, suff) = entries.split_at(split_at);
        match mode {
            TAKE_WHILE_1 | TAKE_WHILE_2 => rebuild_coll(c, at, RtCollKind::Array, pref),
            DROP_WHILE_1 | DROP_WHILE_2 => rebuild_coll(c, at, RtCollKind::Array, suff),
            _ => {
                let a = rebuild_coll(c, at, RtCollKind::Array, pref);
                let b = rebuild_coll(c, at, RtCollKind::Array, suff);
                let out = or_rt_err(at, c.heap.alloc_tuple(&[a, b]));
                let _ = c.heap.dec_rc(a);
                let _ = c.heap.dec_rc(b);
                out
            }
        }
    }
}

#[expect(
    unsafe_code,
    reason = "lazy O(k) takeWhile/dropWhile/span on unbounded open Range"
)]
unsafe fn rt_open_range_while_span(
    c: &mut RtContext,
    at: &AtomTable,
    mode: i64,
    two_arg: bool,
    mut cur: i64,
    p: Word,
) -> Word {
    // SAFETY: Caller guarantees `p` is a live borrowed closure word in `c.heap`.
    unsafe {
        let mut taken: Vec<Word> = Vec::new();
        let mut idx = 0i64;
        loop {
            let v = Word::int(cur);
            let k = Word::int(idx);
            let res = call_cb(c, at, p, two_arg, k, v);
            if res.is_atom() {
                return res;
            }
            let Some(b) = res.as_bool() else {
                let _ = c.heap.dec_rc(res);
                return Word::atom(at.type_mismatch);
            };
            if !b {
                break;
            }
            if !matches!(mode, DROP_WHILE_1 | DROP_WHILE_2) {
                taken.push(v);
            }
            cur = cur.saturating_add(1);
            idx = idx.saturating_add(1);
        }
        match mode {
            TAKE_WHILE_1 | TAKE_WHILE_2 => or_rt_err(at, c.heap.alloc_pvec(&taken)),
            DROP_WHILE_1 | DROP_WHILE_2 => or_rt_err(at, c.heap.alloc_range_open(cur, 1)),
            _ => {
                let a = or_rt_err(at, c.heap.alloc_pvec(&taken));
                let b = or_rt_err(at, c.heap.alloc_range_open(cur, 1));
                let out = or_rt_err(at, c.heap.alloc_tuple(&[a, b]));
                let _ = c.heap.dec_rc(a);
                let _ = c.heap.dec_rc(b);
                out
            }
        }
    }
}

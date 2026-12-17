//! Native C-ABI runtime helpers for `splitWhen`, `isSorted`/`isSortedBy`,
//! `distinct`/`distinctBy`, `dedup`/`dedupBy`, and `frequencies`/`countsBy`
//! (`design/03-03 §3.4.1`, Wave Q3).
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both Cranelift JIT and the standalone `< 1 MB` `libzed_aot_rt.a` archive.

use std::cmp::Ordering;

use zed_rt::{ObjTag, RtContext, Word};

use crate::abi_map::AtomTable;
use crate::rt_coll::or_rt_err;
use crate::rt_coll_part_win::{
    COUNTS_BY_2, DEDUP_BY, DISTINCT_BY_2, IS_SORTED, IS_SORTED_BY_2, RtCollKind, call_cb,
    extract_kv_any, rebuild_coll,
};
use crate::rt_coll_part_win_seq::{alloc_bytes_slices, release_words, word_obj_tag};
use crate::rt_join_seq::{cmp_words_canon, invoke_closure_borrowed};

#[expect(unsafe_code, reason = "single-pass splitWhen on PVec or Bytes")]
pub(crate) unsafe fn rt_split_when(
    c: &mut RtContext,
    at: &AtomTable,
    two_arg: bool,
    recv: Word,
    p: Word,
) -> Word {
    // SAFETY: Caller guarantees `recv` and `p` are live borrowed words in `c.heap`.
    unsafe {
        let is_bytes = c.heap.bytes_len(recv).is_ok();
        let entries = match extract_kv_any(c, recv) {
            Ok(v) => v,
            Err(e) => return e,
        };
        let mut ranges: Vec<(usize, usize)> = Vec::new();
        let mut start = 0usize;
        for (i, &(k, v)) in entries.iter().enumerate() {
            let res = call_cb(c, at, p, two_arg, k, v);
            if res.is_atom() {
                return res;
            }
            let Some(b) = res.as_bool() else {
                let _ = c.heap.dec_rc(res);
                return Word::atom(at.type_mismatch);
            };
            if b {
                ranges.push((start, i));
                start = i + 1;
            }
        }
        ranges.push((start, entries.len()));
        if is_bytes {
            return alloc_bytes_slices(c, at, recv, &ranges);
        }
        let vals: Vec<Word> = entries.iter().map(|&(_, v)| v).collect();
        let mut parts: Vec<Word> = Vec::with_capacity(ranges.len());
        for &(lo, hi) in &ranges {
            match c.heap.alloc_pvec(&vals[lo..hi]) {
                Ok(w) => parts.push(w),
                Err(e) => {
                    release_words(c, &parts);
                    return or_rt_err(at, Err(e));
                }
            }
        }
        let out = or_rt_err(at, c.heap.alloc_pvec(&parts));
        release_words(c, &parts);
        out
    }
}

#[expect(unsafe_code, reason = "early-exit adjacent-pair isSorted / isSortedBy")]
pub(crate) unsafe fn rt_is_sorted(
    c: &mut RtContext,
    at: &AtomTable,
    mode: i64,
    recv: Word,
    key_fn: Option<Word>,
) -> Word {
    // SAFETY: Caller guarantees `recv` and `key_fn` are live borrowed words in `c.heap`.
    unsafe {
        if mode == IS_SORTED && word_obj_tag(c, recv) == Some(ObjTag::Range) {
            return Word::bool(true);
        }
        let entries = match extract_kv_any(c, recv) {
            Ok(v) => v,
            Err(e) => return e,
        };
        let two_arg = mode == IS_SORTED_BY_2;
        let mut prev_k: Option<(Word, bool)> = None;
        for (k, v) in entries {
            let (cur_k, owned) = if let Some(f) = key_fn {
                let res = call_cb(c, at, f, two_arg, k, v);
                if res.is_atom() {
                    if let Some((pk, true)) = prev_k {
                        let _ = c.heap.dec_rc(pk);
                    }
                    return res;
                }
                (res, true)
            } else {
                (v, false)
            };
            if let Some((pk, pk_owned)) = prev_k {
                let ord = cmp_words_canon(c, pk, cur_k);
                if pk_owned {
                    let _ = c.heap.dec_rc(pk);
                }
                if ord == Ordering::Greater {
                    if owned {
                        let _ = c.heap.dec_rc(cur_k);
                    }
                    return Word::bool(false);
                }
            }
            prev_k = Some((cur_k, owned));
        }
        if let Some((pk, true)) = prev_k {
            let _ = c.heap.dec_rc(pk);
        }
        Word::bool(true)
    }
}

#[expect(
    unsafe_code,
    reason = "O(n) order-preserving distinct / distinctBy via PSet"
)]
pub(crate) unsafe fn rt_distinct(
    c: &mut RtContext,
    at: &AtomTable,
    mode: i64,
    recv: Word,
    key_fn: Option<Word>,
) -> Word {
    // SAFETY: Caller guarantees `recv` and `key_fn` are live borrowed words in `c.heap`.
    unsafe {
        let kind = if c.heap.bytes_len(recv).is_ok() {
            RtCollKind::Bytes
        } else {
            RtCollKind::Array
        };
        let entries = match extract_kv_any(c, recv) {
            Ok(v) => v,
            Err(e) => return e,
        };
        let two_arg = mode == DISTINCT_BY_2;
        let mut seen = match c.heap.alloc_pset(&[]) {
            Ok(s) => s,
            Err(e) => return or_rt_err(at, Err(e)),
        };
        let mut kept: Vec<(Word, Word)> = Vec::new();
        for (k, v) in entries {
            let (dk, owned) = if let Some(f) = key_fn {
                let res = call_cb(c, at, f, two_arg, k, v);
                if res.is_atom() {
                    let _ = c.heap.dec_rc(seen);
                    return res;
                }
                (res, true)
            } else {
                (v, false)
            };
            let already = c.heap.pset_contains(seen, dk).unwrap_or(false);
            if !already {
                let next_seen = c.heap.pset_insert(seen, dk);
                seen = match next_seen {
                    Ok(s) => s,
                    Err(e) => {
                        if owned {
                            let _ = c.heap.dec_rc(dk);
                        }
                        return or_rt_err(at, Err(e));
                    }
                };
                kept.push((k, v));
            }
            if owned {
                let _ = c.heap.dec_rc(dk);
            }
        }
        let _ = c.heap.dec_rc(seen);
        rebuild_coll(c, at, kind, &kept)
    }
}

#[expect(
    unsafe_code,
    reason = "O(n) time, O(1) aux space consecutive dedup / dedupBy"
)]
pub(crate) unsafe fn rt_dedup(
    c: &mut RtContext,
    at: &AtomTable,
    mode: i64,
    recv: Word,
    eq_fn: Option<Word>,
) -> Word {
    // SAFETY: Caller guarantees `recv` and `eq_fn` are live borrowed words in `c.heap`.
    unsafe {
        let kind = if c.heap.bytes_len(recv).is_ok() {
            RtCollKind::Bytes
        } else {
            RtCollKind::Array
        };
        let entries = match extract_kv_any(c, recv) {
            Ok(v) => v,
            Err(e) => return e,
        };
        let mut kept: Vec<(Word, Word)> = Vec::new();
        let mut prev_v: Option<Word> = None;
        for (k, v) in entries {
            let same = if let Some(pv) = prev_v {
                if mode == DEDUP_BY {
                    let Some(f) = eq_fn else {
                        return Word::atom(at.type_mismatch);
                    };
                    let res = invoke_closure_borrowed(c, at, f, &[pv, v]);
                    if res.is_atom() {
                        return res;
                    }
                    let Some(b) = res.as_bool() else {
                        let _ = c.heap.dec_rc(res);
                        return Word::atom(at.type_mismatch);
                    };
                    b
                } else {
                    cmp_words_canon(c, pv, v) == Ordering::Equal
                }
            } else {
                false
            };
            if !same {
                prev_v = Some(v);
                kept.push((k, v));
            }
        }
        rebuild_coll(c, at, kind, &kept)
    }
}

#[expect(
    unsafe_code,
    reason = "single-pass O(n) frequencies / countsBy into PMap"
)]
pub(crate) unsafe fn rt_counts(
    c: &mut RtContext,
    at: &AtomTable,
    mode: i64,
    recv: Word,
    key_fn: Option<Word>,
) -> Word {
    // SAFETY: Caller guarantees `recv` and `key_fn` are live borrowed words in `c.heap`.
    unsafe {
        let entries = match extract_kv_any(c, recv) {
            Ok(v) => v,
            Err(e) => return e,
        };
        let two_arg = mode == COUNTS_BY_2;
        let mut map = match c.heap.alloc_pmap(&[]) {
            Ok(m) => m,
            Err(e) => return or_rt_err(at, Err(e)),
        };
        for (k, v) in entries {
            let (ck, owned) = if let Some(f) = key_fn {
                let res = call_cb(c, at, f, two_arg, k, v);
                if res.is_atom() {
                    let _ = c.heap.dec_rc(map);
                    return res;
                }
                (res, true)
            } else {
                (v, false)
            };
            let cur = match c.heap.pmap_get(map, ck) {
                Ok(Some(w)) => w.as_int().unwrap_or(0),
                _ => 0,
            };
            let next_map = c
                .heap
                .pmap_insert(map, ck, Word::int(cur.saturating_add(1)));
            if owned {
                let _ = c.heap.dec_rc(ck);
            }
            map = match next_map {
                Ok(m) => m,
                Err(e) => return or_rt_err(at, Err(e)),
            };
        }
        map
    }
}

#[cfg(test)]
#[path = "rt_coll_part_win_tests.rs"]
mod rt_coll_part_win_tests;

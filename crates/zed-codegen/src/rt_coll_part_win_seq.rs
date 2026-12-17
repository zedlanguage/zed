//! Native C-ABI runtime helpers for `O(n + m)` KMP subsequence matching,
//! `splitBy`, `windows`, `chunks`, `chunksExact`, and `pairs`
//! (`design/03-03 §3.4.1`, Wave Q3).
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both Cranelift JIT and the standalone `< 1 MB` `libzed_aot_rt.a` archive.

use std::cmp::Ordering;

use zed_rt::{ObjTag, RtContext, Word};

use crate::abi_map::AtomTable;
use crate::rt_coll::or_rt_err;
use crate::rt_coll_part_win::{
    CHUNKS, CHUNKS_EXACT, CONTAINS_SUBSEQ, ENDS_WITH, INDEX_OF_SUBSEQ, PAIRS, STARTS_WITH, WINDOWS,
};
use crate::rt_join_seq::{cmp_words_canon, conv_err_word, extract_seq_words_res};

/// Builds the Knuth-Morris-Pratt LPS table in `O(m)` time.
pub(crate) fn kmp_lps<T, F>(pat: &[T], eq: F) -> Vec<usize>
where
    F: Fn(&T, &T) -> bool,
{
    let m = pat.len();
    let mut lps = vec![0usize; m];
    let mut len = 0usize;
    let mut i = 1usize;
    while i < m {
        if eq(&pat[i], &pat[len]) {
            len += 1;
            lps[i] = len;
            i += 1;
        } else if len != 0 {
            len = lps[len - 1];
        } else {
            lps[i] = 0;
            i += 1;
        }
    }
    lps
}

/// Finds the first occurrence of `pat` in `hay[start..]` in guaranteed `O(n + m)` time
/// using KMP (zero quadratic worst-case on adversarial `aaaa...ab` inputs).
pub(crate) fn kmp_find_from<T, F>(
    hay: &[T],
    pat: &[T],
    lps: &[usize],
    start: usize,
    eq: F,
) -> Option<usize>
where
    F: Fn(&T, &T) -> bool,
{
    let n = hay.len();
    let m = pat.len();
    if m == 0 {
        return (start <= n).then_some(start);
    }
    if start >= n || m > n - start {
        return None;
    }
    let mut i = start;
    let mut j = 0usize;
    while i < n {
        if eq(&hay[i], &pat[j]) {
            i += 1;
            j += 1;
            if j == m {
                return Some(i - m);
            }
        } else if j != 0 {
            j = lps[j - 1];
        } else {
            i += 1;
        }
    }
    None
}

#[expect(unsafe_code, reason = "checking heap ObjTag of live Word")]
pub(crate) unsafe fn word_obj_tag(c: &RtContext, w: Word) -> Option<ObjTag> {
    // SAFETY: Caller guarantees `w` belongs to `c.heap`.
    unsafe { c.heap.header(w).ok().map(|h| h.tag) }
}

/// Evaluates `startsWith`, `endsWith`, `containsSubseq`, and `indexOfSubseq`
/// across `[T]`, `Bytes`, and `Utf8String` in `O(n + m)` time.
#[expect(unsafe_code, reason = "C-ABI subsequence matching over RtHeap objects")]
pub(crate) unsafe fn rt_cpw_subseq(
    c: &mut RtContext,
    at: &AtomTable,
    mode: i64,
    recv: Word,
    sub: Word,
) -> Word {
    // SAFETY: Caller guarantees `recv` and `sub` are live borrowed words in `c.heap`.
    unsafe {
        if let (Ok(h_str), Ok(p_str)) = (c.heap.rope_to_string(recv), c.heap.rope_to_string(sub)) {
            return eval_byte_slice_subseq(at, mode, h_str.as_bytes(), p_str.as_bytes());
        }
        if let (Ok(hv), Ok(pv)) = (c.heap.bytes_as_slice(recv), c.heap.bytes_as_slice(sub)) {
            return eval_byte_slice_subseq(at, mode, &hv, &pv);
        }
        let h = match extract_seq_words_res(c, recv) {
            Ok(v) => v,
            Err(e) => return conv_err_word(at, e),
        };
        let p = match extract_seq_words_res(c, sub) {
            Ok(v) => v,
            Err(e) => return conv_err_word(at, e),
        };
        let eq = |a: &Word, b: &Word| cmp_words_canon(c, *a, *b) == Ordering::Equal;
        match mode {
            STARTS_WITH => {
                Word::bool(h.len() >= p.len() && p.iter().enumerate().all(|(i, x)| eq(&h[i], x)))
            }
            ENDS_WITH => Word::bool(
                h.len() >= p.len()
                    && p.iter()
                        .enumerate()
                        .all(|(i, x)| eq(&h[h.len() - p.len() + i], x)),
            ),
            CONTAINS_SUBSEQ => {
                let lps = kmp_lps(&p, eq);
                Word::bool(kmp_find_from(&h, &p, &lps, 0, eq).is_some())
            }
            INDEX_OF_SUBSEQ => {
                let lps = kmp_lps(&p, eq);
                match kmp_find_from(&h, &p, &lps, 0, eq) {
                    Some(idx) => Word::int(i64::try_from(idx).unwrap_or(i64::MAX)),
                    None => Word::atom(at.none),
                }
            }
            _ => Word::atom(at.type_mismatch),
        }
    }
}

fn eval_byte_slice_subseq(at: &AtomTable, mode: i64, h: &[u8], p: &[u8]) -> Word {
    match mode {
        STARTS_WITH => Word::bool(h.starts_with(p)),
        ENDS_WITH => Word::bool(h.ends_with(p)),
        CONTAINS_SUBSEQ => {
            let lps = kmp_lps(p, |a, b| a == b);
            Word::bool(kmp_find_from(h, p, &lps, 0, |a, b| a == b).is_some())
        }
        INDEX_OF_SUBSEQ => {
            let lps = kmp_lps(p, |a, b| a == b);
            match kmp_find_from(h, p, &lps, 0, |a, b| a == b) {
                Some(idx) => Word::int(i64::try_from(idx).unwrap_or(i64::MAX)),
                None => Word::atom(at.none),
            }
        }
        _ => Word::atom(at.type_mismatch),
    }
}

#[expect(unsafe_code, reason = "releasing owned temporary words on RtHeap")]
pub(crate) unsafe fn release_words(c: &mut RtContext, xs: &[Word]) {
    // SAFETY: Each word in `xs` holds one owned reference in `c.heap`.
    unsafe {
        for &w in xs {
            let _ = c.heap.dec_rc(w);
        }
    }
}

/// Evaluates `splitBy` on `[T]` and `Bytes` (element separator or `O(n + m)` KMP subsequence).
#[expect(unsafe_code, reason = "C-ABI splitBy over RtHeap PVec or Bytes")]
pub(crate) unsafe fn rt_cpw_split_by(
    c: &mut RtContext,
    at: &AtomTable,
    is_subseq: bool,
    recv: Word,
    sep: Word,
) -> Word {
    // SAFETY: Caller guarantees `recv` and `sep` are live borrowed words in `c.heap`.
    unsafe {
        if c.heap.bytes_len(recv).is_ok() {
            return rt_bytes_split_by(c, at, is_subseq, recv, sep);
        }
        let elems = match extract_seq_words_res(c, recv) {
            Ok(v) => v,
            Err(e) => return conv_err_word(at, e),
        };
        let mut ranges: Vec<(usize, usize)> = Vec::new();
        if !is_subseq {
            let mut start = 0usize;
            for (i, &el) in elems.iter().enumerate() {
                if cmp_words_canon(c, el, sep) == Ordering::Equal {
                    ranges.push((start, i));
                    start = i + 1;
                }
            }
            ranges.push((start, elems.len()));
        } else {
            let pat = match extract_seq_words_res(c, sep) {
                Ok(v) => v,
                Err(e) => return conv_err_word(at, e),
            };
            if pat.is_empty() {
                ranges.push((0, elems.len()));
            } else {
                let eq = |a: &Word, b: &Word| cmp_words_canon(c, *a, *b) == Ordering::Equal;
                let lps = kmp_lps(&pat, eq);
                let mut pos = 0usize;
                while let Some(idx) = kmp_find_from(&elems, &pat, &lps, pos, eq) {
                    ranges.push((pos, idx));
                    pos = idx + pat.len();
                }
                ranges.push((pos, elems.len()));
            }
        }
        alloc_pvec_slices(c, at, &elems, &ranges)
    }
}

#[expect(
    unsafe_code,
    reason = "allocating PVec of PVec slices with exact RC cleanup"
)]
unsafe fn alloc_pvec_slices(
    c: &mut RtContext,
    at: &AtomTable,
    elems: &[Word],
    ranges: &[(usize, usize)],
) -> Word {
    // SAFETY: `elems` are live borrowed words; temporary inner PVecs are released after outer alloc.
    unsafe {
        let mut parts: Vec<Word> = Vec::with_capacity(ranges.len());
        for &(lo, hi) in ranges {
            match c.heap.alloc_pvec(&elems[lo..hi]) {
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

#[expect(unsafe_code, reason = "C-ABI splitBy on zero-copy Bytes")]
unsafe fn rt_bytes_split_by(
    c: &mut RtContext,
    at: &AtomTable,
    is_subseq: bool,
    recv: Word,
    sep: Word,
) -> Word {
    // SAFETY: Caller guarantees `recv` is a live `Bytes` word and `sep` is live in `c.heap`.
    unsafe {
        let bs = match c.heap.bytes_as_slice(recv) {
            Ok(v) => v.to_vec(),
            Err(e) => return or_rt_err(at, Err(e)),
        };
        let mut ranges: Vec<(usize, usize)> = Vec::new();
        if !is_subseq {
            let Some(target) = sep.as_int().and_then(|n| u8::try_from(n).ok()) else {
                return Word::atom(at.type_mismatch);
            };
            let mut start = 0usize;
            for (i, &b) in bs.iter().enumerate() {
                if b == target {
                    ranges.push((start, i));
                    start = i + 1;
                }
            }
            ranges.push((start, bs.len()));
        } else {
            let pat = match c.heap.bytes_as_slice(sep) {
                Ok(v) => v.to_vec(),
                Err(e) => return or_rt_err(at, Err(e)),
            };
            if pat.is_empty() {
                ranges.push((0, bs.len()));
            } else {
                let lps = kmp_lps(&pat, |a, b| a == b);
                let mut pos = 0usize;
                while let Some(idx) = kmp_find_from(&bs, &pat, &lps, pos, |a, b| a == b) {
                    ranges.push((pos, idx));
                    pos = idx + pat.len();
                }
                ranges.push((pos, bs.len()));
            }
        }
        alloc_bytes_slices(c, at, recv, &ranges)
    }
}

#[expect(
    unsafe_code,
    reason = "allocating PVec of zero-copy Bytes slices with exact RC cleanup"
)]
pub(crate) unsafe fn alloc_bytes_slices(
    c: &mut RtContext,
    at: &AtomTable,
    recv: Word,
    ranges: &[(usize, usize)],
) -> Word {
    // SAFETY: `recv` is a live `Bytes` word; inner slices are released after outer PVec retains them.
    unsafe {
        let mut parts: Vec<Word> = Vec::with_capacity(ranges.len());
        for &(lo, hi) in ranges {
            match c.heap.bytes_slice(recv, lo, hi) {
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

/// Evaluates `windows`, `chunks`, `chunksExact`, and `pairs` on `[T]` and `Bytes`.
#[expect(
    unsafe_code,
    reason = "C-ABI windows/chunks/chunksExact/pairs over RtHeap"
)]
pub(crate) unsafe fn rt_cpw_windows_chunks(
    c: &mut RtContext,
    at: &AtomTable,
    mode: i64,
    recv: Word,
    size_arg: Option<Word>,
) -> Word {
    // SAFETY: Caller guarantees `recv` and `size_arg` are live borrowed words in `c.heap`.
    unsafe {
        if mode == PAIRS {
            let elems: Vec<Word> = if let Ok(bv) = c.heap.bytes_as_slice(recv) {
                bv.iter().map(|&b| Word::int(i64::from(b))).collect()
            } else {
                match extract_seq_words_res(c, recv) {
                    Ok(v) => v,
                    Err(e) => return conv_err_word(at, e),
                }
            };
            let mut pairs: Vec<Word> = Vec::with_capacity(elems.len().saturating_sub(1));
            for w in elems.windows(2) {
                match c.heap.alloc_tuple(&[w[0], w[1]]) {
                    Ok(t) => pairs.push(t),
                    Err(e) => {
                        release_words(c, &pairs);
                        return or_rt_err(at, Err(e));
                    }
                }
            }
            let out = or_rt_err(at, c.heap.alloc_pvec(&pairs));
            release_words(c, &pairs);
            return out;
        }
        let Some(k) = size_arg
            .and_then(Word::as_int)
            .and_then(|n| usize::try_from(n).ok())
        else {
            return Word::atom(at.type_mismatch);
        };
        if k == 0 {
            return Word::atom(at.invalid);
        }
        if let Ok(len) = c.heap.bytes_len(recv) {
            return rt_bytes_win_chunks(c, at, mode, recv, len, k);
        }
        let elems = match extract_seq_words_res(c, recv) {
            Ok(v) => v,
            Err(e) => return conv_err_word(at, e),
        };
        let ranges = compute_win_chunk_ranges(mode, elems.len(), k);
        if mode == CHUNKS_EXACT {
            let full = (elems.len() / k) * k;
            let main = alloc_pvec_slices(c, at, &elems, &ranges);
            if main.is_atom() {
                return main;
            }
            let rem = match c.heap.alloc_pvec(&elems[full..]) {
                Ok(w) => w,
                Err(e) => {
                    let _ = c.heap.dec_rc(main);
                    return or_rt_err(at, Err(e));
                }
            };
            let out = or_rt_err(at, c.heap.alloc_tuple(&[main, rem]));
            let _ = c.heap.dec_rc(main);
            let _ = c.heap.dec_rc(rem);
            out
        } else {
            alloc_pvec_slices(c, at, &elems, &ranges)
        }
    }
}

fn compute_win_chunk_ranges(mode: i64, len: usize, k: usize) -> Vec<(usize, usize)> {
    let mut ranges = Vec::new();
    match mode {
        WINDOWS => {
            if len >= k {
                for i in 0..=(len - k) {
                    ranges.push((i, i + k));
                }
            }
        }
        CHUNKS => {
            let mut i = 0usize;
            while i < len {
                let end = (i + k).min(len);
                ranges.push((i, end));
                i = end;
            }
        }
        CHUNKS_EXACT => {
            let full = (len / k) * k;
            let mut i = 0usize;
            while i < full {
                ranges.push((i, i + k));
                i += k;
            }
        }
        _ => {}
    }
    ranges
}

#[expect(unsafe_code, reason = "zero-copy Bytes windows/chunks/chunksExact")]
unsafe fn rt_bytes_win_chunks(
    c: &mut RtContext,
    at: &AtomTable,
    mode: i64,
    recv: Word,
    len: usize,
    k: usize,
) -> Word {
    // SAFETY: Caller guarantees `recv` is a live `Bytes` word of length `len`.
    unsafe {
        let ranges = compute_win_chunk_ranges(mode, len, k);
        if mode == CHUNKS_EXACT {
            let full = (len / k) * k;
            let main = alloc_bytes_slices(c, at, recv, &ranges);
            if main.is_atom() {
                return main;
            }
            let rem = match c.heap.bytes_slice(recv, full, len) {
                Ok(w) => w,
                Err(e) => {
                    let _ = c.heap.dec_rc(main);
                    return or_rt_err(at, Err(e));
                }
            };
            let out = or_rt_err(at, c.heap.alloc_tuple(&[main, rem]));
            let _ = c.heap.dec_rc(main);
            let _ = c.heap.dec_rc(rem);
            out
        } else {
            alloc_bytes_slices(c, at, recv, &ranges)
        }
    }
}

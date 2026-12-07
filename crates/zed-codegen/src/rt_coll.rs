//! C-ABI runtime shims for `R3-01` persistent vectors (`PVec`) and shared
//! collection error/atom-merging helpers over [`zed_rt::RtContext`].
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both Cranelift JIT and the standalone `< 1 MB` `libzed_aot_rt.a` archive.

use zed_num::Int;
use zed_rt::{ObjTag, RtContext, RtError, Word, builtin_atom};

use crate::abi_map::{AtomTable, INTERNAL_BYTES_TAG};
use crate::rt_arith::word_to_int;
use crate::rt_shims::{atoms_ref, ctx_mut, user_atom_id_of};

pub(crate) fn rt_err_atom(at: &AtomTable, err: &RtError) -> Word {
    match err {
        RtError::OutOfMemory { .. } => Word::atom(at.alloc_failed),
        RtError::OutOfBounds { .. } => Word::atom(at.out_of_bounds),
        RtError::InvalidRange { .. } => Word::atom(at.invalid),
        _ => Word::atom(at.type_mismatch),
    }
}

pub(crate) fn or_rt_err(at: &AtomTable, res: Result<Word, RtError>) -> Word {
    match res {
        Ok(w) => w,
        Err(ref err) => rt_err_atom(at, err),
    }
}

/// Returns `Some(merged)` if any word in `candidates` is a user/failure atom,
/// merging `>= 2` distinct atoms into `#errs(PSet)` matching `zed-kernel`.
#[expect(unsafe_code, reason = "merging raw C-ABI failure-atom Words on RtHeap")]
pub(crate) unsafe fn propagate_borrowed_atoms(
    ctx: &mut RtContext,
    at: &AtomTable,
    candidates: &[Word],
) -> Option<Word> {
    // SAFETY: Caller guarantees every heap word in `candidates` belongs to `ctx.heap`.
    unsafe {
        let mut found = Vec::new();
        for &w in candidates {
            if user_atom_id_of(ctx, w).is_some() {
                found.push(w);
            }
        }
        if found.is_empty() {
            None
        } else {
            Some(merge_failure_words(ctx, at, &found))
        }
    }
}

/// Propagates a single borrowed failing operand unchanged (`design/03-02 §2.6`);
/// when `>= 2` operands fail, merges into an owned canonical failure value
/// matching `zed_kernel::merge_failure_atoms`.
#[expect(
    unsafe_code,
    reason = "constructing canonical #errs(PSet) from raw Words"
)]
pub(crate) unsafe fn merge_failure_words(
    ctx: &mut RtContext,
    at: &AtomTable,
    atoms: &[Word],
) -> Word {
    // SAFETY: Caller guarantees every heap word in `atoms` belongs to `ctx.heap`.
    unsafe {
        if let [only] = atoms {
            let _ = ctx.heap.inc_rc(*only);
            return *only;
        }
        let mut flat: Vec<Word> = Vec::with_capacity(atoms.len());
        let mut work: Vec<Word> = atoms.to_vec();
        while let Some(a) = work.pop() {
            if let Ok((id, pay)) = ctx.heap.atom_payload_parts(a)
                && id == at.errs
                && let Some(members) = errs_family_atoms(ctx, pay)
                && !members.is_empty()
                && members.iter().all(|&w| user_atom_id_of(ctx, w).is_some())
            {
                work.extend(members);
                continue;
            }
            flat.push(a);
        }
        let Ok(set) = ctx.heap.alloc_pset(&flat) else {
            return Word::atom(at.alloc_failed);
        };
        if ctx.heap.pset_len(set).ok() == Some(1)
            && let Ok(single) = ctx.heap.pset_kth(set, 0)
        {
            let _ = ctx.heap.inc_rc(single);
            let _ = ctx.heap.dec_rc(set);
            return single;
        }
        let out = or_rt_err(at, ctx.heap.alloc_atom_payload(at.errs, set));
        let _ = ctx.heap.dec_rc(set);
        out
    }
}

/// Borrowed members of an `#errs` family payload that `zed_kernel::merge_failure_atoms`
/// treats as a set: every `PSet` element, or every key of a `PMap` whose entries
/// are all identity pairs (`k -> k`). Returns `None` for any other payload.
#[expect(
    unsafe_code,
    reason = "reading borrowed PSet/PMap members from raw Words"
)]
unsafe fn errs_family_atoms(ctx: &RtContext, pay: Word) -> Option<Vec<Word>> {
    // SAFETY: Caller guarantees `pay` is a live heap word in `ctx.heap`.
    unsafe {
        if let Ok(members) = ctx.heap.pset_to_vec(pay) {
            return Some(members);
        }
        let entries = ctx.heap.pmap_entries(pay).ok()?;
        entries
            .iter()
            .all(|&(k, v)| ctx.heap.words_eq(k, v).ok() == Some(true))
            .then(|| entries.iter().map(|&(k, _)| k).collect())
    }
}

#[expect(unsafe_code, reason = "decoding raw Word slice bounds on RtHeap")]
pub(crate) unsafe fn clamp_slice_words(
    ctx: &RtContext,
    start: Word,
    end: Word,
    len: usize,
) -> Option<(usize, usize)> {
    // SAFETY: Caller guarantees `start` and `end` are live words in `ctx.heap`.
    let (s, e) = unsafe { (word_to_int(ctx, start)?, word_to_int(ctx, end)?) };
    let clamp = |x: &Int| -> usize {
        if x.is_negative() {
            0
        } else {
            x.to_i64()
                .and_then(|n| usize::try_from(n).ok())
                .map_or(len, |u| u.min(len))
        }
    };
    let lo = clamp(&s);
    let hi = clamp(&e).max(lo);
    Some((lo, hi))
}

#[expect(unsafe_code, reason = "normalizing raw Array/PVec Word on RtHeap")]
pub(crate) unsafe fn ensure_pvec_owned(ctx: &mut RtContext, w: Word) -> Result<Word, RtError> {
    // SAFETY: Caller passes an owned live `Word` belonging to `ctx.heap`.
    unsafe {
        let hdr = ctx.heap.header(w)?;
        if hdr.tag == ObjTag::PVecRoot {
            return Ok(w);
        }
        if hdr.tag == ObjTag::PamSeq {
            let items = ctx.heap.pam_seq_to_vec(w)?;
            let pv = ctx.heap.alloc_pvec(&items)?;
            let _ = ctx.heap.dec_rc(w);
            return Ok(pv);
        }
        if hdr.tag == ObjTag::Array {
            let items = ctx.heap.array_items(w)?.to_vec();
            let pv = ctx.heap.alloc_pvec(&items)?;
            let _ = ctx.heap.dec_rc(w);
            return Ok(pv);
        }
        Err(RtError::TagMismatch {
            expected: ObjTag::PVecRoot,
            actual: hdr.tag,
        })
    }
}

/// Persistent vector append `(arr, elem) -> arr`, consuming owned `arr` and `elem`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for owned-move PVec push")]
pub(crate) unsafe extern "C" fn zed_jit_pvec_push_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    at: u64,
    ap: u64,
    vt: u64,
    vp: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live owned `arr`/`val`.
    unsafe {
        let arr = Word::from_raw_parts(at, ap);
        let val = Word::from_raw_parts(vt, vp);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if user_atom_id_of(c, arr).is_some() {
            let _ = c.heap.dec_rc(val);
            return arr;
        }
        let pv = match ensure_pvec_owned(c, arr) {
            Ok(w) => w,
            Err(ref err) => {
                let _ = c.heap.dec_rc(arr);
                let _ = c.heap.dec_rc(val);
                return rt_err_atom(tbl, err);
            }
        };
        match c.heap.pvec_push(pv, val) {
            Ok(out) => {
                let _ = c.heap.dec_rc(val);
                out
            }
            Err(ref err) => {
                let _ = c.heap.dec_rc(pv);
                let _ = c.heap.dec_rc(val);
                rt_err_atom(tbl, err)
            }
        }
    }
}

#[expect(unsafe_code, reason = "querying sequence length on raw Word in RtHeap")]
pub(crate) unsafe fn seq_len_checked(c: &RtContext, word: Word) -> Option<u64> {
    // SAFETY: Caller guarantees `word` belongs to `c.heap`.
    unsafe {
        match c.heap.header(word).ok()?.tag {
            ObjTag::PamSeq => c.heap.pam_seq_len(word).ok(),
            ObjTag::PVecRoot => c.heap.pvec_len(word).ok(),
            ObjTag::Array => c.heap.array_items(word).ok().map(|s| s.len() as u64),
            _ => None,
        }
    }
}

#[expect(unsafe_code, reason = "reading sequence items from raw Word in RtHeap")]
pub(crate) unsafe fn seq_items_vec(c: &RtContext, word: Word) -> Vec<Word> {
    // SAFETY: Caller guarantees `word` belongs to `c.heap`.
    unsafe {
        match c.heap.header(word).map(|h| h.tag) {
            Ok(ObjTag::PamSeq) => c.heap.pam_seq_to_vec(word).unwrap_or_default(),
            Ok(ObjTag::PVecRoot) => c.heap.pvec_to_vec(word).unwrap_or_default(),
            Ok(ObjTag::Array) => c
                .heap
                .array_items(word)
                .map(<[Word]>::to_vec)
                .unwrap_or_default(),
            _ => Vec::new(),
        }
    }
}

pub(crate) enum PreflightIdx {
    Valid(u64),
    TypeMismatch,
    OutOfBounds,
}

#[expect(unsafe_code, reason = "decoding raw Word sequence index on RtHeap")]
pub(crate) unsafe fn preflight_seq_set_index(c: &RtContext, len: u64, idx_w: Word) -> PreflightIdx {
    // SAFETY: Caller guarantees `idx_w` belongs to `c.heap`.
    let Some(idx_int) = (unsafe { word_to_int(c, idx_w) }) else {
        return PreflightIdx::TypeMismatch;
    };
    match idx_int.to_i64().and_then(|n| u64::try_from(n).ok()) {
        Some(i) if i < len => PreflightIdx::Valid(i),
        _ => PreflightIdx::OutOfBounds,
    }
}

/// Persistent vector pop `(arr) -> (new_arr, last) | #empty`, consuming owned `arr`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for owned-move PVec pop")]
pub(crate) unsafe extern "C" fn zed_jit_pvec_pop_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    at: u64,
    ap: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live owned `arr`.
    unsafe {
        let arr = Word::from_raw_parts(at, ap);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if user_atom_id_of(c, arr).is_some() {
            return arr;
        }
        let Some(len) = seq_len_checked(c, arr) else {
            let _ = c.heap.dec_rc(arr);
            return Word::atom(tbl.type_mismatch);
        };
        if len == 0 {
            let _ = c.heap.dec_rc(arr);
            return Word::atom(tbl.empty);
        }
        let pv = match ensure_pvec_owned(c, arr) {
            Ok(w) => w,
            Err(ref err) => {
                let _ = c.heap.dec_rc(arr);
                return rt_err_atom(tbl, err);
            }
        };
        match c.heap.pvec_pop(pv) {
            Ok((new_vec, popped)) => {
                let res = c.heap.alloc_tuple(&[new_vec, popped]);
                let _ = c.heap.dec_rc(new_vec);
                let _ = c.heap.dec_rc(popped);
                or_rt_err(tbl, res)
            }
            Err(ref err) => {
                let _ = c.heap.dec_rc(pv);
                rt_err_atom(tbl, err)
            }
        }
    }
}

/// Persistent vector update `(arr, idx, val) -> arr | #outOfBounds`, consuming
/// owned `arr` and `val` while borrowing `idx`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for owned-move PVec set")]
pub(crate) unsafe extern "C" fn zed_jit_pvec_set_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    at: u64,
    ap: u64,
    it: u64,
    ip: u64,
    vt: u64,
    vp: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live `arr`/`idx_w`/`val`.
    unsafe {
        let arr = Word::from_raw_parts(at, ap);
        let idx_w = Word::from_raw_parts(it, ip);
        let val = Word::from_raw_parts(vt, vp);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, tbl, &[arr, idx_w]) {
            let _ = c.heap.dec_rc(arr);
            let _ = c.heap.dec_rc(val);
            return merged;
        }
        let Some(len) = seq_len_checked(c, arr) else {
            let _ = c.heap.dec_rc(arr);
            let _ = c.heap.dec_rc(val);
            return Word::atom(tbl.type_mismatch);
        };
        let idx = match preflight_seq_set_index(c, len, idx_w) {
            PreflightIdx::Valid(i) => i,
            PreflightIdx::TypeMismatch => {
                let _ = c.heap.dec_rc(arr);
                let _ = c.heap.dec_rc(val);
                return Word::atom(tbl.type_mismatch);
            }
            PreflightIdx::OutOfBounds => {
                let _ = c.heap.dec_rc(arr);
                let _ = c.heap.dec_rc(val);
                return Word::atom(tbl.out_of_bounds);
            }
        };
        let pv = match ensure_pvec_owned(c, arr) {
            Ok(w) => w,
            Err(ref err) => {
                let _ = c.heap.dec_rc(arr);
                let _ = c.heap.dec_rc(val);
                return rt_err_atom(tbl, err);
            }
        };
        match c.heap.pvec_set(pv, idx, val) {
            Ok(out) => {
                let _ = c.heap.dec_rc(val);
                out
            }
            Err(ref err) => {
                let _ = c.heap.dec_rc(pv);
                let _ = c.heap.dec_rc(val);
                rt_err_atom(tbl, err)
            }
        }
    }
}

/// Persistent vector concatenation `(lhs, rhs) -> arr`, consuming owned `lhs` and `rhs`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for owned-move PVec concat")]
pub(crate) unsafe extern "C" fn zed_jit_pvec_concat_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    lt: u64,
    lp: u64,
    rt: u64,
    rp: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live owned `lhs`/`rhs`.
    unsafe {
        let lhs = Word::from_raw_parts(lt, lp);
        let rhs = Word::from_raw_parts(rt, rp);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, tbl, &[lhs, rhs]) {
            let _ = c.heap.dec_rc(lhs);
            let _ = c.heap.dec_rc(rhs);
            return merged;
        }
        let (Some(llen), Some(rlen)) = (seq_len_checked(c, lhs), seq_len_checked(c, rhs)) else {
            let _ = c.heap.dec_rc(lhs);
            let _ = c.heap.dec_rc(rhs);
            return Word::atom(tbl.type_mismatch);
        };
        if rlen == 0 {
            let _ = c.heap.dec_rc(rhs);
            return match ensure_pvec_owned(c, lhs) {
                Ok(w) => w,
                Err(ref err) => {
                    let _ = c.heap.dec_rc(lhs);
                    rt_err_atom(tbl, err)
                }
            };
        }
        if llen == 0 {
            let _ = c.heap.dec_rc(lhs);
            return match ensure_pvec_owned(c, rhs) {
                Ok(w) => w,
                Err(ref err) => {
                    let _ = c.heap.dec_rc(rhs);
                    rt_err_atom(tbl, err)
                }
            };
        }
        let lhs_unique_pvec = c.heap.header(lhs).is_ok_and(|h| h.tag == ObjTag::PVecRoot)
            && c.heap.is_unique(lhs)
            && llen >= rlen;
        if lhs_unique_pvec {
            let mut acc = lhs;
            let r_items = seq_items_vec(c, rhs);
            for item in r_items {
                match c.heap.pvec_push(acc, item) {
                    Ok(next) => acc = next,
                    Err(ref err) => {
                        let _ = c.heap.dec_rc(acc);
                        let _ = c.heap.dec_rc(rhs);
                        return rt_err_atom(tbl, err);
                    }
                }
            }
            let _ = c.heap.dec_rc(rhs);
            return acc;
        }
        let mut combined = seq_items_vec(c, lhs);
        combined.extend(seq_items_vec(c, rhs));
        let out = or_rt_err(tbl, c.heap.alloc_pvec(&combined));
        let _ = c.heap.dec_rc(lhs);
        let _ = c.heap.dec_rc(rhs);
        out
    }
}

#[expect(
    unsafe_code,
    reason = "querying container length on raw Word in RtHeap"
)]
pub(crate) unsafe fn word_len_u128(
    c: &RtContext,
    tag: ObjTag,
    hdr_len: u32,
    word: Word,
) -> Option<u128> {
    // SAFETY: Caller verified `word` belongs to `c.heap` and carries `tag`.
    unsafe {
        match tag {
            ObjTag::PamSeq => c.heap.pam_seq_len(word).ok().map(u128::from),
            ObjTag::PVecRoot => c.heap.pvec_len(word).ok().map(u128::from),
            ObjTag::Array => c.heap.array_items(word).ok().map(|s| s.len() as u128),
            ObjTag::Tuple => c.heap.tuple_items(word).ok().map(|s| s.len() as u128),
            ObjTag::RopeLeaf | ObjTag::RopeConcat => {
                c.heap.rope_char_len(word).ok().map(|v| v as u128)
            }
            ObjTag::BytesSlice => c.heap.bytes_len(word).ok().map(|v| v as u128),
            ObjTag::PMap => c.heap.pmap_len(word).ok().map(u128::from),
            ObjTag::PSet => c.heap.pset_len(word).ok().map(u128::from),
            ObjTag::Range => c.heap.range_len(word).ok().flatten(),
            ObjTag::IntervalSet => c.heap.interval_set_total_len(word).ok(),
            ObjTag::AtomPayload if hdr_len == INTERNAL_BYTES_TAG => c
                .heap
                .atom_payload_parts(word)
                .ok()
                .and_then(|(_, inner)| c.heap.array_items(inner).ok())
                .map(|s| s.len() as u128),
            _ => None,
        }
    }
}

//! C-ABI runtime shims for `R3-01` persistent vectors (`PVec`) and shared
//! collection error/atom-merging helpers over [`zed_rt::RtContext`].
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both Cranelift JIT and the standalone `< 1 MB` `libzed_aot_rt.a` archive.

use zed_num::Int;
use zed_rt::{ObjTag, RtContext, RtError, Word, builtin_atom};

use crate::abi_map::AtomTable;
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
pub(crate) fn propagate_borrowed_atoms(
    ctx: &mut RtContext,
    at: &AtomTable,
    candidates: &[Word],
) -> Option<Word> {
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

/// Merges one or more borrowed failure-atom [`Word`]s into an owned canonical
/// failure value (singletons unwrap directly; `>= 2` distinct atoms wrap into
/// `#errs(PSet)` matching `zed_kernel::merge_failure_atoms`).
pub(crate) fn merge_failure_words(ctx: &mut RtContext, at: &AtomTable, atoms: &[Word]) -> Word {
    let mut flat: Vec<Word> = Vec::with_capacity(atoms.len());
    let mut work: Vec<Word> = atoms.to_vec();
    while let Some(a) = work.pop() {
        if let Ok((id, pay)) = ctx.heap.atom_payload_parts(a)
            && id == at.errs
            && let Ok(members) = ctx.heap.pset_to_vec(pay)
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

pub(crate) fn clamp_slice_words(
    ctx: &RtContext,
    start: Word,
    end: Word,
    len: usize,
) -> Option<(usize, usize)> {
    let s = word_to_int(ctx, start)?;
    let e = word_to_int(ctx, end)?;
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

pub(crate) fn ensure_pvec_owned(ctx: &mut RtContext, w: Word) -> Result<Word, RtError> {
    let hdr = ctx.heap.header(w)?;
    if hdr.tag == ObjTag::PVecRoot {
        return Ok(w);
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
    let arr = Word {
        tag: at,
        payload: ap,
    };
    let val = Word {
        tag: vt,
        payload: vp,
    };
    // SAFETY: Caller passes valid `ctx` and `atoms`.
    let (Some(c), tbl) = (unsafe { ctx_mut(ctx) }, unsafe { atoms_ref(atoms) }) else {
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

/// Persistent vector pop `(arr) -> (new_arr, last) | #empty`, consuming owned `arr`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for owned-move PVec pop")]
pub(crate) unsafe extern "C" fn zed_jit_pvec_pop_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    at: u64,
    ap: u64,
) -> Word {
    let arr = Word {
        tag: at,
        payload: ap,
    };
    // SAFETY: Caller passes valid `ctx` and `atoms`.
    let (Some(c), tbl) = (unsafe { ctx_mut(ctx) }, unsafe { atoms_ref(atoms) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if user_atom_id_of(c, arr).is_some() {
        return arr;
    }
    let pv = match ensure_pvec_owned(c, arr) {
        Ok(w) => w,
        Err(ref err) => {
            let _ = c.heap.dec_rc(arr);
            return rt_err_atom(tbl, err);
        }
    };
    if c.heap.pvec_len(pv).ok() == Some(0) {
        let _ = c.heap.dec_rc(pv);
        return Word::atom(tbl.empty);
    }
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
    let arr = Word {
        tag: at,
        payload: ap,
    };
    let idx_w = Word {
        tag: it,
        payload: ip,
    };
    let val = Word {
        tag: vt,
        payload: vp,
    };
    // SAFETY: Caller passes valid `ctx` and `atoms`.
    let (Some(c), tbl) = (unsafe { ctx_mut(ctx) }, unsafe { atoms_ref(atoms) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Some(merged) = propagate_borrowed_atoms(c, tbl, &[arr, idx_w]) {
        let _ = c.heap.dec_rc(arr);
        let _ = c.heap.dec_rc(val);
        return merged;
    }
    let pv = match ensure_pvec_owned(c, arr) {
        Ok(w) => w,
        Err(ref err) => {
            let _ = c.heap.dec_rc(arr);
            let _ = c.heap.dec_rc(val);
            return rt_err_atom(tbl, err);
        }
    };
    let Some(idx_int) = word_to_int(c, idx_w) else {
        let _ = c.heap.dec_rc(pv);
        let _ = c.heap.dec_rc(val);
        return Word::atom(tbl.type_mismatch);
    };
    let Some(idx) = idx_int.to_i64().and_then(|n| u64::try_from(n).ok()) else {
        let _ = c.heap.dec_rc(pv);
        let _ = c.heap.dec_rc(val);
        return Word::atom(tbl.out_of_bounds);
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
    let lhs = Word {
        tag: lt,
        payload: lp,
    };
    let rhs = Word {
        tag: rt,
        payload: rp,
    };
    // SAFETY: Caller passes valid `ctx` and `atoms`.
    let (Some(c), tbl) = (unsafe { ctx_mut(ctx) }, unsafe { atoms_ref(atoms) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Some(merged) = propagate_borrowed_atoms(c, tbl, &[lhs, rhs]) {
        let _ = c.heap.dec_rc(lhs);
        let _ = c.heap.dec_rc(rhs);
        return merged;
    }
    let mut acc = match ensure_pvec_owned(c, lhs) {
        Ok(w) => w,
        Err(ref err) => {
            let _ = c.heap.dec_rc(lhs);
            let _ = c.heap.dec_rc(rhs);
            return rt_err_atom(tbl, err);
        }
    };
    let rhs_pv = match ensure_pvec_owned(c, rhs) {
        Ok(w) => w,
        Err(ref err) => {
            let _ = c.heap.dec_rc(acc);
            let _ = c.heap.dec_rc(rhs);
            return rt_err_atom(tbl, err);
        }
    };
    if c.heap.pvec_len(rhs_pv).unwrap_or(0) == 0 {
        let _ = c.heap.dec_rc(rhs_pv);
        return acc;
    }
    if c.heap.pvec_len(acc).unwrap_or(0) == 0 {
        let _ = c.heap.dec_rc(acc);
        return rhs_pv;
    }
    let r_items = c.heap.pvec_to_vec(rhs_pv).unwrap_or_default();
    for item in r_items {
        match c.heap.pvec_push(acc, item) {
            Ok(next) => acc = next,
            Err(ref err) => {
                let _ = c.heap.dec_rc(acc);
                let _ = c.heap.dec_rc(rhs_pv);
                return rt_err_atom(tbl, err);
            }
        }
    }
    let _ = c.heap.dec_rc(rhs_pv);
    acc
}

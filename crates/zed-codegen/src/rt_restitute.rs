//! C-ABI runtime shims for §2.4.1 outcome-conditioned restitution (`ArraySet`,
//! `ArrayPop`) and §2.4.2 residual-shell field takes/refills (`Record` and `Tuple`).
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both Cranelift JIT and the standalone `< 1 MB` `libzed_aot_rt.a` archive.

use zed_rt::{ObjTag, RtContext, Word, builtin_atom};

use crate::abi_map::AtomTable;
use crate::rt_coll::{
    PreflightIdx, ensure_pvec_owned, or_rt_err, preflight_seq_set_index, propagate_borrowed_atoms,
    rt_err_atom, seq_len_checked,
};
use crate::rt_shims::{atoms_ref, ctx_mut, user_atom_id_of};

/// Performs `push` preserving or promoting to flat unboxed arrays (`FlatI64`/`FlatF64`).
#[expect(unsafe_code, reason = "dispatching flat/PVec push on owned Words")]
pub(crate) unsafe fn push_seq_owned(
    c: &mut RtContext,
    tbl: &AtomTable,
    arr: Word,
    val: Word,
) -> Word {
    // SAFETY: Caller passes owned live `arr` and `val` in `c.heap`.
    unsafe {
        let tag = match c.heap.header(arr) {
            Ok(h) => h.tag,
            Err(ref err) => {
                let _ = c.heap.dec_rc(arr);
                let _ = c.heap.dec_rc(val);
                return rt_err_atom(tbl, err);
            }
        };
        if matches!(tag, ObjTag::FlatI64 | ObjTag::FlatF64) {
            return match c.heap.flat_push(arr, val) {
                Ok(out) => {
                    let _ = c.heap.dec_rc(val);
                    out
                }
                Err(ref err) => {
                    let _ = c.heap.dec_rc(arr);
                    let _ = c.heap.dec_rc(val);
                    rt_err_atom(tbl, err)
                }
            };
        }
        if tag == ObjTag::Array
            && let Ok(Some(out)) = c.heap.array_push_owned_in_place(arr, val)
        {
            return out;
        }
        if matches!(tag, ObjTag::PVecRoot | ObjTag::Array) && seq_len_checked(c, arr) == Some(0) {
            match c.heap.flat_singleton(val) {
                Ok(Some(flat)) => {
                    let _ = c.heap.dec_rc(arr);
                    return flat;
                }
                Ok(None) => {}
                Err(ref err) => {
                    let _ = c.heap.dec_rc(arr);
                    return rt_err_atom(tbl, err);
                }
            }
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

/// Updates slot `idx` of a validated `FlatI64`/`FlatF64`/`PVec`/`Array`/`PamSeq`.
#[expect(unsafe_code, reason = "dispatching flat/PVec set on owned Words")]
pub(crate) unsafe fn set_seq_owned(
    c: &mut RtContext,
    tbl: &AtomTable,
    arr: Word,
    idx: u64,
    val: Word,
) -> Word {
    // SAFETY: Caller verified `idx < len(arr)` and owns `arr` and `val` in `c.heap`.
    unsafe {
        if c.heap.flat_kind(arr).is_some() {
            return match c.heap.flat_set(arr, idx, val) {
                Ok(out) => {
                    let _ = c.heap.dec_rc(val);
                    out
                }
                Err(ref err) => {
                    let _ = c.heap.dec_rc(arr);
                    let _ = c.heap.dec_rc(val);
                    rt_err_atom(tbl, err)
                }
            };
        }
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

/// Pops the last element of a validated non-empty `FlatI64`/`FlatF64`/`PVec`/`Array`/`PamSeq`.
#[expect(unsafe_code, reason = "dispatching flat/PVec pop on owned Word")]
pub(crate) unsafe fn pop_seq_owned(c: &mut RtContext, tbl: &AtomTable, arr: Word) -> Word {
    // SAFETY: Caller verified `len(arr) > 0` and owns `arr` in `c.heap`.
    unsafe {
        let popped = if c.heap.flat_kind(arr).is_some() {
            c.heap.flat_pop(arr)
        } else {
            match ensure_pvec_owned(c, arr) {
                Ok(pv) => match c.heap.pvec_pop(pv) {
                    Ok(pair) => Ok(pair),
                    Err(err) => {
                        let _ = c.heap.dec_rc(pv);
                        return rt_err_atom(tbl, &err);
                    }
                },
                Err(ref err) => {
                    let _ = c.heap.dec_rc(arr);
                    return rt_err_atom(tbl, err);
                }
            }
        };
        match popped {
            Ok((new_vec, last)) => {
                let res = c.heap.alloc_tuple(&[new_vec, last]);
                let _ = c.heap.dec_rc(new_vec);
                let _ = c.heap.dec_rc(last);
                or_rt_err(tbl, res)
            }
            Err(ref err) => {
                let _ = c.heap.dec_rc(arr);
                rt_err_atom(tbl, err)
            }
        }
    }
}

/// Restituting persistent vector update `(restitute_mask, arr, idx, val) -> arr | #outOfBounds`.
///
/// When returning `#outOfBounds`, leaves `arr` (bit 0) and/or `val` (bit 2)
/// untouched without `dec_rc` when the corresponding bit of `restitute_mask` is set.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT/AOT shim for §2.4.1 restituting PVec set"
)]
pub(crate) unsafe extern "C" fn zed_jit_pvec_set_restitute(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    restitute_mask: u64,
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
            let is_oob = user_atom_id_of(c, merged) == Some(tbl.out_of_bounds);
            if !is_oob || (restitute_mask & 1) == 0 {
                let _ = c.heap.dec_rc(arr);
            }
            if !is_oob || (restitute_mask & 4) == 0 {
                let _ = c.heap.dec_rc(val);
            }
            return merged;
        }
        let Some(len) = seq_len_checked(c, arr) else {
            let _ = c.heap.dec_rc(arr);
            let _ = c.heap.dec_rc(val);
            return Word::atom(tbl.type_mismatch);
        };
        let valid_idx = match preflight_seq_set_index(c, len, idx_w) {
            PreflightIdx::Valid(i) => i,
            PreflightIdx::TypeMismatch => {
                let _ = c.heap.dec_rc(arr);
                let _ = c.heap.dec_rc(val);
                return Word::atom(tbl.type_mismatch);
            }
            PreflightIdx::OutOfBounds => {
                if (restitute_mask & 1) == 0 {
                    let _ = c.heap.dec_rc(arr);
                }
                if (restitute_mask & 4) == 0 {
                    let _ = c.heap.dec_rc(val);
                }
                return Word::atom(tbl.out_of_bounds);
            }
        };
        set_seq_owned(c, tbl, arr, valid_idx, val)
    }
}

/// Restituting persistent vector pop `(restitute_mask, arr) -> (new_arr, last) | #empty`.
///
/// When returning `#empty`, leaves `arr` untouched without `dec_rc` if bit 0
/// of `restitute_mask` is set.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT/AOT shim for §2.4.1 restituting PVec pop"
)]
pub(crate) unsafe extern "C" fn zed_jit_pvec_pop_restitute(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    restitute_mask: u64,
    at: u64,
    ap: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live owned `arr`.
    unsafe {
        let arr = Word::from_raw_parts(at, ap);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(aid) = user_atom_id_of(c, arr) {
            if aid == tbl.empty && (restitute_mask & 1) != 0 {
                let _ = c.heap.inc_rc(arr);
            }
            return arr;
        }
        let Some(len) = seq_len_checked(c, arr) else {
            let _ = c.heap.dec_rc(arr);
            return Word::atom(tbl.type_mismatch);
        };
        if len == 0 {
            if (restitute_mask & 1) == 0 {
                let _ = c.heap.dec_rc(arr);
            }
            return Word::atom(tbl.empty);
        }
        pop_seq_owned(c, tbl, arr)
    }
}

/// Moves record field `field_id` out of dying record `rec` at `rc == 1` (writing
/// `Word::unit()` into the taken slot with zero allocations), falling back to
/// `inc_rc` when dynamically shared (`rc >= 2`) (§2.4.2 `DismantleTake`).
#[expect(
    unsafe_code,
    reason = "C-ABI JIT/AOT shim for §2.4.2 record field DismantleTake"
)]
pub(crate) unsafe extern "C" fn zed_jit_record_take_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    r_tag: u64,
    r_payload: u64,
    field_id: u32,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live `rec`.
    unsafe {
        let rec = Word::from_raw_parts(r_tag, r_payload);
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if user_atom_id_of(c, rec).is_some() {
            let _ = c.heap.inc_rc(rec);
            return rec;
        }
        let Ok(val) = c.heap.record_get(rec, field_id) else {
            return Word::atom(at.type_mismatch);
        };
        if c.heap.is_unique(rec) {
            if !val.is_scalar() {
                let _ = c.heap.inc_rc(val);
                let _ = c.heap.record_with_or_reuse(rec, field_id, Word::unit());
            }
            val
        } else {
            let _ = c.heap.inc_rc(val);
            val
        }
    }
}

/// Moves tuple element `idx` out of dying tuple `tup` at `rc == 1` (writing
/// `Word::unit()` into the taken slot with zero allocations), falling back to
/// `inc_rc` when dynamically shared (`rc >= 2`) (§2.4.2 `DismantleTake`).
#[expect(
    unsafe_code,
    reason = "C-ABI JIT/AOT shim for §2.4.2 tuple field DismantleTake"
)]
pub(crate) unsafe extern "C" fn zed_jit_tuple_take_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    t_tag: u64,
    t_payload: u64,
    idx: usize,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live `tup`.
    unsafe {
        let tup = Word::from_raw_parts(t_tag, t_payload);
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if user_atom_id_of(c, tup).is_some() {
            let _ = c.heap.inc_rc(tup);
            return tup;
        }
        let Ok(val) = c.heap.tuple_get(tup, idx) else {
            return Word::atom(at.out_of_bounds);
        };
        if c.heap.is_unique(tup) {
            if !val.is_scalar() {
                let _ = c.heap.inc_rc(val);
                let _ = c.heap.tuple_set_or_reuse(tup, idx, Word::unit());
            }
            val
        } else {
            let _ = c.heap.inc_rc(val);
            val
        }
    }
}

/// Restores restituted field `val` into vacant slot `field_id` of residual record
/// shell `rec` in-place when `rc == 1`, or drops the extra reference when shared
/// (`rc >= 2`) (§2.4.2 + §2.4.1 `ShellRefill`).
#[expect(
    unsafe_code,
    reason = "C-ABI JIT/AOT shim for §2.4.2+§2.4.1 record ShellRefill"
)]
pub(crate) unsafe extern "C" fn zed_jit_record_refill_owned(
    ctx: *mut RtContext,
    r_tag: u64,
    r_payload: u64,
    field_id: u32,
    v_tag: u64,
    v_payload: u64,
) {
    // SAFETY: Caller passes valid `ctx` and live `rec`/`val`.
    unsafe {
        let rec = Word::from_raw_parts(r_tag, r_payload);
        let val = Word::from_raw_parts(v_tag, v_payload);
        let Some(c) = ctx_mut(ctx) else {
            return;
        };
        if rec != val && c.heap.is_unique(rec) && c.heap.record_get(rec, field_id).is_ok() {
            let _ = c.heap.record_with_or_reuse(rec, field_id, val);
        }
        let _ = c.heap.dec_rc(val);
    }
}

/// Restores restituted element `val` into vacant slot `idx` of residual tuple
/// shell `tup` in-place when `rc == 1`, or drops the extra reference when shared
/// (`rc >= 2`) (§2.4.2 + §2.4.1 `ShellRefill`).
#[expect(
    unsafe_code,
    reason = "C-ABI JIT/AOT shim for §2.4.2+§2.4.1 tuple ShellRefill"
)]
pub(crate) unsafe extern "C" fn zed_jit_tuple_refill_owned(
    ctx: *mut RtContext,
    t_tag: u64,
    t_payload: u64,
    idx: usize,
    v_tag: u64,
    v_payload: u64,
) {
    // SAFETY: Caller passes valid `ctx` and live `tup`/`val`.
    unsafe {
        let tup = Word::from_raw_parts(t_tag, t_payload);
        let val = Word::from_raw_parts(v_tag, v_payload);
        let Some(c) = ctx_mut(ctx) else {
            return;
        };
        if tup != val && c.heap.is_unique(tup) {
            let _ = c.heap.tuple_set_or_reuse(tup, idx, val);
        }
        let _ = c.heap.dec_rc(val);
    }
}

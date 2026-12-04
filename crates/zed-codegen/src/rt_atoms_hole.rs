//! C-ABI runtime shim for single-pass Value-Hole TRMC write-once slot filling
//! (`PrimOp::WriteHoleSlot`, `design/05-01 §2.4.3(1)`).
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both Cranelift JIT and the standalone `< 1 MB` `libzed_aot_rt.a` archive.

use zed_rt::{ObjTag, PVecRootBody, RcHeader, RtContext, Word, builtin_atom};

use crate::abi_map::AtomTable;
use crate::rt_shims::{atoms_ref, ctx_mut};

enum HoleErr {
    TypeMismatch,
    OutOfBounds,
}

/// Write-once Value-Hole TRMC slot fill (`WriteHoleSlot(cell, idx, child) -> ()`):
/// borrows non-atomic `cell` (`Tuple`/`Array`/`PVecRoot`/`AtomPayload`) whose
/// target slot currently holds `Word::unit()`, transferring one owned reference
/// of `child`.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT/AOT shim for write-once Value-Hole TRMC slot fill"
)]
pub(crate) unsafe extern "C" fn zed_jit_write_hole_slot_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    h_tag: u64,
    h_payload: u64,
    i_tag: u64,
    i_payload: u64,
    v_tag: u64,
    v_payload: u64,
) -> Word {
    // SAFETY: Caller provides valid `ctx`, `atoms`, live borrowed `cell`, index word, and owned `child`.
    unsafe {
        let cell = Word::from_raw_parts(h_tag, h_payload);
        let idx_w = Word::from_raw_parts(i_tag, i_payload);
        let child = Word::from_raw_parts(v_tag, v_payload);
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        match write_hole_slot_inner(c, cell, idx_w, child) {
            Ok(()) => Word::unit(),
            Err(HoleErr::TypeMismatch) => {
                let _ = c.heap.dec_rc(child);
                Word::atom(at.type_mismatch)
            }
            Err(HoleErr::OutOfBounds) => {
                let _ = c.heap.dec_rc(child);
                Word::atom(at.out_of_bounds)
            }
        }
    }
}

#[expect(
    unsafe_code,
    reason = "validated write-once pointer store into a live non-atomic RtHeap hole slot"
)]
unsafe fn write_hole_slot_inner(
    c: &mut RtContext,
    cell: Word,
    idx_w: Word,
    child: Word,
) -> Result<(), HoleErr> {
    let Some(raw_idx) = idx_w.as_int() else {
        return Err(HoleErr::TypeMismatch);
    };
    let Ok(idx) = usize::try_from(raw_idx) else {
        return Err(HoleErr::OutOfBounds);
    };
    // SAFETY: Checking live `RcHeader` proves `cell` is a valid heap allocation in `c.heap`.
    let Ok(hdr) = (unsafe { c.heap.header(cell) }) else {
        return Err(HoleErr::TypeMismatch);
    };
    // SAFETY: `cell` was validated live above.
    if unsafe { c.heap.is_atomic_rc(cell) } != Ok(false) {
        return Err(HoleErr::TypeMismatch);
    }
    let (target_word, target_slot) = match hdr.tag {
        ObjTag::Tuple | ObjTag::Array => {
            if idx >= hdr.len as usize {
                return Err(HoleErr::OutOfBounds);
            }
            (cell, idx)
        }
        ObjTag::AtomPayload => {
            if idx != 0 || hdr.cap < 1 {
                return Err(HoleErr::OutOfBounds);
            }
            (cell, 0)
        }
        ObjTag::PVecRoot => {
            // SAFETY: `cell` is a live `ObjTag::PVecRoot` containing `PVecRootBody` at offset 24.
            unsafe { resolve_pvec_hole_slot(c, cell, idx)? }
        }
        _ => return Err(HoleErr::TypeMismatch),
    };
    // SAFETY: `target_word.payload_bits()` points to a live non-atomic `RcHeader` followed by
    // aligned `Word` slots (`size_of::<RcHeader>() == 24`, `size_of::<Word>() == 16`), with
    // `target_slot` bounds-checked above. Write-once requires `*slot_ptr == Word::unit()`.
    unsafe {
        let base = target_word.payload_bits() as *mut u8;
        let slot_ptr = base
            .add(std::mem::size_of::<RcHeader>())
            .cast::<Word>()
            .add(target_slot);
        if *slot_ptr != Word::unit() {
            return Err(HoleErr::TypeMismatch);
        }
        *slot_ptr = child;
    }
    Ok(())
}

#[expect(
    unsafe_code,
    reason = "reading validated PVecRootBody and radix-32 PVecNode leaf pointers for write-once hole fill"
)]
unsafe fn resolve_pvec_hole_slot(
    c: &RtContext,
    root_word: Word,
    idx: usize,
) -> Result<(Word, usize), HoleErr> {
    // SAFETY: Caller verified `root_word` is a live non-atomic `ObjTag::PVecRoot`.
    let body = unsafe {
        *(root_word.payload_bits() as *const u8)
            .add(std::mem::size_of::<RcHeader>())
            .cast::<PVecRootBody>()
    };
    let idx_u64 = idx as u64;
    if body.pad != 0 {
        return Err(HoleErr::TypeMismatch);
    }
    if idx_u64 >= body.len {
        return Err(HoleErr::OutOfBounds);
    }
    let tail_off = if body.len <= 32 {
        0
    } else {
        ((body.len - 1) >> 5) << 5
    };
    let (leaf, leaf_slot) = if idx_u64 >= tail_off {
        (body.tail, (idx_u64 - tail_off) as usize)
    } else {
        let mut cur = body.root;
        let mut shift = body.shift;
        while shift > 0 {
            let branch = ((idx_u64 >> shift) & 31) as usize;
            // SAFETY: Validating live unique non-atomic `PVecNode` before child pointer load.
            unsafe { check_unique_pvec_node(c, cur, branch)? };
            // SAFETY: `branch < nh.len` within live `ObjTag::PVecNode` word array at offset 24.
            cur = unsafe {
                *(cur.payload_bits() as *const u8)
                    .add(std::mem::size_of::<RcHeader>())
                    .cast::<Word>()
                    .add(branch)
            };
            shift -= 5;
        }
        (cur, (idx_u64 & 31) as usize)
    };
    // SAFETY: Validating live unique non-atomic `PVecNode` leaf before returning for mutation.
    unsafe { check_unique_pvec_node(c, leaf, leaf_slot)? };
    Ok((leaf, leaf_slot))
}

#[expect(
    unsafe_code,
    reason = "validating live unique non-atomic PVecNode header and bounds before hole fill"
)]
unsafe fn check_unique_pvec_node(c: &RtContext, node: Word, slot: usize) -> Result<(), HoleErr> {
    // SAFETY: `c.heap.header` validates `node` is a live heap object before inspecting metadata.
    let Ok(hdr) = (unsafe { c.heap.header(node) }) else {
        return Err(HoleErr::TypeMismatch);
    };
    // SAFETY: `node` passed `c.heap.header` above as a live heap object.
    let is_atomic = unsafe { c.heap.is_atomic_rc(node) };
    if hdr.tag != ObjTag::PVecNode || hdr.refcount != 1 || is_atomic != Ok(false) {
        return Err(HoleErr::TypeMismatch);
    }
    if slot >= hdr.len as usize {
        return Err(HoleErr::OutOfBounds);
    }
    Ok(())
}

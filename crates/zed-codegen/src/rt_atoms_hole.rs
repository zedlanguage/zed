//! C-ABI runtime shim for single-pass Value-Hole TRMC write-once slot filling
//! (`PrimOp::WriteHoleSlot`, `design/05-01 §2.4.3(1)`).
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both Cranelift JIT and the standalone `< 1 MB` `libzed_aot_rt.a` archive.

use zed_num::Int;
use zed_rt::{ObjTag, PVecRootBody, RcHeader, RtContext, Word, builtin_atom, tag};

use crate::abi_map::AtomTable;
use crate::rt_arith::int_to_word_with_atom;
use crate::rt_shims::{atoms_ref, ctx_mut, user_atom_id_of};

enum HoleErr {
    TypeMismatch,
    OutOfBounds,
}

/// Write-once Value-Hole TRMC slot fill (`WriteHoleSlot(cell, idx, child) -> ()`):
/// borrows non-atomic `cell` (`Tuple`/`Array`/`PVecRoot`/`AtomPayload`) whose
/// target slot currently holds `Word::unit()`, transferring one owned reference
/// of `child`. Rejects self-referential writes (`cell == child` or `leaf == child`)
/// with `#typeMismatch` to preserve acyclic RC deallocation.
///
/// # Safety
/// The JIT/AOT C-ABI caller must supply a valid exclusively-borrowed `ctx: *mut RtContext`,
/// an aligned `atoms: *const AtomTable` (or null), a live borrowed `cell` word belonging to
/// `ctx.heap`, a valid index word, and one owned live `child` word belonging to `ctx.heap`.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT/AOT unsafe extern fn entry point for write-once Value-Hole TRMC slot fill"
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
    // SAFETY: Per the C-ABI caller contract above, `(h_tag, h_payload)`, `(i_tag, i_payload)`,
    // and `(v_tag, v_payload)` encode valid `Word` values from Cranelift SSA registers.
    let (cell, idx_w, child) = unsafe {
        (
            Word::from_raw_parts(h_tag, h_payload),
            Word::from_raw_parts(i_tag, i_payload),
            Word::from_raw_parts(v_tag, v_payload),
        )
    };
    // SAFETY: Per the C-ABI caller contract above, `ctx` is an exclusively-borrowed live
    // `RtContext` (or null, handled fail-closed) and `atoms` is a valid aligned `AtomTable` (or null).
    let (Some(c), at) = (unsafe { ctx_mut(ctx) }, unsafe { atoms_ref(atoms) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match write_hole_slot_inner(c, cell, idx_w, child) {
        Ok(()) => Word::unit(),
        Err(HoleErr::TypeMismatch) => {
            // SAFETY: Per the C-ABI caller contract above, `child` carries one owned reference in `c.heap`.
            let _ = unsafe { c.heap.dec_rc(child) };
            Word::atom(at.type_mismatch)
        }
        Err(HoleErr::OutOfBounds) => {
            // SAFETY: Per the C-ABI caller contract above, `child` carries one owned reference in `c.heap`.
            let _ = unsafe { c.heap.dec_rc(child) };
            Word::atom(at.out_of_bounds)
        }
    }
}

fn write_hole_slot_inner(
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
    #[expect(
        unsafe_code,
        reason = "inspecting live RcHeader metadata on borrowed RtHeap Word"
    )]
    // SAFETY: `zed_jit_write_hole_slot_owned`'s C-ABI caller guarantees any heap-pointer `cell`
    // belongs to `c.heap`; `c.heap.header` validates non-null heap tag before reading metadata.
    let Ok(hdr) = (unsafe { c.heap.header(cell) }) else {
        return Err(HoleErr::TypeMismatch);
    };
    #[expect(
        unsafe_code,
        reason = "checking atomic-RC flag on validated live RtHeap Word"
    )]
    // SAFETY: `cell` passed `c.heap.header` above as a live heap object in `c.heap`.
    let is_atomic = unsafe { c.heap.is_atomic_rc(cell) };
    if is_atomic != Ok(false) {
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
        ObjTag::PVecRoot => resolve_pvec_hole_slot(c, cell, idx)?,
        _ => return Err(HoleErr::TypeMismatch),
    };
    if child.is_heap_ptr()
        && (cell.payload_bits() == child.payload_bits()
            || target_word.payload_bits() == child.payload_bits())
    {
        return Err(HoleErr::TypeMismatch);
    }
    #[expect(
        unsafe_code,
        reason = "write-once Word store into bounds-checked live non-atomic RtHeap hole slot"
    )]
    // SAFETY: `target_word.payload_bits()` points to a live non-atomic `RcHeader` followed by
    // aligned `Word` slots (`size_of::<RcHeader>() == 24`, `size_of::<Word>() == 16`), with
    // `target_slot` bounds-checked above. Write-once requires `*slot_ptr == Word::unit()`, and
    // the C-ABI caller transfers one owned reference of `child` with self-cycles rejected above.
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

fn resolve_pvec_hole_slot(
    c: &RtContext,
    root_word: Word,
    idx: usize,
) -> Result<(Word, usize), HoleErr> {
    #[expect(
        unsafe_code,
        reason = "reading validated PVecRootBody following live RcHeader"
    )]
    // SAFETY: `write_hole_slot_inner` verified `root_word` is a live non-atomic `ObjTag::PVecRoot`
    // in `c.heap`, whose payload at byte offset `size_of::<RcHeader>()` is an initialized `PVecRootBody`.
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
            check_unique_pvec_node(c, cur, branch)?;
            #[expect(
                unsafe_code,
                reason = "loading bounds-checked child Word from validated unique PVecNode"
            )]
            // SAFETY: `check_unique_pvec_node` validated `cur` is a live unique non-atomic
            // `ObjTag::PVecNode` in `c.heap` with `branch < hdr.len` initialized `Word`s at offset 24.
            let next = unsafe {
                *(cur.payload_bits() as *const u8)
                    .add(std::mem::size_of::<RcHeader>())
                    .cast::<Word>()
                    .add(branch)
            };
            cur = next;
            shift -= 5;
        }
        (cur, (idx_u64 & 31) as usize)
    };
    check_unique_pvec_node(c, leaf, leaf_slot)?;
    Ok((leaf, leaf_slot))
}

fn check_unique_pvec_node(c: &RtContext, node: Word, slot: usize) -> Result<(), HoleErr> {
    #[expect(
        unsafe_code,
        reason = "reading RcHeader metadata of PVecNode owned by validated PVecRoot"
    )]
    // SAFETY: `node` was loaded from a live `ObjTag::PVecRoot`/`PVecNode` in `c.heap`;
    // `c.heap.header` validates its heap tag before reading metadata.
    let Ok(hdr) = (unsafe { c.heap.header(node) }) else {
        return Err(HoleErr::TypeMismatch);
    };
    #[expect(
        unsafe_code,
        reason = "checking atomic-RC flag on validated live PVecNode"
    )]
    // SAFETY: `node` passed `c.heap.header` above as a live heap object in `c.heap`.
    let is_atomic = unsafe { c.heap.is_atomic_rc(node) };
    if hdr.tag != ObjTag::PVecNode
        || hdr.refcount.load(std::sync::atomic::Ordering::Relaxed) != 1
        || is_atomic != Ok(false)
    {
        return Err(HoleErr::TypeMismatch);
    }
    if slot >= hdr.len as usize {
        return Err(HoleErr::OutOfBounds);
    }
    Ok(())
}

/// Translates `zed_rt::builtin_atom::*` IDs returned by `zed_rt_port_*` into `atoms`.
#[expect(unsafe_code, reason = "C-ABI port builtin-atom translator")]
pub(crate) unsafe extern "C" fn zed_jit_translate_port_word(
    atoms: *const AtomTable,
    w_tag: u64,
    w_payload: u64,
) -> Word {
    if w_tag != tag::ATOM {
        // SAFETY: Forwarding non-atom C-ABI Word returned by `zed_rt_port_*`.
        return unsafe { Word::from_raw_parts(w_tag, w_payload) };
    }
    // SAFETY: Caller passes a valid aligned `*const AtomTable` (or null -> DEFAULT_ATOMS).
    let at = unsafe { atoms_ref(atoms) };
    let mapped = match w_payload as u32 {
        builtin_atom::DIV_BY_ZERO => at.div_by_zero,
        builtin_atom::INT_OVERFLOW => at.int_overflow,
        builtin_atom::OUT_OF_BOUNDS => at.out_of_bounds,
        builtin_atom::NOT_FOUND => at.not_found,
        builtin_atom::STACK_OVERFLOW => at.stack_overflow,
        builtin_atom::TYPE_MISMATCH => at.type_mismatch,
        builtin_atom::ALLOC_FAILED => at.alloc_failed,
        builtin_atom::INVALID_UTF8 => at.invalid_utf8,
        builtin_atom::ARITY_MISMATCH => at.arity_mismatch,
        builtin_atom::TIMEOUT => at.timeout,
        builtin_atom::PERMISSION_DENIED => at.permission_denied,
        builtin_atom::IO_ERROR | builtin_atom::IO_NOT_A_FILE..=builtin_atom::IO_OTHER => {
            at.io_error
        }
        builtin_atom::REPLAY_MISMATCH => at.replay_mismatch,
        builtin_atom::INVALID_LIMIT => at.invalid_limit,
        builtin_atom::OK => at.ok,
        builtin_atom::FULL => at.full,
        builtin_atom::BREAKER_OPEN => at.breaker_open,
        builtin_atom::CONTRACT_MISMATCH => at.contract_mismatch,
        builtin_atom::COLLISION => at.collision,
        builtin_atom::NOT_FINITE => at.not_finite,
        builtin_atom::EMPTY => at.empty,
        builtin_atom::RATE_LIMITED => at.rate_limited,
        builtin_atom::PMU_UNAVAILABLE => at.pmu_unavailable,
        builtin_atom::PMU_MULTIPLEXED => at.pmu_multiplexed,
        other => other,
    };
    Word::atom(mapped)
}

/// Returns the cardinality/length of any finite collection, string, bytes, or range.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT shim for polymorphic collection/string length"
)]
pub(crate) unsafe extern "C" fn zed_jit_len(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    w_tag: u64,
    w_payload: u64,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx`, `atoms`, and live `word` in `ctx.heap`.
    unsafe {
        let word = Word::from_raw_parts(w_tag, w_payload);
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if word.is_small_bytes() {
            return Word::int(word.small_len() as i64);
        }
        if word.is_small_str() {
            return Word::int(c.heap.rope_char_len(word).unwrap_or(0) as i64);
        }
        if !word.is_heap_ptr() {
            return match word.as_atom() {
                Some(id) if id != zed_rt::abi::PAR_BOOL_CANCELLED_ATOM => word,
                _ => Word::atom(at.type_mismatch),
            };
        }
        let Ok(hdr) = c.heap.header(word) else {
            return Word::atom(at.type_mismatch);
        };
        if hdr.tag == ObjTag::AtomPayload && user_atom_id_of(c, word).is_some() {
            let _ = c.heap.inc_rc(word);
            return word;
        }
        match crate::rt_coll::word_len_u128(c, hdr.tag, hdr.len, word) {
            Some(n) if n <= i64::MAX as u128 => Word::int(n as i64),
            Some(n) => int_to_word_with_atom(c, &Int::from(n), at.alloc_failed),
            None => Word::atom(at.type_mismatch),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn call_write(
        ctx: &mut RtContext,
        atoms: &AtomTable,
        cell: Word,
        idx: Word,
        child: Word,
    ) -> Word {
        #[expect(
            unsafe_code,
            reason = "unit testing C-ABI write_hole_slot shim on local RtContext"
        )]
        // SAFETY: `ctx` and `atoms` are valid aligned stack refs; `cell`, `idx`, `child` belong to `ctx.heap`.
        unsafe {
            zed_jit_write_hole_slot_owned(
                ctx,
                atoms,
                cell.tag(),
                cell.payload_bits(),
                idx.tag(),
                idx.payload_bits(),
                child.tag(),
                child.payload_bits(),
            )
        }
    }

    fn dec_test_word(ctx: &mut RtContext, w: Word) {
        #[expect(
            unsafe_code,
            reason = "releasing test-owned Word allocated in local ctx.heap"
        )]
        // SAFETY: `w` is an owned live `Word` allocated in `ctx.heap`.
        let _ = unsafe { ctx.heap.dec_rc(w) };
    }

    fn alloc_test_cell(ctx: &mut RtContext, is_pvec: bool, elems: &[Word]) -> Option<Word> {
        #[expect(
            unsafe_code,
            reason = "allocating local test cell in ctx.heap with immediate scalar words"
        )]
        // SAFETY: `elems` contains only immediate scalar words (`Unit`/`Int`) valid in `ctx.heap`.
        unsafe {
            if is_pvec {
                ctx.heap.alloc_pvec(elems).ok()
            } else {
                ctx.heap.alloc_tuple(elems).ok()
            }
        }
    }

    #[test]
    fn write_hole_slot_self_cycle_genuine_unit_hole() -> Result<(), &'static str> {
        let mut interner = zed_intern::Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let mut ctx = RtContext::default();
        let pair = [Word::unit(), Word::int(42)];
        // Genuine Unit-hole self-cycle on Tuple and PVecRoot:
        // removing `rt_atoms_hole.rs:116-121` turns self-cycle into `Unit` + 1 leaked object!
        for is_pvec in [false, true] {
            let cell = alloc_test_cell(&mut ctx, is_pvec, &pair).ok_or("alloc cell")?;
            let oc = alloc_test_cell(&mut ctx, is_pvec, &pair).ok_or("alloc ok cell")?;
            let r_ok = call_write(&mut ctx, &atoms, oc, Word::int(0), Word::int(99));
            assert!(r_ok.is_unit());
            let r_twice = call_write(&mut ctx, &atoms, oc, Word::int(0), Word::int(7));
            assert_eq!(r_twice.as_atom(), Some(atoms.type_mismatch));
            dec_test_word(&mut ctx, oc);
            #[expect(
                unsafe_code,
                reason = "inc_rc on live local test cell for owned child arg"
            )]
            // SAFETY: `cell` is a live `Word` allocated in `ctx.heap`.
            let _ = unsafe { ctx.heap.inc_rc(cell) };
            let r_self = call_write(&mut ctx, &atoms, cell, Word::int(0), cell);
            assert_eq!(r_self.as_atom(), Some(atoms.type_mismatch));
            dec_test_word(&mut ctx, cell);
            assert_eq!(ctx.heap.live_objects(), 0);
        }
        Ok(())
    }

    #[test]
    fn write_hole_slot_pvec_radix32_shared_and_guards() -> Result<(), &'static str> {
        let mut interner = zed_intern::Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let mut ctx = RtContext::default();
        #[expect(unsafe_code, reason = "unit testing null ctx fail-closed guard")]
        // SAFETY: passing null pointers exercises the null-context fail-closed path.
        let null_r = unsafe {
            zed_jit_write_hole_slot_owned(std::ptr::null_mut(), std::ptr::null(), 0, 0, 0, 0, 0, 0)
        };
        assert_eq!(null_r.as_atom(), Some(builtin_atom::TYPE_MISMATCH));
        assert_eq!(
            call_write(&mut ctx, &atoms, Word::int(1), Word::int(0), Word::int(1)).as_atom(),
            Some(atoms.type_mismatch)
        );
        let t = alloc_test_cell(&mut ctx, false, &[Word::unit()]).ok_or("alloc tuple")?;
        assert_eq!(
            call_write(&mut ctx, &atoms, t, Word::unit(), Word::int(1)).as_atom(),
            Some(atoms.type_mismatch)
        );
        assert_eq!(
            call_write(&mut ctx, &atoms, t, Word::int(-1), Word::int(1)).as_atom(),
            Some(atoms.out_of_bounds)
        );
        assert_eq!(
            call_write(&mut ctx, &atoms, t, Word::int(5), Word::int(1)).as_atom(),
            Some(atoms.out_of_bounds)
        );
        #[expect(unsafe_code, reason = "promoting local tuple to atomic RC")]
        // SAFETY: `t` is a live heap `Word` allocated in `ctx.heap`.
        let _ = unsafe { ctx.heap.promote_rc_atomic(t) };
        assert_eq!(
            call_write(&mut ctx, &atoms, t, Word::int(0), Word::int(1)).as_atom(),
            Some(atoms.type_mismatch)
        );
        dec_test_word(&mut ctx, t);

        let s = ctx
            .heap
            .alloc_rope_str("not_box")
            .map_err(|_| "alloc str")?;
        assert_eq!(
            call_write(&mut ctx, &atoms, s, Word::int(0), Word::int(1)).as_atom(),
            Some(atoms.type_mismatch)
        );
        dec_test_word(&mut ctx, s);

        #[expect(unsafe_code, reason = "allocating AtomPayload with Unit hole")]
        // SAFETY: `Word::unit()` is an immediate scalar word valid in `ctx.heap`.
        let ap = unsafe { ctx.heap.alloc_atom_payload(7, Word::unit()) }.map_err(|_| "alloc ap")?;
        assert_eq!(
            call_write(&mut ctx, &atoms, ap, Word::int(1), Word::int(1)).as_atom(),
            Some(atoms.out_of_bounds)
        );
        assert!(call_write(&mut ctx, &atoms, ap, Word::int(0), Word::int(5)).is_unit());
        dec_test_word(&mut ctx, ap);
        assert_eq!(ctx.heap.live_objects(), 0);
        Ok(())
    }

    #[test]
    fn write_hole_slot_pvec_radix32_and_shared_reject() -> Result<(), &'static str> {
        let mut interner = zed_intern::Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let mut ctx = RtContext::default();
        // Deep 70-element radix-32 PVecRoot (`shift == 5`): internal node, tail, OOB, and shared node.
        let pv = alloc_test_cell(&mut ctx, true, &vec![Word::unit(); 70]).ok_or("alloc pvec")?;
        assert_eq!(
            call_write(&mut ctx, &atoms, pv, Word::int(99), Word::int(1)).as_atom(),
            Some(atoms.out_of_bounds)
        );
        assert!(call_write(&mut ctx, &atoms, pv, Word::int(5), Word::int(555)).is_unit());
        assert!(call_write(&mut ctx, &atoms, pv, Word::int(68), Word::int(688)).is_unit());
        #[expect(unsafe_code, reason = "reading pvec slots & pushing shared root")]
        // SAFETY: `pv` is a live PVecRoot in `ctx.heap` and `0` is an immediate Int.
        let shared = unsafe {
            assert_eq!(ctx.heap.pvec_get(pv, 5).ok(), Some(Word::int(555)));
            assert_eq!(ctx.heap.pvec_get(pv, 68).ok(), Some(Word::int(688)));
            let _ = ctx.heap.inc_rc(pv);
            ctx.heap
                .pvec_push(pv, Word::int(0))
                .map_err(|_| "pvec push")?
        };
        assert_eq!(
            call_write(&mut ctx, &atoms, pv, Word::int(6), Word::int(123)).as_atom(),
            Some(atoms.type_mismatch)
        );
        dec_test_word(&mut ctx, shared);
        dec_test_word(&mut ctx, pv);
        assert_eq!(ctx.heap.live_objects(), 0);
        Ok(())
    }
}

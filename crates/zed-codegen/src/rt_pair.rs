//! Pure C-ABI runtime shims for compact 24-byte `zed_rt::NichedPairNode` trees and
//! 56-byte slab-backed 2-tuples (`Wave O3-A` / `P0-5`). Zero Cranelift dependencies so
//! `libzed_aot_rt.a` embeds this module directly.

use zed_rt::{RtContext, Word};

use crate::abi_map::AtomTable;
use crate::rt_shims::{atoms_ref, ctx_mut, or_atom};

/// Allocates a slab-backed 2-element `ObjTag::Tuple` taking ownership of `(w0, w1)` directly.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT shim for owned-move 2-tuple slab allocation"
)]
pub(crate) unsafe extern "C" fn zed_jit_tuple_pair_new_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    t0: u64,
    p0: u64,
    t1: u64,
    p1: u64,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx`, `atoms`, and owned words `(w0, w1)` in `ctx.heap`.
    unsafe {
        let at = atoms_ref(atoms);
        let w0 = Word::from_raw_parts(t0, p0);
        let w1 = Word::from_raw_parts(t1, p1);
        let Some(c) = ctx_mut(ctx) else {
            return Word::atom(at.type_mismatch);
        };
        match c.heap.alloc_tuple_pair_owned(w0, w1) {
            Ok(w) => w,
            Err(_) => {
                let _ = c.heap.dec_rc(w0);
                let _ = c.heap.dec_rc(w1);
                Word::atom(at.alloc_failed)
            }
        }
    }
}

/// Allocates a compact 24-byte `NichedPairNode` taking ownership of `(left, right)`.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT shim for 24-byte NichedPairNode slab allocation"
)]
pub(crate) unsafe extern "C" fn zed_jit_niched_pair_alloc(
    ctx: *mut RtContext,
    left: u64,
    right: u64,
) -> u64 {
    // SAFETY: JIT caller provides a valid `ctx` and owned `(left, right)` that are each either
    // a sentinel (`0` or `(v & 7) == 1`) or a live `NichedPairNode` allocated on `ctx.heap`,
    // satisfying `RtHeap::dec_rc_niched_pair` on the OOM rollback path.
    unsafe {
        let Some(c) = ctx_mut(ctx) else {
            return 0;
        };
        match c.heap.alloc_niched_pair(left, right) {
            Ok(raw) => raw,
            Err(_) => {
                let _ = c.heap.dec_rc_niched_pair(left);
                let _ = c.heap.dec_rc_niched_pair(right);
                0
            }
        }
    }
}

/// Reuses a unique 24-byte `NichedPairNode` in place when `rc == 1`, else allocates from slab.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT shim for 24-byte NichedPairNode Perceus reuse"
)]
pub(crate) unsafe extern "C" fn zed_jit_niched_pair_reuse(
    ctx: *mut RtContext,
    old: u64,
    left: u64,
    right: u64,
) -> u64 {
    // SAFETY: JIT caller provides a valid `ctx` and owned `old`, `left`, `right` that are each
    // either a sentinel (`0` or `(v & 7) == 1`) or a live `NichedPairNode` allocated on
    // `ctx.heap`, satisfying `reuse_niched_pair` and error-path `dec_rc_niched_pair`.
    unsafe {
        let Some(c) = ctx_mut(ctx) else {
            return 0;
        };
        match c.heap.reuse_niched_pair(old, left, right) {
            Ok(raw) => raw,
            Err(_) => {
                let _ = c.heap.dec_rc_niched_pair(old);
                let _ = c.heap.dec_rc_niched_pair(left);
                let _ = c.heap.dec_rc_niched_pair(right);
                0
            }
        }
    }
}

/// Iteratively drops a 24-byte `NichedPairNode` tree, skipping `0` / low-bit sentinels.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT shim for 24-byte NichedPairNode teardown"
)]
pub(crate) unsafe extern "C" fn zed_jit_niched_pair_drop(ctx: *mut RtContext, raw: u64) {
    // SAFETY: JIT caller provides a valid `ctx` and an owned `raw` that is either a sentinel
    // (`0` or `(raw & 7) == 1`) or a live `NichedPairNode` tree allocated on `ctx.heap`.
    unsafe {
        if let Some(c) = ctx_mut(ctx) {
            let _ = c.heap.dec_rc_niched_pair(raw);
        }
    }
}

/// Materializes a 24-byte `NichedPairNode` tree into a canonical `Word` at an external boundary.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT shim for NichedPairNode -> Word boundary materialization"
)]
pub(crate) unsafe extern "C" fn zed_jit_niched_pair_to_word(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    raw: u64,
    sentinel_atom_id: u32,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx`, `atoms`, and a live `raw` sentinel or
    // `NichedPairNode` tree allocated on `ctx.heap`, satisfying `niched_pair_to_word`.
    unsafe {
        let at = atoms_ref(atoms);
        let Some(c) = ctx_mut(ctx) else {
            return Word::atom(at.type_mismatch);
        };
        or_atom(
            c.heap.niched_pair_to_word(raw, sentinel_atom_id),
            at.alloc_failed,
        )
    }
}

/// Converts a canonical `Word` tree into a 24-byte `NichedPairNode` tree at an ABI boundary.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT shim for Word -> NichedPairNode boundary unboxing"
)]
pub(crate) unsafe extern "C" fn zed_jit_word_to_niched_pair(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    w_tag: u64,
    w_payload: u64,
    sentinel_atom_id: u32,
) -> u64 {
    // SAFETY: JIT caller provides valid `ctx`, `atoms`, and a live `Word` tree whose heap
    // pointers belong to `ctx.heap`, satisfying `word_to_niched_pair`.
    unsafe {
        let _ = atoms_ref(atoms);
        let Some(c) = ctx_mut(ctx) else {
            return 0;
        };
        let word = Word::from_raw_parts(w_tag, w_payload);
        c.heap
            .word_to_niched_pair(word, sentinel_atom_id)
            .unwrap_or(0)
    }
}

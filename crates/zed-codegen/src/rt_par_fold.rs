//! Arbitrary-precision `BigInt` parallel canonical-tree fallback shim for
//! `PrimOp::ParFold` (`R3-04`), bundled into both JIT and standalone AOT
//! `libzed_aot_rt.a` (zero compiler/kernel dependencies).

use zed_num::Int;
use zed_rt::{
    HeartbeatConfig, HeartbeatScheduler, ObjTag, RtContext, Word, builtin_atom,
    par_fold_canonical_tree, par_fold_op, resolve_par_fold_workers,
};

use crate::abi_map::AtomTable;
use crate::rt_arith::{int_to_word_with_atom, word_to_int};
use crate::rt_join_seq::extract_seq_words_res;
use crate::rt_shims::{atoms_ref, ctx_mut};

/// Slow-path arbitrary-precision integer parallel canonical-tree reduction
/// invoked only when `zed_rt_par_fold_seq_canonical` signals `INT_OVERFLOW`
/// (either a collection element is already a `BigInt`, or `i64`/`i128` overflowed).
///
/// # Safety
/// `ctx` must be a valid mutable pointer to an initialized [`RtContext`],
/// `atoms` must point to a valid [`AtomTable`], and `(coll_tag, coll_payload)`
/// must encode a borrowed live [`Word`] in `ctx.heap`.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT/AOT BigInt fallback shim for PrimOp::ParFold"
)]
pub(crate) unsafe extern "C" fn zed_jit_par_fold_bigint_fallback(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    coll_tag: u64,
    coll_payload: u64,
    op: u8,
    empty_returns_atom: u8,
) -> Word {
    // SAFETY: Caller upholds C-ABI pointer and live-word invariants.
    unsafe {
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        let coll = Word::from_raw_parts(coll_tag, coll_payload);
        if is_fast_empty_coll(c, coll) {
            return empty_bigint_word(at, op, empty_returns_atom != 0);
        }
        let Ok(words) = extract_seq_words_res(c, coll) else {
            return Word::atom(at.type_mismatch);
        };
        if words.is_empty() {
            return empty_bigint_word(at, op, empty_returns_atom != 0);
        }
        let mut ints = Vec::with_capacity(words.len());
        for w in words {
            let Some(n) = word_to_int(c, w) else {
                return Word::atom(at.type_mismatch);
            };
            ints.push(n);
        }
        let workers = resolve_par_fold_workers(c.par_fold_workers(), 0, ints.len());
        let Ok(sched) = HeartbeatScheduler::new(HeartbeatConfig::deterministic(workers, 1)) else {
            return Word::atom(at.alloc_failed);
        };
        let Some(res) = reduce_bigints(&sched, &ints, op) else {
            return Word::atom(at.type_mismatch);
        };
        int_to_word_with_atom(c, &res, at.alloc_failed)
    }
}

#[expect(
    unsafe_code,
    reason = "zero-allocation empty check on borrowed collection Word"
)]
unsafe fn is_fast_empty_coll(c: &RtContext, coll: Word) -> bool {
    // SAFETY: Caller guarantees `coll` is a live Word in `c.heap`.
    unsafe {
        match c.heap.header(coll).map(|h| h.tag) {
            Ok(ObjTag::Array) => c.heap.array_items(coll).is_ok_and(<[Word]>::is_empty),
            Ok(ObjTag::PamSeq) => c.heap.pam_seq_len(coll) == Ok(0),
            Ok(ObjTag::Range) => c.heap.range_len(coll) == Ok(Some(0)),
            _ => false,
        }
    }
}

fn empty_bigint_word(at: &AtomTable, op: u8, empty_returns_atom: bool) -> Word {
    if empty_returns_atom {
        return Word::atom(at.empty);
    }
    match op {
        par_fold_op::ADD | par_fold_op::BIT_OR | par_fold_op::BIT_XOR => Word::int(0),
        par_fold_op::MUL => Word::int(1),
        par_fold_op::BIT_AND => Word::int(-1),
        par_fold_op::MIN | par_fold_op::MAX => Word::atom(at.empty),
        _ => Word::atom(at.type_mismatch),
    }
}

fn reduce_bigints(sched: &HeartbeatScheduler, ints: &[Int], op: u8) -> Option<Int> {
    let comb: fn(&Int, &Int) -> Int = match op {
        par_fold_op::ADD => |a, b| a.add(b),
        par_fold_op::MUL => |a, b| a.mul(b),
        par_fold_op::MIN => |a, b| if a <= b { a.clone() } else { b.clone() },
        par_fold_op::MAX => |a, b| if a >= b { a.clone() } else { b.clone() },
        par_fold_op::BIT_AND => |a, b| Int::from_bigint(a.as_bigint() & b.as_bigint()),
        par_fold_op::BIT_OR => |a, b| Int::from_bigint(a.as_bigint() | b.as_bigint()),
        par_fold_op::BIT_XOR => |a, b| Int::from_bigint(a.as_bigint() ^ b.as_bigint()),
        _ => return None,
    };
    Some(par_fold_canonical_tree(
        sched,
        ints,
        Int::zero(),
        &|a, b| comb(&a, &b),
    ))
}

#[cfg(test)]
#[path = "rt_par_fold_tests.rs"]
mod tests;

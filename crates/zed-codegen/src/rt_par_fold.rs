//! Arbitrary-precision `BigInt` canonical-tree fallback shims for
//! `PrimOp::ParFold` (`R3-04`), bundled into both JIT and standalone AOT
//! `libzed_aot_rt.a` (zero compiler/kernel dependencies).
//!
//! `zed_jit_par_fold_bigint_fallback` reduces inline below the calibrated
//! work quantum and on a heartbeat scheduler above it (GitHub Issue #6);
//! `zed_jit_fold_bigint_fallback_serial` backs `SchedulerModel::SerialCooperative`
//! targets and references zero scheduler or thread-pool code. Both evaluate the
//! identical canonical tree, so their results are bit-identical.

use zed_num::Int;
use zed_rt::{
    HeartbeatConfig, HeartbeatScheduler, ObjTag, RtContext, Word, builtin_atom,
    fold_canonical_serial, par_fold_canonical_tree, par_fold_op, resolve_par_fold_workers,
};

use crate::abi_map::AtomTable;
use crate::rt_arith::{int_to_word_with_atom, word_to_int};
use crate::rt_join_seq::extract_seq_words_res;
use crate::rt_shims::{atoms_ref, ctx_mut};

/// Binary `BigInt` monoid combiner selected from a `par_fold_op` code.
type IntCombine = fn(&Int, &Int) -> Int;

/// Canonical-tree `BigInt` reducer: `(ctx_workers, ints, combine)` returning
/// `None` only when a required scheduler cannot be created.
type BigReduce = fn(Option<u32>, &[Int], IntCombine) -> Option<Int>;

/// Slow-path arbitrary-precision integer canonical-tree reduction invoked only
/// when `zed_rt_par_fold_seq_canonical` signals `INT_OVERFLOW` (either a
/// collection element is already a `BigInt`, or `i64`/`i128` overflowed).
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
    // SAFETY: Caller upholds the identical C-ABI pointer and live-word invariants.
    unsafe {
        bigint_fallback_with(
            ctx,
            atoms,
            Word::from_raw_parts(coll_tag, coll_payload),
            op,
            empty_returns_atom,
            reduce_bigints_pooled,
        )
    }
}

/// Strictly serial `BigInt` fallback for `SchedulerModel::SerialCooperative`
/// targets, invoked only when `zed_rt_fold_seq_serial` signals `INT_OVERFLOW`.
///
/// # Safety
/// Same contract as [`zed_jit_par_fold_bigint_fallback`].
#[expect(
    unsafe_code,
    reason = "C-ABI JIT/AOT serial BigInt fallback shim for PrimOp::ParFold"
)]
pub(crate) unsafe extern "C" fn zed_jit_fold_bigint_fallback_serial(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    coll_tag: u64,
    coll_payload: u64,
    op: u8,
    empty_returns_atom: u8,
) -> Word {
    // SAFETY: Caller upholds the identical C-ABI pointer and live-word invariants.
    unsafe {
        bigint_fallback_with(
            ctx,
            atoms,
            Word::from_raw_parts(coll_tag, coll_payload),
            op,
            empty_returns_atom,
            reduce_bigints_serial,
        )
    }
}

#[expect(unsafe_code, reason = "shared body of the BigInt fallback C-ABI shims")]
unsafe fn bigint_fallback_with(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    coll: Word,
    op: u8,
    empty_returns_atom: u8,
    reduce: BigReduce,
) -> Word {
    // SAFETY: Caller upholds C-ABI pointer and live-word invariants.
    unsafe {
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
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
        let Some(comb) = int_combine(op) else {
            return Word::atom(at.type_mismatch);
        };
        let Some(res) = reduce(c.par_fold_workers(), &ints, comb) else {
            return Word::atom(at.alloc_failed);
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
            Ok(ObjTag::FlatI64 | ObjTag::FlatF64) => c.heap.flat_len(coll) == Ok(0),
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

fn int_combine(op: u8) -> Option<IntCombine> {
    let comb: IntCombine = match op {
        par_fold_op::ADD => |a, b| a.add(b),
        par_fold_op::MUL => |a, b| a.mul(b),
        par_fold_op::MIN => |a, b| if a <= b { a.clone() } else { b.clone() },
        par_fold_op::MAX => |a, b| if a >= b { a.clone() } else { b.clone() },
        par_fold_op::BIT_AND => |a, b| Int::from_bigint(a.as_bigint() & b.as_bigint()),
        par_fold_op::BIT_OR => |a, b| Int::from_bigint(a.as_bigint() | b.as_bigint()),
        par_fold_op::BIT_XOR => |a, b| Int::from_bigint(a.as_bigint() ^ b.as_bigint()),
        _ => return None,
    };
    Some(comb)
}

fn reduce_bigints_serial(_ctx_workers: Option<u32>, ints: &[Int], comb: IntCombine) -> Option<Int> {
    Some(fold_canonical_serial(ints, Int::zero(), &|a, b| {
        comb(&a, &b)
    }))
}

fn reduce_bigints_pooled(ctx_workers: Option<u32>, ints: &[Int], comb: IntCombine) -> Option<Int> {
    let workers = resolve_par_fold_workers(ctx_workers, 0, ints.len());
    if workers <= 1 {
        return reduce_bigints_serial(ctx_workers, ints, comb);
    }
    let sched = HeartbeatScheduler::new(HeartbeatConfig::with_workers(workers)).ok()?;
    Some(par_fold_canonical_tree(
        &sched,
        ints,
        Int::zero(),
        &|a, b| comb(&a, &b),
    ))
}

#[cfg(test)]
#[path = "rt_par_fold_tests.rs"]
mod tests;

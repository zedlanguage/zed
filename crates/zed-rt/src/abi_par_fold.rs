//! C-ABI (`extern "C"`) runtime entrypoints for bit-identical parallel tree
//! reductions backed by [`crate::HeartbeatScheduler`] (`R3-04/par-fold`).
//!
//! All reduction logic lives in pure safe Rust inside [`crate::par_fold_rt`];
//! this module contains only minimal pointer-validation boundary wrappers.

use crate::abi::{ctx_mut, ctx_ref, slice_from_raw};
use crate::par_fold_rt::{
    ParFoldCfg, par_fold_carrier, par_fold_op, par_fold_policy, run_coll_par_fold,
    run_coll_serial_fold, run_pam_cached_sum, run_raw_f64_canonical, run_raw_f64_compensated,
    run_raw_f64_exact, run_words_par_fold,
};
use crate::stack::RtContext;
use crate::word::{CANON_NAN_BITS, Word, builtin_atom};

/// Sets or clears (`workers == 0`) the per-context worker override for parallel
/// reductions, returning the previous override (`0` if unset or `ctx` is null).
///
/// # Safety
/// `ctx` must be null or a valid exclusively-borrowed [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI worker configuration for par_fold")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_par_fold_set_workers(ctx: *mut RtContext, workers: u32) -> u32 {
    // SAFETY: Caller guarantees `ctx` is null or exclusively borrowed.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return 0;
    };
    let next = (workers > 0).then_some(workers);
    c.set_par_fold_workers(next).unwrap_or(0)
}

/// Parallel canonical binary-decomposition `f64` reduction over raw `(ptr, len)`
/// (`op`: `1 = Add`, `2 = Mul`, `3 = Min`, `4 = Max`; `workers == 0` uses context/env/default).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; when `len > 0`, `ptr` must point
/// to `len` aligned initialized `f64` values.
#[expect(unsafe_code, reason = "C-ABI raw f64 canonical parallel tree fold")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_par_fold_f64_canonical(
    ctx: *mut RtContext,
    ptr: *const f64,
    len: usize,
    op: u8,
    workers: u32,
) -> f64 {
    // SAFETY: Caller upholds C-ABI pointer validity for `ctx` and `(ptr, len)`.
    let (Some(c), Some(slice)) = (unsafe { ctx_mut(ctx) }, unsafe { slice_from_raw(ptr, len) })
    else {
        return f64::from_bits(CANON_NAN_BITS);
    };
    run_raw_f64_canonical(c, slice, op, workers)
}

/// Parallel Neumaier compensated canonical-tree `f64` sum over raw `(ptr, len)`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; when `len > 0`, `ptr` must point
/// to `len` aligned initialized `f64` values.
#[expect(unsafe_code, reason = "C-ABI raw f64 compensated parallel tree sum")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_par_fold_f64_compensated(
    ctx: *mut RtContext,
    ptr: *const f64,
    len: usize,
    workers: u32,
) -> f64 {
    // SAFETY: Caller upholds C-ABI pointer validity for `ctx` and `(ptr, len)`.
    let (Some(c), Some(slice)) = (unsafe { ctx_mut(ctx) }, unsafe { slice_from_raw(ptr, len) })
    else {
        return f64::from_bits(CANON_NAN_BITS);
    };
    run_raw_f64_compensated(c, slice, workers)
}

/// Parallel exact 34-limb superaccumulator `f64` sum over raw `(ptr, len)`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; when `len > 0`, `ptr` must point
/// to `len` aligned initialized `f64` values.
#[expect(unsafe_code, reason = "C-ABI raw f64 exact superaccumulator sum")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_par_fold_f64_exact(
    ctx: *mut RtContext,
    ptr: *const f64,
    len: usize,
    workers: u32,
) -> f64 {
    // SAFETY: Caller upholds C-ABI pointer validity for `ctx` and `(ptr, len)`.
    let (Some(c), Some(slice)) = (unsafe { ctx_mut(ctx) }, unsafe { slice_from_raw(ptr, len) })
    else {
        return f64::from_bits(CANON_NAN_BITS);
    };
    run_raw_f64_exact(c, slice, workers)
}

/// Parallel canonical binary-decomposition tree reduction over borrowed `(ptr, len)` [`Word`]s.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; when `len > 0`, `ptr` must point
/// to `len` live [`Word`] values belonging to `ctx.heap`.
#[expect(unsafe_code, reason = "C-ABI Word-slice canonical parallel tree fold")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_par_fold_canonical_tree(
    ctx: *mut RtContext,
    ptr: *const Word,
    len: usize,
    op: u8,
    flags: u32,
    empty_atom: u32,
    type_err_atom: u32,
) -> Word {
    // SAFETY: Caller upholds C-ABI pointer validity for `ctx` and `(ptr, len)`.
    let (Some(c), Some(items)) = (unsafe { ctx_mut(ctx) }, unsafe { slice_from_raw(ptr, len) })
    else {
        return Word::atom(type_err_atom);
    };
    let Some(cfg) = ParFoldCfg::decode(op, flags, empty_atom, type_err_atom) else {
        return Word::atom(type_err_atom);
    };
    run_words_par_fold(c, items, cfg)
}

/// Strictly serial canonical-tree reduction over any Zed collection handle for
/// `SchedulerModel::SerialCooperative` targets (`--single-core`, `--no-threads`,
/// `--freestanding`). Accepts the exact `(op, flags)` encoding of
/// [`zed_rt_par_fold_seq_canonical`] and returns bit-identical results while
/// referencing zero heartbeat-scheduler, thread-pool, or work-stealing code.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `coll` must be a scalar or live heap [`Word`]
/// belonging to `ctx.heap`.
#[expect(
    unsafe_code,
    reason = "C-ABI Zed collection strictly serial canonical fold"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_fold_seq_serial(
    ctx: *mut RtContext,
    coll: Word,
    op: u8,
    flags: u32,
    empty_atom: u32,
    type_err_atom: u32,
) -> Word {
    // SAFETY: Caller guarantees `ctx` is null or exclusively borrowed.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(type_err_atom);
    };
    let Some(cfg) = ParFoldCfg::decode(op, flags, empty_atom, type_err_atom) else {
        return Word::atom(type_err_atom);
    };
    run_coll_serial_fold(c, coll, cfg)
}

/// Parallel canonical-tree reduction over any Zed collection handle (`Array`, `PamSeq`,
/// `PVecRoot`, `Range`, `PMap`, `PSet`), taking the `O(1)` cached `PamSeq` root summary
/// fast path for `Int + Add` and zero-allocation in-place paths for `Array` and `Range`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `coll` must be a scalar or live heap [`Word`]
/// belonging to `ctx.heap`.
#[expect(unsafe_code, reason = "C-ABI Zed collection canonical parallel fold")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_par_fold_seq_canonical(
    ctx: *mut RtContext,
    coll: Word,
    op: u8,
    flags: u32,
    empty_atom: u32,
    type_err_atom: u32,
) -> Word {
    // SAFETY: Caller guarantees `ctx` is null or exclusively borrowed.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(type_err_atom);
    };
    let Some(cfg) = ParFoldCfg::decode(op, flags, empty_atom, type_err_atom) else {
        return Word::atom(type_err_atom);
    };
    run_coll_par_fold(c, coll, cfg)
}

/// Parallel canonical binary-decomposition `f64` reduction over a Zed collection handle.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `coll` must be a live collection in `ctx.heap`.
#[expect(
    unsafe_code,
    reason = "C-ABI Zed collection f64 canonical parallel fold"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_par_fold_seq_f64_canonical(
    ctx: *mut RtContext,
    coll: Word,
    op: u8,
    flags: u32,
    empty_atom: u32,
    type_err_atom: u32,
) -> Word {
    let forced = (flags & !(0xF << 4))
        | (u32::from(par_fold_policy::CANONICAL_TREE) << 4)
        | (u32::from(par_fold_carrier::F64) << 6);
    // SAFETY: Forwarding validated C-ABI arguments to `zed_rt_par_fold_seq_canonical`.
    unsafe { zed_rt_par_fold_seq_canonical(ctx, coll, op, forced, empty_atom, type_err_atom) }
}

/// Parallel Neumaier compensated canonical-tree `f64` sum over a Zed collection handle.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `coll` must be a live collection in `ctx.heap`.
#[expect(
    unsafe_code,
    reason = "C-ABI Zed collection f64 compensated parallel sum"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_par_fold_seq_f64_compensated(
    ctx: *mut RtContext,
    coll: Word,
    flags: u32,
    empty_atom: u32,
    type_err_atom: u32,
) -> Word {
    let forced = (flags & !(0xF << 4))
        | (u32::from(par_fold_policy::COMPENSATED_F64) << 4)
        | (u32::from(par_fold_carrier::F64) << 6);
    // SAFETY: Forwarding validated C-ABI arguments to `zed_rt_par_fold_seq_canonical`.
    unsafe {
        zed_rt_par_fold_seq_canonical(
            ctx,
            coll,
            par_fold_op::ADD,
            forced,
            empty_atom,
            type_err_atom,
        )
    }
}

/// Parallel exact 34-limb superaccumulator `f64` sum over a Zed collection handle.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `coll` must be a live collection in `ctx.heap`.
#[expect(
    unsafe_code,
    reason = "C-ABI Zed collection f64 exact superaccumulator sum"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_par_fold_seq_f64_exact(
    ctx: *mut RtContext,
    coll: Word,
    flags: u32,
    empty_atom: u32,
    type_err_atom: u32,
) -> Word {
    let forced = (flags & !(0xF << 4))
        | (u32::from(par_fold_policy::EXACT_F64) << 4)
        | (u32::from(par_fold_carrier::F64) << 6);
    // SAFETY: Forwarding validated C-ABI arguments to `zed_rt_par_fold_seq_canonical`.
    unsafe {
        zed_rt_par_fold_seq_canonical(
            ctx,
            coll,
            par_fold_op::ADD,
            forced,
            empty_atom,
            type_err_atom,
        )
    }
}

/// `O(1)` zero-allocation cached root-summary `i64` sum over a `PamSeq` handle.
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer; `coll` must be a scalar or
/// live heap [`Word`] belonging to `ctx.heap`.
#[expect(unsafe_code, reason = "C-ABI O(1) cached PamSeq root-summary fold")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_par_fold_pam_cached(
    ctx: *const RtContext,
    coll: Word,
    empty_atom: u32,
    type_err_atom: u32,
    empty_returns_atom: u8,
) -> Word {
    // SAFETY: Caller guarantees `ctx` is null or valid and live.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return Word::atom(if type_err_atom == 0 {
            builtin_atom::TYPE_MISMATCH
        } else {
            type_err_atom
        });
    };
    run_pam_cached_sum(
        &c.heap,
        coll,
        empty_atom,
        type_err_atom,
        empty_returns_atom != 0,
    )
}

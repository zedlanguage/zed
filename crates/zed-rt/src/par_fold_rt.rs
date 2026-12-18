//! Safe runtime implementation backing the `zed_rt_par_fold_*` C-ABI entrypoints
//! (`R3-04/par-fold`).
//!
//! Guarantees bit-exact canonical binary-decomposition reductions across
//! `1..=256` workers (configurable per-call, per-`RtContext`, or via
//! `ZED_THREADS` / `ZED_RT_WORKERS`), `O(1)` zero-allocation cached root-summary lookup on
//! `PamSeq`, zero-allocation in-place `&[Word]` reductions on `Array` and
//! `Range`, and fail-closed validation with zero handle leaks.

#![forbid(unsafe_code)]

use crate::heap::{ObjTag, RtError, RtHeap};
use crate::heartbeat::{ZED_RT_WORKERS_ENV, resolve_executor_workers};
use crate::par_fold::{
    F64ReduceOp, par_fold_f64_canonical, par_fold_f64_compensated, par_fold_f64_exact,
};
use crate::par_fold_exec::WordSliceSource;
use crate::par_fold_rt_ops::{
    ElemKind, FoldBackend, FoldOut, PooledBackend, SerialBackend, finish_fold_outcome,
    infer_fast_kind, op_valid_for_kind, reduce_range_inner, reduce_words_slow,
    try_reduce_pvec_leaves,
};
use crate::pvec::chunk_inplace::PVecView;
use crate::stack::{ParFoldSchedSlot, RtContext};
use crate::word::{CANON_NAN_BITS, Word};

/// Legacy fallback environment variable overriding default worker count for `zed_rt_par_fold_*`
/// (`ZED_THREADS` takes precedence when set).
pub const PAR_FOLD_WORKERS_ENV: &str = ZED_RT_WORKERS_ENV;

/// Minimum element count for automatic multi-worker promotion when no explicit
/// worker override is set via argument, [`RtContext`], or [`PAR_FOLD_WORKERS_ENV`].
pub const PAR_FOLD_MIN_PARALLEL_ELEMS: usize = 16_384;

/// Bit flag in `flags`: return `#empty` atom on empty collection instead of identity.
pub const PAR_FOLD_FLAG_EMPTY_ATOM: u32 = 1 << 8;

/// Monoid operator codes shared between ZIR `PrimOp::ParFold` and `zed_rt_par_fold_*`.
pub mod par_fold_op {
    /// Addition (`+`).
    pub const ADD: u8 = 1;
    /// Multiplication (`*`).
    pub const MUL: u8 = 2;
    /// Minimum (`min` / IEEE 754-2019 `minimum`).
    pub const MIN: u8 = 3;
    /// Maximum (`max` / IEEE 754-2019 `maximum`).
    pub const MAX: u8 = 4;
    /// Boolean conjunction (`&&`).
    pub const AND: u8 = 5;
    /// Boolean disjunction (`||`).
    pub const OR: u8 = 6;
    /// Bitwise AND (`bitAnd`).
    pub const BIT_AND: u8 = 7;
    /// Bitwise OR (`bitOr`).
    pub const BIT_OR: u8 = 8;
    /// Bitwise XOR (`bitXor`).
    pub const BIT_XOR: u8 = 9;
    /// Parallel temporal short-circuit AND (`&&&`).
    pub const PAR_AND: u8 = 10;
    /// Parallel temporal short-circuit OR (`|||`).
    pub const PAR_OR: u8 = 11;
}

/// Evaluation policy codes encoded in bits `4..=5` of `flags`.
pub mod par_fold_policy {
    /// Canonical balanced binary-decomposition tree (`p = max 2^k < n`).
    pub const CANONICAL_TREE: u8 = 0;
    /// Neumaier compensated `(sum, comp)` on the canonical tree (`f64` `+` only).
    pub const COMPENSATED_F64: u8 = 1;
    /// Exact 34-limb superaccumulator rounded once to nearest-even (`f64` `+` only).
    pub const EXACT_F64: u8 = 2;
}

/// Element carrier hint codes encoded in bits `6..=7` of `flags`.
pub mod par_fold_carrier {
    /// Auto-infer carrier from collection elements.
    pub const AUTO: u8 = 0;
    /// Exact integer carrier.
    pub const INT: u8 = 1;
    /// IEEE-754 `f64` carrier.
    pub const F64: u8 = 2;
    /// Boolean carrier.
    pub const BOOL: u8 = 3;
}

/// Decoded reduction descriptor from C-ABI `(op, flags, empty_atom, type_err_atom)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ParFoldCfg {
    pub(crate) op: u8,
    pub(crate) policy: u8,
    pub(crate) carrier: u8,
    pub(crate) empty_returns_atom: bool,
    pub(crate) req_workers: u32,
    pub(crate) empty_atom: u32,
    pub(crate) type_err_atom: u32,
}

impl ParFoldCfg {
    /// Decodes `flags` (`bits 4..=5 = policy`, `bits 6..=7 = carrier`, `bit 8 = empty_atom`,
    /// `bits 16..=24 = workers`), returning `None` if reserved/invalid policy or op bits are set.
    #[must_use]
    pub(crate) fn decode(op: u8, flags: u32, empty_atom: u32, type_err_atom: u32) -> Option<Self> {
        let reserved = flags & !((0x1FFu32 << 16) | PAR_FOLD_FLAG_EMPTY_ATOM | 0xFF);
        if reserved != 0 || !(par_fold_op::ADD..=par_fold_op::PAR_OR).contains(&op) {
            return None;
        }
        let policy = ((flags >> 4) & 0x3) as u8;
        if policy > par_fold_policy::EXACT_F64 {
            return None;
        }
        let carrier = ((flags >> 6) & 0x3) as u8;
        let req_workers = (flags >> 16) & 0x1FF;
        Some(Self {
            op,
            policy,
            carrier,
            empty_returns_atom: (flags & PAR_FOLD_FLAG_EMPTY_ATOM) != 0,
            req_workers,
            empty_atom,
            type_err_atom,
        })
    }
}

/// Resolves the deterministic worker count for a reduction of `len` elements,
/// checking explicit request, context override, `ZED_THREADS`, `ZED_RT_WORKERS`,
/// and bounded host parallelism in order.
#[must_use]
pub fn resolve_par_fold_workers(ctx_override: Option<u32>, requested: u32, len: usize) -> usize {
    resolve_executor_workers(
        requested as usize,
        ctx_override,
        len,
        PAR_FOLD_MIN_PARALLEL_ELEMS,
        2,
        4,
    )
}

#[inline]
pub(crate) const fn decode_f64_op(op: u8) -> Option<F64ReduceOp> {
    match op {
        par_fold_op::ADD => Some(F64ReduceOp::Add),
        par_fold_op::MUL => Some(F64ReduceOp::Mul),
        par_fold_op::MIN => Some(F64ReduceOp::Min),
        par_fold_op::MAX => Some(F64ReduceOp::Max),
        _ => None,
    }
}

/// Runs canonical-tree parallel `f64` reduction on raw slice `slice`.
pub(crate) fn run_raw_f64_canonical(
    ctx: &mut RtContext,
    slice: &[f64],
    op_raw: u8,
    workers: u32,
) -> f64 {
    let Some(op) = decode_f64_op(op_raw) else {
        return f64::from_bits(CANON_NAN_BITS);
    };
    let w = resolve_par_fold_workers(ctx.par_fold_workers(), workers, slice.len());
    RtContext::ensure_par_fold_scheduler(&mut ctx.par_fold_sched, w)
        .ok()
        .and_then(|sched| par_fold_f64_canonical(sched, slice, op))
        .unwrap_or_else(|| f64::from_bits(CANON_NAN_BITS))
}

/// Runs Neumaier compensated canonical-tree parallel `f64` sum on raw slice `slice`.
pub(crate) fn run_raw_f64_compensated(ctx: &mut RtContext, slice: &[f64], workers: u32) -> f64 {
    let w = resolve_par_fold_workers(ctx.par_fold_workers(), workers, slice.len());
    match RtContext::ensure_par_fold_scheduler(&mut ctx.par_fold_sched, w) {
        Ok(s) => par_fold_f64_compensated(s, slice),
        Err(_) => f64::from_bits(CANON_NAN_BITS),
    }
}

/// Runs exact 34-limb superaccumulator parallel `f64` sum on raw slice `slice`.
pub(crate) fn run_raw_f64_exact(ctx: &mut RtContext, slice: &[f64], workers: u32) -> f64 {
    let w = resolve_par_fold_workers(ctx.par_fold_workers(), workers, slice.len());
    match RtContext::ensure_par_fold_scheduler(&mut ctx.par_fold_sched, w) {
        Ok(s) => par_fold_f64_exact(s, slice),
        Err(_) => f64::from_bits(CANON_NAN_BITS),
    }
}

/// `O(1)` zero-allocation cached root-summary lookup for an `i64` `PamSeq`.
pub(crate) fn run_pam_cached_sum(
    heap: &RtHeap,
    coll: Word,
    empty_atom: u32,
    type_err_atom: u32,
    empty_returns_atom: bool,
) -> Word {
    let Ok(len) = heap.pam_seq_len_inner(coll) else {
        return Word::atom(type_err_atom);
    };
    if len == 0 {
        return if empty_returns_atom {
            Word::atom(empty_atom)
        } else {
            Word::int(0)
        };
    }
    match heap.pam_seq_range_sum_i64_inner(coll, 0, len) {
        Ok(Some(sum)) => Word::int(sum),
        _ => Word::atom(type_err_atom),
    }
}

/// Parallel canonical-tree reduction over a borrowed `&[Word]` slice (`0` heap
/// allocation for `i64`, `f64`, and `bool` carriers).
pub(crate) fn run_words_par_fold(ctx: &mut RtContext, items: &[Word], cfg: ParFoldCfg) -> Word {
    let ctx_workers = ctx.par_fold_workers();
    let out = reduce_words_borrowed::<PooledBackend>(
        &ctx.heap,
        &mut ctx.par_fold_sched,
        ctx_workers,
        items,
        cfg,
    );
    finish_fold_outcome(&mut ctx.heap, out)
}

/// Parallel canonical-tree reduction over any Zed collection `Word` handle
/// (`Array`, `PamSeq`, `PVecRoot`, `Range`, `PMap`, `PSet`), executing inline
/// with zero scheduler construction below the calibrated work quantum.
pub(crate) fn run_coll_par_fold(ctx: &mut RtContext, coll: Word, cfg: ParFoldCfg) -> Word {
    run_coll_fold::<PooledBackend>(ctx, coll, cfg)
}

/// Strictly serial canonical-tree reduction over any Zed collection `Word`
/// handle for `SchedulerModel::SerialCooperative` targets: bit-identical to
/// [`run_coll_par_fold`] at every worker count, with zero references to the
/// heartbeat scheduler, thread pool, or work-stealing deques.
pub(crate) fn run_coll_serial_fold(ctx: &mut RtContext, coll: Word, cfg: ParFoldCfg) -> Word {
    run_coll_fold::<SerialBackend>(ctx, coll, cfg)
}

fn run_coll_fold<B: FoldBackend>(ctx: &mut RtContext, coll: Word, cfg: ParFoldCfg) -> Word {
    match run_coll_inner::<B>(ctx, coll, cfg) {
        Ok(out) => finish_fold_outcome(&mut ctx.heap, out),
        Err(_) => Word::atom(cfg.type_err_atom),
    }
}

fn run_pam_seq_inner<B: FoldBackend>(
    ctx: &mut RtContext,
    coll: Word,
    cfg: ParFoldCfg,
    ctx_workers: Option<u32>,
) -> Result<FoldOut, RtError> {
    let len = ctx.heap.pam_seq_len_inner(coll)?;
    if len == 0 {
        return Ok(FoldOut::Word(empty_result_word(cfg)));
    }
    if cfg.op == par_fold_op::ADD
        && cfg.policy == par_fold_policy::CANONICAL_TREE
        && matches!(cfg.carrier, par_fold_carrier::AUTO | par_fold_carrier::INT)
        && let Ok(Some(sum)) = ctx.heap.pam_seq_range_sum_i64_inner(coll, 0, len)
    {
        return Ok(FoldOut::Word(Word::int(sum)));
    }
    let items = ctx.heap.pam_seq_to_vec_inner(coll)?;
    Ok(reduce_words_borrowed::<B>(
        &ctx.heap,
        &mut ctx.par_fold_sched,
        ctx_workers,
        &items,
        cfg,
    ))
}

fn run_pvec_inner<B: FoldBackend>(
    ctx: &mut RtContext,
    coll: Word,
    cfg: ParFoldCfg,
    ctx_workers: Option<u32>,
) -> Result<FoldOut, RtError> {
    match ctx.heap.pvec_view_inner(coll)? {
        PVecView::Empty => Ok(FoldOut::Word(empty_result_word(cfg))),
        PVecView::Single(items) => Ok(reduce_words_borrowed::<B>(
            &ctx.heap,
            &mut ctx.par_fold_sched,
            ctx_workers,
            items,
            cfg,
        )),
        PVecView::Leaves(len, leaves) => {
            if let Some(out) =
                try_reduce_pvec_leaves::<B>(&mut ctx.par_fold_sched, ctx_workers, len, &leaves, cfg)
            {
                return Ok(out);
            }
            let items = ctx.heap.pvec_to_vec_inner(coll)?;
            Ok(reduce_words_slow(&ctx.heap, &items, cfg))
        }
        PVecView::ChunkTree => {
            let items = ctx.heap.pvec_to_vec_inner(coll)?;
            Ok(reduce_words_borrowed::<B>(
                &ctx.heap,
                &mut ctx.par_fold_sched,
                ctx_workers,
                &items,
                cfg,
            ))
        }
    }
}

fn run_coll_inner<B: FoldBackend>(
    ctx: &mut RtContext,
    coll: Word,
    cfg: ParFoldCfg,
) -> Result<FoldOut, RtError> {
    let tag = ctx.heap.header_inner(coll)?.tag;
    let w = ctx.par_fold_workers();
    match tag {
        ObjTag::Array => {
            let items = ctx.heap.array_items_inner(coll)?;
            Ok(reduce_words_borrowed::<B>(
                &ctx.heap,
                &mut ctx.par_fold_sched,
                w,
                items,
                cfg,
            ))
        }
        ObjTag::FlatI64 => crate::flat_vec_fold::reduce_flat_i64_inner::<B>(ctx, coll, cfg),
        ObjTag::FlatF64 => crate::flat_vec_fold::reduce_flat_f64_inner::<B>(ctx, coll, cfg),
        ObjTag::PamSeq => run_pam_seq_inner::<B>(ctx, coll, cfg, w),
        ObjTag::Range => reduce_range_inner::<B>(ctx, coll, cfg),
        ObjTag::PVecRoot => run_pvec_inner::<B>(ctx, coll, cfg, w),
        ObjTag::PMap | ObjTag::FlatMap => {
            let vals: Vec<Word> = ctx
                .heap
                .pmap_entries_inner(coll)?
                .into_iter()
                .map(|(_, v)| v)
                .collect();
            Ok(reduce_words_borrowed::<B>(
                &ctx.heap,
                &mut ctx.par_fold_sched,
                w,
                &vals,
                cfg,
            ))
        }
        ObjTag::PSet => {
            let items = ctx.heap.pset_to_vec_inner(coll)?;
            Ok(reduce_words_borrowed::<B>(
                &ctx.heap,
                &mut ctx.par_fold_sched,
                w,
                &items,
                cfg,
            ))
        }
        _ => Ok(FoldOut::Word(Word::atom(cfg.type_err_atom))),
    }
}

pub(crate) fn empty_result_word(cfg: ParFoldCfg) -> Word {
    let explicit_kind = match cfg.carrier {
        par_fold_carrier::INT => Some(ElemKind::Int),
        par_fold_carrier::F64 => Some(ElemKind::F64),
        par_fold_carrier::BOOL => Some(ElemKind::Bool),
        _ => None,
    };
    let invalid = match explicit_kind {
        Some(k) => !op_valid_for_kind(cfg.op, cfg.policy, k),
        None => cfg.policy != par_fold_policy::CANONICAL_TREE && cfg.op != par_fold_op::ADD,
    };
    if invalid {
        return Word::atom(cfg.type_err_atom);
    }
    if cfg.empty_returns_atom {
        return Word::atom(cfg.empty_atom);
    }
    match (cfg.carrier, cfg.op) {
        (par_fold_carrier::F64, par_fold_op::ADD) => Word::f64(-0.0),
        (par_fold_carrier::F64, par_fold_op::MUL) => Word::f64(1.0),
        (par_fold_carrier::AUTO, par_fold_op::ADD)
            if cfg.policy != par_fold_policy::CANONICAL_TREE =>
        {
            Word::f64(-0.0)
        }
        (
            par_fold_carrier::AUTO | par_fold_carrier::INT,
            par_fold_op::ADD | par_fold_op::BIT_OR | par_fold_op::BIT_XOR,
        ) => Word::int(0),
        (par_fold_carrier::AUTO | par_fold_carrier::INT, par_fold_op::MUL) => Word::int(1),
        (par_fold_carrier::AUTO | par_fold_carrier::INT, par_fold_op::BIT_AND) => Word::int(-1),
        (
            par_fold_carrier::AUTO | par_fold_carrier::BOOL,
            par_fold_op::AND | par_fold_op::PAR_AND,
        ) => Word::bool(true),
        (
            par_fold_carrier::AUTO | par_fold_carrier::BOOL,
            par_fold_op::OR | par_fold_op::PAR_OR,
        ) => Word::bool(false),
        (_, par_fold_op::MIN | par_fold_op::MAX) => Word::atom(cfg.empty_atom),
        _ => Word::atom(cfg.type_err_atom),
    }
}

fn reduce_words_borrowed<B: FoldBackend>(
    heap: &RtHeap,
    sched_cache: &mut ParFoldSchedSlot,
    ctx_workers: Option<u32>,
    items: &[Word],
    cfg: ParFoldCfg,
) -> FoldOut {
    if let Some(out) =
        crate::par_fold_quant::try_run_par_bool_words(sched_cache, ctx_workers, items, cfg)
    {
        return out;
    }
    if items.is_empty() {
        return FoldOut::Word(empty_result_word(cfg));
    }
    if let Some(kind) = infer_fast_kind(items[0], cfg.carrier) {
        if !op_valid_for_kind(cfg.op, cfg.policy, kind) {
            return FoldOut::Word(Word::atom(cfg.type_err_atom));
        }
        let src = WordSliceSource::Flat(items);
        if let Ok(out) = B::reduce_checked(sched_cache, ctx_workers, items.len(), src, kind, cfg) {
            return out;
        }
    }
    reduce_words_slow(heap, items, cfg)
}

#[cfg(test)]
mod tests {
    use crate::heartbeat::{parse_worker_count_str, resolve_env_workers_from};

    #[test]
    fn parse_workers_str_handles_valid_zero_and_malformed() {
        assert_eq!(parse_worker_count_str(" 4 "), Some(4));
        assert_eq!(parse_worker_count_str("0"), None);
        assert_eq!(parse_worker_count_str("bad"), None);
        assert_eq!(resolve_env_workers_from(Some("1"), Some("8")), Some(1));
        assert_eq!(resolve_env_workers_from(Some("0"), Some("6")), Some(6));
    }

    #[test]
    fn par_fold_rt_covers_flat_i64_f64_bool_carrier_and_range_overflow() {
        use super::{
            ParFoldCfg, PooledBackend, SerialBackend, finish_fold_outcome, par_fold_carrier as c,
            par_fold_op as op, par_fold_policy as pol, run_coll_inner,
        };
        use crate::{RtContext, Word};
        let mut ctx = RtContext::new(64);
        let fi = ctx.heap.alloc_flat_i64(&[1, 2, 3, 4, 5], 5).unwrap();
        let ff = ctx.heap.alloc_flat_f64(&[1.0, 2.0, 3.0, 4.0], 4).unwrap();
        let bs = ctx
            .heap
            .alloc_array_inner(&[Word::bool(true), Word::bool(false)])
            .unwrap();
        let rg = ctx
            .heap
            .alloc_range(i64::MAX - 10, i64::MAX, 1, true)
            .unwrap();
        let mk = |o, k| ParFoldCfg {
            op: o,
            policy: pol::CANONICAL_TREE,
            carrier: k,
            empty_returns_atom: false,
            empty_atom: 1,
            type_err_atom: 2,
            req_workers: 2,
        };
        let p_i = run_coll_inner::<PooledBackend>(&mut ctx, fi, mk(op::ADD, c::INT)).unwrap();
        let s_i = run_coll_inner::<SerialBackend>(&mut ctx, fi, mk(op::ADD, c::INT)).unwrap();
        let p_f = run_coll_inner::<PooledBackend>(&mut ctx, ff, mk(op::ADD, c::F64)).unwrap();
        let p_b = run_coll_inner::<PooledBackend>(&mut ctx, bs, mk(op::AND, c::BOOL)).unwrap();
        let p_r = run_coll_inner::<PooledBackend>(&mut ctx, rg, mk(op::ADD, c::INT)).unwrap();
        let _ = super::run_words_par_fold(&mut ctx, &[], mk(op::BIT_AND, c::F64));
        let _ = super::run_words_par_fold(
            &mut ctx,
            &[Word::bool(true), Word::bool(false)],
            mk(op::PAR_AND, c::BOOL),
        );
        let _ = super::run_words_par_fold(&mut ctx, &[Word::int(1)], mk(op::AND, c::INT));
        assert_eq!(finish_fold_outcome(&mut ctx.heap, p_i).as_int(), Some(15));
        assert_eq!(finish_fold_outcome(&mut ctx.heap, s_i).as_int(), Some(15));
        assert_eq!(finish_fold_outcome(&mut ctx.heap, p_f).as_f64(), Some(10.0));
        assert_eq!(
            finish_fold_outcome(&mut ctx.heap, p_b).as_bool(),
            Some(false)
        );
        let r_w = finish_fold_outcome(&mut ctx.heap, p_r);
        assert!(r_w.is_heap_ptr());
        for x in [r_w, rg, bs, ff, fi] {
            ctx.heap.dec_rc_inner(x).unwrap();
        }
        assert_eq!(ctx.heap.live_objects(), 0);
    }
}

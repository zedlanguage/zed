//! Safe runtime implementation backing the `zed_rt_par_fold_*` C-ABI entrypoints
//! (`R3-04/par-fold`).
//!
//! Guarantees bit-exact canonical binary-decomposition reductions across
//! `1..=256` workers (configurable per-call, per-`RtContext`, or via
//! `ZED_RT_WORKERS`), `O(1)` zero-allocation cached root-summary lookup on
//! `PamSeq`, zero-allocation in-place `&[Word]` reductions on `Array` and
//! `Range`, and fail-closed validation with zero handle leaks.

#![forbid(unsafe_code)]

use std::num::NonZeroUsize;

use crate::heap::{ObjTag, RtError, RtHeap};
use crate::heartbeat::MAX_HEARTBEAT_WORKERS;
use crate::par_fold::{
    F64ReduceOp, par_fold_f64_canonical, par_fold_f64_compensated, par_fold_f64_exact,
};
use crate::par_fold_rt_ops::{
    ElemKind, FoldOut, WordSliceSource, finish_fold_outcome, infer_fast_kind, op_valid_for_kind,
    reduce_range_inner, try_reduce_pvec_leaves, try_reduce_source_checked,
};
use crate::pvec::chunk_inplace::PVecView;
use crate::stack::{ParFoldSchedSlot, RtContext};
use crate::word::{CANON_NAN_BITS, Word, builtin_atom};

/// Environment variable overriding default worker count for `zed_rt_par_fold_*`.
pub const PAR_FOLD_WORKERS_ENV: &str = "ZED_RT_WORKERS";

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
        if reserved != 0 || !(par_fold_op::ADD..=par_fold_op::BIT_XOR).contains(&op) {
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

/// Resolves the deterministic worker count for a reduction of `len` elements.
#[must_use]
pub fn resolve_par_fold_workers(ctx_override: Option<u32>, requested: u32, len: usize) -> usize {
    if len <= 1 {
        return 1;
    }
    let explicit = if requested > 0 {
        Some(requested as usize)
    } else if let Some(w) = ctx_override.filter(|&w| w > 0) {
        Some(w as usize)
    } else {
        parse_env_workers()
    };
    if let Some(w) = explicit {
        return w.clamp(1, MAX_HEARTBEAT_WORKERS);
    }
    if len < PAR_FOLD_MIN_PARALLEL_ELEMS {
        return 1;
    }
    std::thread::available_parallelism()
        .map(NonZeroUsize::get)
        .unwrap_or(2)
        .clamp(2, 4)
}

fn parse_workers_str(raw: &str) -> Option<usize> {
    let n = raw.trim().parse::<usize>().ok()?;
    (n > 0).then_some(n)
}

fn parse_env_workers() -> Option<usize> {
    let raw = std::env::var(PAR_FOLD_WORKERS_ENV).ok()?;
    parse_workers_str(&raw)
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
    let out = reduce_words_borrowed(&ctx.heap, &mut ctx.par_fold_sched, ctx_workers, items, cfg);
    finish_fold_outcome(&mut ctx.heap, out)
}

/// Parallel canonical-tree reduction over any Zed collection `Word` handle
/// (`Array`, `PamSeq`, `PVecRoot`, `Range`, `PMap`, `PSet`).
pub(crate) fn run_coll_par_fold(ctx: &mut RtContext, coll: Word, cfg: ParFoldCfg) -> Word {
    match run_coll_inner(ctx, coll, cfg) {
        Ok(out) => finish_fold_outcome(&mut ctx.heap, out),
        Err(_) => Word::atom(cfg.type_err_atom),
    }
}

fn run_pam_seq_inner(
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
    Ok(reduce_words_borrowed(
        &ctx.heap,
        &mut ctx.par_fold_sched,
        ctx_workers,
        &items,
        cfg,
    ))
}

fn run_pvec_inner(
    ctx: &mut RtContext,
    coll: Word,
    cfg: ParFoldCfg,
    ctx_workers: Option<u32>,
) -> Result<FoldOut, RtError> {
    match ctx.heap.pvec_view_inner(coll)? {
        PVecView::Empty => Ok(FoldOut::Word(empty_result_word(cfg))),
        PVecView::Single(items) => Ok(reduce_words_borrowed(
            &ctx.heap,
            &mut ctx.par_fold_sched,
            ctx_workers,
            items,
            cfg,
        )),
        PVecView::Leaves(len, leaves) => {
            if let Some(out) =
                try_reduce_pvec_leaves(&mut ctx.par_fold_sched, ctx_workers, len, &leaves, cfg)
            {
                return Ok(out);
            }
            let items = ctx.heap.pvec_to_vec_inner(coll)?;
            Ok(reduce_words_slow(&ctx.heap, &items, cfg))
        }
        PVecView::ChunkTree => {
            let items = ctx.heap.pvec_to_vec_inner(coll)?;
            Ok(reduce_words_borrowed(
                &ctx.heap,
                &mut ctx.par_fold_sched,
                ctx_workers,
                &items,
                cfg,
            ))
        }
    }
}

fn run_coll_inner(ctx: &mut RtContext, coll: Word, cfg: ParFoldCfg) -> Result<FoldOut, RtError> {
    let tag = ctx.heap.header_inner(coll)?.tag;
    let w = ctx.par_fold_workers();
    match tag {
        ObjTag::Array => {
            let items = ctx.heap.array_items_inner(coll)?;
            Ok(reduce_words_borrowed(
                &ctx.heap,
                &mut ctx.par_fold_sched,
                w,
                items,
                cfg,
            ))
        }
        ObjTag::PamSeq => run_pam_seq_inner(ctx, coll, cfg, w),
        ObjTag::Range => reduce_range_inner(ctx, coll, cfg),
        ObjTag::PVecRoot => run_pvec_inner(ctx, coll, cfg, w),
        ObjTag::PMap => {
            let vals: Vec<Word> = ctx
                .heap
                .pmap_entries_inner(coll)?
                .into_iter()
                .map(|(_, v)| v)
                .collect();
            Ok(reduce_words_borrowed(
                &ctx.heap,
                &mut ctx.par_fold_sched,
                w,
                &vals,
                cfg,
            ))
        }
        ObjTag::PSet => {
            let items = ctx.heap.pset_to_vec_inner(coll)?;
            Ok(reduce_words_borrowed(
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
        (par_fold_carrier::AUTO | par_fold_carrier::BOOL, par_fold_op::AND) => Word::bool(true),
        (par_fold_carrier::AUTO | par_fold_carrier::BOOL, par_fold_op::OR) => Word::bool(false),
        (_, par_fold_op::MIN | par_fold_op::MAX) => Word::atom(cfg.empty_atom),
        _ => Word::atom(cfg.type_err_atom),
    }
}

fn classify_items(
    heap: &RtHeap,
    items: &[Word],
    cfg: ParFoldCfg,
) -> Result<(Option<ElemKind>, Option<Word>, bool), Word> {
    let mut expected = match cfg.carrier {
        par_fold_carrier::INT => Some(ElemKind::Int),
        par_fold_carrier::F64 => Some(ElemKind::F64),
        par_fold_carrier::BOOL => Some(ElemKind::Bool),
        _ => None,
    };
    let mut first_atom: Option<Word> = None;
    let mut has_bigint = false;
    for &w in items {
        if w.as_atom().is_some()
            || (w.is_heap_ptr()
                && heap
                    .atom_payload_parts_inner(w)
                    .is_ok_and(|(id, _)| id < u32::MAX - 4))
        {
            if first_atom.is_none() {
                first_atom = Some(w);
            }
            continue;
        }
        let k = if w.as_int().is_some() {
            ElemKind::Int
        } else if w.as_f64().is_some() {
            ElemKind::F64
        } else if w.as_bool().is_some() {
            ElemKind::Bool
        } else if heap.header_inner(w).is_ok_and(|h| h.tag == ObjTag::BigInt) {
            has_bigint = true;
            ElemKind::Int
        } else {
            return Err(Word::atom(cfg.type_err_atom));
        };
        if let Some(prev) = expected
            && prev != k
        {
            return Err(Word::atom(cfg.type_err_atom));
        }
        expected = Some(k);
    }
    Ok((expected, first_atom, has_bigint))
}

fn reduce_words_slow(heap: &RtHeap, items: &[Word], cfg: ParFoldCfg) -> FoldOut {
    let (kind, first_atom, has_bigint) = match classify_items(heap, items, cfg) {
        Ok(triple) => triple,
        Err(err) => return FoldOut::Word(err),
    };
    let valid = match kind {
        Some(k) => op_valid_for_kind(cfg.op, cfg.policy, k),
        None => cfg.policy == par_fold_policy::CANONICAL_TREE || cfg.op == par_fold_op::ADD,
    };
    if !valid {
        return FoldOut::Word(Word::atom(cfg.type_err_atom));
    }
    if let Some(atom) = first_atom {
        return FoldOut::RetainAtom(atom);
    }
    debug_assert!(has_bigint || kind.is_some());
    FoldOut::Word(Word::atom(builtin_atom::INT_OVERFLOW))
}

fn reduce_words_borrowed(
    heap: &RtHeap,
    sched_cache: &mut ParFoldSchedSlot,
    ctx_workers: Option<u32>,
    items: &[Word],
    cfg: ParFoldCfg,
) -> FoldOut {
    if items.is_empty() {
        return FoldOut::Word(empty_result_word(cfg));
    }
    if let Some(kind) = infer_fast_kind(items[0], cfg.carrier) {
        if !op_valid_for_kind(cfg.op, cfg.policy, kind) {
            return FoldOut::Word(Word::atom(cfg.type_err_atom));
        }
        let w = resolve_par_fold_workers(ctx_workers, cfg.req_workers, items.len());
        let Ok(sched) = RtContext::ensure_par_fold_scheduler(sched_cache, w) else {
            return FoldOut::Word(Word::atom(builtin_atom::ALLOC_FAILED));
        };
        if let Ok(out) = try_reduce_source_checked(sched, WordSliceSource::Flat(items), kind, cfg) {
            return out;
        }
    }
    reduce_words_slow(heap, items, cfg)
}

#[cfg(test)]
mod tests {
    use super::parse_workers_str;

    #[test]
    fn parse_workers_str_handles_valid_zero_and_malformed() {
        assert_eq!(parse_workers_str(" 4 "), Some(4));
        assert_eq!(parse_workers_str("0"), None);
        assert_eq!(parse_workers_str("bad"), None);
    }
}

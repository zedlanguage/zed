//! Per-carrier parallel canonical-tree kernels (`f64`, `i64`/`i128`, `bool`, and
//! `Range`) backing [`crate::par_fold_rt`].

#![forbid(unsafe_code)]

use crate::heap::{RtError, RtHeap};
use crate::heartbeat::{HeartbeatScheduler, WorkerCtx, canonical_tree_split};
use crate::pam_f64::ExactF64Acc;
use crate::pam_monoid::canon_f64;
use crate::par_fold::{
    F64ReduceOp, MAX_CANON_DEPTH, NeumaierPair, try_par_fold_map_scaled, try_reduce_canonical_leaf,
};
use crate::par_fold_rt::{
    ParFoldCfg, decode_f64_op, empty_result_word, par_fold_carrier, par_fold_op, par_fold_policy,
    resolve_par_fold_workers,
};
use crate::pvec::PVEC_BRANCH;
use crate::stack::{ParFoldSchedSlot, RtContext};
use crate::word::{Word, builtin_atom};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ElemKind {
    Int,
    F64,
    Bool,
}

pub(crate) fn infer_fast_kind(first: Word, carrier: u8) -> Option<ElemKind> {
    match carrier {
        par_fold_carrier::INT => Some(ElemKind::Int),
        par_fold_carrier::F64 => Some(ElemKind::F64),
        par_fold_carrier::BOOL => Some(ElemKind::Bool),
        _ if first.as_int().is_some() => Some(ElemKind::Int),
        _ if first.as_f64().is_some() => Some(ElemKind::F64),
        _ if first.as_bool().is_some() => Some(ElemKind::Bool),
        _ => None,
    }
}

pub(crate) const fn op_valid_for_kind(op: u8, policy: u8, kind: ElemKind) -> bool {
    if policy != par_fold_policy::CANONICAL_TREE {
        return matches!(kind, ElemKind::F64) && op == par_fold_op::ADD;
    }
    match kind {
        ElemKind::Int => matches!(
            op,
            par_fold_op::ADD
                | par_fold_op::MUL
                | par_fold_op::MIN
                | par_fold_op::MAX
                | par_fold_op::BIT_AND
                | par_fold_op::BIT_OR
                | par_fold_op::BIT_XOR
        ),
        ElemKind::F64 => decode_f64_op(op).is_some(),
        ElemKind::Bool => matches!(op, par_fold_op::AND | par_fold_op::OR),
    }
}

pub(crate) fn try_reduce_pvec_leaves(
    sched_cache: &mut ParFoldSchedSlot,
    ctx_workers: Option<u32>,
    len: usize,
    leaves: &[&[Word]],
    cfg: ParFoldCfg,
) -> Option<FoldOut> {
    let first = *leaves.first()?.first()?;
    let kind = infer_fast_kind(first, cfg.carrier)?;
    if !op_valid_for_kind(cfg.op, cfg.policy, kind) {
        return Some(FoldOut::Word(Word::atom(cfg.type_err_atom)));
    }
    let w = resolve_par_fold_workers(ctx_workers, cfg.req_workers, len);
    let Ok(sched) = RtContext::ensure_par_fold_scheduler(sched_cache, w) else {
        return Some(FoldOut::Word(Word::atom(builtin_atom::ALLOC_FAILED)));
    };
    try_reduce_source_checked(sched, WordSliceSource::Chunks(leaves), kind, cfg).ok()
}

pub(crate) enum FoldOut {
    Word(Word),
    Int128(i128),
    RetainAtom(Word),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum FastFoldErr {
    Overflow,
    NonHomogeneous,
}

#[derive(Clone, Copy)]
pub(crate) enum WordSliceSource<'a> {
    Flat(&'a [Word]),
    Chunks(&'a [&'a [Word]]),
}

pub(crate) fn finish_fold_outcome(heap: &mut RtHeap, out: FoldOut) -> Word {
    match out {
        FoldOut::Word(w) => w,
        FoldOut::RetainAtom(w) => {
            let _ = heap.inc_rc_inner(w);
            w
        }
        FoldOut::Int128(v) => {
            if let Ok(i) = i64::try_from(v) {
                return Word::int(i);
            }
            let sign = if v < 0 { -1i8 } else { 1i8 };
            let mag = v.unsigned_abs();
            let lo = mag as u64;
            let hi = (mag >> 64) as u64;
            let limbs: &[u64] = if hi == 0 { &[lo] } else { &[lo, hi] };
            heap.alloc_bigint(sign, limbs)
                .unwrap_or_else(|_| Word::atom(builtin_atom::ALLOC_FAILED))
        }
    }
}

fn try_fold_source<R, M, C>(
    sched: &HeartbeatScheduler,
    src: WordSliceSource<'_>,
    map: &M,
    combine: &C,
) -> Result<R, FastFoldErr>
where
    R: Send,
    M: Fn(&Word) -> Result<R, FastFoldErr> + Sync,
    C: Fn(R, R) -> Result<R, FastFoldErr> + Sync,
{
    sched.scope(|ctx| match src {
        WordSliceSource::Flat(items) => {
            try_par_fold_map_scaled(ctx, items, ctx.min_grain(), 1, map, combine)
        }
        WordSliceSource::Chunks(leaves) => {
            let chunk_grain = ctx.min_grain().div_ceil(PVEC_BRANCH).max(1);
            try_par_fold_map_scaled(
                ctx,
                leaves,
                chunk_grain,
                PVEC_BRANCH,
                &|chunk| try_reduce_canonical_leaf(chunk, map, combine),
                combine,
            )
        }
    })
}

/// Fused single-pass checked parallel reduction over flat `&[Word]` or radix-32
/// `PVec` leaf slices, rejecting any non-homogeneous element or integer overflow
/// so the caller can run the exact slow-path atom/BigInt/type-error classifier.
pub(crate) fn try_reduce_source_checked(
    sched: &HeartbeatScheduler,
    src: WordSliceSource<'_>,
    kind: ElemKind,
    cfg: ParFoldCfg,
) -> Result<FoldOut, FastFoldErr> {
    match kind {
        ElemKind::F64 => reduce_f64_checked(sched, src, cfg).map(|v| FoldOut::Word(Word::f64(v))),
        ElemKind::Int => reduce_i64_checked(sched, src, cfg.op),
        ElemKind::Bool => {
            reduce_bool_checked(sched, src, cfg.op).map(|b| FoldOut::Word(Word::bool(b)))
        }
    }
}

fn reduce_f64_checked(
    sched: &HeartbeatScheduler,
    src: WordSliceSource<'_>,
    cfg: ParFoldCfg,
) -> Result<f64, FastFoldErr> {
    match cfg.policy {
        par_fold_policy::COMPENSATED_F64 => try_fold_source(
            sched,
            src,
            &|w| {
                w.as_f64()
                    .map(NeumaierPair::from_f64)
                    .ok_or(FastFoldErr::NonHomogeneous)
            },
            &|a, b| Ok(a.combine(b)),
        )
        .map(NeumaierPair::finish),
        par_fold_policy::EXACT_F64 => try_fold_source(
            sched,
            src,
            &|w| {
                w.as_f64()
                    .map(ExactF64Acc::from_f64)
                    .ok_or(FastFoldErr::NonHomogeneous)
            },
            &|a, b| Ok(a.combine(&b)),
        )
        .map(|acc| acc.to_f64()),
        _ => {
            let op = decode_f64_op(cfg.op).unwrap_or(F64ReduceOp::Add);
            try_fold_source(
                sched,
                src,
                &|w| w.as_f64().map(canon_f64).ok_or(FastFoldErr::NonHomogeneous),
                &|a, b| Ok(op.apply(a, b)),
            )
        }
    }
}

fn reduce_i64_checked(
    sched: &HeartbeatScheduler,
    src: WordSliceSource<'_>,
    op: u8,
) -> Result<FoldOut, FastFoldErr> {
    if op == par_fold_op::ADD {
        return try_fold_source(
            sched,
            src,
            &|w| {
                w.as_int()
                    .map(i128::from)
                    .ok_or(FastFoldErr::NonHomogeneous)
            },
            &|a, b| a.checked_add(b).ok_or(FastFoldErr::Overflow),
        )
        .map(FoldOut::Int128);
    }
    if op == par_fold_op::MUL {
        return try_fold_source(
            sched,
            src,
            &|w| w.as_int().ok_or(FastFoldErr::NonHomogeneous),
            &|a, b| a.checked_mul(b).ok_or(FastFoldErr::Overflow),
        )
        .map(|v| FoldOut::Word(Word::int(v)));
    }
    try_fold_source(
        sched,
        src,
        &|w| w.as_int().ok_or(FastFoldErr::NonHomogeneous),
        &|a, b| Ok(apply_i64_infallible(op, a, b)),
    )
    .map(|v| FoldOut::Word(Word::int(v)))
}

#[inline]
pub(crate) fn apply_i64_infallible(op: u8, a: i64, b: i64) -> i64 {
    match op {
        par_fold_op::MIN => a.min(b),
        par_fold_op::MAX => a.max(b),
        par_fold_op::BIT_AND => a & b,
        par_fold_op::BIT_OR => a | b,
        _ => a ^ b,
    }
}

fn reduce_bool_checked(
    sched: &HeartbeatScheduler,
    src: WordSliceSource<'_>,
    op: u8,
) -> Result<bool, FastFoldErr> {
    let is_and = op == par_fold_op::AND;
    try_fold_source(
        sched,
        src,
        &|w| w.as_bool().ok_or(FastFoldErr::NonHomogeneous),
        &|a, b| Ok(if is_and { a && b } else { a || b }),
    )
}

pub(crate) fn reduce_range_inner(
    ctx: &mut RtContext,
    coll: Word,
    cfg: ParFoldCfg,
) -> Result<FoldOut, RtError> {
    if cfg.policy != par_fold_policy::CANONICAL_TREE
        || matches!(cfg.carrier, par_fold_carrier::F64 | par_fold_carrier::BOOL)
        || matches!(cfg.op, par_fold_op::AND | par_fold_op::OR)
    {
        return Ok(FoldOut::Word(Word::atom(cfg.type_err_atom)));
    }
    let body = ctx.heap.range_body_inner(coll)?;
    let Some(len_u128) = ctx.heap.range_len_inner(coll)? else {
        return Ok(FoldOut::Word(Word::atom(cfg.type_err_atom)));
    };
    if len_u128 == 0 {
        return Ok(FoldOut::Word(empty_result_word(cfg)));
    }
    let Ok(len) = usize::try_from(len_u128) else {
        return Ok(FoldOut::Word(Word::atom(builtin_atom::INT_OVERFLOW)));
    };
    let w = resolve_par_fold_workers(ctx.par_fold_workers(), cfg.req_workers, len);
    let Ok(sched) = RtContext::ensure_par_fold_scheduler(&mut ctx.par_fold_sched, w) else {
        return Ok(FoldOut::Word(Word::atom(builtin_atom::ALLOC_FAILED)));
    };
    let (start, step, op) = (i128::from(body.start), i128::from(body.step), cfg.op);
    Ok(sched.scope(|wctx| {
        if op == par_fold_op::ADD {
            match par_fold_range_ctx(wctx, start, step, len, &|v| v, &|a, b| {
                a.checked_add(b).ok_or(())
            }) {
                Ok(v) => FoldOut::Int128(v),
                Err(()) => FoldOut::Word(Word::atom(builtin_atom::INT_OVERFLOW)),
            }
        } else {
            let combine = |a: i64, b: i64| -> Result<i64, ()> {
                if op == par_fold_op::MUL {
                    a.checked_mul(b).ok_or(())
                } else {
                    Ok(apply_i64_infallible(op, a, b))
                }
            };
            match par_fold_range_ctx(wctx, start, step, len, &|v| v as i64, &combine) {
                Ok(v) => FoldOut::Word(Word::int(v)),
                Err(()) => FoldOut::Word(Word::atom(builtin_atom::INT_OVERFLOW)),
            }
        }
    }))
}

#[derive(Clone, Copy)]
enum RangeFrame<R: Copy> {
    RightPending(i128, usize),
    LeftReady(R),
}

fn reduce_range_leaf<R, L, C>(
    start: i128,
    step: i128,
    len: usize,
    leaf: &L,
    combine: &C,
) -> Result<R, ()>
where
    R: Copy,
    L: Fn(i128) -> R,
    C: Fn(R, R) -> Result<R, ()>,
{
    let mut blocks: [Option<R>; MAX_CANON_DEPTH] = [None; MAX_CANON_DEPTH];
    let mut mask = 0u64;
    let mut val = start;
    for _ in 0..len - 1 {
        let mut cur = leaf(val);
        val += step;
        let mut h = 0usize;
        while (mask >> h) & 1 != 0 {
            mask &= !(1u64 << h);
            if let Some(prev) = blocks[h].take() {
                cur = combine(prev, cur)?;
            }
            h += 1;
        }
        blocks[h] = Some(cur);
        mask |= 1u64 << h;
    }
    let mut cur = leaf(val);
    let mut h = 0usize;
    while (mask >> h) & 1 != 0 {
        mask &= !(1u64 << h);
        if let Some(prev) = blocks[h].take() {
            cur = combine(prev, cur)?;
        }
        h += 1;
    }
    while mask != 0 {
        let k = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        if let Some(prev) = blocks[k].take() {
            cur = combine(prev, cur)?;
        }
    }
    Ok(cur)
}

fn par_fold_range_ctx<R, L, C>(
    ctx: &WorkerCtx<'_>,
    start: i128,
    step: i128,
    len: usize,
    leaf: &L,
    combine: &C,
) -> Result<R, ()>
where
    R: Copy + Send,
    L: Fn(i128) -> R + Sync,
    C: Fn(R, R) -> Result<R, ()> + Sync,
{
    let grain = ctx.min_grain();
    let mut frames: [Option<RangeFrame<R>>; MAX_CANON_DEPTH] = [None; MAX_CANON_DEPTH];
    let mut sp = 0usize;
    let (mut cur_start, mut cur_len) = (start, len);
    loop {
        let mut cur_val = loop {
            if cur_len <= grain {
                break reduce_range_leaf(cur_start, step, cur_len, leaf, combine)?;
            }
            let p = canonical_tree_split(cur_len);
            let r_start = cur_start + step * (p as i128);
            let r_len = cur_len - p;
            if ctx.should_promote_coarse(r_len) {
                let (lo, ro) = ctx.join_forced_promote(
                    |c| par_fold_range_ctx(c, cur_start, step, p, leaf, combine),
                    |c| par_fold_range_ctx(c, r_start, step, r_len, leaf, combine),
                );
                break combine(lo?, ro?)?;
            }
            ctx.record_inline_join();
            frames[sp] = Some(RangeFrame::RightPending(r_start, r_len));
            sp += 1;
            cur_len = p;
        };
        loop {
            if sp == 0 {
                return Ok(cur_val);
            }
            sp -= 1;
            if let Some(frame) = frames[sp].take() {
                match frame {
                    RangeFrame::LeftReady(lv) => cur_val = combine(lv, cur_val)?,
                    RangeFrame::RightPending(rs, rl) => {
                        frames[sp] = Some(RangeFrame::LeftReady(cur_val));
                        sp += 1;
                        cur_start = rs;
                        cur_len = rl;
                        break;
                    }
                }
            }
        }
    }
}

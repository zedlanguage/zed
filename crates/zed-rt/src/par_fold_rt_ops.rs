//! Per-carrier canonical-tree kernels (`f64`, `i64`/`i128`, `bool`, and
//! `Range`) backing [`crate::par_fold_rt`], generic over a [`FoldExec`] and
//! dispatched through a static [`FoldBackend`] executor-selection policy.
//!
//! [`PooledBackend`] runs every reduction below the calibrated work quantum
//! (`resolve_par_fold_workers(..) == 1`) on [`SerialFold`] with zero scheduler
//! construction, zero task spawns, and zero heap allocation, and only builds or
//! reuses the cached [`crate::HeartbeatScheduler`] for larger reductions.
//! [`SerialBackend`] never references the scheduler at all, so
//! `SchedulerModel::SerialCooperative` executables link zero thread-pool code.

#![forbid(unsafe_code)]

use crate::heap::{ObjTag, RtError, RtHeap};
use crate::heartbeat::HeartbeatScheduler;
use crate::pam_f64::ExactF64Acc;
use crate::pam_monoid::canon_f64;
use crate::par_fold::{F64ReduceOp, NeumaierPair};
use crate::par_fold_exec::{FoldExec, SerialFold, WordSliceSource};
use crate::par_fold_rt::{
    ParFoldCfg, decode_f64_op, empty_result_word, par_fold_carrier, par_fold_op, par_fold_policy,
    resolve_par_fold_workers,
};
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
        ElemKind::Bool => matches!(
            op,
            par_fold_op::AND | par_fold_op::OR | par_fold_op::PAR_AND | par_fold_op::PAR_OR
        ),
    }
}

/// Static executor-selection policy shared by one C-ABI fold entrypoint family.
pub(crate) trait FoldBackend {
    /// Runs the checked carrier kernel for `kind` over the `len`-element `src`.
    fn reduce_checked(
        slot: &mut ParFoldSchedSlot,
        ctx_workers: Option<u32>,
        len: usize,
        src: WordSliceSource<'_>,
        kind: ElemKind,
        cfg: ParFoldCfg,
    ) -> Result<FoldOut, FastFoldErr>;

    /// Reduces the `len >= 1` arithmetic range `start + i * step`.
    fn reduce_range(
        slot: &mut ParFoldSchedSlot,
        ctx_workers: Option<u32>,
        cfg: ParFoldCfg,
        start: i128,
        step: i128,
        len: usize,
    ) -> FoldOut;

    /// Dispatches a flat unboxed array fold through either the zero-scheduler
    /// serial leaf (`serial`) or the pooled heartbeat scheduler (`pooled`).
    fn run_flat<F, G>(
        slot: &mut ParFoldSchedSlot,
        ctx_workers: Option<u32>,
        len: usize,
        cfg: ParFoldCfg,
        serial: F,
        pooled: G,
    ) -> FoldOut
    where
        F: FnOnce() -> FoldOut,
        G: FnOnce(&HeartbeatScheduler) -> FoldOut;
}

/// Quantum-gated backend: inline [`SerialFold`] below the work quantum, cached
/// heartbeat work-stealing scheduler above it.
pub(crate) struct PooledBackend;

impl FoldBackend for PooledBackend {
    fn reduce_checked(
        slot: &mut ParFoldSchedSlot,
        ctx_workers: Option<u32>,
        len: usize,
        src: WordSliceSource<'_>,
        kind: ElemKind,
        cfg: ParFoldCfg,
    ) -> Result<FoldOut, FastFoldErr> {
        let workers = resolve_par_fold_workers(ctx_workers, cfg.req_workers, len);
        if workers <= 1 {
            return try_reduce_source_checked(&SerialFold, src, kind, cfg);
        }
        match RtContext::ensure_par_fold_scheduler(slot, workers) {
            Ok(sched) => try_reduce_source_checked(sched, src, kind, cfg),
            Err(_) => Ok(FoldOut::Word(Word::atom(builtin_atom::ALLOC_FAILED))),
        }
    }

    fn reduce_range(
        slot: &mut ParFoldSchedSlot,
        ctx_workers: Option<u32>,
        cfg: ParFoldCfg,
        start: i128,
        step: i128,
        len: usize,
    ) -> FoldOut {
        let workers = resolve_par_fold_workers(ctx_workers, cfg.req_workers, len);
        if workers <= 1 {
            return fold_range_with(&SerialFold, cfg.op, start, step, len);
        }
        match RtContext::ensure_par_fold_scheduler(slot, workers) {
            Ok(sched) => fold_range_with(sched, cfg.op, start, step, len),
            Err(_) => FoldOut::Word(Word::atom(builtin_atom::ALLOC_FAILED)),
        }
    }

    fn run_flat<F, G>(
        slot: &mut ParFoldSchedSlot,
        ctx_workers: Option<u32>,
        len: usize,
        cfg: ParFoldCfg,
        serial: F,
        pooled: G,
    ) -> FoldOut
    where
        F: FnOnce() -> FoldOut,
        G: FnOnce(&HeartbeatScheduler) -> FoldOut,
    {
        let workers = resolve_par_fold_workers(ctx_workers, cfg.req_workers, len);
        if workers <= 1 {
            return serial();
        }
        match RtContext::ensure_par_fold_scheduler(slot, workers) {
            Ok(sched) => pooled(sched),
            Err(_) => FoldOut::Word(Word::atom(builtin_atom::ALLOC_FAILED)),
        }
    }
}

/// `SchedulerModel::SerialCooperative` backend: always [`SerialFold`], with zero
/// references to the heartbeat scheduler, thread pool, or work-stealing deques.
pub(crate) struct SerialBackend;

impl FoldBackend for SerialBackend {
    fn reduce_checked(
        _slot: &mut ParFoldSchedSlot,
        _ctx_workers: Option<u32>,
        _len: usize,
        src: WordSliceSource<'_>,
        kind: ElemKind,
        cfg: ParFoldCfg,
    ) -> Result<FoldOut, FastFoldErr> {
        try_reduce_source_checked(&SerialFold, src, kind, cfg)
    }

    fn reduce_range(
        _slot: &mut ParFoldSchedSlot,
        _ctx_workers: Option<u32>,
        cfg: ParFoldCfg,
        start: i128,
        step: i128,
        len: usize,
    ) -> FoldOut {
        fold_range_with(&SerialFold, cfg.op, start, step, len)
    }

    fn run_flat<F, G>(
        _slot: &mut ParFoldSchedSlot,
        _ctx_workers: Option<u32>,
        _len: usize,
        _cfg: ParFoldCfg,
        serial: F,
        _pooled: G,
    ) -> FoldOut
    where
        F: FnOnce() -> FoldOut,
        G: FnOnce(&HeartbeatScheduler) -> FoldOut,
    {
        serial()
    }
}

pub(crate) fn try_reduce_pvec_leaves<B: FoldBackend>(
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
    let src = WordSliceSource::Chunks(leaves);
    B::reduce_checked(sched_cache, ctx_workers, len, src, kind, cfg).ok()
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

/// Fused single-pass checked reduction over flat `&[Word]` or radix-32 `PVec`
/// leaf slices, rejecting any non-homogeneous element or integer overflow so
/// the caller can run the exact slow-path atom/BigInt/type-error classifier.
pub(crate) fn try_reduce_source_checked<X: FoldExec>(
    exec: &X,
    src: WordSliceSource<'_>,
    kind: ElemKind,
    cfg: ParFoldCfg,
) -> Result<FoldOut, FastFoldErr> {
    match kind {
        ElemKind::F64 => reduce_f64_checked(exec, src, cfg).map(|v| FoldOut::Word(Word::f64(v))),
        ElemKind::Int => reduce_i64_checked(exec, src, cfg.op),
        ElemKind::Bool => {
            reduce_bool_checked(exec, src, cfg.op).map(|b| FoldOut::Word(Word::bool(b)))
        }
    }
}

fn reduce_f64_checked<X: FoldExec>(
    exec: &X,
    src: WordSliceSource<'_>,
    cfg: ParFoldCfg,
) -> Result<f64, FastFoldErr> {
    match cfg.policy {
        par_fold_policy::COMPENSATED_F64 => exec
            .try_fold(
                src,
                &|w| {
                    w.as_f64()
                        .map(NeumaierPair::from_f64)
                        .ok_or(FastFoldErr::NonHomogeneous)
                },
                &|a, b| Ok(a.combine(b)),
            )
            .map(NeumaierPair::finish),
        par_fold_policy::EXACT_F64 => exec
            .try_fold(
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
            exec.try_fold(
                src,
                &|w| w.as_f64().map(canon_f64).ok_or(FastFoldErr::NonHomogeneous),
                &|a, b| Ok(op.apply(a, b)),
            )
        }
    }
}

fn reduce_i64_checked<X: FoldExec>(
    exec: &X,
    src: WordSliceSource<'_>,
    op: u8,
) -> Result<FoldOut, FastFoldErr> {
    if op == par_fold_op::ADD {
        return exec
            .try_fold(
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
        return exec
            .try_fold(
                src,
                &|w| w.as_int().ok_or(FastFoldErr::NonHomogeneous),
                &|a, b| a.checked_mul(b).ok_or(FastFoldErr::Overflow),
            )
            .map(|v| FoldOut::Word(Word::int(v)));
    }
    exec.try_fold(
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

fn reduce_bool_checked<X: FoldExec>(
    exec: &X,
    src: WordSliceSource<'_>,
    op: u8,
) -> Result<bool, FastFoldErr> {
    let is_and = op == par_fold_op::AND;
    exec.try_fold(
        src,
        &|w| w.as_bool().ok_or(FastFoldErr::NonHomogeneous),
        &|a, b| Ok(if is_and { a && b } else { a || b }),
    )
}

pub(crate) fn reduce_range_inner<B: FoldBackend>(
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
    let (start, step) = (i128::from(body.start), i128::from(body.step));
    let workers = ctx.par_fold_workers();
    Ok(B::reduce_range(
        &mut ctx.par_fold_sched,
        workers,
        cfg,
        start,
        step,
        len,
    ))
}

fn fold_range_with<X: FoldExec>(exec: &X, op: u8, start: i128, step: i128, len: usize) -> FoldOut {
    if op == par_fold_op::ADD {
        return match exec
            .try_fold_range(start, step, len, &|v| v, &|a, b| a.checked_add(b).ok_or(()))
        {
            Ok(v) => FoldOut::Int128(v),
            Err(()) => FoldOut::Word(Word::atom(builtin_atom::INT_OVERFLOW)),
        };
    }
    let combine = |a: i64, b: i64| -> Result<i64, ()> {
        if op == par_fold_op::MUL {
            a.checked_mul(b).ok_or(())
        } else {
            Ok(apply_i64_infallible(op, a, b))
        }
    };
    match exec.try_fold_range(start, step, len, &|v| v as i64, &combine) {
        Ok(v) => FoldOut::Word(Word::int(v)),
        Err(()) => FoldOut::Word(Word::atom(builtin_atom::INT_OVERFLOW)),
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

pub(crate) fn reduce_words_slow(heap: &RtHeap, items: &[Word], cfg: ParFoldCfg) -> FoldOut {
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

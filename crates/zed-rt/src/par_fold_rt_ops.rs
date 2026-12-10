//! Per-carrier parallel canonical-tree kernels (`f64`, `i64`/`i128`, `bool`, and
//! `Range`) backing [`crate::par_fold_rt`].

#![forbid(unsafe_code)]

use crate::heap::{RtError, RtHeap};
use crate::heartbeat::{HeartbeatScheduler, WorkerCtx, canonical_tree_split};
use crate::pam_f64::ExactF64Acc;
use crate::pam_monoid::canon_f64;
use crate::par_fold::{F64ReduceOp, MAX_CANON_DEPTH, NeumaierPair, par_fold_map, try_par_fold_map};
use crate::par_fold_rt::{
    ParFoldCfg, decode_f64_op, empty_result_word, par_fold_carrier, par_fold_op, par_fold_policy,
    resolve_par_fold_workers,
};
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom};

pub(crate) enum FoldOut {
    Word(Word),
    Int128(i128),
    RetainAtom(Word),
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

pub(crate) fn reduce_f64_words(sched: &HeartbeatScheduler, items: &[Word], cfg: ParFoldCfg) -> f64 {
    match cfg.policy {
        par_fold_policy::COMPENSATED_F64 => par_fold_map(
            sched,
            items,
            NeumaierPair::from_f64(-0.0),
            &|w| NeumaierPair::from_f64(w.as_f64().unwrap_or(0.0)),
            &NeumaierPair::combine,
        )
        .finish(),
        par_fold_policy::EXACT_F64 => par_fold_map(
            sched,
            items,
            ExactF64Acc::identity(),
            &|w| ExactF64Acc::from_f64(w.as_f64().unwrap_or(0.0)),
            &|a, b| a.combine(&b),
        )
        .to_f64(),
        _ => {
            let op = decode_f64_op(cfg.op).unwrap_or(F64ReduceOp::Add);
            par_fold_map(
                sched,
                items,
                op.empty_identity().unwrap_or(0.0),
                &|w| canon_f64(w.as_f64().unwrap_or(0.0)),
                &|a, b| op.apply(a, b),
            )
        }
    }
}

pub(crate) fn reduce_i64_words(sched: &HeartbeatScheduler, items: &[Word], op: u8) -> FoldOut {
    if op == par_fold_op::ADD {
        return match try_par_fold_map(
            sched,
            items,
            0i128,
            &|w| Ok(i128::from(w.as_int().unwrap_or(0))),
            &|a, b| a.checked_add(b).ok_or(()),
        ) {
            Ok(v) => FoldOut::Int128(v),
            Err(()) => FoldOut::Word(Word::atom(builtin_atom::INT_OVERFLOW)),
        };
    }
    if op == par_fold_op::MUL {
        return match try_par_fold_map(
            sched,
            items,
            1i64,
            &|w| Ok(w.as_int().unwrap_or(0)),
            &|a, b| a.checked_mul(b).ok_or(()),
        ) {
            Ok(v) => FoldOut::Word(Word::int(v)),
            Err(()) => FoldOut::Word(Word::atom(builtin_atom::INT_OVERFLOW)),
        };
    }
    let val = par_fold_map(sched, items, 0i64, &|w| w.as_int().unwrap_or(0), &|a, b| {
        apply_i64_infallible(op, a, b)
    });
    FoldOut::Word(Word::int(val))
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

pub(crate) fn reduce_bool_words(sched: &HeartbeatScheduler, items: &[Word], op: u8) -> bool {
    let is_and = op == par_fold_op::AND;
    par_fold_map(
        sched,
        items,
        is_and,
        &|w| w.as_bool().unwrap_or(false),
        &|a, b| if is_and { a && b } else { a || b },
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
            match par_fold_range_ctx(wctx, start, step, len, &Ok, &|a, b| {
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
            match par_fold_range_ctx(
                wctx,
                start,
                step,
                len,
                &|v| i64::try_from(v).map_err(|_| ()),
                &combine,
            ) {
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
    L: Fn(i128) -> Result<R, ()> + Sync,
    C: Fn(R, R) -> Result<R, ()> + Sync,
{
    let mut frames: [Option<RangeFrame<R>>; MAX_CANON_DEPTH] = [None; MAX_CANON_DEPTH];
    let mut sp = 0usize;
    let (mut cur_start, mut cur_len) = (start, len);
    loop {
        let mut cur_val = loop {
            if cur_len <= 1 {
                break leaf(cur_start)?;
            }
            let p = canonical_tree_split(cur_len);
            let r_start = cur_start + step * (p as i128);
            let r_len = cur_len - p;
            if ctx.should_promote() {
                let (lo, ro) = ctx.join_forced_promote(
                    |c| par_fold_range_ctx(c, cur_start, step, p, leaf, combine),
                    |c| par_fold_range_ctx(c, r_start, step, r_len, leaf, combine),
                );
                break combine(lo?, ro?)?;
            }
            ctx.pool().record_inline_join();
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

//! Zero-copy canonical-tree reductions over flat unboxed `i64`/`f64` arrays
//! ([`crate::ObjTag::FlatI64`], [`crate::ObjTag::FlatF64`]), dispatched through
//! [`FoldBackend`] so sub-quantum and single-core builds run zero-allocation
//! inline serial leaves without referencing the heartbeat thread pool.

#![forbid(unsafe_code)]

use crate::heap::RtError;
use crate::pam_f64::ExactF64Acc;
use crate::pam_monoid::canon_f64;
use crate::par_fold::{
    F64ReduceOp, NeumaierPair, par_fold_f64_canonical, par_fold_f64_compensated,
    par_fold_f64_exact, reduce_canonical_leaf, try_par_fold_map_scaled, try_reduce_canonical_leaf,
};
use crate::par_fold_rt::{
    ParFoldCfg, decode_f64_op, empty_result_word, par_fold_carrier, par_fold_op, par_fold_policy,
};
use crate::par_fold_rt_ops::{
    ElemKind, FoldBackend, FoldOut, apply_i64_infallible, op_valid_for_kind,
};
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom};

fn validate_flat_cfg(cfg: ParFoldCfg, kind: ElemKind, want_carrier: u8) -> bool {
    (cfg.carrier == par_fold_carrier::AUTO || cfg.carrier == want_carrier)
        && op_valid_for_kind(cfg.op, cfg.policy, kind)
}

fn reduce_flat_i64_serial(slice: &[i64], op: u8) -> FoldOut {
    if op == par_fold_op::ADD {
        return match try_reduce_canonical_leaf(slice, &|&x| Ok(i128::from(x)), &|a, b| {
            a.checked_add(b).ok_or(())
        }) {
            Ok(v) => FoldOut::Int128(v),
            Err(()) => FoldOut::Word(Word::atom(builtin_atom::INT_OVERFLOW)),
        };
    }
    let comb = |a: i64, b: i64| {
        if op == par_fold_op::MUL {
            a.checked_mul(b).ok_or(())
        } else {
            Ok(apply_i64_infallible(op, a, b))
        }
    };
    match try_reduce_canonical_leaf(slice, &|&x| Ok(x), &comb) {
        Ok(v) => FoldOut::Word(Word::int(v)),
        Err(()) => FoldOut::Word(Word::atom(builtin_atom::INT_OVERFLOW)),
    }
}

fn reduce_flat_f64_serial(slice: &[f64], cfg: ParFoldCfg) -> FoldOut {
    let val = match cfg.policy {
        par_fold_policy::COMPENSATED_F64 => reduce_canonical_leaf(
            slice,
            &|&x| NeumaierPair::from_f64(canon_f64(x)),
            &NeumaierPair::combine,
        )
        .finish(),
        par_fold_policy::EXACT_F64 => {
            let mut acc = ExactF64Acc::default();
            for &x in slice {
                acc.add_f64(canon_f64(x));
            }
            acc.finish()
        }
        _ => {
            let op = decode_f64_op(cfg.op).unwrap_or(F64ReduceOp::Add);
            reduce_canonical_leaf(slice, &|&x| canon_f64(x), &|a, b| op.apply(a, b))
        }
    };
    FoldOut::Word(Word::f64(val))
}

/// Zero-copy canonical-tree reduction over [`crate::ObjTag::FlatI64`] (`&[i64]`).
pub(crate) fn reduce_flat_i64_inner<B: FoldBackend>(
    ctx: &mut RtContext,
    coll: Word,
    cfg: ParFoldCfg,
) -> Result<FoldOut, RtError> {
    let slice = ctx.heap.flat_i64_slice_inner(coll)?;
    if slice.is_empty() {
        return Ok(FoldOut::Word(empty_result_word(cfg)));
    }
    if !validate_flat_cfg(cfg, ElemKind::Int, par_fold_carrier::INT) {
        return Ok(FoldOut::Word(Word::atom(cfg.type_err_atom)));
    }
    let workers = ctx.par_fold_workers();
    let op = cfg.op;
    Ok(B::run_flat(
        &mut ctx.par_fold_sched,
        workers,
        slice.len(),
        cfg,
        || reduce_flat_i64_serial(slice, op),
        |sched| {
            sched.scope(|wc| {
                let g = wc.min_grain();
                if op == par_fold_op::ADD {
                    return match try_par_fold_map_scaled(
                        wc,
                        slice,
                        g,
                        1,
                        &|&x| Ok(i128::from(x)),
                        &|a, b| a.checked_add(b).ok_or(()),
                    ) {
                        Ok(v) => FoldOut::Int128(v),
                        Err(()) => FoldOut::Word(Word::atom(builtin_atom::INT_OVERFLOW)),
                    };
                }
                let comb = |a: i64, b: i64| {
                    if op == par_fold_op::MUL {
                        a.checked_mul(b).ok_or(())
                    } else {
                        Ok(apply_i64_infallible(op, a, b))
                    }
                };
                match try_par_fold_map_scaled(wc, slice, g, 1, &|&x| Ok(x), &comb) {
                    Ok(v) => FoldOut::Word(Word::int(v)),
                    Err(()) => FoldOut::Word(Word::atom(builtin_atom::INT_OVERFLOW)),
                }
            })
        },
    ))
}

/// Zero-copy canonical-tree reduction over [`crate::ObjTag::FlatF64`] (`&[f64]`).
pub(crate) fn reduce_flat_f64_inner<B: FoldBackend>(
    ctx: &mut RtContext,
    coll: Word,
    cfg: ParFoldCfg,
) -> Result<FoldOut, RtError> {
    let slice = ctx.heap.flat_f64_slice_inner(coll)?;
    if slice.is_empty() {
        return Ok(FoldOut::Word(empty_result_word(cfg)));
    }
    if !validate_flat_cfg(cfg, ElemKind::F64, par_fold_carrier::F64) {
        return Ok(FoldOut::Word(Word::atom(cfg.type_err_atom)));
    }
    let workers = ctx.par_fold_workers();
    Ok(B::run_flat(
        &mut ctx.par_fold_sched,
        workers,
        slice.len(),
        cfg,
        || reduce_flat_f64_serial(slice, cfg),
        |sched| {
            let val = match cfg.policy {
                par_fold_policy::COMPENSATED_F64 => par_fold_f64_compensated(sched, slice),
                par_fold_policy::EXACT_F64 => par_fold_f64_exact(sched, slice),
                _ => par_fold_f64_canonical(
                    sched,
                    slice,
                    decode_f64_op(cfg.op).unwrap_or(F64ReduceOp::Add),
                )
                .unwrap_or(-0.0),
            };
            FoldOut::Word(Word::f64(val))
        },
    ))
}

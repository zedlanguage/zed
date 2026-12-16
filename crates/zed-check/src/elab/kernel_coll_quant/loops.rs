//! Iterator and short-circuit loop helpers for Wave Q1 kernel lowering.

use zed_intern::SymId;
use zed_kernel::{Prim, Term, TermId};
use zed_span::Span;

use crate::coll_ops::CollQuantCarrier;
use crate::elab::kernel_bridge::KernelLowerer;

use super::{kbool, kint, klet, kprim, kvar};

pub(super) fn prepare_kiter(
    ctx: &mut KernelLowerer<'_>,
    c_s: SymId,
    carrier: CollQuantCarrier,
    arity: u8,
    unbounded: bool,
    span: Span,
) -> (SymId, Option<TermId>, Option<TermId>) {
    match carrier {
        CollQuantCarrier::Array => {
            let cv = kvar(ctx, c_s, span);
            (c_s, None, Some(kprim(ctx, Prim::ArrayLen, vec![cv], span)))
        }
        CollQuantCarrier::Bytes => {
            let cv = kvar(ctx, c_s, span);
            (c_s, None, Some(kprim(ctx, Prim::BytesLen, vec![cv], span)))
        }
        CollQuantCarrier::Range => {
            if unbounded {
                (c_s, None, None)
            } else {
                let cv = kvar(ctx, c_s, span);
                (c_s, None, Some(kprim(ctx, Prim::Count, vec![cv], span)))
            }
        }
        CollQuantCarrier::Str => {
            let cv = kvar(ctx, c_s, span);
            (c_s, None, Some(kprim(ctx, Prim::StrLen, vec![cv], span)))
        }
        CollQuantCarrier::Map if arity == 2 => {
            let ks = ctx.fresh_sym();
            let cv = kvar(ctx, c_s, span);
            let bind = kprim(ctx, Prim::MapKeys, vec![cv], span);
            let kv = kvar(ctx, ks, span);
            let len = kprim(ctx, Prim::ArrayLen, vec![kv], span);
            (ks, Some(bind), Some(len))
        }
        CollQuantCarrier::Map | CollQuantCarrier::Set | CollQuantCarrier::IntervalSet => {
            let vs = ctx.fresh_sym();
            let cv = kvar(ctx, c_s, span);
            let bind = kprim(ctx, Prim::SeqOrderedValues, vec![cv], span);
            let vv = kvar(ctx, vs, span);
            let len = kprim(ctx, Prim::ArrayLen, vec![vv], span);
            (vs, Some(bind), Some(len))
        }
    }
}

pub(super) fn fetch_kiter_kv(
    ctx: &mut KernelLowerer<'_>,
    c_s: SymId,
    src_s: SymId,
    carrier: CollQuantCarrier,
    arity: u8,
    idx: TermId,
    span: Span,
) -> (TermId, TermId) {
    let idx_s = ctx.fresh_sym();
    let _ = idx_s;
    let sv = kvar(ctx, src_s, span);
    match carrier {
        CollQuantCarrier::Array => (idx, kprim(ctx, Prim::TupleGet, vec![sv, idx], span)),
        CollQuantCarrier::Bytes => (idx, kprim(ctx, Prim::BytesGet, vec![sv, idx], span)),
        CollQuantCarrier::Range => (idx, kprim(ctx, Prim::RangeGet, vec![sv, idx], span)),
        CollQuantCarrier::Str => (idx, kprim(ctx, Prim::StrCharAt, vec![sv, idx], span)),
        CollQuantCarrier::Map if arity == 2 => {
            let k = kprim(ctx, Prim::TupleGet, vec![sv, idx], span);
            let cv = kvar(ctx, c_s, span);
            let v = kprim(ctx, Prim::MapGet, vec![cv, k], span);
            (k, v)
        }
        CollQuantCarrier::Set => {
            let v = kprim(ctx, Prim::TupleGet, vec![sv, idx], span);
            (v, v)
        }
        CollQuantCarrier::Map | CollQuantCarrier::IntervalSet => {
            (idx, kprim(ctx, Prim::TupleGet, vec![sv, idx], span))
        }
    }
}

pub(super) fn emit_kbool_loop<F>(
    ctx: &mut KernelLowerer<'_>,
    len_opt: Option<TermId>,
    init_acc: bool,
    absorbing: bool,
    full_scan: bool,
    span: Span,
    step_fn: F,
) -> TermId
where
    F: FnOnce(&mut KernelLowerer<'_>, TermId) -> TermId,
{
    let init_v = kbool(ctx, init_acc, span);
    match len_opt {
        Some(len_t) => {
            let lim_s = ctx.fresh_sym();
            let (z, lv1, lv2) = (
                kint(ctx, 0, span),
                kvar(ctx, lim_s, span),
                kvar(ctx, lim_s, span),
            );
            let has_any = kprim(ctx, Prim::Lt, vec![z, lv1], span);
            let mut step_opt = Some(step_fn);
            let run_t = crate::elab::kernel_bridge_coll::emit_kcounted_gen(
                ctx,
                lv2,
                init_v,
                span,
                |c, idx, acc| {
                    let acc_s = c.fresh_sym();
                    let av1 = kvar(c, acc_s, span);
                    let Some(f) = step_opt.take() else {
                        return klet(c, acc_s, acc, av1, span);
                    };
                    let b_term = f(c, idx);
                    let combine_op = if absorbing { Prim::Or } else { Prim::And };
                    let next_v = kprim(c, combine_op, vec![av1, b_term], span);
                    let body = if full_scan {
                        next_v
                    } else {
                        let (av2, av3, abs_c) = (
                            kvar(c, acc_s, span),
                            kvar(c, acc_s, span),
                            kbool(c, absorbing, span),
                        );
                        let already = kprim(c, Prim::Eq, vec![av2, abs_c], span);
                        c.arena.alloc_spanned(
                            Term::If {
                                cond: already,
                                then_br: av3,
                                else_br: next_v,
                            },
                            span,
                        )
                    };
                    klet(c, acc_s, acc, body, span)
                },
            );
            let fallback = kbool(ctx, init_acc, span);
            let guarded = ctx.arena.alloc_spanned(
                Term::If {
                    cond: has_any,
                    then_br: run_t,
                    else_br: fallback,
                },
                span,
            );
            klet(ctx, lim_s, len_t, guarded, span)
        }
        None => {
            let max_lim = kint(ctx, 1_000_000, span);
            emit_kbool_loop(
                ctx,
                Some(max_lim),
                init_acc,
                absorbing,
                false,
                span,
                step_fn,
            )
        }
    }
}

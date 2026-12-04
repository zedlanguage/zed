//! Container (`Array`, `Map`) and union `OP_ENTER` phase arm builders for
//! [`super::rec_kernel`].

#![forbid(unsafe_code)]

use zed_kernel::{MatchArm as KMatchArm, Pattern as KPattern, Prim, Term, TermId, Value};
use zed_span::Span;

use crate::elab::kernel_bridge::KernelLowerer;
use crate::rec_fold::elab_shape::VariantDisc;

use super::gen_loop::{kint, klet, kprim, ktuple_get, kvar};
use super::rec_kernel::{OP_ARR_COLLECT, OP_ENTER, OP_MAP_COLLECT, StepSyms};
use super::rec_kernel_ops::{kpush_frame, tail_step};

pub(super) fn emit_kenter_array(
    ctx: &mut KernelLowerer<'_>,
    elem: u32,
    ssyms: StepSyms,
    span: Span,
) -> TermId {
    let (step_sym, wr_sym, r_sym, _, val_sym, _) = ssyms;
    let wr = kvar(wr_sym, span, ctx);
    let res = kvar(r_sym, span, ctx);
    let arr_v = kvar(val_sym, span, ctx);
    let empty_arr = kprim(Prim::SeqMake, Vec::new(), span, ctx);
    let len = kprim(Prim::ArrayLen, vec![arr_v], span, ctx);
    let non_empty = kprim(Prim::Gt, vec![len, kint(0, span, ctx)], span, ctx);
    let unit = ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span);

    let one = kint(1, span, ctx);
    let st = ctx.arena.alloc_spanned(Term::Tuple(vec![arr_v, one]), span);
    let w1 = kpush_frame(
        wr,
        OP_ARR_COLLECT,
        i64::from(elem),
        st,
        empty_arr,
        span,
        ctx,
    );
    let item0 = ktuple_get(arr_v, 0, span, ctx);
    let w2 = kpush_frame(w1, OP_ENTER, i64::from(elem), item0, unit, span, ctx);
    let then_br = tail_step(step_sym, w2, res, span, ctx);
    let pushed_e = kprim(Prim::ArrayPush, vec![res, empty_arr], span, ctx);
    let else_br = tail_step(step_sym, wr, pushed_e, span, ctx);
    ctx.arena.alloc_spanned(
        Term::If {
            cond: non_empty,
            then_br,
            else_br,
        },
        span,
    )
}

pub(super) fn emit_kenter_map(
    ctx: &mut KernelLowerer<'_>,
    vnode: u32,
    ssyms: StepSyms,
    span: Span,
) -> TermId {
    let (step_sym, wr_sym, r_sym, _, val_sym, _) = ssyms;
    let ks_sym = ctx.fresh_sym();
    let vs_sym = ctx.fresh_sym();
    let wr = kvar(wr_sym, span, ctx);
    let res = kvar(r_sym, span, ctx);
    let empty_map = kprim(Prim::MapMake, Vec::new(), span, ctx);
    let len = kprim(Prim::ArrayLen, vec![kvar(ks_sym, span, ctx)], span, ctx);
    let non_empty = kprim(Prim::Gt, vec![len, kint(0, span, ctx)], span, ctx);
    let unit = ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span);

    let ks_v = kvar(ks_sym, span, ctx);
    let vs_v = kvar(vs_sym, span, ctx);
    let one = kint(1, span, ctx);
    let st = ctx
        .arena
        .alloc_spanned(Term::Tuple(vec![ks_v, vs_v, one]), span);
    let w1 = kpush_frame(
        wr,
        OP_MAP_COLLECT,
        i64::from(vnode),
        st,
        empty_map,
        span,
        ctx,
    );
    let v0 = ktuple_get(vs_v, 0, span, ctx);
    let w2 = kpush_frame(w1, OP_ENTER, i64::from(vnode), v0, unit, span, ctx);
    let then_br = tail_step(step_sym, w2, res, span, ctx);
    let pushed_e = kprim(Prim::ArrayPush, vec![res, empty_map], span, ctx);
    let else_br = tail_step(step_sym, wr, pushed_e, span, ctx);
    let branch = ctx.arena.alloc_spanned(
        Term::If {
            cond: non_empty,
            then_br,
            else_br,
        },
        span,
    );
    let map_v = kvar(val_sym, span, ctx);
    let mv_arr = kprim(Prim::MapValues, vec![map_v], span, ctx);
    let b1 = klet(vs_sym, mv_arr, branch, span, ctx);
    let mk_arr = kprim(Prim::MapKeys, vec![map_v], span, ctx);
    klet(ks_sym, mk_arr, b1, span, ctx)
}

pub(super) fn emit_kenter_union(
    ctx: &mut KernelLowerer<'_>,
    arms: &[(VariantDisc, u32)],
    ssyms: StepSyms,
    span: Span,
) -> TermId {
    let (step_sym, wr_sym, r_sym, _, val_sym, _) = ssyms;
    let wr = kvar(wr_sym, span, ctx);
    let res = kvar(r_sym, span, ctx);
    let val = kvar(val_sym, span, ctx);
    let unit = ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span);
    let mut marms = Vec::with_capacity(arms.len() * 2 + 1);
    for &(ref disc, sub) in arms {
        if let VariantDisc::Atom(t) = *disc {
            let w = kpush_frame(wr, OP_ENTER, i64::from(sub), val, unit, span, ctx);
            let go = tail_step(step_sym, w, res, span, ctx);
            marms.push(KMatchArm {
                pattern: KPattern::Atom {
                    name: t,
                    payload: Vec::new(),
                },
                body: go,
            });
            marms.push(KMatchArm {
                pattern: KPattern::Atom {
                    name: t,
                    payload: vec![KPattern::Wildcard],
                },
                body: go,
            });
        }
    }
    let def_sub = arms.last().map_or(0, |&(_, s)| s);
    let def_w = kpush_frame(wr, OP_ENTER, i64::from(def_sub), val, unit, span, ctx);
    marms.push(KMatchArm {
        pattern: KPattern::Wildcard,
        body: tail_step(step_sym, def_w, res, span, ctx),
    });
    ctx.arena.alloc_spanned(
        Term::Match {
            scrutinee: val,
            arms: marms,
        },
        span,
    )
}

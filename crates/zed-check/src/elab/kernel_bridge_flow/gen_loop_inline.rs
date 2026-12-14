//! Cross-function faceted loop call inlining and `walk::frames[...]` active
//! self-lookback `zed-kernel` emitters backing [`super::gen_loop`].

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_kernel::{MatchArm as KMatchArm, Pattern as KPattern, Prim, Term, TermId, Value};
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{CallArg, ExprId};

use crate::atom_bubble::AtomBubblePolicy;
use crate::elab::kernel_bridge::{KernelLowerer, THIS_SYM};
use crate::elab::{ArgSource, ElabError, match_call_args};

use super::gen_loop::{kint, klet, kprim, kvar, lower_block_tail_loop_tuple};
use super::gen_loop_step_ops::LoopDefs;

pub(super) fn record_kloop_trace_syms(
    ctx: &mut KernelLowerer<'_>,
    loop_defs: &LoopDefs,
    t_sym: SymId,
    gv_syms: &[SymId],
    sl_syms: &[SymId],
    next_gv_syms: &[SymId],
    computed_primed: &[bool],
) {
    if let Some(sv_def) = loop_defs.step_var {
        ctx.record_def_trace_sym(sv_def, t_sym);
    }
    for (defs, &gv_sym) in loop_defs.gen_vars.iter().zip(gv_syms) {
        for &d in defs {
            ctx.record_def_trace_sym(d, gv_sym);
        }
    }
    for (&opt_def, &sl_sym) in loop_defs.step_locals.iter().zip(sl_syms) {
        if let Some(d) = opt_def {
            ctx.record_def_trace_sym(d, sl_sym);
        }
    }
    for ((&opt_p, &ns), &did_upd) in loop_defs
        .primed_gen_vars
        .iter()
        .zip(next_gv_syms)
        .zip(computed_primed)
    {
        if did_upd && let Some((_, pdef)) = opt_p {
            ctx.record_def_trace_sym(pdef, ns);
        }
    }
}

pub(super) fn lower_inlined_call_loop_tuple(
    ctx: &mut KernelLowerer<'_>,
    call_id: ExprId,
    callee_def: DefId,
    recv: Option<ExprId>,
    args: &[CallArg],
    loop_eid: ExprId,
    span: Span,
) -> Result<TermId, ElabError> {
    let Some(info) = ctx.func_infos.get(&callee_def).cloned() else {
        return Err(ElabError::UnsupportedExpr {
            kind: "missing callee for faceted loop call",
            span,
        });
    };
    let sources = match_call_args(&info.params, info.is_method, recv, args);
    let arg_terms = eval_inlined_call_args(ctx, sources)?;
    let bubbles = ctx
        .typed
        .call_arg_bubbles(call_id)
        .map(<[AtomBubblePolicy]>::to_vec);
    let mark = ctx.sym_undo.len();
    let param_syms = ctx.bind_func_params(&info.params, info.is_method);
    let inner_tup = lower_block_tail_loop_tuple(ctx, info.body, loop_eid, span)?;
    ctx.rollback_scope(mark);
    Ok(wrap_inlined_param_lets(
        ctx,
        &param_syms,
        &arg_terms,
        bubbles.as_deref(),
        inner_tup,
        span,
    ))
}

fn eval_inlined_call_args(
    ctx: &mut KernelLowerer<'_>,
    sources: Vec<ArgSource>,
) -> Result<Vec<TermId>, ElabError> {
    let mut out = Vec::with_capacity(sources.len());
    for src in sources {
        let t = match src {
            ArgSource::Expr(e) | ArgSource::Default(e) => ctx.lower_expr_iter(e)?,
            ArgSource::PreEvalKernel(term, _) => term,
            ArgSource::PreEvalZir(_, _) => continue,
            ArgSource::Pun { sym, span, .. } => {
                let s = ctx
                    .scope_syms
                    .get(&sym)
                    .copied()
                    .ok_or(ElabError::UnresolvedBinding { name: sym, span })?;
                kvar(s, span, ctx)
            }
        };
        out.push(t);
    }
    Ok(out)
}

fn wrap_inlined_param_lets(
    ctx: &mut KernelLowerer<'_>,
    param_syms: &[SymId],
    arg_terms: &[TermId],
    bubbles: Option<&[AtomBubblePolicy]>,
    mut body: TermId,
    span: Span,
) -> TermId {
    let empty_map = kprim(Prim::MapMake, Vec::new(), span, ctx);
    let zero = kint(0, span, ctx);
    for ((idx, &psym), &aterm) in param_syms.iter().enumerate().zip(arg_terms.iter()).rev() {
        let should_guard = bubbles
            .and_then(|bs| bs.get(idx))
            .is_some_and(|b| !matches!(b, AtomBubblePolicy::None));
        let guarded = if should_guard {
            let pv_err = kvar(psym, span, ctx);
            let err_tup = ctx
                .arena
                .alloc_spanned(Term::Tuple(vec![pv_err, zero, empty_map]), span);
            let pv_sc = kvar(psym, span, ctx);
            ctx.arena.alloc_spanned(
                Term::Match {
                    scrutinee: pv_sc,
                    arms: vec![
                        KMatchArm {
                            pattern: KPattern::AnyAtom(None),
                            body: err_tup,
                        },
                        KMatchArm {
                            pattern: KPattern::Wildcard,
                            body,
                        },
                    ],
                },
                span,
            )
        } else {
            body
        };
        let actual_sym = if psym == THIS_SYM { THIS_SYM } else { psym };
        body = klet(actual_sym, aterm, guarded, span, ctx);
    }
    body
}

pub(super) fn emit_kself_lookback_field(
    ctx: &mut KernelLowerer<'_>,
    loop_name: SymId,
    gv_idx: usize,
    field: SymId,
    idx_v: TermId,
    span: Span,
) -> TermId {
    let Some(act) = ctx
        .gen_state
        .active_loops
        .iter()
        .rev()
        .find(|a| a.loop_name == loop_name)
        .cloned()
    else {
        return kint(0, span, ctx);
    };
    let i_s = ctx.fresh_sym();
    let oob = ctx
        .arena
        .alloc_spanned(Term::Lit(Value::atom(act.oob_atom)), span);
    let lt_zero = kprim(
        Prim::Lt,
        vec![kvar(i_s, span, ctx), kint(0, span, ctx)],
        span,
        ctx,
    );
    let neg_br = emit_kneg_lookback_branch(ctx, act.neg_map_syms.get(gv_idx), i_s, oob, span);
    let lt_t = kprim(
        Prim::Lt,
        vec![kvar(i_s, span, ctx), kvar(act.cur_t_sym, span, ctx)],
        span,
        ctx,
    );
    let has_f = kprim(
        Prim::ContainsKey,
        vec![kvar(i_s, span, ctx), kvar(act.frames_sym, span, ctx)],
        span,
        ctx,
    );
    let ok_f = kprim(Prim::And, vec![lt_t, has_f], span, ctx);
    let fr = kprim(
        Prim::MapGet,
        vec![kvar(act.frames_sym, span, ctx), kvar(i_s, span, ctx)],
        span,
        ctx,
    );
    let fval = ctx
        .arena
        .alloc_spanned(Term::Field { target: fr, field }, span);
    let pos_br = ctx.arena.alloc_spanned(
        Term::If {
            cond: ok_f,
            then_br: fval,
            else_br: oob,
        },
        span,
    );
    let full = ctx.arena.alloc_spanned(
        Term::If {
            cond: lt_zero,
            then_br: neg_br,
            else_br: pos_br,
        },
        span,
    );
    klet(i_s, idx_v, full, span, ctx)
}

fn emit_kneg_lookback_branch(
    ctx: &mut KernelLowerer<'_>,
    neg_map_opt: Option<&Option<SymId>>,
    i_s: SymId,
    oob: TermId,
    span: Span,
) -> TermId {
    let Some(Some(nm)) = neg_map_opt else {
        return oob;
    };
    let has = kprim(
        Prim::ContainsKey,
        vec![kvar(i_s, span, ctx), kvar(*nm, span, ctx)],
        span,
        ctx,
    );
    let get = kprim(
        Prim::MapGet,
        vec![kvar(*nm, span, ctx), kvar(i_s, span, ctx)],
        span,
        ctx,
    );
    ctx.arena.alloc_spanned(
        Term::If {
            cond: has,
            then_br: get,
            else_br: oob,
        },
        span,
    )
}

pub(super) fn emit_kself_lookback_frame(
    ctx: &mut KernelLowerer<'_>,
    loop_name: SymId,
    idx_v: TermId,
    span: Span,
) -> TermId {
    let Some(act) = ctx
        .gen_state
        .active_loops
        .iter()
        .rev()
        .find(|a| a.loop_name == loop_name)
        .cloned()
    else {
        return kint(0, span, ctx);
    };
    let i_s = ctx.fresh_sym();
    let oob = ctx
        .arena
        .alloc_spanned(Term::Lit(Value::atom(act.oob_atom)), span);
    let lt_zero = kprim(
        Prim::Lt,
        vec![kvar(i_s, span, ctx), kint(0, span, ctx)],
        span,
        ctx,
    );
    let neg_br = emit_kneg_frame_record(ctx, &act, i_s, oob, span);
    let lt_t = kprim(
        Prim::Lt,
        vec![kvar(i_s, span, ctx), kvar(act.cur_t_sym, span, ctx)],
        span,
        ctx,
    );
    let has_f = kprim(
        Prim::ContainsKey,
        vec![kvar(i_s, span, ctx), kvar(act.frames_sym, span, ctx)],
        span,
        ctx,
    );
    let ok = kprim(Prim::And, vec![lt_t, has_f], span, ctx);
    let fr = kprim(
        Prim::MapGet,
        vec![kvar(act.frames_sym, span, ctx), kvar(i_s, span, ctx)],
        span,
        ctx,
    );
    let pos_br = ctx.arena.alloc_spanned(
        Term::If {
            cond: ok,
            then_br: fr,
            else_br: oob,
        },
        span,
    );
    let br = ctx.arena.alloc_spanned(
        Term::If {
            cond: lt_zero,
            then_br: neg_br,
            else_br: pos_br,
        },
        span,
    );
    klet(i_s, idx_v, br, span, ctx)
}

fn emit_kneg_frame_record(
    ctx: &mut KernelLowerer<'_>,
    act: &super::gen_loop::KActiveLoop,
    i_s: SymId,
    oob: TermId,
    span: Span,
) -> TermId {
    let mut vars: Vec<(SymId, usize)> = act.gen_var_idx.iter().map(|(&s, &i)| (s, i)).collect();
    vars.sort_unstable_by_key(|&(_, idx)| idx);
    let mut fields = Vec::with_capacity(vars.len());
    let mut cond_opt: Option<TermId> = None;
    for (gv_sym, gv_idx) in vars {
        if let Some(Some(nm)) = act.neg_map_syms.get(gv_idx) {
            let has = kprim(
                Prim::ContainsKey,
                vec![kvar(i_s, span, ctx), kvar(*nm, span, ctx)],
                span,
                ctx,
            );
            cond_opt = Some(match cond_opt {
                Some(prev) => kprim(Prim::And, vec![prev, has], span, ctx),
                None => has,
            });
            let v = kprim(
                Prim::MapGet,
                vec![kvar(*nm, span, ctx), kvar(i_s, span, ctx)],
                span,
                ctx,
            );
            fields.push((gv_sym, v));
        }
    }
    let Some(cond) = cond_opt else {
        return oob;
    };
    let rec = ctx.arena.alloc_spanned(Term::Record(fields), span);
    ctx.arena.alloc_spanned(
        Term::If {
            cond,
            then_br: rec,
            else_br: oob,
        },
        span,
    )
}

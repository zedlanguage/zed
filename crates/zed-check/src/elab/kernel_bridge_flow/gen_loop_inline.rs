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

#[cfg(test)]
mod d2_inline_edges {
    use super::*;
    use crate::elab::ArgSource;
    use crate::elab::block_elab::stdio_push::{stdio_push_port_sym, stmt_loop_push_or_emit};
    use crate::elab::kernel_bridge_flow::gen_loop::{eval_karg, try_enter_kgen_or_rec};
    use crate::{CheckConfig, check_module_source_with_config};
    use zed_intern::Interner;
    use zed_span::{BytePos, FileId};
    use zed_syntax::ast::{AstArena, Expr, ExprId, PushTarget, Stmt};

    #[test]
    fn self_lookback_and_stdio_gen_loop_edges() {
        let mut interner = Interner::new();
        let m = interner.intern("m");
        let out = interner.intern("stdout");
        let frames = interner.intern("frames");
        let bound = interner.intern("bound");
        let sp = Span::new(FileId(0), BytePos(0), BytePos(1));
        let mut ast = AstArena::new();
        let e = ast.alloc_expr(Expr::Bool(true), sp);
        let keyed = PushTarget {
            path: vec![out],
            port: None,
            keys: vec![e],
        };
        assert!(stdio_push_port_sym(&interner, &keyed).is_none());
        let tgt = PushTarget {
            path: vec![m],
            port: Some(out),
            keys: vec![],
        };
        let s_emit = ast.alloc_stmt(
            Stmt::Emit {
                target: Some(tgt),
                value: e,
            },
            sp,
        );
        assert!(stmt_loop_push_or_emit(&ast, &interner, s_emit).is_some());
        let (p, r, t) = check_module_source_with_config(
            FileId(0),
            "f() -> int = 1;",
            &mut interner,
            CheckConfig::default(),
        );
        let mut ctx = KernelLowerer::new(&p.arena, &r, &t, &interner);
        let zero = ctx.arena.alloc_spanned(Term::Lit(Value::Int(0.into())), sp);
        let _ = emit_kself_lookback_field(&mut ctx, m, 0, out, zero, sp);
        let _ = emit_kself_lookback_frame(&mut ctx, m, zero, sp);
        let mut work = Vec::new();
        let mut vals = Vec::new();
        assert!(
            eval_karg(
                &mut ctx,
                ArgSource::PreEvalZir(zed_zir::ValueId(0), None),
                &mut work,
                &mut vals
            )
            .is_ok()
        );
        let wf = Expr::WithFacet {
            base: ExprId(0),
            facet: bound,
            args: vec![],
        };
        assert!(try_enter_kgen_or_rec(&mut ctx, ExprId(0), &wf, sp, &mut work, &mut vals).is_ok());
        let fa = Expr::ReadFacet {
            receiver: ExprId(0),
            facet: frames,
        };
        assert!(try_enter_kgen_or_rec(&mut ctx, ExprId(0), &fa, sp, &mut work, &mut vals).is_ok());
        let (pr, rr, tr) = check_module_source_with_config(
            FileId(0),
            "g() -> int { { p, q } = { .p = 1; .q = 2; }; p + q }",
            &mut interner,
            CheckConfig::default(),
        );
        let (&rd_sp, _) = tr.blocks.record_destructs.iter().next().unwrap();
        let mut rctx = KernelLowerer::new(&pr.arena, &rr, &tr, &interner);
        let z2 = rctx
            .arena
            .alloc_spanned(Term::Lit(Value::Int(0.into())), rd_sp);
        let _ = crate::elab::block_elab::destruct::wrap_ktree_bound(
            &mut rctx,
            &[Some(m), None],
            z2,
            z2,
            rd_sp,
        );
        let _ =
            crate::elab::block_elab::destruct::wrap_ktree_bound(&mut rctx, &[Some(m)], z2, z2, sp);
        let _ = crate::elab::block_elab::destruct::wrap_ktree_bound(
            &mut rctx,
            &[Some(m), None],
            z2,
            z2,
            sp,
        );
        let d_expr = ast.alloc_decl(zed_syntax::ast::Decl::Expr(e), sp);
        let s_de = ast.alloc_stmt(Stmt::Decl(d_expr), sp);
        assert!(crate::elab::block_elab::destruct::stmt_expr_part(&ast, s_de).is_some());
        let d_bind = ast.alloc_decl(
            zed_syntax::ast::Decl::Bind {
                targets: vec![zed_syntax::ast::BindTarget::Name(m)],
                ty: None,
                value: e,
                local: false,
            },
            sp,
        );
        let s_db = ast.alloc_stmt(Stmt::Decl(d_bind), sp);
        assert!(crate::elab::block_elab::destruct::stmt_bind_parts(&ast, s_db).is_some());
    }
}

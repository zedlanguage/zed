//! Block, lambda, and call translation helpers for [`KernelLowerer`].

use zed_intern::SymId;
use zed_kernel::{Prim, Term, TermId, Value};
use zed_num::Int;
use zed_resolve::DefKind;
use zed_span::Span;
use zed_syntax::ast::{BindTarget, CallArg, Expr, ExprId, Param, Stmt, StmtId};
use zed_types::is_subtype;

use crate::elab::block_plan::{BlockEnding, BranchSpec, plan_block};
use crate::elab::kernel_bridge::{KernelLowerer, def_sym};
use crate::elab::kernel_bridge_record::enter_kstruct_ctor;
use crate::elab::kernel_bridge_step::{KBlockItem, KCallKind, KStep, drain_terms, pop_term};
use crate::elab::{ArgSource, ElabError, match_call_args};

pub(crate) fn enter_klambda(
    ctx: &mut KernelLowerer<'_>,
    params: &[Param],
    body: ExprId,
    span: Span,
    work: &mut Vec<KStep>,
) -> Result<(), ElabError> {
    let mark = ctx.sym_undo.len();
    let prev_non_tail = std::mem::replace(&mut ctx.non_tail_depth, 0);
    let mut psyms = Vec::with_capacity(params.len());
    for p in params {
        let s = ctx.binder_or_fresh(p.name, p.span);
        ctx.bind_scope(p.name, s);
        psyms.push(s);
    }
    work.push(KStep::FinishLambda {
        params: psyms,
        mark,
        prev_non_tail,
        span,
    });
    work.push(KStep::EnterExpr(body));
    Ok(())
}

pub(crate) fn enter_kblock(
    ctx: &mut KernelLowerer<'_>,
    stmts: &[StmtId],
    tail: Option<ExprId>,
    prefix_discard: Option<ExprId>,
    span: Span,
    work: &mut Vec<KStep>,
) -> Result<(), ElabError> {
    let mark = ctx.sym_undo.len();
    let plan = plan_block(ctx.ast, stmts, tail, span);
    let mut items = Vec::with_capacity(plan.prefix_stmts.len() + 2);
    let mut stmt_chunks: Vec<Vec<KStep>> = Vec::new();

    if let Some(pe) = prefix_discard {
        items.push(KBlockItem::Discard);
        stmt_chunks.push(vec![
            KStep::PopNonTail,
            KStep::EnterExpr(pe),
            KStep::PushNonTail,
        ]);
    }
    for &sid in &plan.prefix_stmts {
        let Some(stmt) = ctx.ast.stmt(sid).cloned() else {
            continue;
        };
        let sspan = ctx.ast.stmt_span(sid).unwrap_or(span);
        match stmt {
            Stmt::Bind { targets, value, .. } => {
                stmt_chunks.push(vec![
                    KStep::BindKStmt {
                        targets: targets.clone(),
                        span: sspan,
                    },
                    KStep::PopNonTail,
                    KStep::EnterExpr(value),
                    KStep::PushNonTail,
                ]);
                items.push(KBlockItem::Bind {
                    targets,
                    span: sspan,
                });
            }
            Stmt::Expr(e) | Stmt::Push { value: e, .. } => {
                stmt_chunks.push(vec![
                    KStep::PopNonTail,
                    KStep::EnterExpr(e),
                    KStep::PushNonTail,
                ]);
                items.push(KBlockItem::Discard);
            }
            Stmt::Decl(_) | Stmt::Error | Stmt::Return(_) => {}
        }
    }

    let mut ending_steps: Vec<KStep> = Vec::new();
    let has_result = plan_kblock_ending(ctx, plan.ending, span, &mut items, &mut ending_steps)?;

    work.push(KStep::FinishBlock {
        bindings: items,
        has_result,
        mark,
        span,
    });
    work.extend(ending_steps);
    for chunk in stmt_chunks.into_iter().rev() {
        work.extend(chunk);
    }
    Ok(())
}

fn plan_kblock_ending(
    ctx: &KernelLowerer<'_>,
    ending: BlockEnding,
    span: Span,
    items: &mut Vec<KBlockItem>,
    ending_steps: &mut Vec<KStep>,
) -> Result<bool, ElabError> {
    match ending {
        BlockEnding::Tail(Some(t)) => {
            ending_steps.push(KStep::EnterExpr(t));
            Ok(true)
        }
        BlockEnding::Tail(None) => Ok(false),
        BlockEnding::DirectReturn(sid) => {
            if ctx.non_tail_depth > 0 {
                return Err(ElabError::UnsupportedExpr {
                    kind: "non-tail return inside value expression",
                    span: ctx.ast.stmt_span(sid).unwrap_or(span),
                });
            }
            if let Some(Stmt::Return(es)) = ctx.ast.stmt(sid).cloned() {
                let rspan = ctx.ast.stmt_span(sid).unwrap_or(span);
                ending_steps.push(KStep::PopNonTail);
                for &e in es.iter().rev() {
                    ending_steps.push(KStep::EnterExpr(e));
                }
                ending_steps.push(KStep::PushNonTail);
                items.push(KBlockItem::Return {
                    count: es.len(),
                    span: rspan,
                });
            }
            Ok(false)
        }
        BlockEnding::GuardIf {
            cond,
            then_spec,
            else_spec,
            span: ispan,
        } => {
            ending_steps.push(KStep::FinishIf {
                has_else: true,
                span: ispan,
            });
            push_kbranch_spec(else_spec, ending_steps);
            push_kbranch_spec(then_spec, ending_steps);
            ending_steps.push(KStep::PopNonTail);
            ending_steps.push(KStep::EnterExpr(cond));
            ending_steps.push(KStep::PushNonTail);
            Ok(true)
        }
    }
}

fn push_kbranch_spec(spec: BranchSpec, out: &mut Vec<KStep>) {
    match spec {
        BranchSpec::Expr(eid) => out.push(KStep::EnterExpr(eid)),
        BranchSpec::Seq {
            stmts,
            tail,
            prefix_discard,
            span,
        } => out.push(KStep::EnterKBlock {
            stmts,
            tail,
            prefix_discard,
            span,
        }),
        BranchSpec::Unit => {}
    }
}

pub(crate) fn finish_kblock(
    ctx: &mut KernelLowerer<'_>,
    items: &[KBlockItem],
    has_result: bool,
    mark: usize,
    span: Span,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let mut body = if has_result {
        pop_term(vals)
    } else {
        ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span)
    };
    for item in items.iter().rev() {
        match item {
            KBlockItem::Return { count, span: rspan } => {
                body = match *count {
                    0 => ctx.arena.alloc_spanned(Term::Lit(Value::Unit), *rspan),
                    1 => pop_term(vals),
                    n => {
                        let elems = drain_terms(vals, n);
                        ctx.arena.alloc_spanned(Term::Tuple(elems), *rspan)
                    }
                };
            }
            KBlockItem::Discard => {
                let expr_val = pop_term(vals);
                let tmp = ctx.fresh_sym();
                body = ctx.arena.alloc_spanned(
                    Term::Let {
                        name: tmp,
                        value: expr_val,
                        body,
                    },
                    span,
                );
            }
            KBlockItem::Bind {
                targets,
                span: bspan,
            } => {
                let expr_val = pop_term(vals);
                body = wrap_kbind_targets(ctx, targets, expr_val, body, *bspan);
            }
        }
    }
    ctx.rollback_scope(mark);
    vals.push(body);
    Ok(())
}

fn wrap_kbind_targets(
    ctx: &mut KernelLowerer<'_>,
    targets: &[BindTarget],
    val_term: TermId,
    mut body: TermId,
    span: Span,
) -> TermId {
    if targets.len() == 1 {
        let name = match targets[0] {
            BindTarget::Name(sym) => ctx.binder_or_fresh(sym, span),
            BindTarget::Wild => ctx.fresh_sym(),
        };
        return ctx.arena.alloc_spanned(
            Term::Let {
                name,
                value: val_term,
                body,
            },
            span,
        );
    }
    let tmp = ctx.fresh_sym();
    for (i, target) in targets.iter().enumerate().rev() {
        if let BindTarget::Name(sym) = *target
            && let Some(&d) = ctx.binder_defs.get(&(sym, span))
        {
            let tmp_ref = ctx.arena.alloc_spanned(Term::Var(tmp), span);
            let idx = ctx
                .arena
                .alloc_spanned(Term::Lit(Value::Int(Int::from(i as i64))), span);
            let proj = ctx.arena.alloc_spanned(
                Term::Prim {
                    prim: Prim::TupleGet,
                    args: vec![tmp_ref, idx],
                },
                span,
            );
            body = ctx.arena.alloc_spanned(
                Term::Let {
                    name: def_sym(d),
                    value: proj,
                    body,
                },
                span,
            );
        }
    }
    ctx.arena.alloc_spanned(
        Term::Let {
            name: tmp,
            value: val_term,
            body,
        },
        span,
    )
}

pub(crate) fn enter_kcall(
    ctx: &mut KernelLowerer<'_>,
    call_id: ExprId,
    callee: ExprId,
    args: &[CallArg],
    span: Span,
    work: &mut Vec<KStep>,
) -> Result<(), ElabError> {
    if let Some(Expr::Atom(tag)) = ctx.ast.expr(callee) {
        let sources = raw_karg_sources(args);
        work.push(KStep::FinishCall {
            kind: KCallKind::Atom(*tag),
            arg_count: sources.len(),
            span,
        });
        work.push(KStep::PopNonTail);
        for s in sources.into_iter().rev() {
            work.push(KStep::EvalArg(s));
        }
        work.push(KStep::PushNonTail);
        return Ok(());
    }
    if ctx.typed.selected_call(call_id).is_some() {
        return enter_kselected_call(ctx, call_id, None, args, span, work);
    }
    let sources = raw_karg_sources(args);
    work.push(KStep::FinishCall {
        kind: KCallKind::Indirect,
        arg_count: sources.len(),
        span,
    });
    work.push(KStep::PopNonTail);
    for s in sources.into_iter().rev() {
        work.push(KStep::EvalArg(s));
    }
    work.push(KStep::EnterExpr(callee));
    work.push(KStep::PushNonTail);
    Ok(())
}

pub(crate) fn enter_kselected_call(
    ctx: &mut KernelLowerer<'_>,
    call_id: ExprId,
    receiver: Option<ExprId>,
    args: &[CallArg],
    span: Span,
    work: &mut Vec<KStep>,
) -> Result<(), ElabError> {
    let def_id = ctx
        .typed
        .selected_call(call_id)
        .ok_or(ElabError::UnresolvedBinding {
            name: SymId(0),
            span,
        })?;
    if ctx.typed.struct_info(def_id).is_some() {
        return enter_kstruct_ctor(call_id, def_id, args, span, work);
    }
    if let Some(info) = ctx.func_infos.get(&def_id) {
        let ordered = match_call_args(&info.params, info.is_method, receiver, args);
        work.push(KStep::FinishCall {
            kind: KCallKind::Direct(def_sym(def_id)),
            arg_count: ordered.len(),
            span,
        });
        work.push(KStep::PopNonTail);
        for s in ordered.into_iter().rev() {
            work.push(KStep::EvalArg(s));
        }
        work.push(KStep::PushNonTail);
        return Ok(());
    }
    if let Some(info) = ctx.resolved.def(def_id)
        && matches!(info.kind, DefKind::Prelude { is_func: true })
    {
        let mut sources = Vec::with_capacity(args.len() + usize::from(receiver.is_some()));
        if let Some(recv) = receiver {
            sources.push(ArgSource::Expr(recv));
        }
        sources.extend(raw_karg_sources(args));
        let first_ty = sources.first().and_then(|s| match *s {
            ArgSource::Expr(eid) | ArgSource::Default(eid) => ctx.typed.expr_type(eid),
            ArgSource::Pun { .. } => None,
        });
        let arg_is_str = first_ty.is_some_and(|t| {
            is_subtype(&ctx.typed.arena, t, ctx.typed.arena.str_ty).unwrap_or(false)
                || is_subtype(&ctx.typed.arena, t, ctx.typed.arena.bytes_ty).unwrap_or(false)
        });
        let name_text = ctx.interner.resolve(info.name).unwrap_or("");
        let identity_ok = first_ty.is_some_and(|t| match name_text {
            "int" => is_subtype(&ctx.typed.arena, t, ctx.typed.arena.int_ty).unwrap_or(false),
            "f64" => is_subtype(&ctx.typed.arena, t, ctx.typed.arena.f64_ty).unwrap_or(false),
            "f32" => is_subtype(&ctx.typed.arena, t, ctx.typed.arena.f32_ty).unwrap_or(false),
            _ => false,
        });
        work.push(KStep::FinishCall {
            kind: KCallKind::Prelude {
                name: info.name,
                arg_is_str,
                identity_ok,
            },
            arg_count: sources.len(),
            span,
        });
        work.push(KStep::PopNonTail);
        for s in sources.into_iter().rev() {
            work.push(KStep::EvalArg(s));
        }
        work.push(KStep::PushNonTail);
        return Ok(());
    }
    Err(ElabError::UnresolvedBinding {
        name: SymId(0),
        span,
    })
}

pub(crate) fn finish_kcall(
    ctx: &mut KernelLowerer<'_>,
    kind: KCallKind,
    arg_count: usize,
    span: Span,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let args = drain_terms(vals, arg_count);
    let term = match kind {
        KCallKind::Direct(sym) => {
            let callee = ctx.arena.alloc_spanned(Term::Var(sym), span);
            ctx.arena.alloc_spanned(Term::App { callee, args }, span)
        }
        KCallKind::Indirect => {
            let callee = pop_term(vals);
            ctx.arena.alloc_spanned(Term::App { callee, args }, span)
        }
        KCallKind::Atom(name) => {
            let payload = if args.len() > 1 {
                vec![ctx.arena.alloc_spanned(Term::Tuple(args), span)]
            } else {
                args
            };
            ctx.arena.alloc_spanned(Term::Atom { name, payload }, span)
        }
        KCallKind::Prelude {
            name,
            arg_is_str,
            identity_ok,
        } => emit_kprelude(ctx, name, arg_is_str, identity_ok, &args, span)?,
    };
    vals.push(term);
    Ok(())
}

fn emit_kprelude(
    ctx: &mut KernelLowerer<'_>,
    sym: SymId,
    arg_is_str: bool,
    identity_ok: bool,
    args: &[TermId],
    span: Span,
) -> Result<TermId, ElabError> {
    let text = ctx.interner.resolve(sym).unwrap_or("");
    match (text, args) {
        ("abs", [x]) => Ok(ctx.arena.alloc_spanned(
            Term::Prim {
                prim: Prim::Abs,
                args: vec![*x],
            },
            span,
        )),
        ("min", [a, b]) => Ok(ctx.arena.alloc_spanned(
            Term::Prim {
                prim: Prim::Min,
                args: vec![*a, *b],
            },
            span,
        )),
        ("max", [a, b]) => Ok(ctx.arena.alloc_spanned(
            Term::Prim {
                prim: Prim::Max,
                args: vec![*a, *b],
            },
            span,
        )),
        ("len", [x]) if arg_is_str => Ok(ctx.arena.alloc_spanned(
            Term::Prim {
                prim: Prim::StrLen,
                args: vec![*x],
            },
            span,
        )),
        ("int" | "f64" | "f32", [x]) if identity_ok => Ok(*x),
        _ => Err(ElabError::UnsupportedExpr {
            kind: "unsupported prelude function",
            span,
        }),
    }
}

fn raw_karg_sources(args: &[CallArg]) -> Vec<ArgSource> {
    args.iter()
        .filter_map(|a| {
            if let Some(e) = a.value {
                Some(ArgSource::Expr(e))
            } else {
                a.label.map(|sym| ArgSource::Pun { sym, span: a.span })
            }
        })
        .collect()
}

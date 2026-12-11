//! `zed-kernel` lowering for `R3-02a/keypaths` runtime keypath provenance
//! queries (`::keypath`, `::origin`, `origin.show`, `origin.keypath`,
//! `::keypaths`, `::names`, `keypaths(...)`, `keypath_shard(...)`).

#![forbid(unsafe_code)]

use zed_kernel::{Prim, Term, TermId, Value};
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::ExprId;

use crate::elab::ElabError;
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_remap::KRemapStep;
use crate::elab::kernel_bridge_step::{KStep, drain_terms, pop_term};
use crate::keypath_check::{KeypathQuery, KeypathStepAst};

/// Kernel lowering completion frame for checked [`KeypathQuery`] expressions.
pub(crate) struct KeypathKernelStep {
    pub(crate) query: KeypathQuery,
    pub(crate) eval_count: usize,
    pub(crate) span: Span,
}

/// Schedules `zed-kernel` lowering for a checked [`KeypathQuery`] expression.
pub(crate) fn enter_kkeypath(
    ctx: &mut KernelLowerer<'_>,
    query: KeypathQuery,
    span: Span,
    work: &mut Vec<KStep>,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    if let KeypathQuery::LevelNames(names) = query {
        vals.push(emit_klevel_names_tuple(ctx, &names, span));
        return Ok(());
    }
    let exprs = collect_query_exprs(&query);
    let eval_count = exprs.len();
    work.push(KStep::Remap(Box::new(KRemapStep::Keypath(
        KeypathKernelStep {
            query,
            eval_count,
            span,
        },
    ))));
    work.push(KStep::PopNonTail);
    for eid in exprs.into_iter().rev() {
        work.push(KStep::EnterExpr(eid));
    }
    work.push(KStep::PushNonTail);
    Ok(())
}

/// Completes a [`KeypathKernelStep`] frame, emitting exact `Prim::Keypath*` terms.
pub(crate) fn run_kkeypath_step(
    ctx: &mut KernelLowerer<'_>,
    step: KeypathKernelStep,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let span = step.span;
    let out = match step.query {
        KeypathQuery::Show { steps, .. } => {
            let mut evals = drain_terms(vals, step.eval_count).into_iter();
            let target = evals.next().unwrap_or(TermId(0));
            let mut args = Vec::with_capacity(1 + steps.len() * 2);
            args.push(target);
            push_step_args_kernel(ctx, &steps, &mut evals, &mut args, span);
            ctx.arena.alloc_spanned(
                Term::Prim {
                    prim: Prim::KeypathShow,
                    args,
                },
                span,
            )
        }
        KeypathQuery::Origin {
            anchor,
            kind,
            steps,
            ..
        } => emit_korigin_term(ctx, vals, step.eval_count, anchor, kind, &steps, span),
        KeypathQuery::OriginShow(_) => {
            let recv = pop_term(vals);
            ctx.arena.alloc_spanned(
                Term::Prim {
                    prim: Prim::KeypathOriginShow,
                    args: vec![recv],
                },
                span,
            )
        }
        KeypathQuery::OriginKeypath(_) => {
            let recv = pop_term(vals);
            let one = ctx
                .arena
                .alloc_spanned(Term::Lit(Value::Int(Int::one())), span);
            ctx.arena.alloc_spanned(
                Term::Prim {
                    prim: Prim::TupleGet,
                    args: vec![recv, one],
                },
                span,
            )
        }
        KeypathQuery::Entries(_) => {
            let recv = pop_term(vals);
            ctx.arena.alloc_spanned(
                Term::Prim {
                    prim: Prim::KeypathEntries,
                    args: vec![recv],
                },
                span,
            )
        }
        KeypathQuery::LevelNames(names) => emit_klevel_names_tuple(ctx, &names, span),
    };
    vals.push(out);
    Ok(())
}

fn emit_korigin_term(
    ctx: &mut KernelLowerer<'_>,
    vals: &mut Vec<TermId>,
    eval_count: usize,
    anchor: String,
    kind: String,
    steps: &[KeypathStepAst],
    span: Span,
) -> TermId {
    let mut evals = drain_terms(vals, eval_count).into_iter();
    let target = evals.next().unwrap_or(TermId(0));
    let anchor_t = ctx.arena.alloc_spanned(Term::Lit(Value::Str(anchor)), span);
    let kind_t = ctx.arena.alloc_spanned(Term::Lit(Value::Str(kind)), span);
    let mut args = Vec::with_capacity(3 + steps.len() * 2);
    args.push(target);
    args.push(anchor_t);
    args.push(kind_t);
    push_step_args_kernel(ctx, steps, &mut evals, &mut args, span);
    ctx.arena.alloc_spanned(
        Term::Prim {
            prim: Prim::KeypathOrigin,
            args,
        },
        span,
    )
}

fn collect_query_exprs(query: &KeypathQuery) -> Vec<ExprId> {
    match query {
        KeypathQuery::Show { target, steps } | KeypathQuery::Origin { target, steps, .. } => {
            let mut out = Vec::with_capacity(1 + steps.len());
            out.push(*target);
            for s in steps {
                if let KeypathStepAst::Index(idx) = *s {
                    out.push(idx);
                }
            }
            out
        }
        KeypathQuery::OriginShow(e) | KeypathQuery::OriginKeypath(e) | KeypathQuery::Entries(e) => {
            vec![*e]
        }
        KeypathQuery::LevelNames(_) => Vec::new(),
    }
}

fn push_step_args_kernel(
    ctx: &mut KernelLowerer<'_>,
    steps: &[KeypathStepAst],
    evals: &mut std::vec::IntoIter<TermId>,
    args: &mut Vec<TermId>,
    span: Span,
) {
    for step in steps {
        match step {
            KeypathStepAst::Index(_) => {
                let k = ctx
                    .arena
                    .alloc_spanned(Term::Lit(Value::Int(Int::zero())), span);
                let v = evals.next().unwrap_or(TermId(0));
                args.push(k);
                args.push(v);
            }
            KeypathStepAst::Field(name) => {
                let k = ctx
                    .arena
                    .alloc_spanned(Term::Lit(Value::Int(Int::from(2))), span);
                let v = ctx
                    .arena
                    .alloc_spanned(Term::Lit(Value::Str(name.clone())), span);
                args.push(k);
                args.push(v);
            }
        }
    }
}

fn emit_klevel_names_tuple(ctx: &mut KernelLowerer<'_>, names: &[String], span: Span) -> TermId {
    if names.is_empty() {
        return ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span);
    }
    let items: Vec<TermId> = names
        .iter()
        .map(|s| {
            ctx.arena
                .alloc_spanned(Term::Lit(Value::Str(s.clone())), span)
        })
        .collect();
    ctx.arena.alloc_spanned(Term::Tuple(items), span)
}

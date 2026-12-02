//! Iterative `zed-kernel` lowering for built-in collection constructors,
//! indexing, membership (`in` / `not in`), concatenation, methods, and
//! properties (`R3-01` Track B).

use zed_kernel::{MatchArm, Pattern, Prim, Term, TermId, Value};
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{CallArg, Expr, ExprId};

use crate::coll_ops::CollectionOp;
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_step::{KStep, drain_terms};
use crate::elab::lower_expr_coll::collect_coll_sources;
use crate::elab::{ArgSource, ElabError};

/// Collection lowering worklist frames for [`KernelLowerer`].
pub(crate) enum KCollStep {
    Op {
        op: CollectionOp,
        count: usize,
        span: Span,
    },
    Map {
        entries: Vec<bool>,
        span: Span,
    },
}

/// Enqueues kernel lowering for a checked built-in [`CollectionOp`] expression.
pub(crate) fn enter_kcoll_op(
    ctx: &KernelLowerer<'_>,
    _eid: ExprId,
    op: CollectionOp,
    expr: Expr,
    span: Span,
    work: &mut Vec<KStep>,
) -> Result<(), ElabError> {
    if op == CollectionOp::MapMake {
        return match expr {
            Expr::Call { args, .. } => enter_kmap_make(ctx, &args, span, work),
            Expr::Display(zed_syntax::ast::DisplayExpr::Empty) => {
                work.push(KStep::Coll(KCollStep::Map {
                    entries: Vec::new(),
                    span,
                }));
                Ok(())
            }
            Expr::Display(zed_syntax::ast::DisplayExpr::Map(pairs)) => {
                let entries = vec![true; pairs.len()];
                work.push(KStep::Coll(KCollStep::Map { entries, span }));
                work.push(KStep::PopNonTail);
                for (k, v) in pairs.into_iter().rev() {
                    work.push(KStep::EvalArg(ArgSource::Expr(v)));
                    work.push(KStep::EvalArg(ArgSource::Expr(k)));
                }
                work.push(KStep::PushNonTail);
                Ok(())
            }
            _ => Err(ElabError::UnsupportedExpr {
                kind: "invalid Map constructor expression",
                span,
            }),
        };
    }

    let sources = collect_coll_sources(op, expr, span)?;
    work.push(KStep::Coll(KCollStep::Op {
        op,
        count: sources.len(),
        span,
    }));
    work.push(KStep::PopNonTail);
    for src in sources.into_iter().rev() {
        work.push(KStep::EvalArg(src));
    }
    work.push(KStep::PushNonTail);
    Ok(())
}

/// Executes a [`KCollStep`] completion frame inside [`crate::elab::kernel_bridge_ops`].
pub(crate) fn run_kcoll_step(
    ctx: &mut KernelLowerer<'_>,
    step: KCollStep,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    match step {
        KCollStep::Op { op, count, span } => {
            let args = drain_terms(vals, count);
            let out = emit_kcoll_prim(ctx, op, args, span);
            vals.push(out);
            Ok(())
        }
        KCollStep::Map { entries, span } => {
            let out = finish_kmap_make(ctx, &entries, span, vals);
            vals.push(out);
            Ok(())
        }
    }
}

fn enter_kmap_make(
    ctx: &KernelLowerer<'_>,
    args: &[CallArg],
    span: Span,
    work: &mut Vec<KStep>,
) -> Result<(), ElabError> {
    let mut entries = Vec::with_capacity(args.len());
    let mut sources = Vec::with_capacity(args.len() * 2);
    for a in args {
        if let Some(eid) = a.value {
            if let Some(Expr::Tuple(items)) = ctx.ast.expr(eid)
                && items.len() == 2
            {
                entries.push(true);
                sources.push(ArgSource::Expr(items[0]));
                sources.push(ArgSource::Expr(items[1]));
            } else {
                entries.push(false);
                sources.push(ArgSource::Expr(eid));
            }
        } else if let Some(sym) = a.label {
            entries.push(false);
            sources.push(ArgSource::Pun { sym, span: a.span });
        }
    }
    work.push(KStep::Coll(KCollStep::Map { entries, span }));
    work.push(KStep::PopNonTail);
    for src in sources.into_iter().rev() {
        work.push(KStep::EvalArg(src));
    }
    work.push(KStep::PushNonTail);
    Ok(())
}

fn emit_kcoll_prim(
    ctx: &mut KernelLowerer<'_>,
    op: CollectionOp,
    mut args: Vec<TermId>,
    span: Span,
) -> TermId {
    let (prim, swap_contains, negated) = match op {
        CollectionOp::ArrayGet => (Prim::TupleGet, false, false),
        CollectionOp::ArrayLen => (Prim::ArrayLen, false, false),
        CollectionOp::ArrayPush => (Prim::ArrayPush, false, false),
        CollectionOp::ArrayPop => (Prim::ArrayPop, false, false),
        CollectionOp::ArraySet => (Prim::ArraySet, false, false),
        CollectionOp::ArraySlice => (Prim::ArraySlice, false, false),
        CollectionOp::ArrayConcat => (Prim::ArrayConcat, false, false),
        CollectionOp::MapMake => (Prim::MapMake, false, false),
        CollectionOp::MapGet | CollectionOp::SetGet => (Prim::MapGet, false, false),
        CollectionOp::RangeGet => (Prim::RangeGet, false, false),
        CollectionOp::MapSet => (Prim::MapSet, false, false),
        CollectionOp::MapRemove => (Prim::MapRemove, false, false),
        CollectionOp::MapLen | CollectionOp::SetLen | CollectionOp::RangeLen => {
            (Prim::Count, false, false)
        }
        CollectionOp::MapContains | CollectionOp::SetContains => (Prim::ContainsKey, true, false),
        CollectionOp::MapNotContains | CollectionOp::SetNotContains => {
            (Prim::ContainsKey, true, true)
        }
        CollectionOp::RangeContains => (Prim::RangeContains, false, false),
        CollectionOp::RangeNotContains => (Prim::RangeContains, false, true),
        CollectionOp::MapKeys => (Prim::MapKeys, false, false),
        CollectionOp::MapValues => (Prim::MapValues, false, false),
        CollectionOp::SetMake => (Prim::SetMake, false, false),
        CollectionOp::SetInsert => (Prim::SetInsert, false, false),
        CollectionOp::SetRemove => (Prim::SetRemove, false, false),
        CollectionOp::SetUnion => (Prim::SetUnion, false, false),
        CollectionOp::SetInter => (Prim::SetInter, false, false),
        CollectionOp::SetDiff => (Prim::SetDiff, false, false),
        CollectionOp::BytesMake => (Prim::BytesMake, false, false),
        CollectionOp::BytesGet => (Prim::BytesGet, false, false),
        CollectionOp::BytesLen => (Prim::BytesLen, false, false),
        CollectionOp::BytesSlice => (Prim::BytesSlice, false, false),
        CollectionOp::BytesConcat => (Prim::BytesConcat, false, false),
        CollectionOp::RangeSlice => (Prim::RangeSlice, false, false),
        CollectionOp::SeqMake => (Prim::SeqMake, false, false),
        CollectionOp::SeqConcat => (Prim::SeqConcat, false, false),
        CollectionOp::SeqRangeSummary => {
            if args.len() == 2 {
                args.push(ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span));
            }
            (Prim::SeqRangeSummary, false, false)
        }
    };
    // Kernel `Prim::ContainsKey` takes `(key, collection)` whereas internal order is `(collection, key)`.
    if swap_contains && args.len() == 2 {
        args.swap(0, 1);
    }
    let inner = ctx.arena.alloc_spanned(Term::Prim { prim, args }, span);
    if negated {
        ctx.arena.alloc_spanned(
            Term::Prim {
                prim: Prim::Not,
                args: vec![inner],
            },
            span,
        )
    } else {
        inner
    }
}

fn finish_kmap_make(
    ctx: &mut KernelLowerer<'_>,
    entries: &[bool],
    span: Span,
    vals: &mut Vec<TermId>,
) -> TermId {
    let total: usize = entries.iter().map(|&inl| if inl { 2 } else { 1 }).sum();
    let raw = drain_terms(vals, total);
    if entries.iter().all(|&inl| inl) {
        return ctx.arena.alloc_spanned(
            Term::Prim {
                prim: Prim::MapMake,
                args: raw,
            },
            span,
        );
    }
    let mut acc = ctx.arena.alloc_spanned(
        Term::Prim {
            prim: Prim::MapMake,
            args: Vec::new(),
        },
        span,
    );
    let mut idx = 0usize;
    for &inl in entries {
        if inl {
            let (k, v) = (raw[idx], raw[idx + 1]);
            idx += 2;
            acc = ctx.arena.alloc_spanned(
                Term::Prim {
                    prim: Prim::MapSet,
                    args: vec![acc, k, v],
                },
                span,
            );
        } else {
            let pair = raw[idx];
            idx += 1;
            acc = emit_kmap_pair_step(ctx, acc, pair, span);
        }
    }
    acc
}

fn kprim(ctx: &mut KernelLowerer<'_>, prim: Prim, args: Vec<TermId>, span: Span) -> TermId {
    ctx.arena.alloc_spanned(Term::Prim { prim, args }, span)
}

fn emit_kmap_pair_step(
    ctx: &mut KernelLowerer<'_>,
    acc: TermId,
    pair: TermId,
    span: Span,
) -> TermId {
    let (acc_sym, pair_sym) = (ctx.fresh_sym(), ctx.fresh_sym());
    let av = ctx.arena.alloc_spanned(Term::Var(acc_sym), span);
    let pv = ctx.arena.alloc_spanned(Term::Var(pair_sym), span);
    let i0 = ctx
        .arena
        .alloc_spanned(Term::Lit(Value::Int(Int::zero())), span);
    let i1 = ctx
        .arena
        .alloc_spanned(Term::Lit(Value::Int(Int::one())), span);
    let k = kprim(ctx, Prim::TupleGet, vec![pv, i0], span);
    let v = kprim(ctx, Prim::TupleGet, vec![pv, i1], span);
    let ok_body = kprim(ctx, Prim::MapSet, vec![av, k, v], span);
    let merged = kprim(ctx, Prim::SetUnion, vec![av, pv], span);
    let on_atom = ctx.arena.alloc_spanned(
        Term::Match {
            scrutinee: av,
            arms: vec![
                MatchArm {
                    pattern: Pattern::AnyAtom(None),
                    body: merged,
                },
                MatchArm {
                    pattern: Pattern::Wildcard,
                    body: pv,
                },
            ],
        },
        span,
    );
    let m_pair = ctx.arena.alloc_spanned(
        Term::Match {
            scrutinee: pv,
            arms: vec![
                MatchArm {
                    pattern: Pattern::AnyAtom(None),
                    body: on_atom,
                },
                MatchArm {
                    pattern: Pattern::Wildcard,
                    body: ok_body,
                },
            ],
        },
        span,
    );
    let inner = ctx.arena.alloc_spanned(
        Term::Let {
            name: pair_sym,
            value: pair,
            body: m_pair,
        },
        span,
    );
    ctx.arena.alloc_spanned(
        Term::Let {
            name: acc_sym,
            value: acc,
            body: inner,
        },
        span,
    )
}

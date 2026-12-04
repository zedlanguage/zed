//! Iterative ZIR lowering for built-in collection constructors, indexing,
//! membership (`in` / `not in`), concatenation, methods, properties, and ranges.

use zed_span::Span;
use zed_syntax::ast::{BinOp, CallArg, Expr, ExprId};
use zed_zir::{EdgeFact, PrimOp, RegionKind, ValueId, ZirType};

use crate::coll_ops::CollectionOp;
use crate::elab::lower_expr_step::{LowerStep, ZirLowerer, drain_vals, pop_val};
use crate::elab::{ArgSource, ElabError};

/// Collection lowering worklist frames owned by this module.
pub(crate) enum CollStep {
    Op {
        op: CollectionOp,
        count: usize,
        fact: EdgeFact,
        span: Span,
    },
    Map {
        entries: Vec<bool>,
        fact: EdgeFact,
        span: Span,
    },
    Range {
        inclusive: bool,
        has_end: bool,
        fact: EdgeFact,
        span: Span,
    },
}

/// Enqueues ZIR lowering for a checked built-in [`CollectionOp`] expression.
pub(crate) fn enter_coll_op(
    ctx: &mut ZirLowerer<'_>,
    _eid: ExprId,
    op: CollectionOp,
    expr: Expr,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    if op == CollectionOp::MapMake {
        return match expr {
            Expr::Call { args, .. } => enter_map_make(ctx, &args, fact, span, work),
            Expr::Display(zed_syntax::ast::DisplayExpr::Empty) => {
                work.push(LowerStep::Coll(CollStep::Map {
                    entries: Vec::new(),
                    fact,
                    span,
                }));
                Ok(())
            }
            Expr::Display(zed_syntax::ast::DisplayExpr::Map(pairs)) => {
                let entries = vec![true; pairs.len()];
                work.push(LowerStep::Coll(CollStep::Map {
                    entries,
                    fact,
                    span,
                }));
                work.push(LowerStep::PopNonTail);
                ctx.non_tail_depth += 1;
                for (k, v) in pairs.into_iter().rev() {
                    work.push(LowerStep::EvalArg(ArgSource::Expr(v)));
                    work.push(LowerStep::EvalArg(ArgSource::Expr(k)));
                }
                Ok(())
            }
            _ => Err(ElabError::UnsupportedExpr {
                kind: "invalid Map constructor expression",
                span,
            }),
        };
    }

    let sources = collect_coll_sources(op, expr, span)?;
    work.push(LowerStep::Coll(CollStep::Op {
        op,
        count: sources.len(),
        fact,
        span,
    }));
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    for src in sources.into_iter().rev() {
        work.push(LowerStep::EvalArg(src));
    }
    Ok(())
}

/// Executes a [`CollStep`] completion frame inside [`crate::elab::lower_expr`].
pub(crate) fn run_coll_step(
    ctx: &mut ZirLowerer<'_>,
    step: CollStep,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    match step {
        CollStep::Op {
            op,
            count,
            fact,
            span,
        } => {
            let args = drain_vals(vals, count);
            let out = emit_coll_prim(ctx, op, &args, fact, span);
            vals.push(out);
            Ok(())
        }
        CollStep::Map {
            entries,
            fact,
            span,
        } => {
            let out = finish_map_make(ctx, &entries, fact, span, vals);
            vals.push(out);
            Ok(())
        }
        CollStep::Range {
            inclusive,
            has_end,
            fact,
            span,
        } => {
            let out = if has_end {
                let end = pop_val(vals);
                let start = pop_val(vals);
                ctx.emit_prim(
                    ctx.cur_region,
                    PrimOp::RangeMake { inclusive },
                    &[start, end],
                    fact,
                    span,
                )
            } else {
                let start = pop_val(vals);
                ctx.emit_prim(ctx.cur_region, PrimOp::RangeMakeOpen, &[start], fact, span)
            };
            vals.push(out);
            Ok(())
        }
    }
}

fn finish_map_make(
    ctx: &mut ZirLowerer<'_>,
    entries: &[bool],
    fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) -> ValueId {
    let total: usize = entries.iter().map(|&inl| if inl { 2 } else { 1 }).sum();
    let raw = drain_vals(vals, total);
    if entries.iter().all(|&inl| inl) {
        return ctx.emit_prim(ctx.cur_region, PrimOp::MapMake, &raw, fact, span);
    }
    let bf = EdgeFact::typed(ZirType::Bool);
    if entries == [false] {
        let pair = raw[0];
        let is_atom = ctx.emit_prim(ctx.cur_region, PrimOp::IsAnyAtom, &[pair], bf, span);
        let saved = ctx.cur_region;
        let (ok_br, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        let (err_br, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        ctx.cur_region = ok_br;
        let k = ctx.emit_prim(
            ok_br,
            PrimOp::TupleGet(0),
            &[pair],
            EdgeFact::unknown(),
            span,
        );
        let v = ctx.emit_prim(
            ok_br,
            PrimOp::TupleGet(1),
            &[pair],
            EdgeFact::unknown(),
            span,
        );
        let m = ctx.emit_prim(ok_br, PrimOp::MapMake, &[k, v], fact.clone(), span);
        ctx.set_region_results(ok_br, &[m]);
        ctx.set_region_results(err_br, &[pair]);
        ctx.cur_region = saved;
        return ctx.emit_gamma(saved, is_atom, &[], &[ok_br, err_br], &fact, span);
    }
    let mut acc = ctx.emit_prim(ctx.cur_region, PrimOp::MapMake, &[], fact.clone(), span);
    let mut idx = 0usize;
    for &inl in entries {
        if inl {
            let (k, v) = (raw[idx], raw[idx + 1]);
            idx += 2;
            acc = ctx.emit_prim(
                ctx.cur_region,
                PrimOp::MapSet,
                &[acc, k, v],
                fact.clone(),
                span,
            );
        } else {
            let pair = raw[idx];
            idx += 1;
            acc = emit_map_pair_step(ctx, acc, pair, &fact, &bf, span);
        }
    }
    acc
}

fn emit_map_pair_step(
    ctx: &mut ZirLowerer<'_>,
    acc: ValueId,
    pair: ValueId,
    fact: &EdgeFact,
    bf: &EdgeFact,
    span: Span,
) -> ValueId {
    let saved = ctx.cur_region;
    let is_atom = ctx.emit_prim(saved, PrimOp::IsAnyAtom, &[pair], bf.clone(), span);
    let (ok_br, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let (err_br, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.cur_region = ok_br;
    let k = ctx.emit_prim(
        ok_br,
        PrimOp::TupleGet(0),
        &[pair],
        EdgeFact::unknown(),
        span,
    );
    let v = ctx.emit_prim(
        ok_br,
        PrimOp::TupleGet(1),
        &[pair],
        EdgeFact::unknown(),
        span,
    );
    let ins = ctx.emit_prim(ok_br, PrimOp::MapSet, &[acc, k, v], fact.clone(), span);
    ctx.set_region_results(ok_br, &[ins]);

    ctx.cur_region = err_br;
    let acc_atom = ctx.emit_prim(err_br, PrimOp::IsAnyAtom, &[acc], bf.clone(), span);
    let (keep_pair, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let (merge_br, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(keep_pair, &[pair]);
    ctx.cur_region = merge_br;
    let merged = ctx.emit_prim(merge_br, PrimOp::SetUnion, &[acc, pair], fact.clone(), span);
    ctx.set_region_results(merge_br, &[merged]);
    ctx.cur_region = err_br;
    let err_out = ctx.emit_gamma(err_br, acc_atom, &[], &[keep_pair, merge_br], fact, span);
    ctx.set_region_results(err_br, &[err_out]);

    ctx.cur_region = saved;
    ctx.emit_gamma(saved, is_atom, &[], &[ok_br, err_br], fact, span)
}

fn enter_map_make(
    ctx: &mut ZirLowerer<'_>,
    args: &[CallArg],
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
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
            sources.push(ArgSource::Pun {
                sym,
                span: a.span,
                site: None,
            });
        }
    }
    work.push(LowerStep::Coll(CollStep::Map {
        entries,
        fact,
        span,
    }));
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    for src in sources.into_iter().rev() {
        work.push(LowerStep::EvalArg(src));
    }
    Ok(())
}

pub(crate) fn collect_coll_sources(
    op: CollectionOp,
    expr: Expr,
    span: Span,
) -> Result<Vec<ArgSource>, ElabError> {
    match expr {
        Expr::Call { args, .. } => Ok(args_to_sources(&args)),
        Expr::Display(zed_syntax::ast::DisplayExpr::Empty) => Ok(Vec::new()),
        Expr::Display(zed_syntax::ast::DisplayExpr::Set(items)) => {
            Ok(items.into_iter().map(ArgSource::Expr).collect())
        }
        Expr::MethodCall { receiver, args, .. } => {
            let mut out = Vec::with_capacity(args.len() + 1);
            out.push(ArgSource::Expr(receiver));
            out.extend(args_to_sources(&args));
            Ok(out)
        }
        Expr::Field { receiver, .. } | Expr::SafeField { receiver, .. } => {
            Ok(vec![ArgSource::Expr(receiver)])
        }
        Expr::Index { receiver, index } => {
            Ok(vec![ArgSource::Expr(receiver), ArgSource::Expr(index)])
        }
        Expr::Binary {
            op: BinOp::In | BinOp::NotIn,
            lhs,
            rhs,
        } => {
            let _ = op;
            // Canonical internal order: `(collection, key)`.
            Ok(vec![ArgSource::Expr(rhs), ArgSource::Expr(lhs)])
        }
        Expr::Binary { lhs, rhs, .. } => Ok(vec![ArgSource::Expr(lhs), ArgSource::Expr(rhs)]),
        _ => Err(ElabError::UnsupportedExpr {
            kind: "unsupported collection op expression",
            span,
        }),
    }
}

fn args_to_sources(args: &[CallArg]) -> Vec<ArgSource> {
    args.iter()
        .filter_map(|a| {
            if let Some(e) = a.value {
                Some(ArgSource::Expr(e))
            } else {
                a.label.map(|sym| ArgSource::Pun {
                    sym,
                    span: a.span,
                    site: None,
                })
            }
        })
        .collect()
}

fn emit_coll_prim(
    ctx: &mut ZirLowerer<'_>,
    op: CollectionOp,
    args: &[ValueId],
    fact: EdgeFact,
    span: Span,
) -> ValueId {
    let (prim, negated) = match op {
        CollectionOp::ArrayGet => (PrimOp::ArrayGet, false),
        CollectionOp::ArrayLen => (PrimOp::ArrayLen, false),
        CollectionOp::ArrayPush => (PrimOp::ArrayPush, false),
        CollectionOp::ArrayPop => (PrimOp::ArrayPop, false),
        CollectionOp::ArraySet => (PrimOp::ArraySet, false),
        CollectionOp::ArraySlice => (PrimOp::ArraySlice, false),
        CollectionOp::ArrayConcat => (PrimOp::ArrayConcat, false),
        CollectionOp::MapMake => (PrimOp::MapMake, false),
        CollectionOp::MapGet | CollectionOp::SetGet => (PrimOp::MapGet, false),
        CollectionOp::MapSet => (PrimOp::MapSet, false),
        CollectionOp::MapRemove => (PrimOp::MapRemove, false),
        CollectionOp::MapLen => (PrimOp::MapLen, false),
        CollectionOp::MapContains => (PrimOp::MapContains, false),
        CollectionOp::MapNotContains => (PrimOp::MapContains, true),
        CollectionOp::MapKeys => (PrimOp::MapKeys, false),
        CollectionOp::MapValues => (PrimOp::MapValues, false),
        CollectionOp::SetMake => (PrimOp::SetMake, false),
        CollectionOp::SetInsert => (PrimOp::SetInsert, false),
        CollectionOp::SetRemove => (PrimOp::SetRemove, false),
        CollectionOp::SetLen => (PrimOp::SetLen, false),
        CollectionOp::SetContains => (PrimOp::SetContains, false),
        CollectionOp::SetNotContains => (PrimOp::SetContains, true),
        CollectionOp::SetUnion => (PrimOp::SetUnion, false),
        CollectionOp::SetInter => (PrimOp::SetInter, false),
        CollectionOp::SetDiff => (PrimOp::SetDiff, false),
        CollectionOp::BytesMake => (PrimOp::BytesMake, false),
        CollectionOp::BytesGet => (PrimOp::BytesGet, false),
        CollectionOp::BytesLen => (PrimOp::BytesLen, false),
        CollectionOp::BytesSlice => (PrimOp::BytesSlice, false),
        CollectionOp::BytesConcat => (PrimOp::BytesConcat, false),
        CollectionOp::RangeGet => (PrimOp::RangeGet, false),
        CollectionOp::RangeLen => (PrimOp::RangeLen, false),
        CollectionOp::RangeContains => (PrimOp::RangeContains, false),
        CollectionOp::RangeNotContains => (PrimOp::RangeContains, true),
        CollectionOp::RangeSlice => (PrimOp::RangeSlice, false),
        CollectionOp::SeqMake => (PrimOp::SeqMake, false),
        CollectionOp::SeqConcat => (PrimOp::SeqConcat, false),
        CollectionOp::SeqRangeSummary => {
            let mut op_args = args.to_vec();
            if op_args.len() == 2 {
                let u = ctx.emit_const(
                    ctx.cur_region,
                    zed_zir::ConstVal::Unit,
                    EdgeFact::typed(ZirType::Unit),
                    span,
                );
                op_args.push(u);
            }
            return ctx.emit_prim(
                ctx.cur_region,
                PrimOp::SeqRangeSummary,
                &op_args,
                fact,
                span,
            );
        }
    };
    if negated {
        let b = ctx.emit_prim(
            ctx.cur_region,
            prim,
            args,
            EdgeFact::typed(ZirType::Bool),
            span,
        );
        ctx.emit_prim(ctx.cur_region, PrimOp::Not, &[b], fact, span)
    } else {
        ctx.emit_prim(ctx.cur_region, prim, args, fact, span)
    }
}

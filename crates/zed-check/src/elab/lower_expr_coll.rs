//! Iterative ZIR lowering for built-in collection constructors, indexing,
//! membership (`in` / `not in`), concatenation, methods, properties, and ranges.

mod patch;
mod patch_fn;
mod patch_splice;

use zed_span::Span;
use zed_syntax::ast::{BinOp, CallArg, Expr, ExprId};
use zed_zir::{EdgeFact, PrimOp, RegionKind, ValueId, ZirType};

use crate::coll_ops::CollectionOp;
use crate::elab::lower_expr_step::{LowerStep, ZirLowerer, drain_vals, pop_val};
use crate::elab::{ArgSource, ElabError};

/// Collection lowering worklist frames owned by this module.
pub(crate) enum CollStep {
    Op {
        eid: ExprId,
        op: CollectionOp,
        count: usize,
        ct: bool,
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
    eid: ExprId,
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
    let ct = ctx.typed.effects.dead_branches.requires_constant_time(eid);
    work.push(LowerStep::Coll(CollStep::Op {
        eid,
        op,
        count: sources.len(),
        ct,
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
            eid,
            op,
            count,
            ct,
            fact,
            span,
        } => {
            let perm = ctx.typed.indirect_call_arg_order(eid);
            let args =
                crate::elab::call_reorder::reorder_zir_coll_args(perm, drain_vals(vals, count));
            let out = emit_coll_prim(ctx, op, &args, fact, ct, span);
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
            if matches!(
                op,
                CollectionOp::IntervalSetEmpty | CollectionOp::IntervalSetFromRange
            ) {
                return Ok(args_to_sources(&args));
            }
            let mut out = Vec::with_capacity(args.len() + 1);
            out.push(ArgSource::Expr(receiver));
            out.extend(args_to_sources(&args));
            Ok(out)
        }
        Expr::Field { receiver, .. }
        | Expr::SafeField { receiver, .. }
        | Expr::ReadFacet { receiver, .. } => Ok(vec![ArgSource::Expr(receiver)]),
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

enum CollPrimPlan {
    Simple(PrimOp, bool),
    SeqRangeSummary,
    MapPatch(bool),
    ArrayPatch(bool, bool),
    ArraySplice(bool, bool, bool),
    FnPatch(bool),
    IntervalSet,
}

const fn plan_coll_prim(op: CollectionOp) -> CollPrimPlan {
    match op {
        CollectionOp::ArrayGet => CollPrimPlan::Simple(PrimOp::ArrayGet, false),
        CollectionOp::ArrayLen => CollPrimPlan::Simple(PrimOp::ArrayLen, false),
        CollectionOp::ArrayPush => CollPrimPlan::Simple(PrimOp::ArrayPush, false),
        CollectionOp::ArrayPop => CollPrimPlan::Simple(PrimOp::ArrayPop, false),
        CollectionOp::ArraySet => CollPrimPlan::Simple(PrimOp::ArraySet, false),
        CollectionOp::ArraySlice => CollPrimPlan::Simple(PrimOp::ArraySlice, false),
        CollectionOp::ArrayConcat => CollPrimPlan::Simple(PrimOp::ArrayConcat, false),
        CollectionOp::MapMake => CollPrimPlan::Simple(PrimOp::MapMake, false),
        CollectionOp::MapGet | CollectionOp::SetGet => CollPrimPlan::Simple(PrimOp::MapGet, false),
        CollectionOp::MapSet => CollPrimPlan::Simple(PrimOp::MapSet, false),
        CollectionOp::MapRemove => CollPrimPlan::Simple(PrimOp::MapRemove, false),
        CollectionOp::MapLen => CollPrimPlan::Simple(PrimOp::MapLen, false),
        CollectionOp::MapContains => CollPrimPlan::Simple(PrimOp::MapContains, false),
        CollectionOp::MapNotContains => CollPrimPlan::Simple(PrimOp::MapContains, true),
        CollectionOp::MapKeys => CollPrimPlan::Simple(PrimOp::MapKeys, false),
        CollectionOp::MapValues => CollPrimPlan::Simple(PrimOp::MapValues, false),
        CollectionOp::SetMake => CollPrimPlan::Simple(PrimOp::SetMake, false),
        CollectionOp::SetInsert => CollPrimPlan::Simple(PrimOp::SetInsert, false),
        CollectionOp::SetRemove => CollPrimPlan::Simple(PrimOp::SetRemove, false),
        CollectionOp::SetLen => CollPrimPlan::Simple(PrimOp::SetLen, false),
        CollectionOp::SetContains => CollPrimPlan::Simple(PrimOp::SetContains, false),
        CollectionOp::SetNotContains => CollPrimPlan::Simple(PrimOp::SetContains, true),
        CollectionOp::SetUnion => CollPrimPlan::Simple(PrimOp::SetUnion, false),
        CollectionOp::SetInter => CollPrimPlan::Simple(PrimOp::SetInter, false),
        CollectionOp::SetDiff => CollPrimPlan::Simple(PrimOp::SetDiff, false),
        CollectionOp::BytesMake => CollPrimPlan::Simple(PrimOp::BytesMake, false),
        CollectionOp::BytesGet => CollPrimPlan::Simple(PrimOp::BytesGet, false),
        CollectionOp::BytesLen => CollPrimPlan::Simple(PrimOp::BytesLen, false),
        CollectionOp::BytesSlice => CollPrimPlan::Simple(PrimOp::BytesSlice, false),
        CollectionOp::BytesConcat => CollPrimPlan::Simple(PrimOp::BytesConcat, false),
        CollectionOp::StrLen => CollPrimPlan::Simple(PrimOp::StrLen, false),
        CollectionOp::StrByteLen => CollPrimPlan::Simple(PrimOp::StrByteLen, false),
        CollectionOp::StrCharAt => CollPrimPlan::Simple(PrimOp::StrCharAt, false),
        CollectionOp::StrSlice => CollPrimPlan::Simple(PrimOp::StrSlice, false),
        CollectionOp::StrByteAt => CollPrimPlan::Simple(PrimOp::StrByteAt, false),
        CollectionOp::StrBytes => CollPrimPlan::Simple(PrimOp::StrBytes, false),
        CollectionOp::StrCodepoints => CollPrimPlan::Simple(PrimOp::StrCodepoints, false),
        CollectionOp::StrSplit => CollPrimPlan::Simple(PrimOp::StrSplit, false),
        CollectionOp::StrLower => CollPrimPlan::Simple(PrimOp::StrLower, false),
        CollectionOp::StrUpper => CollPrimPlan::Simple(PrimOp::StrUpper, false),
        CollectionOp::StrTrim => CollPrimPlan::Simple(PrimOp::StrTrim, false),
        CollectionOp::RangeGet => CollPrimPlan::Simple(PrimOp::RangeGet, false),
        CollectionOp::RangeLen => CollPrimPlan::Simple(PrimOp::RangeLen, false),
        CollectionOp::RangeContains => CollPrimPlan::Simple(PrimOp::RangeContains, false),
        CollectionOp::RangeNotContains => CollPrimPlan::Simple(PrimOp::RangeContains, true),
        CollectionOp::RangeSlice => CollPrimPlan::Simple(PrimOp::RangeSlice, false),
        CollectionOp::SeqMake => CollPrimPlan::Simple(PrimOp::SeqMake, false),
        CollectionOp::SeqConcat => CollPrimPlan::Simple(PrimOp::SeqConcat, false),
        CollectionOp::SeqRangeSummary => CollPrimPlan::SeqRangeSummary,
        CollectionOp::MapPatch { ranked } => CollPrimPlan::MapPatch(ranked),
        CollectionOp::ArrayPatch { ranked, check_oob } => {
            CollPrimPlan::ArrayPatch(ranked, check_oob)
        }
        CollectionOp::ArraySplice {
            ranked,
            array_edits,
            check_oob,
        } => CollPrimPlan::ArraySplice(ranked, array_edits, check_oob),
        CollectionOp::FnPatch { ranked } => CollPrimPlan::FnPatch(ranked),
        CollectionOp::IntervalSetEmpty
        | CollectionOp::IntervalSetMake
        | CollectionOp::IntervalSetFromRange
        | CollectionOp::IntervalSetContains
        | CollectionOp::IntervalSetNotContains
        | CollectionOp::IntervalSetUnion
        | CollectionOp::IntervalSetIntersect
        | CollectionOp::IntervalSetDiff
        | CollectionOp::IntervalSetLen
        | CollectionOp::IntervalSetCount
        | CollectionOp::IntervalSetIsEmpty => CollPrimPlan::IntervalSet,
    }
}

fn emit_coll_prim(
    ctx: &mut ZirLowerer<'_>,
    op: CollectionOp,
    args: &[ValueId],
    fact: EdgeFact,
    ct: bool,
    span: Span,
) -> ValueId {
    use CollPrimPlan as P;
    let r = ctx.cur_region;
    match plan_coll_prim(op) {
        P::Simple(prim, false) => ctx.emit_prim(r, prim, args, fact, span),
        P::Simple(prim, true) => {
            let b = ctx.emit_prim(r, prim, args, EdgeFact::typed(ZirType::Bool), span);
            ctx.emit_prim(r, PrimOp::Not, &[b], fact, span)
        }
        P::SeqRangeSummary => {
            let mut op_args = args.to_vec();
            if op_args.len() == 2 {
                let u = ctx.emit_const(
                    r,
                    zed_zir::ConstVal::Unit,
                    EdgeFact::typed(ZirType::Unit),
                    span,
                );
                op_args.push(u);
            }
            ctx.emit_prim(r, PrimOp::SeqRangeSummary, &op_args, fact, span)
        }
        P::MapPatch(rk) => patch::emit_map_patch(ctx, args[0], args[1], rk, fact, span),
        P::ArrayPatch(rk, oob) => {
            patch_fn::emit_array_patch(ctx, args[0], args[1], rk, oob, fact, span)
        }
        P::ArraySplice(rk, ae, oob) => {
            patch_splice::emit_array_splice(ctx, args[0], args[1], rk, ae, oob, fact, span)
        }
        P::FnPatch(rk) => patch_fn::emit_fn_patch(ctx, args[0], args[1], rk, fact, span),
        P::IntervalSet => {
            crate::interval_set::emit_zir_interval_set_op(ctx, op, args, fact, ct, span)
        }
    }
}

//! Iterative `zed-kernel` lowering for built-in collection constructors,
//! indexing, membership (`in` / `not in`), concatenation, methods, and
//! properties (`R3-01` Track B).

mod patch;
mod patch_fn;
mod patch_splice;

use zed_kernel::{MatchArm, Pattern, Prim, Term, TermId, Value};
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{CallArg, Expr, ExprId};
use zed_types::{TypeArena, TypeId, TypeNode};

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
    RangeSummary {
        count: usize,
        carrier_hint: u8,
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
    eid: ExprId,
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

    let summary_hint = if op == CollectionOp::SeqRangeSummary {
        Some(range_summary_carrier_hint(ctx, eid, &expr))
    } else {
        None
    };
    let sources = collect_coll_sources(op, expr, span)?;
    if let Some(carrier_hint) = summary_hint {
        work.push(KStep::Coll(KCollStep::RangeSummary {
            count: sources.len(),
            carrier_hint,
            span,
        }));
    } else {
        work.push(KStep::Coll(KCollStep::Op {
            op,
            count: sources.len(),
            span,
        }));
    }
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
        KCollStep::RangeSummary {
            count,
            carrier_hint,
            span,
        } => {
            let mut args = drain_terms(vals, count);
            if args.len() == 2 {
                args.push(ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span));
            }
            if carrier_hint != 0 {
                args.push(
                    ctx.arena
                        .alloc_spanned(Term::Lit(Value::Int(Int::from(carrier_hint))), span),
                );
            }
            let out = kprim(ctx, Prim::SeqRangeSummary, args, span);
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

fn range_summary_carrier_hint(ctx: &KernelLowerer<'_>, eid: ExprId, expr: &Expr) -> u8 {
    if let Expr::MethodCall { receiver, .. } = expr
        && let Some(tid) = ctx.typed.expr_type(*receiver)
    {
        let hint = coll_elem_carrier_hint(&ctx.typed.arena, tid);
        if hint != 0 {
            return hint;
        }
    }
    match ctx.typed.expr_type(eid) {
        Some(tid) => scalar_carrier_hint(&ctx.typed.arena, tid),
        None => 0,
    }
}

pub(crate) fn coll_elem_carrier_hint(arena: &TypeArena, tid: TypeId) -> u8 {
    let mut stack = vec![tid];
    let mut found: Option<u8> = None;
    while let Some(cur) = stack.pop() {
        let elem = match arena.get(cur) {
            Some(
                TypeNode::Array { elem, .. } | TypeNode::Set(elem) | TypeNode::Range { elem, .. },
            ) => *elem,
            Some(TypeNode::Morphism { val, .. }) => *val,
            Some(TypeNode::Union(arms)) => {
                stack.extend(arms.iter().copied());
                continue;
            }
            Some(
                TypeNode::Never
                | TypeNode::Atom(_)
                | TypeNode::AnyAtom
                | TypeNode::AtomPayload { .. },
            ) => continue,
            _ => return 0,
        };
        let h = scalar_carrier_hint(arena, elem);
        if h == 0 {
            return 0;
        }
        match found {
            None => found = Some(h),
            Some(prev) if prev == h => {}
            Some(_) => return 0,
        }
    }
    found.unwrap_or(0)
}

pub(crate) fn scalar_carrier_hint(arena: &TypeArena, tid: TypeId) -> u8 {
    let mut stack = vec![tid];
    let mut found: Option<u8> = None;
    while let Some(cur) = stack.pop() {
        let h = match arena.get(cur) {
            Some(TypeNode::Int(_)) => 1,
            Some(TypeNode::Float(_)) => 2,
            Some(TypeNode::Rat) => 3,
            Some(TypeNode::Union(arms)) => {
                stack.extend(arms.iter().copied());
                continue;
            }
            Some(
                TypeNode::Never
                | TypeNode::Atom(_)
                | TypeNode::AnyAtom
                | TypeNode::AtomPayload { .. },
            ) => continue,
            _ => return 0,
        };
        match found {
            None => found = Some(h),
            Some(prev) if prev == h => {}
            Some(_) => return 0,
        }
    }
    found.unwrap_or(0)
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
            sources.push(ArgSource::Pun {
                sym,
                span: a.span,
                site: None,
            });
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

enum KCollPrimPlan {
    Simple(Prim, bool, bool),
    MapPatch(bool),
    ArrayPatch(bool, bool),
    ArraySplice(bool, bool, bool),
    FnPatch(bool),
    IntervalSet,
}

const fn plan_kcoll_prim(op: CollectionOp) -> KCollPrimPlan {
    match op {
        CollectionOp::ArrayGet => KCollPrimPlan::Simple(Prim::TupleGet, false, false),
        CollectionOp::ArrayLen => KCollPrimPlan::Simple(Prim::ArrayLen, false, false),
        CollectionOp::ArrayPush => KCollPrimPlan::Simple(Prim::ArrayPush, false, false),
        CollectionOp::ArrayPop => KCollPrimPlan::Simple(Prim::ArrayPop, false, false),
        CollectionOp::ArraySet => KCollPrimPlan::Simple(Prim::ArraySet, false, false),
        CollectionOp::ArraySlice => KCollPrimPlan::Simple(Prim::ArraySlice, false, false),
        CollectionOp::ArrayConcat => KCollPrimPlan::Simple(Prim::ArrayConcat, false, false),
        CollectionOp::MapMake => KCollPrimPlan::Simple(Prim::MapMake, false, false),
        CollectionOp::MapGet | CollectionOp::SetGet => {
            KCollPrimPlan::Simple(Prim::MapGet, false, false)
        }
        CollectionOp::RangeGet => KCollPrimPlan::Simple(Prim::RangeGet, false, false),
        CollectionOp::MapSet => KCollPrimPlan::Simple(Prim::MapSet, false, false),
        CollectionOp::MapRemove => KCollPrimPlan::Simple(Prim::MapRemove, false, false),
        CollectionOp::MapLen | CollectionOp::SetLen | CollectionOp::RangeLen => {
            KCollPrimPlan::Simple(Prim::Count, false, false)
        }
        CollectionOp::MapContains | CollectionOp::SetContains => {
            KCollPrimPlan::Simple(Prim::ContainsKey, true, false)
        }
        CollectionOp::MapNotContains | CollectionOp::SetNotContains => {
            KCollPrimPlan::Simple(Prim::ContainsKey, true, true)
        }
        CollectionOp::RangeContains => KCollPrimPlan::Simple(Prim::RangeContains, false, false),
        CollectionOp::RangeNotContains => KCollPrimPlan::Simple(Prim::RangeContains, false, true),
        CollectionOp::MapKeys => KCollPrimPlan::Simple(Prim::MapKeys, false, false),
        CollectionOp::MapValues => KCollPrimPlan::Simple(Prim::MapValues, false, false),
        CollectionOp::SetMake => KCollPrimPlan::Simple(Prim::SetMake, false, false),
        CollectionOp::SetInsert => KCollPrimPlan::Simple(Prim::SetInsert, false, false),
        CollectionOp::SetRemove => KCollPrimPlan::Simple(Prim::SetRemove, false, false),
        CollectionOp::SetUnion => KCollPrimPlan::Simple(Prim::SetUnion, false, false),
        CollectionOp::SetInter => KCollPrimPlan::Simple(Prim::SetInter, false, false),
        CollectionOp::SetDiff => KCollPrimPlan::Simple(Prim::SetDiff, false, false),
        CollectionOp::BytesMake => KCollPrimPlan::Simple(Prim::BytesMake, false, false),
        CollectionOp::BytesGet => KCollPrimPlan::Simple(Prim::BytesGet, false, false),
        CollectionOp::BytesLen => KCollPrimPlan::Simple(Prim::BytesLen, false, false),
        CollectionOp::BytesSlice => KCollPrimPlan::Simple(Prim::BytesSlice, false, false),
        CollectionOp::BytesConcat => KCollPrimPlan::Simple(Prim::BytesConcat, false, false),
        CollectionOp::StrLen => KCollPrimPlan::Simple(Prim::StrLen, false, false),
        CollectionOp::StrByteLen => KCollPrimPlan::Simple(Prim::StrByteLen, false, false),
        CollectionOp::StrCharAt => KCollPrimPlan::Simple(Prim::StrCharAt, false, false),
        CollectionOp::StrSlice => KCollPrimPlan::Simple(Prim::StrSlice, false, false),
        CollectionOp::StrByteAt => KCollPrimPlan::Simple(Prim::StrByteAt, false, false),
        CollectionOp::StrBytes => KCollPrimPlan::Simple(Prim::StrBytes, false, false),
        CollectionOp::StrCodepoints => KCollPrimPlan::Simple(Prim::StrCodepoints, false, false),
        CollectionOp::StrSplit => KCollPrimPlan::Simple(Prim::StrSplit, false, false),
        CollectionOp::StrLower => KCollPrimPlan::Simple(Prim::StrLower, false, false),
        CollectionOp::StrUpper => KCollPrimPlan::Simple(Prim::StrUpper, false, false),
        CollectionOp::StrTrim => KCollPrimPlan::Simple(Prim::StrTrim, false, false),
        CollectionOp::RangeSlice => KCollPrimPlan::Simple(Prim::RangeSlice, false, false),
        CollectionOp::SeqMake => KCollPrimPlan::Simple(Prim::SeqMake, false, false),
        CollectionOp::SeqConcat => KCollPrimPlan::Simple(Prim::SeqConcat, false, false),
        CollectionOp::SeqRangeSummary => KCollPrimPlan::Simple(Prim::SeqRangeSummary, false, false),
        CollectionOp::MapPatch { ranked } => KCollPrimPlan::MapPatch(ranked),
        CollectionOp::ArrayPatch { ranked, check_oob } => {
            KCollPrimPlan::ArrayPatch(ranked, check_oob)
        }
        CollectionOp::ArraySplice {
            ranked,
            array_edits,
            check_oob,
        } => KCollPrimPlan::ArraySplice(ranked, array_edits, check_oob),
        CollectionOp::FnPatch { ranked } => KCollPrimPlan::FnPatch(ranked),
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
        | CollectionOp::IntervalSetIsEmpty => KCollPrimPlan::IntervalSet,
    }
}

fn emit_kcoll_prim(
    ctx: &mut KernelLowerer<'_>,
    op: CollectionOp,
    mut args: Vec<TermId>,
    span: Span,
) -> TermId {
    match plan_kcoll_prim(op) {
        KCollPrimPlan::Simple(prim, swap_contains, negated) => {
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
        KCollPrimPlan::MapPatch(ranked) => {
            patch::emit_kmap_patch(ctx, args[0], args[1], ranked, span)
        }
        KCollPrimPlan::ArrayPatch(ranked, check_oob) => {
            patch::emit_karray_patch(ctx, args[0], args[1], ranked, check_oob, span)
        }
        KCollPrimPlan::ArraySplice(ranked, array_edits, check_oob) => {
            patch_splice::emit_karray_splice(
                ctx,
                args[0],
                args[1],
                ranked,
                array_edits,
                check_oob,
                span,
            )
        }
        KCollPrimPlan::FnPatch(ranked) => {
            patch::emit_kfn_patch(ctx, args[0], args[1], ranked, span)
        }
        KCollPrimPlan::IntervalSet => {
            crate::interval_set::emit_kernel_interval_set_op(ctx, op, args, span)
        }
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
        return kprim(ctx, Prim::MapMake, raw, span);
    }
    let mut acc = kprim(ctx, Prim::MapMake, Vec::new(), span);
    let mut idx = 0usize;
    for &inl in entries {
        if inl {
            let (k, v) = (raw[idx], raw[idx + 1]);
            idx += 2;
            acc = kprim(ctx, Prim::MapSet, vec![acc, k, v], span);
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

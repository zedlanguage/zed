//! ZIR and reference-kernel lowering helpers for static `TestIntervalSet`
//! predicates and first-class runtime `IntervalSet` operations (`design/05-04 §5c`).

#![forbid(unsafe_code)]

use zed_kernel::{Prim, Term, TermId, Value};
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::PatId;
use zed_zir::{
    ConstVal, EdgeFact, INTERVAL_SET_MAKE_MAGIC, PrimOp, TestIntervalSetSpec, ValueId, ZirType,
};

use crate::coll_ops::CollectionOp;
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::lower_expr_step::ZirLowerer;

/// Emits a static `TestIntervalSet` ZIR node (`PrimOp::RangeContains` with
/// `Unit`-typed `ZEDIS` spec bytes -> zero RC / zero heap allocation).
pub(crate) fn emit_zir_test_interval_set(
    ctx: &mut ZirLowerer<'_>,
    spec: &TestIntervalSetSpec,
    target: ValueId,
    span: Span,
) -> ValueId {
    let spec_val = ctx.emit_const(
        ctx.cur_region,
        ConstVal::Bytes(spec.encode()),
        EdgeFact::typed(ZirType::Unit),
        span,
    );
    ctx.emit_prim(
        ctx.cur_region,
        PrimOp::RangeContains,
        &[spec_val, target],
        EdgeFact::typed(ZirType::Bool),
        span,
    )
}

/// Emits a static `Prim::TestIntervalSet` kernel term sharing the exact `ZEDIS` encoding.
pub(crate) fn emit_kernel_test_interval_set(
    ctx: &mut KernelLowerer<'_>,
    spec: &TestIntervalSetSpec,
    target: TermId,
    span: Span,
) -> TermId {
    let spec_term = ctx
        .arena
        .alloc_spanned(Term::Lit(Value::Bytes(spec.encode())), span);
    ctx.arena.alloc_spanned(
        Term::Prim {
            prim: Prim::TestIntervalSet,
            args: vec![spec_term, target],
        },
        span,
    )
}

/// Attempts to lower a pure integer-literal/range `Pat::Or` directly into a
/// static `Prim::TestIntervalSet` kernel predicate, matching ZIR lowering.
pub(crate) fn try_lower_kor_interval_set(
    ctx: &mut KernelLowerer<'_>,
    pid: PatId,
    items: &[PatId],
    val: TermId,
    span: Span,
) -> Option<TermId> {
    let spec = super::extract_or_pat_spec(ctx.ast, ctx.interner, items)?;
    let ct = ctx
        .typed
        .effects
        .dead_branches
        .pat_requires_constant_time(pid);
    let spec = spec.with_constant_time(ct);
    Some(emit_kernel_test_interval_set(ctx, &spec, val, span))
}

fn emit_make_marker(ctx: &mut ZirLowerer<'_>, span: Span) -> ValueId {
    ctx.emit_const(
        ctx.cur_region,
        ConstVal::Bytes(INTERVAL_SET_MAKE_MAGIC.to_vec()),
        EdgeFact::typed(ZirType::Unit),
        span,
    )
}

/// Lowers any `CollectionOp::IntervalSet*` to existing ZIR `PrimOp`s.
///
/// When `constant_time` is `true` (`@cryptosafe` or `#secret` operand),
/// membership lowers to `PrimOp::RangeContains` so post-PE folding and dynamic
/// codegen both preserve constant-time branchless execution.
pub(crate) fn emit_zir_interval_set_op(
    ctx: &mut ZirLowerer<'_>,
    op: CollectionOp,
    args: &[ValueId],
    fact: EdgeFact,
    constant_time: bool,
    span: Span,
) -> ValueId {
    let r = ctx.cur_region;
    let contains_op = if constant_time {
        PrimOp::RangeContains
    } else {
        PrimOp::SetContains
    };
    match op {
        CollectionOp::IntervalSetEmpty => {
            let mk = emit_make_marker(ctx, span);
            let unit = ctx.emit_const(r, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), span);
            ctx.emit_prim(r, PrimOp::SetMake, &[mk, unit], fact, span)
        }
        CollectionOp::IntervalSetMake => {
            let mk = emit_make_marker(ctx, span);
            let mut ins = Vec::with_capacity(args.len() + 1);
            ins.push(mk);
            ins.extend_from_slice(args);
            ctx.emit_prim(r, PrimOp::SetMake, &ins, fact, span)
        }
        CollectionOp::IntervalSetFromRange => {
            let mk = emit_make_marker(ctx, span);
            let rng = if args.len() == 2 {
                ctx.emit_prim(
                    r,
                    PrimOp::RangeMake { inclusive: true },
                    args,
                    EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
                    span,
                )
            } else {
                args[0]
            };
            ctx.emit_prim(r, PrimOp::SetMake, &[mk, rng], fact, span)
        }
        CollectionOp::IntervalSetContains => ctx.emit_prim(r, contains_op, args, fact, span),
        CollectionOp::IntervalSetNotContains => {
            let b = ctx.emit_prim(r, contains_op, args, fact.clone(), span);
            ctx.emit_prim(r, PrimOp::Not, &[b], fact, span)
        }
        CollectionOp::IntervalSetUnion => ctx.emit_prim(r, PrimOp::SetUnion, args, fact, span),
        CollectionOp::IntervalSetIntersect => ctx.emit_prim(r, PrimOp::SetInter, args, fact, span),
        CollectionOp::IntervalSetDiff => ctx.emit_prim(r, PrimOp::SetDiff, args, fact, span),
        CollectionOp::IntervalSetLen => ctx.emit_prim(r, PrimOp::SetLen, args, fact, span),
        CollectionOp::IntervalSetCount => ctx.emit_prim(r, PrimOp::RangeLen, args, fact, span),
        CollectionOp::IntervalSetIsEmpty => {
            let cnt = ctx.emit_prim(
                r,
                PrimOp::RangeLen,
                args,
                EdgeFact::typed(ZirType::Int),
                span,
            );
            let zero = ctx.emit_const(
                r,
                ConstVal::Int(Int::zero()),
                EdgeFact::typed(ZirType::Int),
                span,
            );
            ctx.emit_prim(r, PrimOp::Eq, &[cnt, zero], fact, span)
        }
        _ => ctx.emit_const(r, ConstVal::Unit, fact, span),
    }
}

/// Lowers any `CollectionOp::IntervalSet*` to reference-kernel `Term::Prim`.
pub(crate) fn emit_kernel_interval_set_op(
    ctx: &mut KernelLowerer<'_>,
    op: CollectionOp,
    mut args: Vec<TermId>,
    span: Span,
) -> TermId {
    let mk = |ctx: &mut KernelLowerer<'_>, prim: Prim, a: Vec<TermId>| {
        ctx.arena.alloc_spanned(Term::Prim { prim, args: a }, span)
    };
    match op {
        CollectionOp::IntervalSetEmpty => {
            let u = ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span);
            mk(ctx, Prim::IntervalSetMake, vec![u])
        }
        CollectionOp::IntervalSetMake => mk(ctx, Prim::IntervalSetMake, args),
        CollectionOp::IntervalSetFromRange => {
            if args.len() == 2 {
                let rng = ctx.arena.alloc_spanned(
                    Term::Range {
                        start: args[0],
                        end: Some(args[1]),
                        inclusive: true,
                    },
                    span,
                );
                mk(ctx, Prim::IntervalSetMake, vec![rng])
            } else {
                mk(ctx, Prim::IntervalSetMake, args)
            }
        }
        CollectionOp::IntervalSetContains => {
            args.reverse();
            mk(ctx, Prim::ContainsKey, args)
        }
        CollectionOp::IntervalSetNotContains => {
            args.reverse();
            let hit = mk(ctx, Prim::ContainsKey, args);
            mk(ctx, Prim::Not, vec![hit])
        }
        CollectionOp::IntervalSetUnion => mk(ctx, Prim::SetUnion, args),
        CollectionOp::IntervalSetIntersect => mk(ctx, Prim::SetInter, args),
        CollectionOp::IntervalSetDiff => mk(ctx, Prim::SetDiff, args),
        CollectionOp::IntervalSetLen => mk(ctx, Prim::Count, args),
        CollectionOp::IntervalSetCount => mk(ctx, Prim::IntervalSetCount, args),
        CollectionOp::IntervalSetIsEmpty => {
            let cnt = mk(ctx, Prim::IntervalSetCount, args);
            let zero = ctx
                .arena
                .alloc_spanned(Term::Lit(Value::Int(Int::zero())), span);
            mk(ctx, Prim::Eq, vec![cnt, zero])
        }
        _ => ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span),
    }
}

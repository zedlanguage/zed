//! Exhaustive ZIR collection primitive planning and lowering for corpus-driven
//! collection ops (`.sum`, `.first`, `.last`, `.concat(sep)`, `.foldl`,
//! `.flatMap`, `::domain`, `Utf8String.sliceCodePoints(range)`).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, NodeId, ParamSpec, PrimOp, RegionId, RegionKind, ValueId,
    ZirType,
};

mod extrema;
mod reducers;
mod search;
mod topk;

use self::reducers::{
    fn_returns_direct_array, fn_returns_non_atom_array, maybe_seq_ordered_values,
};
pub(crate) use self::search::emit_zir_search_op;
use crate::coll_ops::CollectionOp;
use crate::coll_search::CollSearchOp;
use crate::elab::lower_expr_step::ZirLowerer;

/// Exhaustive ZIR lowering plan for every [`CollectionOp`] variant.
pub(crate) enum CollPrimPlan {
    Simple(PrimOp, bool),
    SeqRangeSummary,
    MapPatch(bool),
    ArrayPatch(bool, bool),
    ArraySplice(bool, bool, bool),
    FnPatch(bool),
    IntervalSet,
    Corpus,
    Quant,
    Search(CollSearchOp),
}

use CollPrimPlan as P;
use CollectionOp as O;

/// Maps every [`CollectionOp`] exhaustively to its [`CollPrimPlan`].
#[must_use]
pub(crate) const fn plan_coll_prim(op: CollectionOp) -> CollPrimPlan {
    match op {
        O::ArrayGet => P::Simple(PrimOp::ArrayGet, false),
        O::ArrayLen => P::Simple(PrimOp::ArrayLen, false),
        O::ArrayPush => P::Simple(PrimOp::ArrayPush, false),
        O::ArrayPop => P::Simple(PrimOp::ArrayPop, false),
        O::ArraySet => P::Simple(PrimOp::ArraySet, false),
        O::ArraySlice => P::Simple(PrimOp::ArraySlice, false),
        O::ArrayConcat => P::Simple(PrimOp::ArrayConcat, false),
        O::MapMake => P::Simple(PrimOp::MapMake, false),
        O::MapGet | O::SetGet => P::Simple(PrimOp::MapGet, false),
        O::MapSet => P::Simple(PrimOp::MapSet, false),
        O::MapRemove => P::Simple(PrimOp::MapRemove, false),
        O::MapLen => P::Simple(PrimOp::MapLen, false),
        O::MapContains => P::Simple(PrimOp::MapContains, false),
        O::MapNotContains => P::Simple(PrimOp::MapContains, true),
        O::MapKeys => P::Simple(PrimOp::MapKeys, false),
        O::MapValues => P::Simple(PrimOp::MapValues, false),
        O::SetMake => P::Simple(PrimOp::SetMake, false),
        O::SetInsert => P::Simple(PrimOp::SetInsert, false),
        O::SetRemove => P::Simple(PrimOp::SetRemove, false),
        O::SetLen => P::Simple(PrimOp::SetLen, false),
        O::SetContains => P::Simple(PrimOp::SetContains, false),
        O::SetNotContains => P::Simple(PrimOp::SetContains, true),
        O::SetUnion => P::Simple(PrimOp::SetUnion, false),
        O::SetInter => P::Simple(PrimOp::SetInter, false),
        O::SetDiff => P::Simple(PrimOp::SetDiff, false),
        O::BytesMake => P::Simple(PrimOp::BytesMake, false),
        O::BytesGet => P::Simple(PrimOp::BytesGet, false),
        O::BytesLen => P::Simple(PrimOp::BytesLen, false),
        O::BytesSlice => P::Simple(PrimOp::BytesSlice, false),
        O::BytesConcat => P::Simple(PrimOp::BytesConcat, false),
        O::StrLen => P::Simple(PrimOp::StrLen, false),
        O::StrByteLen => P::Simple(PrimOp::StrByteLen, false),
        O::StrCharAt => P::Simple(PrimOp::StrCharAt, false),
        O::StrSlice => P::Simple(PrimOp::StrSlice, false),
        O::StrByteAt => P::Simple(PrimOp::StrByteAt, false),
        O::StrBytes => P::Simple(PrimOp::StrBytes, false),
        O::StrCodepoints => P::Simple(PrimOp::StrCodepoints, false),
        O::StrSplit => P::Simple(PrimOp::StrSplit, false),
        O::StrLower => P::Simple(PrimOp::StrLower, false),
        O::StrUpper => P::Simple(PrimOp::StrUpper, false),
        O::StrTrim => P::Simple(PrimOp::StrTrim, false),
        O::StrNfc => P::Simple(PrimOp::StrNfc, false),
        O::StrNfd => P::Simple(PrimOp::StrNfd, false),
        O::StrNfkc => P::Simple(PrimOp::StrNfkc, false),
        O::StrNfkd => P::Simple(PrimOp::StrNfkd, false),
        O::RangeGet => P::Simple(PrimOp::RangeGet, false),
        O::RangeLen => P::Simple(PrimOp::RangeLen, false),
        O::RangeContains => P::Simple(PrimOp::RangeContains, false),
        O::RangeNotContains => P::Simple(PrimOp::RangeContains, true),
        O::RangeSlice => P::Simple(PrimOp::RangeSlice, false),
        O::SeqMake => P::Simple(PrimOp::SeqMake, false),
        O::SeqConcat => P::Simple(PrimOp::SeqConcat, false),
        O::SeqRangeSummary => P::SeqRangeSummary,
        O::MapPatch { ranked } => P::MapPatch(ranked),
        O::ArrayPatch { ranked, check_oob } => P::ArrayPatch(ranked, check_oob),
        O::ArraySplice {
            ranked: r,
            array_edits: a,
            check_oob: c,
        } => P::ArraySplice(r, a, c),
        O::FnPatch { ranked } => P::FnPatch(ranked),
        O::IntervalSetEmpty
        | O::IntervalSetMake
        | O::IntervalSetFromRange
        | O::IntervalSetContains
        | O::IntervalSetNotContains
        | O::IntervalSetUnion
        | O::IntervalSetIntersect
        | O::IntervalSetDiff
        | O::IntervalSetLen
        | O::IntervalSetCount
        | O::IntervalSetIsEmpty => P::IntervalSet,
        O::CollSum { .. }
        | O::CollFirst
        | O::CollLast
        | O::StrJoin
        | O::CollFoldl
        | O::CollFlatMap
        | O::CollDomain { .. }
        | O::StrSliceRange => P::Corpus,
        O::CollIsEmpty { .. }
        | O::ArrayContains
        | O::ArrayNotContains
        | O::BytesContains
        | O::BytesNotContains
        | O::SetIsSubsetOf
        | O::SetIsDisjoint
        | O::CollQuant { .. }
        | O::CollCountPred { .. } => P::Quant,
        O::CollSearch(s) => P::Search(s),
    }
}

/// Emits canonical RVSDG ZIR for corpus-driven [`CollectionOp`] primitives.
pub(crate) fn emit_corpus_coll_prim(
    ctx: &mut ZirLowerer<'_>,
    op: CollectionOp,
    args: &[ValueId],
    fact: EdgeFact,
    span: Span,
) -> ValueId {
    match op {
        CollectionOp::CollSum { is_float } => emit_zir_sum(ctx, args[0], is_float, &fact, span),
        CollectionOp::CollFirst => emit_zir_first_or_last(ctx, args[0], true, &fact, span),
        CollectionOp::CollLast => emit_zir_first_or_last(ctx, args[0], false, &fact, span),
        CollectionOp::StrJoin => emit_zir_str_join(ctx, args[0], args[1], &fact, span),
        CollectionOp::CollFoldl => emit_zir_foldl(ctx, args[0], args[1], args[2], &fact, span),
        CollectionOp::CollFlatMap => emit_zir_flat_map(ctx, args[0], args[1], &fact, span),
        CollectionOp::CollDomain { is_map, is_set } => {
            emit_zir_domain(ctx, args[0], is_map, is_set, &fact, span)
        }
        CollectionOp::StrSliceRange => emit_zir_str_slice_range(ctx, args[0], args[1], &fact, span),
        _ => ctx.emit_const(ctx.cur_region, ConstVal::Unit, fact, span),
    }
}

pub(super) fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

pub(super) fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

pub(super) fn emit_int(ctx: &mut ZirLowerer<'_>, reg: RegionId, n: i64, span: Span) -> ValueId {
    ctx.emit_const(reg, ConstVal::Int(Int::from(n)), int_f(), span)
}

pub(super) fn guard_non_atom<F>(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    val: ValueId,
    out_fact: &EdgeFact,
    span: Span,
    build_ok: F,
) -> ValueId
where
    F: FnOnce(&mut ZirLowerer<'_>, RegionId) -> ValueId,
{
    let is_atom = ctx.emit_prim(reg, PrimOp::IsAnyAtom, &[val], bool_f(), span);
    let (br_ok, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let (br_atom, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let ok_val = build_ok(ctx, br_ok);
    ctx.set_region_results(br_ok, &[ok_val]);
    ctx.set_region_results(br_atom, &[val]);
    ctx.emit_gamma(reg, is_atom, &[], &[br_ok, br_atom], out_fact, span)
}

pub(super) fn emit_counted_theta<F>(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    limit: ValueId,
    init_acc: ValueId,
    acc_fact: &EdgeFact,
    span: Span,
    mut body_fn: F,
) -> ValueId
where
    F: FnMut(&mut ZirLowerer<'_>, RegionId, ValueId, ValueId) -> ValueId,
{
    let zero = emit_int(ctx, reg, 0, span);
    let has_any = ctx.emit_prim(reg, PrimOp::Lt, &[zero, limit], bool_f(), span);
    let (br_skip, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_skip, &[init_acc]);

    let (br_run, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let (th_rid, tparams) = ctx.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f()), ParamSpec::new(acc_fact.clone())],
    );
    let (idx, acc) = (tparams[0], tparams[1]);
    let next_acc = body_fn(ctx, th_rid, idx, acc);
    let one = emit_int(ctx, th_rid, 1, span);
    let next_idx = ctx.emit_prim(th_rid, PrimOp::Add, &[idx, one], int_f(), span);
    let cont = ctx.emit_prim(th_rid, PrimOp::Lt, &[next_idx, limit], bool_f(), span);
    ctx.set_region_results(th_rid, &[cont, next_idx, next_acc]);

    let th_res = ctx.builder.emit_theta(
        br_run,
        th_rid,
        &[zero, init_acc],
        &[int_f(), acc_fact.clone()],
        span,
    );
    let outs = ctx.try_zir(th_res, (NodeId(0), Vec::new())).1;
    let out_acc = outs.get(1).copied().unwrap_or(init_acc);
    ctx.set_region_results(br_run, &[out_acc]);
    ctx.emit_gamma(reg, has_any, &[], &[br_skip, br_run], acc_fact, span)
}

fn emit_zir_sum(
    ctx: &mut ZirLowerer<'_>,
    coll: ValueId,
    is_float: bool,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let reg = ctx.cur_region;
    let sum_fact = if matches!(fact.ty, ZirType::Int | ZirType::F64 | ZirType::Rat) {
        fact.clone()
    } else if is_float {
        EdgeFact::typed(ZirType::F64)
    } else {
        EdgeFact::typed(ZirType::Int)
    };
    guard_non_atom(ctx, reg, coll, fact, span, |c, br| {
        let arr_f = EdgeFact::typed(ZirType::Array(Box::new(sum_fact.ty.clone())));
        let arr = maybe_seq_ordered_values(c, br, coll, arr_f, span);
        let zero = emit_int(c, br, 0, span);
        let len = c.emit_prim(br, PrimOp::ArrayLen, &[arr], int_f(), span);
        c.emit_prim(
            br,
            PrimOp::SeqRangeSummary,
            &[arr, zero, len],
            sum_fact,
            span,
        )
    })
}

fn emit_zir_first_or_last(
    ctx: &mut ZirLowerer<'_>,
    coll: ValueId,
    is_first: bool,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let reg = ctx.cur_region;
    let none_sym = ctx.interner.get("none").unwrap_or(SymId(0));
    guard_non_atom(ctx, reg, coll, fact, span, |c, br| {
        let arr = maybe_seq_ordered_values(c, br, coll, EdgeFact::unknown(), span);
        let zero = emit_int(c, br, 0, span);
        let len = c.emit_prim(br, PrimOp::ArrayLen, &[arr], int_f(), span);
        let has_any = c.emit_prim(br, PrimOp::Lt, &[zero, len], bool_f(), span);
        let (br_empty, _) = c.create_region(RegionKind::GammaBranch, &[]);
        let none_v = c.emit_const(
            br_empty,
            ConstVal::Atom(none_sym),
            EdgeFact::typed(ZirType::Atom(Some(none_sym))),
            span,
        );
        c.set_region_results(br_empty, &[none_v]);

        let (br_hit, _) = c.create_region(RegionKind::GammaBranch, &[]);
        let idx = if is_first {
            zero
        } else {
            let one = emit_int(c, br_hit, 1, span);
            c.emit_prim(br_hit, PrimOp::Sub, &[len, one], int_f(), span)
        };
        let elem = c.emit_prim(br_hit, PrimOp::ArrayGet, &[arr, idx], fact.clone(), span);
        c.set_region_results(br_hit, &[elem]);
        c.emit_gamma(br, has_any, &[], &[br_empty, br_hit], fact, span)
    })
}

fn emit_zir_str_join(
    ctx: &mut ZirLowerer<'_>,
    coll: ValueId,
    sep: ValueId,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let reg = ctx.cur_region;
    guard_non_atom(ctx, reg, coll, fact, span, |c, br0| {
        guard_non_atom(c, br0, sep, fact, span, |c1, br| {
            let seq = maybe_seq_ordered_values(
                c1,
                br,
                coll,
                EdgeFact::typed(ZirType::Array(Box::new(ZirType::Str))),
                span,
            );
            c1.emit_prim(br, PrimOp::StrJoin, &[seq, sep], fact.clone(), span)
        })
    })
}

fn emit_zir_foldl(
    ctx: &mut ZirLowerer<'_>,
    coll: ValueId,
    init: ValueId,
    step_fn: ValueId,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let reg = ctx.cur_region;
    guard_non_atom(ctx, reg, coll, fact, span, |c, br0| {
        guard_non_atom(c, br0, step_fn, fact, span, |c1, br| {
            let arr = maybe_seq_ordered_values(c1, br, coll, EdgeFact::unknown(), span);
            let len = c1.emit_prim(br, PrimOp::ArrayLen, &[arr], int_f(), span);
            emit_counted_theta(c1, br, len, init, fact, span, |c2, th, idx, acc| {
                let elem =
                    c2.emit_prim(th, PrimOp::ArrayGet, &[arr, idx], EdgeFact::unknown(), span);
                c2.emit_apply(th, ApplyTarget::Indirect, &[step_fn, acc, elem], fact, span)
            })
        })
    })
}

fn emit_zir_flat_map(
    ctx: &mut ZirLowerer<'_>,
    coll: ValueId,
    map_fn: ValueId,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let reg = ctx.cur_region;
    guard_non_atom(ctx, reg, coll, fact, span, |c, br0| {
        guard_non_atom(c, br0, map_fn, fact, span, |c1, br| {
            let arr = maybe_seq_ordered_values(c1, br, coll, EdgeFact::unknown(), span);
            let len = c1.emit_prim(br, PrimOp::ArrayLen, &[arr], int_f(), span);
            let fn_fact = c1.builder.module().edge_fact(map_fn).cloned();
            if fn_fact
                .as_ref()
                .is_some_and(|f| fn_returns_non_atom_array(&f.ty))
            {
                let init_arr = c1.emit_prim(br, PrimOp::ArrayMake, &[], fact.clone(), span);
                return emit_counted_theta(
                    c1,
                    br,
                    len,
                    init_arr,
                    fact,
                    span,
                    |c2, th, idx, acc| {
                        let elem = c2.emit_prim(
                            th,
                            PrimOp::ArrayGet,
                            &[arr, idx],
                            EdgeFact::unknown(),
                            span,
                        );
                        let sub = c2.emit_apply(
                            th,
                            ApplyTarget::Indirect,
                            &[map_fn, elem],
                            &EdgeFact::unknown(),
                            span,
                        );
                        let sub_len = c2.emit_prim(th, PrimOp::ArrayLen, &[sub], int_f(), span);
                        emit_counted_theta(c2, th, sub_len, acc, fact, span, |c3, th2, j, acc2| {
                            let item = c3.emit_prim(
                                th2,
                                PrimOp::ArrayGet,
                                &[sub, j],
                                EdgeFact::unknown(),
                                span,
                            );
                            c3.emit_prim(th2, PrimOp::ArrayPush, &[acc2, item], fact.clone(), span)
                        })
                    },
                );
            }
            let init_seq = c1.emit_prim(br, PrimOp::SeqMake, &[], fact.clone(), span);
            let sub_direct = fn_fact
                .as_ref()
                .is_some_and(|f| fn_returns_direct_array(&f.ty));
            emit_counted_theta(c1, br, len, init_seq, fact, span, |c2, th, idx, acc| {
                let elem =
                    c2.emit_prim(th, PrimOp::ArrayGet, &[arr, idx], EdgeFact::unknown(), span);
                let sub_raw = c2.emit_apply(
                    th,
                    ApplyTarget::Indirect,
                    &[map_fn, elem],
                    &EdgeFact::unknown(),
                    span,
                );
                let sub = if sub_direct {
                    sub_raw
                } else {
                    c2.emit_prim(
                        th,
                        PrimOp::SeqOrderedValues,
                        &[sub_raw],
                        EdgeFact::unknown(),
                        span,
                    )
                };
                c2.emit_prim(th, PrimOp::SeqConcat, &[acc, sub], fact.clone(), span)
            })
        })
    })
}

fn emit_zir_domain(
    ctx: &mut ZirLowerer<'_>,
    coll: ValueId,
    is_map: bool,
    is_set: bool,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    if is_set {
        return coll;
    }
    let reg = ctx.cur_region;
    guard_non_atom(ctx, reg, coll, fact, span, |c, br| {
        if is_map {
            let keys = c.emit_prim(br, PrimOp::MapKeys, &[coll], EdgeFact::unknown(), span);
            let len = c.emit_prim(br, PrimOp::ArrayLen, &[keys], int_f(), span);
            let init_set = c.emit_prim(br, PrimOp::SetMake, &[], fact.clone(), span);
            emit_counted_theta(c, br, len, init_set, fact, span, |c2, th, idx, acc| {
                let k = c2.emit_prim(
                    th,
                    PrimOp::ArrayGet,
                    &[keys, idx],
                    EdgeFact::unknown(),
                    span,
                );
                c2.emit_prim(th, PrimOp::SetInsert, &[acc, k], fact.clone(), span)
            })
        } else {
            let zero = emit_int(c, br, 0, span);
            let len = c.emit_prim(br, PrimOp::ArrayLen, &[coll], int_f(), span);
            c.emit_prim(
                br,
                PrimOp::RangeMake { inclusive: false },
                &[zero, len],
                fact.clone(),
                span,
            )
        }
    })
}

fn emit_zir_str_slice_range(
    ctx: &mut ZirLowerer<'_>,
    text: ValueId,
    rng: ValueId,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let reg = ctx.cur_region;
    let str_f = EdgeFact::typed(ZirType::Str);
    guard_non_atom(ctx, reg, text, fact, span, |c, br0| {
        guard_non_atom(c, br0, rng, fact, span, |c1, br| {
            let zero = emit_int(c1, br, 0, span);
            let len = c1.emit_prim(br, PrimOp::RangeLen, &[rng], int_f(), span);
            let has_any = c1.emit_prim(br, PrimOp::Lt, &[zero, len], bool_f(), span);
            let (br_empty, _) = c1.create_region(RegionKind::GammaBranch, &[]);
            let emp = c1.emit_const(br_empty, ConstVal::Str(String::new()), str_f, span);
            c1.set_region_results(br_empty, &[emp]);

            let (br_hit, _) = c1.create_region(RegionKind::GammaBranch, &[]);
            let lo = c1.emit_prim(br_hit, PrimOp::RangeGet, &[rng, zero], int_f(), span);
            let hi = c1.emit_prim(br_hit, PrimOp::Add, &[lo, len], int_f(), span);
            let sub = c1.emit_prim(
                br_hit,
                PrimOp::StrSlice,
                &[text, lo, hi],
                fact.clone(),
                span,
            );
            c1.set_region_results(br_hit, &[sub]);
            c1.emit_gamma(br, has_any, &[], &[br_empty, br_hit], fact, span)
        })
    })
}

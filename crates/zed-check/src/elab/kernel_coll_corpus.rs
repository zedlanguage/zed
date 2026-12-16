//! Exhaustive `zed-kernel` collection primitive planning and lowering for
//! corpus-driven ops (`.sum`, `.first`, `.last`, `.concat(sep)`, `.foldl`,
//! `.flatMap`, `::domain`, `Utf8String.sliceCodePoints(range)`).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_kernel::{MatchArm, Pattern, Prim, Term, TermId, Value};
use zed_num::Int;
use zed_span::Span;

mod extrema;
mod search;
mod topk;

pub(crate) use self::search::emit_kernel_search_op;
use crate::coll_ops::CollectionOp;
use crate::coll_search::CollSearchOp;
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_coll::emit_kcounted_gen;

/// Exhaustive `zed-kernel` lowering plan for every [`CollectionOp`] variant.
pub(crate) enum KCollPrimPlan {
    Simple(Prim, bool, bool),
    MapPatch(bool),
    ArrayPatch(bool, bool),
    ArraySplice(bool, bool, bool),
    FnPatch(bool),
    IntervalSet,
    Corpus,
    Quant,
    Search(CollSearchOp),
}

/// Maps every [`CollectionOp`] exhaustively to its [`KCollPrimPlan`].
#[must_use]
pub(crate) const fn plan_kcoll_prim(op: CollectionOp) -> KCollPrimPlan {
    use {CollectionOp as O, KCollPrimPlan as P};
    match op {
        O::ArrayGet => P::Simple(Prim::TupleGet, false, false),
        O::ArrayLen => P::Simple(Prim::ArrayLen, false, false),
        O::ArrayPush => P::Simple(Prim::ArrayPush, false, false),
        O::ArrayPop => P::Simple(Prim::ArrayPop, false, false),
        O::ArraySet => P::Simple(Prim::ArraySet, false, false),
        O::ArraySlice => P::Simple(Prim::ArraySlice, false, false),
        O::ArrayConcat => P::Simple(Prim::ArrayConcat, false, false),
        O::MapMake => P::Simple(Prim::MapMake, false, false),
        O::MapGet | O::SetGet => P::Simple(Prim::MapGet, false, false),
        O::RangeGet => P::Simple(Prim::RangeGet, false, false),
        O::MapSet => P::Simple(Prim::MapSet, false, false),
        O::MapRemove => P::Simple(Prim::MapRemove, false, false),
        O::MapLen | O::SetLen | O::RangeLen => P::Simple(Prim::Count, false, false),
        O::MapContains | O::SetContains => P::Simple(Prim::ContainsKey, true, false),
        O::MapNotContains | O::SetNotContains => P::Simple(Prim::ContainsKey, true, true),
        O::RangeContains => P::Simple(Prim::RangeContains, false, false),
        O::RangeNotContains => P::Simple(Prim::RangeContains, false, true),
        O::MapKeys => P::Simple(Prim::MapKeys, false, false),
        O::MapValues => P::Simple(Prim::MapValues, false, false),
        O::SetMake => P::Simple(Prim::SetMake, false, false),
        O::SetInsert => P::Simple(Prim::SetInsert, false, false),
        O::SetRemove => P::Simple(Prim::SetRemove, false, false),
        O::SetUnion => P::Simple(Prim::SetUnion, false, false),
        O::SetInter => P::Simple(Prim::SetInter, false, false),
        O::SetDiff => P::Simple(Prim::SetDiff, false, false),
        O::BytesMake => P::Simple(Prim::BytesMake, false, false),
        O::BytesGet => P::Simple(Prim::BytesGet, false, false),
        O::BytesLen => P::Simple(Prim::BytesLen, false, false),
        O::BytesSlice => P::Simple(Prim::BytesSlice, false, false),
        O::BytesConcat => P::Simple(Prim::BytesConcat, false, false),
        O::StrLen => P::Simple(Prim::StrLen, false, false),
        O::StrByteLen => P::Simple(Prim::StrByteLen, false, false),
        O::StrCharAt => P::Simple(Prim::StrCharAt, false, false),
        O::StrSlice => P::Simple(Prim::StrSlice, false, false),
        O::StrByteAt => P::Simple(Prim::StrByteAt, false, false),
        O::StrBytes => P::Simple(Prim::StrBytes, false, false),
        O::StrCodepoints => P::Simple(Prim::StrCodepoints, false, false),
        O::StrSplit => P::Simple(Prim::StrSplit, false, false),
        O::StrLower => P::Simple(Prim::StrLower, false, false),
        O::StrUpper => P::Simple(Prim::StrUpper, false, false),
        O::StrTrim => P::Simple(Prim::StrTrim, false, false),
        O::StrNfc => P::Simple(Prim::StrNfc, false, false),
        O::StrNfd => P::Simple(Prim::StrNfd, false, false),
        O::StrNfkc => P::Simple(Prim::StrNfkc, false, false),
        O::StrNfkd => P::Simple(Prim::StrNfkd, false, false),
        O::RangeSlice => P::Simple(Prim::RangeSlice, false, false),
        O::SeqMake => P::Simple(Prim::SeqMake, false, false),
        O::SeqConcat => P::Simple(Prim::SeqConcat, false, false),
        O::SeqRangeSummary => P::Simple(Prim::SeqRangeSummary, false, false),
        O::MapPatch { ranked } => P::MapPatch(ranked),
        O::ArrayPatch { ranked, check_oob } => P::ArrayPatch(ranked, check_oob),
        O::ArraySplice {
            ranked,
            array_edits,
            check_oob,
        } => P::ArraySplice(ranked, array_edits, check_oob),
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

/// Emits `zed-kernel` oracle terms for corpus-driven [`CollectionOp`] primitives.
pub(crate) fn emit_corpus_kcoll_prim(
    ctx: &mut KernelLowerer<'_>,
    op: CollectionOp,
    args: &[TermId],
    span: Span,
) -> TermId {
    match op {
        CollectionOp::CollSum { is_float } => emit_ksum(ctx, args[0], is_float, span),
        CollectionOp::CollFirst => emit_kfirst_or_last(ctx, args[0], true, span),
        CollectionOp::CollLast => emit_kfirst_or_last(ctx, args[0], false, span),
        CollectionOp::StrJoin => emit_kstr_join(ctx, args[0], args[1], span),
        CollectionOp::CollFoldl => emit_kfoldl(ctx, args[0], args[1], args[2], span),
        CollectionOp::CollFlatMap => emit_kflat_map(ctx, args[0], args[1], span),
        CollectionOp::CollDomain { is_map, is_set } => {
            emit_kdomain(ctx, args[0], is_map, is_set, span)
        }
        CollectionOp::StrSliceRange => emit_kstr_slice_range(ctx, args[0], args[1], span),
        _ => ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span),
    }
}

pub(super) fn kvar(ctx: &mut KernelLowerer<'_>, sym: SymId, span: Span) -> TermId {
    ctx.arena.alloc_spanned(Term::Var(sym), span)
}

pub(super) fn klit_int(ctx: &mut KernelLowerer<'_>, n: i64, span: Span) -> TermId {
    ctx.arena
        .alloc_spanned(Term::Lit(Value::Int(Int::from(n))), span)
}

pub(super) fn kprim(
    ctx: &mut KernelLowerer<'_>,
    prim: Prim,
    args: Vec<TermId>,
    span: Span,
) -> TermId {
    ctx.arena.alloc_spanned(Term::Prim { prim, args }, span)
}

pub(super) fn klet(
    ctx: &mut KernelLowerer<'_>,
    name: SymId,
    value: TermId,
    body: TermId,
    span: Span,
) -> TermId {
    ctx.arena
        .alloc_spanned(Term::Let { name, value, body }, span)
}

pub(super) fn kguard_non_atom<F>(
    ctx: &mut KernelLowerer<'_>,
    val: TermId,
    span: Span,
    build_ok: F,
) -> TermId
where
    F: FnOnce(&mut KernelLowerer<'_>, SymId) -> TermId,
{
    let s = ctx.fresh_sym();
    let v_scrut = kvar(ctx, s, span);
    let v_atom = kvar(ctx, s, span);
    let ok_body = build_ok(ctx, s);
    let matched = ctx.arena.alloc_spanned(
        Term::Match {
            scrutinee: v_scrut,
            arms: vec![
                MatchArm {
                    pattern: Pattern::AnyAtom(None),
                    body: v_atom,
                },
                MatchArm {
                    pattern: Pattern::Wildcard,
                    body: ok_body,
                },
            ],
        },
        span,
    );
    klet(ctx, s, val, matched, span)
}

fn emit_ksum(ctx: &mut KernelLowerer<'_>, coll: TermId, is_float: bool, span: Span) -> TermId {
    kguard_non_atom(ctx, coll, span, |c, c_s| {
        let arr_s = c.fresh_sym();
        let cv = kvar(c, c_s, span);
        let arr = kprim(c, Prim::SeqOrderedValues, vec![cv], span);
        let av1 = kvar(c, arr_s, span);
        let av2 = kvar(c, arr_s, span);
        let len = kprim(c, Prim::ArrayLen, vec![av1], span);
        let zero = klit_int(c, 0, span);
        let hint = klit_int(c, if is_float { 2 } else { 1 }, span);
        let sum = kprim(c, Prim::SeqRangeSummary, vec![av2, zero, len, hint], span);
        klet(c, arr_s, arr, sum, span)
    })
}

fn emit_kfirst_or_last(
    ctx: &mut KernelLowerer<'_>,
    coll: TermId,
    is_first: bool,
    span: Span,
) -> TermId {
    let none_sym = ctx.interner.get("none").unwrap_or(SymId(0));
    kguard_non_atom(ctx, coll, span, |c, c_s| {
        let (arr_s, len_s) = (c.fresh_sym(), c.fresh_sym());
        let cv = kvar(c, c_s, span);
        let arr = kprim(c, Prim::SeqOrderedValues, vec![cv], span);
        let av1 = kvar(c, arr_s, span);
        let len = kprim(c, Prim::ArrayLen, vec![av1], span);
        let zero = klit_int(c, 0, span);
        let lv1 = kvar(c, len_s, span);
        let cond = kprim(c, Prim::Lt, vec![zero, lv1], span);
        let av2 = kvar(c, arr_s, span);
        let idx = if is_first {
            klit_int(c, 0, span)
        } else {
            let lv2 = kvar(c, len_s, span);
            let one = klit_int(c, 1, span);
            kprim(c, Prim::Sub, vec![lv2, one], span)
        };
        let hit = kprim(c, Prim::TupleGet, vec![av2, idx], span);
        let none_t = c.arena.alloc_spanned(
            Term::Atom {
                name: none_sym,
                payload: Vec::new(),
            },
            span,
        );
        let br = c.arena.alloc_spanned(
            Term::If {
                cond,
                then_br: hit,
                else_br: none_t,
            },
            span,
        );
        let inner = klet(c, len_s, len, br, span);
        klet(c, arr_s, arr, inner, span)
    })
}

fn emit_kstr_join(ctx: &mut KernelLowerer<'_>, coll: TermId, sep: TermId, span: Span) -> TermId {
    kguard_non_atom(ctx, coll, span, |c, c_s| {
        kguard_non_atom(c, sep, span, |c1, sep_s| {
            let (arr_s, len_s) = (c1.fresh_sym(), c1.fresh_sym());
            let cv = kvar(c1, c_s, span);
            let arr = kprim(c1, Prim::SeqOrderedValues, vec![cv], span);
            let av1 = kvar(c1, arr_s, span);
            let len = kprim(c1, Prim::ArrayLen, vec![av1], span);
            let zero = klit_int(c1, 0, span);
            let lv1 = kvar(c1, len_s, span);
            let has_any = kprim(c1, Prim::Lt, vec![zero, lv1], span);

            let av2 = kvar(c1, arr_s, span);
            let z2 = klit_int(c1, 0, span);
            let first = kprim(c1, Prim::TupleGet, vec![av2, z2], span);
            let lv2 = kvar(c1, len_s, span);
            let one = klit_int(c1, 1, span);
            let rem = kprim(c1, Prim::Sub, vec![lv2, one], span);
            let joined = emit_kcounted_gen(c1, rem, first, span, |c2, idx, acc| {
                let one_i = klit_int(c2, 1, span);
                let pos = kprim(c2, Prim::Add, vec![idx, one_i], span);
                let av3 = kvar(c2, arr_s, span);
                let elem = kprim(c2, Prim::TupleGet, vec![av3, pos], span);
                let sv = kvar(c2, sep_s, span);
                let with_sep = kprim(c2, Prim::Concat, vec![acc, sv], span);
                kprim(c2, Prim::Concat, vec![with_sep, elem], span)
            });
            let emp = c1
                .arena
                .alloc_spanned(Term::Lit(Value::Str(String::new())), span);
            let br = c1.arena.alloc_spanned(
                Term::If {
                    cond: has_any,
                    then_br: joined,
                    else_br: emp,
                },
                span,
            );
            let inner = klet(c1, len_s, len, br, span);
            klet(c1, arr_s, arr, inner, span)
        })
    })
}

fn emit_kfoldl(
    ctx: &mut KernelLowerer<'_>,
    coll: TermId,
    init: TermId,
    step_fn: TermId,
    span: Span,
) -> TermId {
    kguard_non_atom(ctx, coll, span, |c, c_s| {
        kguard_non_atom(c, step_fn, span, |c1, fn_s| {
            let (arr_s, init_s) = (c1.fresh_sym(), c1.fresh_sym());
            let cv = kvar(c1, c_s, span);
            let arr = kprim(c1, Prim::SeqOrderedValues, vec![cv], span);
            let av1 = kvar(c1, arr_s, span);
            let len = kprim(c1, Prim::ArrayLen, vec![av1], span);
            let iv = kvar(c1, init_s, span);
            let loop_t = emit_kcounted_gen(c1, len, iv, span, |c2, idx, acc| {
                let av2 = kvar(c2, arr_s, span);
                let elem = kprim(c2, Prim::TupleGet, vec![av2, idx], span);
                let fv = kvar(c2, fn_s, span);
                c2.arena.alloc_spanned(
                    Term::App {
                        callee: fv,
                        args: vec![acc, elem],
                    },
                    span,
                )
            });
            let inner = klet(c1, init_s, init, loop_t, span);
            klet(c1, arr_s, arr, inner, span)
        })
    })
}

fn emit_kflat_map(ctx: &mut KernelLowerer<'_>, coll: TermId, map_fn: TermId, span: Span) -> TermId {
    kguard_non_atom(ctx, coll, span, |c, c_s| {
        kguard_non_atom(c, map_fn, span, |c1, fn_s| {
            let arr_s = c1.fresh_sym();
            let cv = kvar(c1, c_s, span);
            let arr = kprim(c1, Prim::SeqOrderedValues, vec![cv], span);
            let av1 = kvar(c1, arr_s, span);
            let len = kprim(c1, Prim::ArrayLen, vec![av1], span);
            let init_seq = kprim(c1, Prim::SeqMake, Vec::new(), span);
            let loop_t = emit_kcounted_gen(c1, len, init_seq, span, |c2, idx, acc| {
                let av2 = kvar(c2, arr_s, span);
                let elem = kprim(c2, Prim::TupleGet, vec![av2, idx], span);
                let fv = kvar(c2, fn_s, span);
                let sub_raw = c2.arena.alloc_spanned(
                    Term::App {
                        callee: fv,
                        args: vec![elem],
                    },
                    span,
                );
                let sub = kprim(c2, Prim::SeqOrderedValues, vec![sub_raw], span);
                kprim(c2, Prim::SeqConcat, vec![acc, sub], span)
            });
            klet(c1, arr_s, arr, loop_t, span)
        })
    })
}

fn emit_kdomain(
    ctx: &mut KernelLowerer<'_>,
    coll: TermId,
    is_map: bool,
    is_set: bool,
    span: Span,
) -> TermId {
    if is_set {
        return coll;
    }
    kguard_non_atom(ctx, coll, span, |c, c_s| {
        if is_map {
            let ks_s = c.fresh_sym();
            let cv = kvar(c, c_s, span);
            let keys = kprim(c, Prim::MapKeys, vec![cv], span);
            let kv1 = kvar(c, ks_s, span);
            let len = kprim(c, Prim::ArrayLen, vec![kv1], span);
            let init_set = kprim(c, Prim::SetMake, Vec::new(), span);
            let loop_t = emit_kcounted_gen(c, len, init_set, span, |c2, idx, acc| {
                let kv2 = kvar(c2, ks_s, span);
                let k = kprim(c2, Prim::TupleGet, vec![kv2, idx], span);
                kprim(c2, Prim::SetInsert, vec![acc, k], span)
            });
            klet(c, ks_s, keys, loop_t, span)
        } else {
            let cv = kvar(c, c_s, span);
            let len = kprim(c, Prim::ArrayLen, vec![cv], span);
            let zero = klit_int(c, 0, span);
            c.arena.alloc_spanned(
                Term::Range {
                    start: zero,
                    end: Some(len),
                    inclusive: false,
                },
                span,
            )
        }
    })
}

fn emit_kstr_slice_range(
    ctx: &mut KernelLowerer<'_>,
    text: TermId,
    rng: TermId,
    span: Span,
) -> TermId {
    kguard_non_atom(ctx, text, span, |c, t_s| {
        kguard_non_atom(c, rng, span, |c1, r_s| {
            let len_s = c1.fresh_sym();
            let rv1 = kvar(c1, r_s, span);
            let len = kprim(c1, Prim::Count, vec![rv1], span);
            let zero = klit_int(c1, 0, span);
            let lv1 = kvar(c1, len_s, span);
            let has_any = kprim(c1, Prim::Lt, vec![zero, lv1], span);

            let lo_s = c1.fresh_sym();
            let rv2 = kvar(c1, r_s, span);
            let z2 = klit_int(c1, 0, span);
            let lo = kprim(c1, Prim::RangeGet, vec![rv2, z2], span);
            let lo_v1 = kvar(c1, lo_s, span);
            let lo_v2 = kvar(c1, lo_s, span);
            let lv2 = kvar(c1, len_s, span);
            let hi = kprim(c1, Prim::Add, vec![lo_v1, lv2], span);
            let tv = kvar(c1, t_s, span);
            let sliced = kprim(c1, Prim::StrSlice, vec![tv, lo_v2, hi], span);
            let hit = klet(c1, lo_s, lo, sliced, span);
            let emp = c1
                .arena
                .alloc_spanned(Term::Lit(Value::Str(String::new())), span);
            let br = c1.arena.alloc_spanned(
                Term::If {
                    cond: has_any,
                    then_br: hit,
                    else_br: emp,
                },
                span,
            );
            klet(c1, len_s, len, br, span)
        })
    })
}

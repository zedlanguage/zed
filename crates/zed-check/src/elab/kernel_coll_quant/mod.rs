//! `zed-kernel` elaboration for Wave Q1 collection quantifiers (`any`, `all`,
//! `none`, `count(p)`), uniform `isEmpty`/`nonEmpty`, `Array`/`Bytes` membership,
//! and `Set` predicates (`isSubsetOf`, `isDisjoint`) (`design/03-03 §3.4.1`).

#![forbid(unsafe_code)]

mod loops;
use self::loops::{emit_kbool_loop, fetch_kiter_kv, prepare_kiter};

use zed_intern::SymId;
use zed_kernel::{MatchArm, Pattern, Prim, Term, TermId, Value};
use zed_num::Int;
use zed_span::Span;

use crate::coll_ops::{CollQuantCarrier, CollQuantKind, CollectionOp};
use crate::elab::kernel_bridge::KernelLowerer;

/// Emits `zed-kernel` terms matching [`crate::elab::lower_coll_quant`] 1-for-1.
pub(crate) fn emit_kquant_coll_prim(
    ctx: &mut KernelLowerer<'_>,
    op: CollectionOp,
    args: &[TermId],
    full_scan: bool,
    span: Span,
) -> TermId {
    match op {
        CollectionOp::CollIsEmpty { carrier, negated } => {
            emit_kis_empty(ctx, args[0], carrier, negated, span)
        }
        CollectionOp::ArrayContains => {
            emit_kseq_contains(ctx, args[0], args[1], false, false, full_scan, span)
        }
        CollectionOp::ArrayNotContains => {
            emit_kseq_contains(ctx, args[0], args[1], false, true, full_scan, span)
        }
        CollectionOp::BytesContains => {
            emit_kseq_contains(ctx, args[0], args[1], true, false, full_scan, span)
        }
        CollectionOp::BytesNotContains => {
            emit_kseq_contains(ctx, args[0], args[1], true, true, full_scan, span)
        }
        CollectionOp::SetIsSubsetOf => emit_kset_subset(ctx, args[0], args[1], span),
        CollectionOp::SetIsDisjoint => emit_kset_disjoint(ctx, args[0], args[1], span),
        CollectionOp::CollQuant {
            kind,
            carrier,
            arity,
            unbounded,
        } => {
            let pred = if arity == 0 {
                None
            } else {
                args.get(1).copied()
            };
            emit_kquant(
                ctx, args[0], pred, kind, carrier, arity, unbounded, full_scan, span,
            )
        }
        CollectionOp::CollCountPred { carrier, arity } => {
            emit_kcount_pred(ctx, args[0], args[1], carrier, arity, span)
        }
        _ => ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span),
    }
}

pub(super) fn kvar(ctx: &mut KernelLowerer<'_>, sym: SymId, span: Span) -> TermId {
    ctx.arena.alloc_spanned(Term::Var(sym), span)
}

pub(super) fn kprim(
    ctx: &mut KernelLowerer<'_>,
    prim: Prim,
    args: Vec<TermId>,
    span: Span,
) -> TermId {
    ctx.arena.alloc_spanned(Term::Prim { prim, args }, span)
}

pub(super) fn kint(ctx: &mut KernelLowerer<'_>, n: i64, span: Span) -> TermId {
    ctx.arena
        .alloc_spanned(Term::Lit(Value::Int(Int::from(n))), span)
}

pub(super) fn kbool(ctx: &mut KernelLowerer<'_>, b: bool, span: Span) -> TermId {
    ctx.arena.alloc_spanned(Term::Lit(Value::Bool(b)), span)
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

fn kguard_non_atom<F>(ctx: &mut KernelLowerer<'_>, val: TermId, span: Span, build_ok: F) -> TermId
where
    F: FnOnce(&mut KernelLowerer<'_>, SymId) -> TermId,
{
    let val_s = ctx.fresh_sym();
    let v1 = kvar(ctx, val_s, span);
    let atom_br = kvar(ctx, val_s, span);
    let ok_br = build_ok(ctx, val_s);
    let m = ctx.arena.alloc_spanned(
        Term::Match {
            scrutinee: v1,
            arms: vec![
                MatchArm {
                    pattern: Pattern::AnyAtom(None),
                    body: atom_br,
                },
                MatchArm {
                    pattern: Pattern::Wildcard,
                    body: ok_br,
                },
            ],
        },
        span,
    );
    klet(ctx, val_s, val, m, span)
}

fn emit_kis_empty(
    ctx: &mut KernelLowerer<'_>,
    coll: TermId,
    carrier: CollQuantCarrier,
    negated: bool,
    span: Span,
) -> TermId {
    kguard_non_atom(ctx, coll, span, |c, c_s| {
        let cv = kvar(c, c_s, span);
        let is_emp = match carrier {
            CollQuantCarrier::IntervalSet => {
                let len = kprim(c, Prim::IntervalSetCount, vec![cv], span);
                let zero = kint(c, 0, span);
                kprim(c, Prim::Eq, vec![len, zero], span)
            }
            _ => {
                let len_prim = match carrier {
                    CollQuantCarrier::Array => Prim::ArrayLen,
                    CollQuantCarrier::Map | CollQuantCarrier::Set | CollQuantCarrier::Range => {
                        Prim::Count
                    }
                    CollQuantCarrier::Bytes => Prim::BytesLen,
                    CollQuantCarrier::Str => Prim::StrLen,
                    CollQuantCarrier::IntervalSet => Prim::IntervalSetCount,
                };
                let len = kprim(c, len_prim, vec![cv], span);
                let z = kint(c, 0, span);
                kprim(c, Prim::Eq, vec![len, z], span)
            }
        };
        if negated {
            kprim(c, Prim::Not, vec![is_emp], span)
        } else {
            is_emp
        }
    })
}

fn emit_kseq_contains(
    ctx: &mut KernelLowerer<'_>,
    coll: TermId,
    target: TermId,
    is_bytes: bool,
    negated: bool,
    full_scan: bool,
    span: Span,
) -> TermId {
    let (len_p, get_p) = if is_bytes {
        (Prim::BytesLen, Prim::BytesGet)
    } else {
        (Prim::ArrayLen, Prim::TupleGet)
    };
    kguard_non_atom(ctx, coll, span, |c, c_s| {
        kguard_non_atom(c, target, span, |c1, t_s| {
            let cv = kvar(c1, c_s, span);
            let len = kprim(c1, len_p, vec![cv], span);
            let found = emit_kbool_loop(c1, Some(len), false, true, full_scan, span, |c2, idx| {
                let cv2 = kvar(c2, c_s, span);
                let el = kprim(c2, get_p, vec![cv2, idx], span);
                let tv = kvar(c2, t_s, span);
                kprim(c2, Prim::Eq, vec![el, tv], span)
            });
            if negated {
                kprim(c1, Prim::Not, vec![found], span)
            } else {
                found
            }
        })
    })
}

fn emit_kset_subset(ctx: &mut KernelLowerer<'_>, a: TermId, b: TermId, span: Span) -> TermId {
    kguard_non_atom(ctx, a, span, |c, a_s| {
        kguard_non_atom(c, b, span, |c1, b_s| {
            let av = kvar(c1, a_s, span);
            let bv = kvar(c1, b_s, span);
            let la = kprim(c1, Prim::Count, vec![av], span);
            let lb = kprim(c1, Prim::Count, vec![bv], span);
            let fits = kprim(c1, Prim::Le, vec![la, lb], span);
            let elems_s = c1.fresh_sym();
            let av2 = kvar(c1, a_s, span);
            let elems = kprim(c1, Prim::SeqOrderedValues, vec![av2], span);
            let ev1 = kvar(c1, elems_s, span);
            let len = kprim(c1, Prim::ArrayLen, vec![ev1], span);
            let ok = emit_kbool_loop(c1, Some(len), true, false, false, span, |c2, idx| {
                let ev2 = kvar(c2, elems_s, span);
                let el = kprim(c2, Prim::TupleGet, vec![ev2, idx], span);
                let bv2 = kvar(c2, b_s, span);
                kprim(c2, Prim::ContainsKey, vec![el, bv2], span)
            });
            let scan = klet(c1, elems_s, elems, ok, span);
            let fval = kbool(c1, false, span);
            c1.arena.alloc_spanned(
                Term::If {
                    cond: fits,
                    then_br: scan,
                    else_br: fval,
                },
                span,
            )
        })
    })
}

fn emit_kset_disjoint(ctx: &mut KernelLowerer<'_>, a: TermId, b: TermId, span: Span) -> TermId {
    kguard_non_atom(ctx, a, span, |c, a_s| {
        kguard_non_atom(c, b, span, |c1, b_s| {
            let av = kvar(c1, a_s, span);
            let bv = kvar(c1, b_s, span);
            let la = kprim(c1, Prim::Count, vec![av], span);
            let lb = kprim(c1, Prim::Count, vec![bv], span);
            let a_le_b = kprim(c1, Prim::Le, vec![la, lb], span);
            let then_br = emit_kdisjoint_scan(c1, a_s, b_s, span);
            let else_br = emit_kdisjoint_scan(c1, b_s, a_s, span);
            c1.arena.alloc_spanned(
                Term::If {
                    cond: a_le_b,
                    then_br,
                    else_br,
                },
                span,
            )
        })
    })
}

fn emit_kdisjoint_scan(
    ctx: &mut KernelLowerer<'_>,
    small_s: SymId,
    large_s: SymId,
    span: Span,
) -> TermId {
    let elems_s = ctx.fresh_sym();
    let sv = kvar(ctx, small_s, span);
    let elems = kprim(ctx, Prim::SeqOrderedValues, vec![sv], span);
    let ev1 = kvar(ctx, elems_s, span);
    let len = kprim(ctx, Prim::ArrayLen, vec![ev1], span);
    let hit = emit_kbool_loop(ctx, Some(len), false, true, false, span, |c2, idx| {
        let ev2 = kvar(c2, elems_s, span);
        let el = kprim(c2, Prim::TupleGet, vec![ev2, idx], span);
        let lv = kvar(c2, large_s, span);
        kprim(c2, Prim::ContainsKey, vec![el, lv], span)
    });
    let res = kprim(ctx, Prim::Not, vec![hit], span);
    klet(ctx, elems_s, elems, res, span)
}

#[expect(
    clippy::too_many_arguments,
    reason = "kernel quantifier emitter mirrors ZIR carrier, arity, unbounded, and full_scan flags"
)]
fn emit_kquant(
    ctx: &mut KernelLowerer<'_>,
    coll: TermId,
    pred: Option<TermId>,
    kind: CollQuantKind,
    carrier: CollQuantCarrier,
    arity: u8,
    unbounded: bool,
    full_scan: bool,
    span: Span,
) -> TermId {
    let is_all = kind == CollQuantKind::All;
    let negate_out = kind == CollQuantKind::None;
    let init_acc = is_all;
    let absorbing = !is_all;
    kguard_non_atom(ctx, coll, span, |c, c_s| {
        let build = |c1: &mut KernelLowerer<'_>, p_s: Option<SymId>| {
            let (src_s, src_bind, len_opt) =
                prepare_kiter(c1, c_s, carrier, arity, unbounded, span);
            let raw = emit_kbool_loop(
                c1,
                len_opt,
                init_acc,
                absorbing,
                full_scan,
                span,
                |c2, idx| {
                    let (k, v) = fetch_kiter_kv(c2, c_s, src_s, carrier, arity, idx, span);
                    match (arity, p_s) {
                        (0, _) => v,
                        (1, Some(ps)) => {
                            let f = kvar(c2, ps, span);
                            c2.arena.alloc_spanned(
                                Term::App {
                                    callee: f,
                                    args: vec![v],
                                },
                                span,
                            )
                        }
                        (_, Some(ps)) => {
                            let f = kvar(c2, ps, span);
                            c2.arena.alloc_spanned(
                                Term::App {
                                    callee: f,
                                    args: vec![k, v],
                                },
                                span,
                            )
                        }
                        _ => v,
                    }
                },
            );
            let res = if negate_out {
                kprim(c1, Prim::Not, vec![raw], span)
            } else {
                raw
            };
            src_bind.map_or(res, |b| klet(c1, src_s, b, res, span))
        };
        match pred {
            Some(p) => kguard_non_atom(c, p, span, |c1, ps| build(c1, Some(ps))),
            None => build(c, None),
        }
    })
}

fn emit_kcount_pred(
    ctx: &mut KernelLowerer<'_>,
    coll: TermId,
    pred: TermId,
    carrier: CollQuantCarrier,
    arity: u8,
    span: Span,
) -> TermId {
    kguard_non_atom(ctx, coll, span, |c, c_s| {
        kguard_non_atom(c, pred, span, |c1, p_s| {
            let (src_s, src_bind, len_opt) = prepare_kiter(c1, c_s, carrier, arity, false, span);
            let len = len_opt.unwrap_or_else(|| kint(c1, 0, span));
            let z = kint(c1, 0, span);
            let res = crate::elab::kernel_bridge_coll::emit_kcounted_gen(
                c1,
                len,
                z,
                span,
                |c2, idx, acc| {
                    let (k, v) = fetch_kiter_kv(c2, c_s, src_s, carrier, arity, idx, span);
                    let f = kvar(c2, p_s, span);
                    let call_args = if arity == 2 { vec![k, v] } else { vec![v] };
                    let hit = c2.arena.alloc_spanned(
                        Term::App {
                            callee: f,
                            args: call_args,
                        },
                        span,
                    );
                    let one = kint(c2, 1, span);
                    let inc = kprim(c2, Prim::Add, vec![acc, one], span);
                    c2.arena.alloc_spanned(
                        Term::If {
                            cond: hit,
                            then_br: inc,
                            else_br: acc,
                        },
                        span,
                    )
                },
            );
            src_bind.map_or(res, |b| klet(c1, src_s, b, res, span))
        })
    })
}

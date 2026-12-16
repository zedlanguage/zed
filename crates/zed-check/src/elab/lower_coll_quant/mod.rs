//! RVSDG ZIR lowering for collection quantifiers (`any`, `all`, `none`, `count(p)`),
//! uniform `isEmpty`/`nonEmpty`, `Array`/`Bytes` membership, and `Set` predicates
//! (`isSubsetOf`, `isDisjoint`) (`design/03-03 §3.4.1`).

#![forbid(unsafe_code)]

mod loops;
use self::loops::{emit_bool_theta, fetch_iter_kv, prepare_iter_source};

use zed_num::Int;
use zed_span::Span;
use zed_zir::par_fold_flags::{self, ParFoldFlags};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, NodeId, ParamSpec, PrimOp, RegionId, RegionKind, ValueId,
    ZirType,
};

use crate::coll_ops::{CollQuantCarrier, CollQuantKind, CollectionOp};
use crate::elab::lower_expr_step::ZirLowerer;

/// Emits canonical RVSDG ZIR for Wave Q1 collection quantifier/predicate ops.
pub(crate) fn emit_quant_coll_prim(
    ctx: &mut ZirLowerer<'_>,
    op: CollectionOp,
    args: &[ValueId],
    full_scan: bool,
    fact: EdgeFact,
    span: Span,
) -> ValueId {
    match op {
        CollectionOp::CollIsEmpty { carrier, negated } => {
            emit_zir_is_empty(ctx, args[0], carrier, negated, &fact, span)
        }
        CollectionOp::ArrayContains => {
            emit_zir_seq_contains(ctx, args[0], args[1], false, false, full_scan, &fact, span)
        }
        CollectionOp::ArrayNotContains => {
            emit_zir_seq_contains(ctx, args[0], args[1], false, true, full_scan, &fact, span)
        }
        CollectionOp::BytesContains => {
            emit_zir_seq_contains(ctx, args[0], args[1], true, false, full_scan, &fact, span)
        }
        CollectionOp::BytesNotContains => {
            emit_zir_seq_contains(ctx, args[0], args[1], true, true, full_scan, &fact, span)
        }
        CollectionOp::SetIsSubsetOf => emit_zir_set_subset(ctx, args[0], args[1], &fact, span),
        CollectionOp::SetIsDisjoint => emit_zir_set_disjoint(ctx, args[0], args[1], &fact, span),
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
            emit_zir_quant(
                ctx, args[0], pred, kind, carrier, arity, unbounded, full_scan, &fact, span,
            )
        }
        CollectionOp::CollCountPred { carrier, arity } => {
            emit_zir_count_pred(ctx, args[0], args[1], carrier, arity, &fact, span)
        }
        _ => ctx.emit_const(ctx.cur_region, ConstVal::Unit, fact, span),
    }
}

pub(super) fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
pub(super) fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
pub(super) fn emit_int(c: &mut ZirLowerer<'_>, r: RegionId, n: i64, sp: Span) -> ValueId {
    c.emit_const(r, ConstVal::Int(Int::from(n)), int_f(), sp)
}
pub(super) fn emit_bool(c: &mut ZirLowerer<'_>, r: RegionId, b: bool, sp: Span) -> ValueId {
    c.emit_const(r, ConstVal::Bool(b), bool_f(), sp)
}

fn guard_non_atom<F>(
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
    let is_a = ctx.emit_prim(reg, PrimOp::IsAnyAtom, &[val], bool_f(), span);
    let (br_ok, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let ok_v = build_ok(ctx, br_ok);
    ctx.set_region_results(br_ok, &[ok_v]);
    let (br_atom, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_atom, &[val]);
    ctx.emit_gamma(reg, is_a, &[], &[br_ok, br_atom], out_fact, span)
}

fn emit_zir_is_empty(
    ctx: &mut ZirLowerer<'_>,
    coll: ValueId,
    carrier: CollQuantCarrier,
    negated: bool,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let reg = ctx.cur_region;
    guard_non_atom(ctx, reg, coll, fact, span, |c, br| {
        let is_emp = if carrier == CollQuantCarrier::IntervalSet {
            let saved = c.cur_region;
            c.cur_region = br;
            let res = crate::interval_set::emit_zir_interval_set_op(
                c,
                CollectionOp::IntervalSetIsEmpty,
                &[coll],
                bool_f(),
                false,
                span,
            );
            c.cur_region = saved;
            res
        } else {
            let len_op = match carrier {
                CollQuantCarrier::Array => PrimOp::ArrayLen,
                CollQuantCarrier::Map => PrimOp::MapLen,
                CollQuantCarrier::Set => PrimOp::SetLen,
                CollQuantCarrier::Bytes => PrimOp::BytesLen,
                CollQuantCarrier::Range => PrimOp::RangeLen,
                CollQuantCarrier::Str | CollQuantCarrier::IntervalSet => PrimOp::StrLen,
            };
            let len = c.emit_prim(br, len_op, &[coll], int_f(), span);
            let zero = emit_int(c, br, 0, span);
            c.emit_prim(br, PrimOp::Eq, &[len, zero], bool_f(), span)
        };
        if negated {
            c.emit_prim(br, PrimOp::Not, &[is_emp], fact.clone(), span)
        } else {
            is_emp
        }
    })
}

#[expect(clippy::too_many_arguments, reason = "contains helper shares flags")]
fn emit_zir_seq_contains(
    ctx: &mut ZirLowerer<'_>,
    coll: ValueId,
    target: ValueId,
    is_bytes: bool,
    negated: bool,
    full_scan: bool,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let reg = ctx.cur_region;
    let (len_op, get_op) = if is_bytes {
        (PrimOp::BytesLen, PrimOp::BytesGet)
    } else {
        (PrimOp::ArrayLen, PrimOp::ArrayGet)
    };
    guard_non_atom(ctx, reg, coll, fact, span, |c, br0| {
        guard_non_atom(c, br0, target, fact, span, |c1, br| {
            let len = c1.emit_prim(br, len_op, &[coll], int_f(), span);
            let found = emit_bool_theta(
                c1,
                br,
                Some(len),
                false,
                true,
                full_scan,
                span,
                |c2, th, idx| {
                    let elem = c2.emit_prim(th, get_op, &[coll, idx], EdgeFact::unknown(), span);
                    c2.emit_prim(th, PrimOp::Eq, &[elem, target], bool_f(), span)
                },
            );
            if negated {
                c1.emit_prim(br, PrimOp::Not, &[found], fact.clone(), span)
            } else {
                found
            }
        })
    })
}

fn emit_zir_set_subset(
    ctx: &mut ZirLowerer<'_>,
    a: ValueId,
    b: ValueId,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let reg = ctx.cur_region;
    guard_non_atom(ctx, reg, a, fact, span, |c, br0| {
        guard_non_atom(c, br0, b, fact, span, |c1, br| {
            let la = c1.emit_prim(br, PrimOp::SetLen, &[a], int_f(), span);
            let lb = c1.emit_prim(br, PrimOp::SetLen, &[b], int_f(), span);
            let fits = c1.emit_prim(br, PrimOp::Le, &[la, lb], bool_f(), span);
            let (br_false, _) = c1.create_region(RegionKind::GammaBranch, &[]);
            let fval = emit_bool(c1, br_false, false, span);
            c1.set_region_results(br_false, &[fval]);
            let (br_scan, _) = c1.create_region(RegionKind::GammaBranch, &[]);
            let elems = c1.emit_prim(
                br_scan,
                PrimOp::SeqOrderedValues,
                &[a],
                EdgeFact::unknown(),
                span,
            );
            let len = c1.emit_prim(br_scan, PrimOp::ArrayLen, &[elems], int_f(), span);
            let ok = emit_bool_theta(
                c1,
                br_scan,
                Some(len),
                true,
                false,
                false,
                span,
                |c2, th, i| {
                    let el =
                        c2.emit_prim(th, PrimOp::ArrayGet, &[elems, i], EdgeFact::unknown(), span);
                    c2.emit_prim(th, PrimOp::SetContains, &[b, el], bool_f(), span)
                },
            );
            c1.set_region_results(br_scan, &[ok]);
            c1.emit_gamma(br, fits, &[], &[br_false, br_scan], fact, span)
        })
    })
}

fn emit_zir_set_disjoint(
    ctx: &mut ZirLowerer<'_>,
    a: ValueId,
    b: ValueId,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let reg = ctx.cur_region;
    guard_non_atom(ctx, reg, a, fact, span, |c, br0| {
        guard_non_atom(c, br0, b, fact, span, |c1, br| {
            let la = c1.emit_prim(br, PrimOp::SetLen, &[a], int_f(), span);
            let lb = c1.emit_prim(br, PrimOp::SetLen, &[b], int_f(), span);
            let a_le_b = c1.emit_prim(br, PrimOp::Le, &[la, lb], bool_f(), span);
            let (br_b_small, _) = c1.create_region(RegionKind::GammaBranch, &[]);
            let r_b = emit_disjoint_scan(c1, br_b_small, b, a, span);
            c1.set_region_results(br_b_small, &[r_b]);
            let (br_a_small, _) = c1.create_region(RegionKind::GammaBranch, &[]);
            let r_a = emit_disjoint_scan(c1, br_a_small, a, b, span);
            c1.set_region_results(br_a_small, &[r_a]);
            c1.emit_gamma(br, a_le_b, &[], &[br_b_small, br_a_small], fact, span)
        })
    })
}

fn emit_disjoint_scan(
    ctx: &mut ZirLowerer<'_>,
    br: RegionId,
    small: ValueId,
    large: ValueId,
    span: Span,
) -> ValueId {
    let elems = ctx.emit_prim(
        br,
        PrimOp::SeqOrderedValues,
        &[small],
        EdgeFact::unknown(),
        span,
    );
    let len = ctx.emit_prim(br, PrimOp::ArrayLen, &[elems], int_f(), span);
    let hit = emit_bool_theta(ctx, br, Some(len), false, true, false, span, |c2, th, i| {
        let el = c2.emit_prim(th, PrimOp::ArrayGet, &[elems, i], EdgeFact::unknown(), span);
        c2.emit_prim(th, PrimOp::SetContains, &[large, el], bool_f(), span)
    });
    ctx.emit_prim(br, PrimOp::Not, &[hit], bool_f(), span)
}

#[expect(
    clippy::too_many_arguments,
    reason = "quantifier emitter shares controls"
)]
fn emit_zir_quant(
    ctx: &mut ZirLowerer<'_>,
    coll: ValueId,
    pred: Option<ValueId>,
    kind: CollQuantKind,
    carrier: CollQuantCarrier,
    arity: u8,
    unbounded: bool,
    full_scan: bool,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let reg = ctx.cur_region;
    let is_all = kind == CollQuantKind::All;
    let negate_out = kind == CollQuantKind::None;
    let (init_acc, absorbing) = (is_all, !is_all);
    guard_non_atom(ctx, reg, coll, fact, span, |c, br0| {
        if arity == 0 && carrier == CollQuantCarrier::Array && !full_scan {
            let op_code = if is_all {
                par_fold_flags::op::PAR_AND
            } else {
                par_fold_flags::op::PAR_OR
            };
            let flags = ParFoldFlags {
                op: op_code,
                policy: par_fold_flags::policy::CANONICAL_TREE,
                carrier: par_fold_flags::carrier::BOOL,
                empty_returns_atom: false,
            };
            let fconst = emit_int(c, br0, flags.encode(), span);
            let raw = c.emit_prim(br0, PrimOp::ParFold, &[coll, fconst], bool_f(), span);
            return if negate_out {
                c.emit_prim(br0, PrimOp::Not, &[raw], fact.clone(), span)
            } else {
                raw
            };
        }
        let body = |c1: &mut ZirLowerer<'_>, br: RegionId| {
            let (src, len_opt) = prepare_iter_source(c1, br, coll, carrier, arity, unbounded, span);
            let raw = emit_bool_theta(
                c1,
                br,
                len_opt,
                init_acc,
                absorbing,
                full_scan,
                span,
                |c2, th, idx| {
                    let (k, v) = fetch_iter_kv(c2, th, coll, src, carrier, arity, idx, span);
                    match (arity, pred) {
                        (0, _) => v,
                        (1, Some(p)) => {
                            c2.emit_apply(th, ApplyTarget::Indirect, &[p, v], &bool_f(), span)
                        }
                        (_, Some(p)) => {
                            c2.emit_apply(th, ApplyTarget::Indirect, &[p, k, v], &bool_f(), span)
                        }
                        _ => v,
                    }
                },
            );
            if negate_out {
                c1.emit_prim(br, PrimOp::Not, &[raw], fact.clone(), span)
            } else {
                raw
            }
        };
        match pred {
            Some(p) => guard_non_atom(c, br0, p, fact, span, body),
            None => body(c, br0),
        }
    })
}

fn emit_zir_count_pred(
    ctx: &mut ZirLowerer<'_>,
    coll: ValueId,
    pred: ValueId,
    carrier: CollQuantCarrier,
    arity: u8,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let reg = ctx.cur_region;
    guard_non_atom(ctx, reg, coll, fact, span, |c, br0| {
        guard_non_atom(c, br0, pred, fact, span, |c1, br| {
            let (src, len_opt) = prepare_iter_source(c1, br, coll, carrier, arity, false, span);
            let len = len_opt.unwrap_or_else(|| emit_int(c1, br, 0, span));
            let zero = emit_int(c1, br, 0, span);
            let has_any = c1.emit_prim(br, PrimOp::Lt, &[zero, len], bool_f(), span);
            let (br_skip, _) = c1.create_region(RegionKind::GammaBranch, &[]);
            c1.set_region_results(br_skip, &[zero]);
            let (br_run, _) = c1.create_region(RegionKind::GammaBranch, &[]);
            let (th, ps) = c1.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
            );
            let (idx, acc) = (ps[0], ps[1]);
            let (k, v) = fetch_iter_kv(c1, th, coll, src, carrier, arity, idx, span);
            let hit = if arity == 2 {
                c1.emit_apply(th, ApplyTarget::Indirect, &[pred, k, v], &bool_f(), span)
            } else {
                c1.emit_apply(th, ApplyTarget::Indirect, &[pred, v], &bool_f(), span)
            };
            let (br_no, _) = c1.create_region(RegionKind::GammaBranch, &[]);
            let z0 = emit_int(c1, br_no, 0, span);
            c1.set_region_results(br_no, &[z0]);
            let (br_yes, _) = c1.create_region(RegionKind::GammaBranch, &[]);
            let o1 = emit_int(c1, br_yes, 1, span);
            c1.set_region_results(br_yes, &[o1]);
            let inc = c1.emit_gamma(th, hit, &[], &[br_no, br_yes], &int_f(), span);
            let acc_next = c1.emit_prim(th, PrimOp::Add, &[acc, inc], int_f(), span);
            let one = emit_int(c1, th, 1, span);
            let idx_next = c1.emit_prim(th, PrimOp::Add, &[idx, one], int_f(), span);
            let cont = c1.emit_prim(th, PrimOp::Lt, &[idx_next, len], bool_f(), span);
            c1.set_region_results(th, &[cont, idx_next, acc_next]);
            let th_res =
                c1.builder
                    .emit_theta(br_run, th, &[zero, zero], &[int_f(), int_f()], span);
            let outs = c1.try_zir(th_res, (NodeId(0), Vec::new())).1;
            let out_acc = outs.get(1).copied().unwrap_or(zero);
            c1.set_region_results(br_run, &[out_acc]);
            c1.emit_gamma(br, has_any, &[], &[br_skip, br_run], fact, span)
        })
    })
}

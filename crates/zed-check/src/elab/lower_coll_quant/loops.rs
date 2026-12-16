//! Iterator and short-circuit theta-loop helpers for Wave Q1 ZIR lowering.

#![forbid(unsafe_code)]

use zed_span::Span;
use zed_zir::{EdgeFact, NodeId, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirType};

use crate::coll_ops::CollQuantCarrier;
use crate::elab::lower_expr_step::ZirLowerer;

use super::{bool_f, emit_bool, emit_int, int_f};

pub(super) fn prepare_iter_source(
    ctx: &mut ZirLowerer<'_>,
    br: RegionId,
    coll: ValueId,
    carrier: CollQuantCarrier,
    arity: u8,
    unbounded: bool,
    span: Span,
) -> (ValueId, Option<ValueId>) {
    match carrier {
        CollQuantCarrier::Array => {
            let len = ctx.emit_prim(br, PrimOp::ArrayLen, &[coll], int_f(), span);
            (coll, Some(len))
        }
        CollQuantCarrier::Bytes => {
            let len = ctx.emit_prim(br, PrimOp::BytesLen, &[coll], int_f(), span);
            (coll, Some(len))
        }
        CollQuantCarrier::Range => {
            if unbounded {
                (coll, None)
            } else {
                let len = ctx.emit_prim(br, PrimOp::RangeLen, &[coll], int_f(), span);
                (coll, Some(len))
            }
        }
        CollQuantCarrier::Str => {
            let len = ctx.emit_prim(br, PrimOp::StrLen, &[coll], int_f(), span);
            (coll, Some(len))
        }
        CollQuantCarrier::Map if arity == 2 => {
            let keys = ctx.emit_prim(br, PrimOp::MapKeys, &[coll], EdgeFact::unknown(), span);
            let len = ctx.emit_prim(br, PrimOp::ArrayLen, &[keys], int_f(), span);
            (keys, Some(len))
        }
        CollQuantCarrier::Map | CollQuantCarrier::Set | CollQuantCarrier::IntervalSet => {
            let vals = ctx.emit_prim(
                br,
                PrimOp::SeqOrderedValues,
                &[coll],
                EdgeFact::unknown(),
                span,
            );
            let len = ctx.emit_prim(br, PrimOp::ArrayLen, &[vals], int_f(), span);
            (vals, Some(len))
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "iter fetch needs carrier and idx"
)]
pub(super) fn fetch_iter_kv(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    coll: ValueId,
    src: ValueId,
    carrier: CollQuantCarrier,
    arity: u8,
    idx: ValueId,
    span: Span,
) -> (ValueId, ValueId) {
    match carrier {
        CollQuantCarrier::Array => {
            let v = ctx.emit_prim(
                reg,
                PrimOp::ArrayGet,
                &[src, idx],
                EdgeFact::unknown(),
                span,
            );
            (idx, v)
        }
        CollQuantCarrier::Bytes => {
            let v = ctx.emit_prim(reg, PrimOp::BytesGet, &[src, idx], int_f(), span);
            (idx, v)
        }
        CollQuantCarrier::Range => {
            let v = ctx.emit_prim(reg, PrimOp::RangeGet, &[src, idx], int_f(), span);
            (idx, v)
        }
        CollQuantCarrier::Str => {
            let v = ctx.emit_prim(
                reg,
                PrimOp::StrCharAt,
                &[src, idx],
                EdgeFact::typed(ZirType::Str),
                span,
            );
            (idx, v)
        }
        CollQuantCarrier::Map if arity == 2 => {
            let k = ctx.emit_prim(
                reg,
                PrimOp::ArrayGet,
                &[src, idx],
                EdgeFact::unknown(),
                span,
            );
            let v = ctx.emit_prim(reg, PrimOp::MapGet, &[coll, k], EdgeFact::unknown(), span);
            (k, v)
        }
        CollQuantCarrier::Set => {
            let v = ctx.emit_prim(
                reg,
                PrimOp::ArrayGet,
                &[src, idx],
                EdgeFact::unknown(),
                span,
            );
            (v, v)
        }
        CollQuantCarrier::Map | CollQuantCarrier::IntervalSet => {
            let v = ctx.emit_prim(
                reg,
                PrimOp::ArrayGet,
                &[src, idx],
                EdgeFact::unknown(),
                span,
            );
            (idx, v)
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "theta builder shares loop controls"
)]
pub(super) fn emit_bool_theta<F>(
    ctx: &mut ZirLowerer<'_>,
    br: RegionId,
    len_opt: Option<ValueId>,
    init_acc: bool,
    absorbing: bool,
    full_scan: bool,
    span: Span,
    step: F,
) -> ValueId
where
    F: FnOnce(&mut ZirLowerer<'_>, RegionId, ValueId) -> ValueId,
{
    let zero = emit_int(ctx, br, 0, span);
    let init_v = emit_bool(ctx, br, init_acc, span);
    let run_loop = |c: &mut ZirLowerer<'_>, run_br: RegionId| {
        let (th, ps) = c.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(int_f()), ParamSpec::new(bool_f())],
        );
        let (idx, acc) = (ps[0], ps[1]);
        let b = step(c, th, idx);
        let acc_next = if absorbing {
            c.emit_prim(th, PrimOp::Or, &[acc, b], bool_f(), span)
        } else {
            c.emit_prim(th, PrimOp::And, &[acc, b], bool_f(), span)
        };
        let one = emit_int(c, th, 1, span);
        let idx_next = c.emit_prim(th, PrimOp::Add, &[idx, one], int_f(), span);
        let not_abs = if full_scan {
            emit_bool(c, th, true, span)
        } else {
            let abs_c = emit_bool(c, th, absorbing, span);
            c.emit_prim(th, PrimOp::Ne, &[b, abs_c], bool_f(), span)
        };
        let cont = match len_opt {
            Some(len) => {
                let in_b = c.emit_prim(th, PrimOp::Lt, &[idx_next, len], bool_f(), span);
                if full_scan {
                    in_b
                } else {
                    c.emit_prim(th, PrimOp::And, &[in_b, not_abs], bool_f(), span)
                }
            }
            None => not_abs,
        };
        c.set_region_results(th, &[cont, idx_next, acc_next]);
        let th_res = c
            .builder
            .emit_theta(run_br, th, &[zero, init_v], &[int_f(), bool_f()], span);
        let outs = c.try_zir(th_res, (NodeId(0), Vec::new())).1;
        outs.get(1).copied().unwrap_or(init_v)
    };
    match len_opt {
        Some(len) => {
            let has_any = ctx.emit_prim(br, PrimOp::Lt, &[zero, len], bool_f(), span);
            let (br_skip, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
            ctx.set_region_results(br_skip, &[init_v]);
            let (br_run, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
            let res = run_loop(ctx, br_run);
            ctx.set_region_results(br_run, &[res]);
            ctx.emit_gamma(br, has_any, &[], &[br_skip, br_run], &bool_f(), span)
        }
        None => run_loop(ctx, br),
    }
}

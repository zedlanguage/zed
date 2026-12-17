//! ZIR and `zed-kernel` lowering for prelude `f64 -> int` rounding functions
//! (`floor`, `ceil`, `trunc`), keeping 100% 4-way differential parity
//! (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF`) using only
//! existing scalar `CastToInt` / `CastToF64` / comparison / `Gamma` ops.

#![forbid(unsafe_code)]

use zed_kernel::{Prim, Term, TermId, Value};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, PrimOp, RegionKind, ValueId, ZirType};

use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_flow::gen_loop::klet;
use crate::elab::lower_ports::ZirLowerer;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MathRoundOp {
    Trunc,
    Floor,
    Ceil,
}

fn classify_math_round(name: &str) -> Option<MathRoundOp> {
    match name {
        "trunc" => Some(MathRoundOp::Trunc),
        "floor" => Some(MathRoundOp::Floor),
        "ceil" => Some(MathRoundOp::Ceil),
        _ => None,
    }
}

fn emit_zir_select_int(
    ctx: &mut ZirLowerer<'_>,
    cond: ValueId,
    on_true: ValueId,
    on_false: ValueId,
    ret_fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let r = ctx.cur_region;
    let (br_f, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_f, &[on_false]);
    let (br_t, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_t, &[on_true]);
    ctx.emit_gamma(r, cond, &[], &[br_f, br_t], ret_fact, span)
}

/// Lowers prelude `trunc`/`floor`/`ceil` (`f64 -> int`) into scalar ZIR.
pub(crate) fn try_emit_zir_math_round(
    ctx: &mut ZirLowerer<'_>,
    name: &str,
    args: &[ValueId],
    ret_fact: &EdgeFact,
    span: Span,
) -> Option<ValueId> {
    let op = classify_math_round(name)?;
    let &[x] = args else {
        return None;
    };
    let r = ctx.cur_region;
    let int_f = EdgeFact::typed(ZirType::Int);
    let f64_f = EdgeFact::typed(ZirType::F64);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let t = ctx.emit_prim(r, PrimOp::CastToInt, &[x], int_f.clone(), span);
    match op {
        MathRoundOp::Trunc => Some(t),
        MathRoundOp::Floor => {
            let tf = ctx.emit_prim(r, PrimOp::CastToF64, &[t], f64_f, span);
            let one = ctx.emit_const(r, ConstVal::Int(Int::one()), int_f.clone(), span);
            let cond = ctx.emit_prim(r, PrimOp::Lt, &[x, tf], bool_f, span);
            let t_sub = ctx.emit_prim(r, PrimOp::Sub, &[t, one], int_f, span);
            Some(emit_zir_select_int(ctx, cond, t_sub, t, ret_fact, span))
        }
        MathRoundOp::Ceil => {
            let tf = ctx.emit_prim(r, PrimOp::CastToF64, &[t], f64_f, span);
            let one = ctx.emit_const(r, ConstVal::Int(Int::one()), int_f.clone(), span);
            let cond = ctx.emit_prim(r, PrimOp::Gt, &[x, tf], bool_f, span);
            let t_add = ctx.emit_prim(r, PrimOp::Add, &[t, one], int_f, span);
            Some(emit_zir_select_int(ctx, cond, t_add, t, ret_fact, span))
        }
    }
}

fn kp(ctx: &mut KernelLowerer<'_>, prim: Prim, args: Vec<TermId>, span: Span) -> TermId {
    ctx.arena.alloc_spanned(Term::Prim { prim, args }, span)
}

fn kif(
    ctx: &mut KernelLowerer<'_>,
    cond: TermId,
    then_br: TermId,
    else_br: TermId,
    span: Span,
) -> TermId {
    ctx.arena.alloc_spanned(
        Term::If {
            cond,
            then_br,
            else_br,
        },
        span,
    )
}

/// Lowers prelude `trunc`/`floor`/`ceil` (`f64 -> int`) into `zed-kernel`.
pub(crate) fn try_emit_kernel_math_round(
    ctx: &mut KernelLowerer<'_>,
    name: &str,
    args: &[TermId],
    span: Span,
) -> Option<TermId> {
    let op = classify_math_round(name)?;
    let &[x_arg] = args else {
        return None;
    };
    let x_sym = ctx.fresh_sym();
    let t_sym = ctx.fresh_sym();
    let xv = ctx.arena.alloc_spanned(Term::Var(x_sym), span);
    let tv = ctx.arena.alloc_spanned(Term::Var(t_sym), span);
    let t_expr = kp(ctx, Prim::CastToInt, vec![xv], span);
    let body = match op {
        MathRoundOp::Trunc => return Some(klet(x_sym, x_arg, t_expr, span, ctx)),
        MathRoundOp::Floor => {
            let tf = kp(ctx, Prim::CastToF64, vec![tv], span);
            let one = ctx
                .arena
                .alloc_spanned(Term::Lit(Value::Int(Int::one())), span);
            let cond = kp(ctx, Prim::Lt, vec![xv, tf], span);
            let t_sub = kp(ctx, Prim::Sub, vec![tv, one], span);
            kif(ctx, cond, t_sub, tv, span)
        }
        MathRoundOp::Ceil => {
            let tf = kp(ctx, Prim::CastToF64, vec![tv], span);
            let one = ctx
                .arena
                .alloc_spanned(Term::Lit(Value::Int(Int::one())), span);
            let cond = kp(ctx, Prim::Gt, vec![xv, tf], span);
            let t_add = kp(ctx, Prim::Add, vec![tv, one], span);
            kif(ctx, cond, t_add, tv, span)
        }
    };
    let let_t = klet(t_sym, t_expr, body, span, ctx);
    Some(klet(x_sym, x_arg, let_t, span, ctx))
}

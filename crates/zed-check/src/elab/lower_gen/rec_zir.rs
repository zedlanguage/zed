//! ZIR elaboration entry and loose-atom short-circuit wrapper for recursive
//! `.fold` and `.map` method calls.

use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId};
use zed_zir::{ConstVal, EdgeFact, PrimOp, RegionId, RegionKind, ValueId, ZirType};

use crate::elab::ElabError;
use crate::elab::lower_expr_step::{LowerStep, ZirLowerer, drain_vals};
use crate::elab::lower_gen::{GenFrameKind, GenLowerFrame};
use crate::rec_fold::elab_shape::{RecShapeGraph, build_rec_shape_graph, ordered_rec_call_sources};

use super::rec_zir_euler::{emit_pure_euler_fold_call, emit_pure_euler_map_call};
use super::rec_zir_work::emit_general_shape_driver_call;

struct BubbleGuard {
    outer_reg: RegionId,
    is_bad: ValueId,
    bad_val: ValueId,
    ok_br: RegionId,
}

pub(crate) fn try_enter_zir_rec_fold_or_map(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    expr: &Expr,
    fact: &EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
    frames: &mut Vec<GenLowerFrame>,
) -> bool {
    let Expr::MethodCall {
        receiver,
        method,
        args,
    } = expr
    else {
        return false;
    };
    if ctx.typed.rec_fold_plan(eid).is_none() && ctx.typed.rec_map_plan(eid).is_none() {
        return false;
    }
    let sources = ordered_rec_call_sources(ctx.ast, ctx.typed, eid, *receiver, args);
    let resume_at = work.len();
    frames.push(GenLowerFrame {
        resume_at,
        kind: GenFrameKind::FinishRecFoldOrMap {
            call_id: eid,
            method: *method,
            arg_count: sources.len(),
            ret_fact: Box::new(fact.clone()),
            span,
        },
    });
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    for s in sources.into_iter().rev() {
        work.push(LowerStep::EvalArg(s));
    }
    true
}

pub(crate) fn finish_zir_rec_fold_or_map(
    ctx: &mut ZirLowerer<'_>,
    call_id: ExprId,
    method: SymId,
    arg_count: usize,
    ret_fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let all_args = drain_vals(vals, arg_count);
    let (&recv_val, callables) = all_args.split_first().ok_or(ElabError::UnsupportedExpr {
        kind: "missing recursive .fold/.map receiver",
        span,
    })?;
    let receiver = match ctx.ast.expr(call_id) {
        Some(Expr::MethodCall { receiver, .. }) => *receiver,
        _ => {
            return Err(ElabError::UnsupportedExpr {
                kind: "expected MethodCall for recursive .fold/.map",
                span,
            });
        }
    };
    let shape = build_rec_shape_graph(
        ctx.ast,
        ctx.resolved,
        ctx.typed,
        ctx.interner,
        call_id,
        receiver,
    )
    .ok_or(ElabError::UnsupportedExpr {
        kind: "unsupported recursive .fold/.map shape",
        span,
    })?;
    let out = emit_guarded_rec_tour(ctx, &shape, method, recv_val, callables, &ret_fact, span)?;
    vals.push(out);
    Ok(())
}

fn emit_guarded_rec_tour(
    ctx: &mut ZirLowerer<'_>,
    shape: &RecShapeGraph,
    method: SymId,
    recv_val: ValueId,
    callables: &[ValueId],
    ret_fact: &EdgeFact,
    span: Span,
) -> Result<ValueId, ElabError> {
    let parent_orig = ctx.cur_region;
    let guards = open_rec_tour_bubble_guards(ctx, shape, recv_val, callables, span);
    let fn_ty = ZirType::Function {
        params: vec![ZirType::Unknown],
        results: vec![ZirType::Unknown],
    };
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(fn_ty)));
    let callables_arr = ctx.emit_prim(ctx.cur_region, PrimOp::ArrayMake, callables, arr_f, span);

    let mut cur_out = if let Some((op, multi)) = &shape.pure_euler_fold {
        emit_pure_euler_fold_call(
            ctx,
            op,
            multi,
            method,
            recv_val,
            callables_arr,
            ret_fact,
            span,
        )?
    } else if let Some((op, multi)) = &shape.pure_euler_map {
        emit_pure_euler_map_call(
            ctx,
            op,
            multi,
            method,
            recv_val,
            callables_arr,
            ret_fact,
            span,
        )?
    } else {
        emit_general_shape_driver_call(ctx, shape, method, recv_val, callables_arr, ret_fact, span)?
    };

    for g in guards.into_iter().rev() {
        ctx.set_region_results(g.ok_br, &[cur_out]);
        let (err_br, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        ctx.set_region_results(err_br, &[g.bad_val]);
        ctx.cur_region = g.outer_reg;
        cur_out = ctx.emit_gamma(
            g.outer_reg,
            g.is_bad,
            &[],
            &[g.ok_br, err_br],
            ret_fact,
            span,
        );
    }
    ctx.cur_region = parent_orig;
    Ok(cur_out)
}

fn open_rec_tour_bubble_guards(
    ctx: &mut ZirLowerer<'_>,
    shape: &RecShapeGraph,
    recv_val: ValueId,
    callables: &[ValueId],
    span: Span,
) -> Vec<BubbleGuard> {
    let mut guards: Vec<BubbleGuard> = Vec::new();
    if shape.recv_has_loose_atoms {
        let is_bad = emit_recv_loose_atom_pred(
            ctx,
            ctx.cur_region,
            recv_val,
            &shape.recv_valid_atom_tags,
            span,
        );
        let (ok_br, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        guards.push(BubbleGuard {
            outer_reg: ctx.cur_region,
            is_bad,
            bad_val: recv_val,
            ok_br,
        });
        ctx.cur_region = ok_br;
    }
    let bool_f = EdgeFact::typed(ZirType::Bool);
    for &cb_val in callables {
        let is_bad = ctx.emit_prim(
            ctx.cur_region,
            PrimOp::IsAnyAtom,
            &[cb_val],
            bool_f.clone(),
            span,
        );
        let (ok_br, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        guards.push(BubbleGuard {
            outer_reg: ctx.cur_region,
            is_bad,
            bad_val: cb_val,
            ok_br,
        });
        ctx.cur_region = ok_br;
    }
    guards
}

fn emit_recv_loose_atom_pred(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    recv_val: ValueId,
    valid_tags: &[SymId],
    span: Span,
) -> ValueId {
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let is_any = ctx.emit_prim(reg, PrimOp::IsAnyAtom, &[recv_val], bool_f.clone(), span);
    if valid_tags.is_empty() {
        return is_any;
    }
    let (br_non_atom, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let f_val = ctx.emit_const(br_non_atom, ConstVal::Bool(false), bool_f.clone(), span);
    ctx.set_region_results(br_non_atom, &[f_val]);

    let (br_atom, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let mut any_valid = ctx.emit_const(br_atom, ConstVal::Bool(false), bool_f.clone(), span);
    for &tag in valid_tags {
        let is_t = ctx.emit_prim(
            br_atom,
            PrimOp::AtomIs(tag),
            &[recv_val],
            bool_f.clone(),
            span,
        );
        any_valid = ctx.emit_prim(
            br_atom,
            PrimOp::Or,
            &[any_valid, is_t],
            bool_f.clone(),
            span,
        );
    }
    let is_loose = ctx.emit_prim(br_atom, PrimOp::Not, &[any_valid], bool_f.clone(), span);
    ctx.set_region_results(br_atom, &[is_loose]);

    ctx.emit_gamma(reg, is_any, &[], &[br_non_atom, br_atom], &bool_f, span)
}

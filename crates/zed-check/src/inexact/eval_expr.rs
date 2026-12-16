//! Expression scheduling helpers for iterative precision-contamination evaluation.

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_resolve::Resolution;
use zed_span::Span;
use zed_syntax::ast::{BinOp, CallArg, Expr, ExprId};

use crate::infer_step::PunSite;

use super::ast_parse::{
    expr_float_kind, is_float_literal_exact, parse_precision_facet_args, precision_from_annots,
    type_float_kind,
};
use super::eval::{ArgSpec, EvalState, FlowStep};
use super::eval_finish::{emit_invalid_bounds, record_expr_val};
use super::eval_stmt::{
    eval_block_sched, eval_display_sched, eval_for_sched, eval_interp_sched, eval_loop_sched,
    eval_par_bool_sched, eval_record_sched, eval_with_sched,
};
use super::transfer::{TransferCtx, ValInfo};
use super::{DeadBranchOracle, PrecisionLevel, PrecisionOriginKind, PrecisionTable};

/// Dispatches one AST expression onto `st`'s explicit worklist stack, skipping
/// dead branches per [`DeadBranchOracle`].
pub(super) fn eval_expr_step<D: DeadBranchOracle>(
    ctx: &TransferCtx<'_>,
    dead: &D,
    table: &mut PrecisionTable,
    st: &mut EvalState,
    eid: ExprId,
) {
    if dead.is_dead(eid) {
        st.vals.push(ValInfo::exact(false));
        return;
    }
    let span = ctx.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
    let Some(expr) = ctx.ast.expr(eid) else {
        st.vals.push(ValInfo::exact(false));
        return;
    };
    match expr {
        Expr::Float(sym) => eval_float_lit(ctx, table, st, eid, *sym, span),
        Expr::Name(sym) => eval_name(ctx, table, st, eid, *sym, span),
        Expr::This => {
            let v = match &st.this_val {
                Some(tv) => tv.clone(),
                None => ValInfo::exact(false),
            };
            record_expr_val(table, eid, v, &mut st.vals);
        }
        Expr::Unary { op, operand } => {
            st.stack.push(FlowStep::FinishUnary(eid, *op));
            st.stack.push(FlowStep::Eval(*operand));
        }
        Expr::Binary { op, lhs, rhs } => eval_binary_sched(dead, st, eid, *op, *lhs, *rhs),
        Expr::Is { expr: inner, .. } => {
            st.stack.push(FlowStep::FinishIs(eid));
            st.stack.push(FlowStep::Eval(*inner));
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => eval_if_sched(dead, st, eid, *cond, *then_branch, *else_branch),
        Expr::Match { scrutinee, arms } => eval_match_sched(dead, st, eid, *scrutinee, arms),
        Expr::Else { expr: base, arms } => eval_else_sched(dead, st, eid, *base, arms),
        Expr::Call { callee, args } => eval_call_sched(ctx, st, eid, *callee, args),
        Expr::InfixCall { op, lhs, rhs } => {
            st.stack.push(FlowStep::FinishInfixCall {
                expr_id: eid,
                op: *op,
                lhs_id: *lhs,
                rhs_id: *rhs,
            });
            st.stack.push(FlowStep::Eval(*rhs));
            st.stack.push(FlowStep::Eval(*lhs));
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
        }
        | Expr::MutMethodCall {
            receiver,
            method,
            args,
        } => eval_method_sched(st, eid, *receiver, *method, args),
        Expr::Block { stmts, tail } => eval_block_sched(ctx, st, eid, stmts, *tail, span),
        other => eval_expr_composite(ctx, dead, table, st, eid, other),
    }
}

fn eval_expr_composite<D: DeadBranchOracle>(
    ctx: &TransferCtx<'_>,
    dead: &D,
    table: &mut PrecisionTable,
    st: &mut EvalState,
    eid: ExprId,
    expr: &Expr,
) {
    match expr {
        Expr::Field {
            receiver: inner, ..
        }
        | Expr::SafeField {
            receiver: inner, ..
        } => {
            st.stack.push(FlowStep::FinishPassThrough(eid));
            st.stack.push(FlowStep::Eval(*inner));
        }
        Expr::ReadFacet { .. } | Expr::WithFacet { .. } | Expr::Annotated { .. } => {
            eval_facet_or_annot(ctx, table, st, eid, expr);
        }
        Expr::Range { start, end, .. } => {
            let count = 1 + usize::from(end.is_some());
            st.stack.push(FlowStep::FinishJoin(eid, count));
            if let Some(e) = end {
                st.stack.push(FlowStep::Eval(*e));
            }
            st.stack.push(FlowStep::Eval(*start));
        }
        Expr::Index { receiver, index } => {
            st.stack.push(FlowStep::FinishIndex(eid));
            st.stack.push(FlowStep::Eval(*index));
            st.stack.push(FlowStep::Eval(*receiver));
        }
        Expr::Display(disp) => eval_display_sched(table, st, eid, disp),
        Expr::Tuple(xs) | Expr::Array(xs) => {
            st.stack.push(FlowStep::FinishJoin(eid, xs.len()));
            for &x in xs.iter().rev() {
                st.stack.push(FlowStep::Eval(x));
            }
        }
        Expr::Record(fields) => eval_record_sched(st, eid, fields),
        Expr::With { base, updates } => eval_with_sched(st, eid, *base, updates),
        Expr::ParBool { operands, .. } => eval_par_bool_sched(dead, st, eid, operands),
        Expr::For { gens, guard, body } => eval_for_sched(st, eid, gens, *guard, *body),
        Expr::Loop { step_var, body } => eval_loop_sched(st, eid, *step_var, *body),
        Expr::Lambda { params, body } => {
            st.stack.push(FlowStep::FinishLambda {
                expr_id: eid,
                undo_mark: st.undo.len(),
            });
            st.stack.push(FlowStep::Eval(*body));
            st.stack.push(FlowStep::EnterLambda(params.clone()));
        }
        Expr::StringInterp { parts, .. } => eval_interp_sched(st, eid, parts),
        _ => record_expr_val(table, eid, ValInfo::exact(false), &mut st.vals),
    }
}

fn eval_facet_or_annot(
    ctx: &TransferCtx<'_>,
    table: &mut PrecisionTable,
    st: &mut EvalState,
    eid: ExprId,
    expr: &Expr,
) {
    match expr {
        Expr::ReadFacet {
            receiver: inner,
            facet,
        } => {
            if matches!(
                ctx.interner.resolve(*facet),
                Some("inexact" | "precision" | "units")
            ) {
                record_expr_val(table, eid, ValInfo::exact(false), &mut st.vals);
                st.stack.push(FlowStep::Discard);
            } else {
                st.stack.push(FlowStep::FinishPassThrough(eid));
            }
            st.stack.push(FlowStep::Eval(*inner));
        }
        Expr::WithFacet { base, facet, args } => {
            let parsed = parse_precision_facet_args(ctx.ast, ctx.interner, *facet, args);
            emit_invalid_bounds(ctx, table, &parsed.invalid_bounds);
            st.stack.push(FlowStep::FinishWithFacet {
                expr_id: eid,
                facet: *facet,
                level: parsed.level,
            });
            st.stack.push(FlowStep::Eval(*base));
        }
        Expr::Annotated {
            annots,
            expr: inner,
        } => {
            let parsed = precision_from_annots(ctx.ast, ctx.interner, annots);
            emit_invalid_bounds(ctx, table, &parsed.invalid_bounds);
            st.stack.push(FlowStep::FinishAnnotated {
                expr_id: eid,
                level: parsed.level,
            });
            st.stack.push(FlowStep::Eval(*inner));
        }
        _ => {}
    }
}

fn eval_match_sched<D: DeadBranchOracle>(
    dead: &D,
    st: &mut EvalState,
    eid: ExprId,
    scrutinee: ExprId,
    arms: &[zed_syntax::ast::MatchArm],
) {
    let live: Vec<(Option<ExprId>, ExprId)> = arms
        .iter()
        .filter(|a| !dead.is_dead(a.body))
        .map(|a| (a.guard.filter(|g| !dead.is_dead(*g)), a.body))
        .collect();
    st.stack.push(FlowStep::FinishJoin(eid, live.len()));
    for (guard, body) in live.into_iter().rev() {
        st.stack.push(FlowStep::Eval(body));
        if let Some(g) = guard {
            st.stack.push(FlowStep::Discard);
            st.stack.push(FlowStep::Eval(g));
        }
    }
    st.stack.push(FlowStep::Discard);
    st.stack.push(FlowStep::Eval(scrutinee));
}

fn eval_else_sched<D: DeadBranchOracle>(
    dead: &D,
    st: &mut EvalState,
    eid: ExprId,
    base: ExprId,
    arms: &[zed_syntax::ast::ElseArm],
) {
    let mut live = vec![base];
    live.extend(
        arms.iter()
            .filter(|a| !dead.is_dead(a.body))
            .map(|a| a.body),
    );
    st.stack.push(FlowStep::FinishJoin(eid, live.len()));
    for b in live.into_iter().rev() {
        st.stack.push(FlowStep::Eval(b));
    }
}

fn push_call_args(st: &mut EvalState, eid: ExprId, args: &[CallArg]) {
    for (idx, a) in args.iter().enumerate().rev() {
        match a.value {
            Some(aid) => st.stack.push(FlowStep::Eval(aid)),
            None => st.stack.push(FlowStep::EvalPun {
                sym: a.label,
                site: PunSite::CallArg(eid, u32::try_from(idx).unwrap_or(u32::MAX)),
                span: a.span,
            }),
        }
    }
}

fn eval_call_sched(
    ctx: &TransferCtx<'_>,
    st: &mut EvalState,
    eid: ExprId,
    callee: ExprId,
    args: &[CallArg],
) {
    let arg_specs: Vec<ArgSpec> = args
        .iter()
        .map(|a| ArgSpec {
            label: a.label,
            expr_id: a.value,
        })
        .collect();
    st.stack.push(FlowStep::FinishCall {
        expr_id: eid,
        callee_id: callee,
        arg_specs,
    });
    push_call_args(st, eid, args);
    if !matches!(ctx.ast.expr(callee), Some(Expr::Name(_) | Expr::Atom(_))) {
        st.stack.push(FlowStep::Discard);
        st.stack.push(FlowStep::Eval(callee));
    }
}

fn eval_method_sched(
    st: &mut EvalState,
    eid: ExprId,
    receiver: ExprId,
    method: SymId,
    args: &[CallArg],
) {
    let arg_specs: Vec<ArgSpec> = args
        .iter()
        .map(|a| ArgSpec {
            label: a.label,
            expr_id: a.value,
        })
        .collect();
    st.stack.push(FlowStep::FinishMethodCall {
        expr_id: eid,
        method,
        recv_id: receiver,
        arg_specs,
    });
    push_call_args(st, eid, args);
    st.stack.push(FlowStep::Eval(receiver));
}

fn eval_float_lit(
    ctx: &TransferCtx<'_>,
    table: &mut PrecisionTable,
    st: &mut EvalState,
    eid: ExprId,
    sym: SymId,
    span: Span,
) {
    let raw = ctx.interner.resolve(sym).unwrap_or("");
    let mut v = ValInfo::exact(true);
    if !is_float_literal_exact(raw) {
        v.level = PrecisionLevel::Ieee;
        v.origin = Some(table.origins.push_site(
            PrecisionOriginKind::InexactFloatLiteral,
            span,
            PrecisionLevel::Ieee,
            raw,
            None,
        ));
    }
    record_expr_val(table, eid, v, &mut st.vals);
}

fn eval_name(
    ctx: &TransferCtx<'_>,
    table: &mut PrecisionTable,
    st: &mut EvalState,
    eid: ExprId,
    sym: SymId,
    span: Span,
) {
    let val = if let Some(local) = st.locals.get(&sym) {
        local.clone()
    } else if let Some(Resolution::Single(did)) = ctx.resolved.expr_resolution(eid) {
        let is_f = expr_float_kind(ctx.ast, ctx.typed, eid, ctx.interner).is_some()
            || ctx
                .typed
                .def_type(*did)
                .and_then(|t| type_float_kind(ctx.typed, t))
                .is_some();
        let lvl = match table.def_level_opt(*did) {
            Some(l) => l.clone(),
            None if is_f => PrecisionLevel::Ieee,
            None => PrecisionLevel::Exact,
        };
        let origin = if lvl.is_inexact() {
            Some(table.origins.push_site(
                PrecisionOriginKind::CallReturn,
                span,
                lvl.clone(),
                ctx.interner.resolve(sym).unwrap_or("binding"),
                None,
            ))
        } else {
            None
        };
        ValInfo {
            level: lvl,
            origin,
            rounded_from_inexact: false,
            is_float: is_f,
            param_mask: 0,
        }
    } else {
        ValInfo::exact(expr_float_kind(ctx.ast, ctx.typed, eid, ctx.interner).is_some())
    };
    record_expr_val(table, eid, val, &mut st.vals);
}

fn eval_binary_sched<D: DeadBranchOracle>(
    dead: &D,
    st: &mut EvalState,
    eid: ExprId,
    op: BinOp,
    lhs: ExprId,
    rhs: ExprId,
) {
    if matches!(op, BinOp::And | BinOp::Or) && dead.is_dead(rhs) {
        st.stack.push(FlowStep::FinishShortCircuit(eid));
        st.stack.push(FlowStep::Eval(lhs));
    } else {
        st.stack.push(FlowStep::FinishBinary {
            expr_id: eid,
            op,
            lhs_id: lhs,
            rhs_id: rhs,
        });
        st.stack.push(FlowStep::Eval(rhs));
        st.stack.push(FlowStep::Eval(lhs));
    }
}

fn eval_if_sched<D: DeadBranchOracle>(
    dead: &D,
    st: &mut EvalState,
    eid: ExprId,
    cond: ExprId,
    then_branch: ExprId,
    else_branch: Option<ExprId>,
) {
    let mut live = Vec::with_capacity(2);
    if !dead.is_dead(then_branch) {
        live.push(then_branch);
    }
    if let Some(eb) = else_branch
        && !dead.is_dead(eb)
    {
        live.push(eb);
    }
    st.stack.push(FlowStep::FinishJoin(eid, live.len()));
    for br in live.into_iter().rev() {
        st.stack.push(FlowStep::Eval(br));
    }
    st.stack.push(FlowStep::Discard);
    st.stack.push(FlowStep::Eval(cond));
}

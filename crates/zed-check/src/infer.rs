//! Iterative bidirectional expression synthesis and checking (`Vec<Step>`,
//! zero native Rust recursion — stack-safe on arbitrarily deep blocks and
//! expression trees).

use zed_diag::DiagDoc;
use zed_intern::{Interner, SymId};
use zed_resolve::{Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Expr, ExprId};
use zed_types::{TypeId, is_disjoint, is_subtype};

use crate::diag::E_UNBOUND;
use crate::env::TypeEnv;
use crate::infer_call::{enter_infix_call, step_lambda_and_calls};
use crate::infer_ctrl::step_block_and_if;
use crate::infer_else::step_else_and_match;
use crate::infer_local_decl::step_local_decl;
pub(crate) use crate::infer_step::{CallableFrame, Step};
use crate::infer_step::{enter_display_expr, is_any_synth_expr, push_synth_rev};
use crate::interp::enter_string_interp;
use crate::lit::{parse_float_singleton, parse_int_lexeme};
use crate::ops::{BinOpInput, synth_binary, synth_range, synth_unary};
use crate::record_expr::{step_record_expr, try_enter_record_or_with};
use crate::ufcs_coherence::compute_overload_set_type;

/// Bidirectional checking mode (`Synth` infers bottom-up; `Check(expected)`
/// pushes an expected type downward into lambdas, blocks, `if`, and `else`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CheckMode {
    /// Bottom-up synthesis.
    Synth,
    /// Top-down checking against `expected`.
    Check(TypeId),
}

/// Enclosing callable context for `return` statement verification and `this`.
#[derive(Clone, Copy, Debug, Default)]
pub struct FnContext {
    /// Expected return type of the enclosing function/method, if declared.
    pub ret_ty: Option<TypeId>,
    /// Span of the explicit return-type annotation, if present.
    pub ret_span: Option<Span>,
    /// Type of `this` inside a method body.
    pub this_ty: Option<TypeId>,
}

/// Shared read-only front-end references threaded through iterative checking.
pub struct CheckInputs<'a> {
    /// Parsed AST arena.
    pub ast: &'a AstArena,
    /// Name resolution tables.
    pub resolved: &'a ResolvedUnit,
    /// Shared string interner.
    pub interner: &'a Interner,
    /// Optional raw source text for verifying repair edits.
    pub source: Option<&'a str>,
}

/// Iteratively checks or synthesizes `root` in `env` under `mode` and `fn_ctx`.
pub fn check_expr_iter(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    root: ExprId,
    mode: CheckMode,
    fn_ctx: FnContext,
) -> TypeId {
    let mut work: Vec<Step> = vec![Step::EnterExpr { id: root, mode }];
    let mut vals: Vec<TypeId> = Vec::new();
    let mut callables: Vec<CallableFrame> = vec![CallableFrame::new(fn_ctx)];
    while let Some(step) = work.pop() {
        step_engine(env, inputs, &mut callables, step, &mut work, &mut vals);
    }
    let body_ty = vals.pop().unwrap_or(env.arena.never);
    if let Some(mut base) = callables.pop()
        && base.ctx.ret_ty.is_none()
        && !base.return_tys.is_empty()
    {
        base.return_tys.push(body_ty);
        return env.arena.union(base.return_tys);
    }
    body_ty
}

fn step_engine(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    callables: &mut Vec<CallableFrame>,
    step: Step,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    let post_id = step.order_expr_id();
    match step {
        Step::EnterExpr { id, mode } => {
            let fn_ctx = callables
                .last()
                .map_or_else(FnContext::default, |frame| frame.ctx);
            enter_expr(env, inputs, fn_ctx, id, mode, work, vals);
        }
        Step::FinishUnary { .. }
        | Step::FinishBinary { .. }
        | Step::FinishIs { .. }
        | Step::FinishRange { .. }
        | Step::FinishTuple { .. }
        | Step::FinishArray { .. }
        | Step::FinishDisplay { .. }
        | Step::FinishIndex { .. } => step_finish_op(env, inputs, step, vals),
        Step::PopDiscard => {
            let _ = vals.pop();
        }
        Step::EnterBlock { .. }
        | Step::ExecStmt(_)
        | Step::FinishBindStmt { .. }
        | Step::FinishReturnStmt { .. }
        | Step::FinishBlock { .. }
        | Step::EnterIf { .. }
        | Step::AfterIfCond { .. }
        | Step::AfterIfThen { .. }
        | Step::AfterIfElse { .. } => step_block_and_if(env, inputs, callables, step, work, vals),
        Step::EnterLocalFnBody(_)
        | Step::FinishLocalFn(_)
        | Step::FinishLocalExpect { .. }
        | Step::FinishLocalContractPred { .. } => {
            step_local_decl(env, inputs, callables, step, work, vals);
        }
        Step::EnterRecord { .. }
        | Step::FinishRecord { .. }
        | Step::FinishField { .. }
        | Step::EnterWith { .. }
        | Step::FinishWith { .. } => step_record_expr(env, inputs, step, work, vals),
        Step::EnterLambda { .. }
        | Step::FinishLambda { .. }
        | Step::EnterCall { .. }
        | Step::AfterCallCallee { .. }
        | Step::EnterMethodCall { .. }
        | Step::AfterMethodRecv { .. }
        | Step::FinishCall { .. }
        | Step::EvalPunArg { .. } => {
            step_lambda_and_calls(env, inputs, callables, step, work, vals)
        }
        other => step_else_and_match(env, inputs, other, work, vals),
    }
    if let Some(eid) = post_id
        && let Some(ty) = env.expr_types.get(eid.0).copied()
    {
        crate::order::propagate_expr_order(env, inputs, eid, ty);
    }
}

fn step_finish_op(env: &mut TypeEnv, inputs: &CheckInputs<'_>, step: Step, vals: &mut Vec<TypeId>) {
    match step {
        Step::FinishUnary { id, op, span } => {
            let op_ty = vals.pop().unwrap_or(env.arena.never);
            let res = synth_unary(env, inputs.interner, op, op_ty, span);
            record(env, id, res, vals);
        }
        Step::FinishBinary {
            id,
            op,
            rhs_span,
            span,
        } => {
            let rhs_ty = vals.pop().unwrap_or(env.arena.never);
            let lhs_ty = vals.pop().unwrap_or(env.arena.never);
            let input = BinOpInput {
                expr_id: id,
                op,
                lhs_ty,
                rhs_ty,
                rhs_span,
                span,
            };
            let res = synth_binary(env, inputs.interner, input);
            record(env, id, res, vals);
        }
        Step::FinishIs {
            id,
            negated,
            ast_ty,
        } => finish_is(env, inputs, id, negated, ast_ty, vals),
        Step::FinishRange {
            id,
            kind,
            has_end,
            span,
        } => {
            let end_ty = if has_end { vals.pop() } else { None };
            let start_ty = vals.pop().unwrap_or(env.arena.never);
            let res = synth_range(env, inputs.interner, start_ty, kind, end_ty, span);
            record(env, id, res, vals);
        }
        Step::FinishTuple { id, count } => {
            let start = vals.len().saturating_sub(count);
            let items: Vec<TypeId> = vals.drain(start..).collect();
            let res = env.arena.tuple(items);
            record(env, id, res, vals);
        }
        Step::FinishArray { id, count } => {
            let start = vals.len().saturating_sub(count);
            let items: Vec<TypeId> = vals.drain(start..).collect();
            let elem = env.arena.union(items);
            let res = env.arena.array_exact_len(elem, count);
            record(env, id, res, vals);
        }
        Step::FinishDisplay { id, is_map, spans } => {
            let res = crate::infer_step::finish_display_expr(
                env,
                inputs.interner,
                id,
                is_map,
                &spans,
                vals,
            );
            record(env, id, res, vals);
        }
        Step::FinishIndex { id } => {
            let res = crate::infer_step::finish_index_expr(env, inputs, id, vals);
            record(env, id, res, vals);
        }
        _ => {}
    }
}

fn finish_is(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    negated: bool,
    ast_ty: zed_syntax::ast::TypeId,
    vals: &mut Vec<TypeId>,
) {
    let expr_ty = vals.pop().unwrap_or(env.arena.never);
    let test_ty = crate::narrow::lower_is_test_type(
        env,
        inputs.ast,
        inputs.resolved,
        inputs.interner,
        ast_ty,
    );
    let res = if is_subtype(&env.arena, expr_ty, test_ty).unwrap_or(false) {
        env.arena.bool_lit(!negated)
    } else if is_disjoint(&env.arena, expr_ty, test_ty).unwrap_or(false) {
        env.arena.bool_lit(negated)
    } else {
        env.arena.bool_ty
    };
    record(env, id, res, vals);
}

fn enter_expr(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    fn_ctx: FnContext,
    id: ExprId,
    mode: CheckMode,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    let Some(expr) = inputs.ast.expr(id) else {
        vals.push(env.arena.never);
        return;
    };
    let span = inputs.ast.expr_span(id).unwrap_or_else(Span::synthetic);
    match expr {
        Expr::Int(sym) => {
            let ty = inputs
                .interner
                .resolve(*sym)
                .and_then(|s| parse_int_lexeme(s, false))
                .map_or(env.arena.int_ty, |v| env.arena.int_singleton(v));
            record(env, id, ty, vals);
        }
        Expr::Rat(_) => record(env, id, env.arena.rat_ty, vals),
        Expr::Float(sym) => {
            let ty = inputs
                .interner
                .resolve(*sym)
                .and_then(|s| parse_float_singleton(&mut env.arena, s, false))
                .unwrap_or(env.arena.f64_ty);
            record(env, id, ty, vals);
        }
        Expr::String(_) => record(env, id, env.arena.str_ty, vals),
        Expr::StringInterp { parts, .. } => enter_string_interp(id, parts, span, work),
        Expr::Bool(b) => record(env, id, env.arena.bool_lit(*b), vals),
        Expr::Atom(sym) => {
            let ty = env.arena.atom(*sym);
            record(env, id, ty, vals);
        }
        Expr::This => record(env, id, fn_ctx.this_ty.unwrap_or(env.arena.any), vals),
        Expr::Name(sym) => enter_name_expr(env, inputs, id, *sym, span, vals),
        Expr::Display(d) => enter_display_expr(env, inputs, id, d, mode, work, vals),
        e if is_any_synth_expr(e) => record(env, id, env.arena.any, vals),
        _ => {
            if !enter_op_or_coll(inputs, id, expr, span, work) {
                enter_ctrl_or_call(env, inputs, id, expr, mode, span, work);
            }
        }
    }
}

fn enter_op_or_coll(
    inputs: &CheckInputs<'_>,
    id: ExprId,
    expr: &Expr,
    span: Span,
    work: &mut Vec<Step>,
) -> bool {
    match expr {
        Expr::Unary { op, operand } => {
            work.push(Step::FinishUnary { id, op: *op, span });
            push_synth_rev(&[*operand], work);
        }
        Expr::Binary {
            op: op @ (zed_syntax::ast::BinOp::And | zed_syntax::ast::BinOp::Or),
            lhs,
            rhs,
        } => {
            work.push(Step::AfterShortCircuitLhs {
                id,
                op: *op,
                lhs: *lhs,
                rhs: *rhs,
                span,
            });
            push_synth_rev(&[*lhs], work);
        }
        Expr::Binary { op, lhs, rhs } => {
            let rhs_span = inputs.ast.expr_span(*rhs).unwrap_or(span);
            work.push(Step::FinishBinary {
                id,
                op: *op,
                rhs_span,
                span,
            });
            push_synth_rev(&[*lhs, *rhs], work);
        }
        Expr::Is {
            expr: target,
            negated,
            ty,
        } => {
            work.push(Step::FinishIs {
                id,
                negated: *negated,
                ast_ty: *ty,
            });
            push_synth_rev(&[*target], work);
        }
        Expr::Range { start, kind, end } => {
            let has_end = end.is_some();
            work.push(Step::FinishRange {
                id,
                kind: *kind,
                has_end,
                span,
            });
            if let Some(e) = end {
                push_synth_rev(&[*start, *e], work);
            } else {
                push_synth_rev(&[*start], work);
            }
        }
        Expr::Tuple(items) => {
            let count = items.len();
            work.push(Step::FinishTuple { id, count });
            push_synth_rev(items, work);
        }
        Expr::Array(items) => {
            let count = items.len();
            work.push(Step::FinishArray { id, count });
            push_synth_rev(items, work);
        }
        Expr::Index { receiver, index } => {
            work.push(Step::FinishIndex { id });
            push_synth_rev(&[*receiver, *index], work);
        }
        _ => return false,
    }
    true
}

fn enter_ctrl_or_call(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    expr: &Expr,
    mode: CheckMode,
    span: Span,
    work: &mut Vec<Step>,
) {
    if try_enter_record_or_with(inputs, id, expr, mode, span, work) {
        return;
    }
    match expr {
        Expr::Block { stmts, tail } => work.push(Step::EnterBlock {
            id,
            stmts: stmts.clone(),
            tail: *tail,
            mode,
        }),
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => work.push(Step::EnterIf {
            id,
            cond: *cond,
            then_br: *then_branch,
            else_br: *else_branch,
            mode,
        }),
        Expr::Lambda { params, body } => work.push(Step::EnterLambda {
            id,
            params: params.clone(),
            body: *body,
            mode,
        }),
        Expr::Call { callee, args } => work.push(Step::EnterCall {
            id,
            callee: *callee,
            args: args.clone(),
            span,
        }),
        Expr::InfixCall { op, lhs, rhs } => {
            enter_infix_call(env, inputs, id, *op, (*lhs, *rhs), span, work);
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
        } => work.push(Step::EnterMethodCall {
            id,
            receiver: *receiver,
            method: *method,
            args: args.clone(),
            span,
        }),
        Expr::Else { expr: base, arms } => work.push(Step::EnterElse {
            id,
            base: *base,
            arms: arms.clone(),
            mode,
        }),
        Expr::Match { scrutinee, arms } => work.push(Step::EnterMatch {
            id,
            scrutinee: *scrutinee,
            arms: arms.clone(),
            mode,
        }),
        _ => {}
    }
}

fn enter_name_expr(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    sym: SymId,
    span: Span,
    vals: &mut Vec<TypeId>,
) {
    let ty = match inputs.resolved.expr_resolution(id) {
        Some(Resolution::Single(def_id)) => env.effective_type(*def_id).unwrap_or(env.arena.any),
        Some(Resolution::Overload(set_id)) => {
            if let Some(&cached) = env.overload_set_tys.get(&set_id.0) {
                cached
            } else if let Some(s) = inputs.resolved.overload_set(*set_id) {
                let inter = compute_overload_set_type(env, &s.candidates);
                let unsettled = s.candidates.iter().any(|d| {
                    env.fn_sigs
                        .get(d)
                        .is_some_and(|sig| sig.ret_span.is_none() && sig.ret_ty == env.arena.any)
                });
                if !unsettled {
                    env.overload_set_tys.insert(set_id.0, inter);
                }
                inter
            } else {
                env.arena.any
            }
        }
        Some(Resolution::Error) | None => {
            let name = inputs.interner.resolve(sym).unwrap_or("?");
            env.push_diag(DiagDoc::error(
                E_UNBOUND,
                span,
                format!("unbound identifier `{name}`"),
            ));
            env.arena.never
        }
        Some(_) => env.arena.any,
    };
    record(env, id, ty, vals);
}

pub(crate) fn record(env: &mut TypeEnv, id: ExprId, ty: TypeId, vals: &mut Vec<TypeId>) {
    env.set_expr_type(id, ty);
    vals.push(ty);
}

//! Iterative bidirectional expression synthesis and checking (`Vec<Step>`,
//! zero native Rust recursion — stack-safe on arbitrarily deep blocks and
//! expression trees).

use zed_diag::DiagDoc;
use zed_intern::{Interner, SymId};
use zed_resolve::{Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Expr, ExprId};
use zed_types::{TypeId, TypeNode, extract_atoms, is_disjoint, is_subtype, without_atoms};

use crate::diag::E_UNBOUND;
use crate::env::TypeEnv;
use crate::infer_call::step_lambda_and_calls;
use crate::infer_ctrl::step_block_and_if;
use crate::infer_else::step_else_and_match;
pub(crate) use crate::infer_step::Step;
use crate::lit::{parse_float_singleton, parse_int_lexeme};
use crate::ops::{BinOpInput, synth_binary, synth_range, synth_unary};
use crate::ty_lower::lower_type;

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
    while let Some(step) = work.pop() {
        step_engine(env, inputs, fn_ctx, step, &mut work, &mut vals);
    }
    vals.pop().unwrap_or(env.arena.never)
}

fn step_engine(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    fn_ctx: FnContext,
    step: Step,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    match step {
        Step::EnterExpr { id, mode } => enter_expr(env, inputs, fn_ctx, id, mode, work, vals),
        Step::FinishUnary { .. }
        | Step::FinishBinary { .. }
        | Step::FinishIs { .. }
        | Step::FinishRange { .. }
        | Step::FinishTuple { .. }
        | Step::FinishArray { .. }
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
        | Step::AfterIfElse { .. } => step_block_and_if(env, inputs, fn_ctx, step, work, vals),
        Step::EnterLambda { .. }
        | Step::FinishLambda { .. }
        | Step::EnterCall { .. }
        | Step::AfterCallCallee { .. }
        | Step::EnterMethodCall { .. }
        | Step::AfterMethodRecv { .. }
        | Step::FinishCall { .. }
        | Step::EvalPunArg { .. } => step_lambda_and_calls(env, inputs, step, work, vals),
        other => step_else_and_match(env, inputs, other, work, vals),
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
            let res = env.arena.array(elem);
            record(env, id, res, vals);
        }
        Step::FinishIndex { id } => finish_index(env, id, vals),
        _ => {}
    }
}

fn finish_index(env: &mut TypeEnv, id: ExprId, vals: &mut Vec<TypeId>) {
    let _idx = vals.pop();
    let recv_ty = vals.pop().unwrap_or(env.arena.never);
    let pure = without_atoms(&mut env.arena, recv_ty);
    let atoms = extract_atoms(&mut env.arena, recv_ty);
    let elem = match env.arena.get(pure) {
        Some(TypeNode::Array(e)) => *e,
        Some(TypeNode::Morphism { val, .. }) => *val,
        _ => env.arena.any,
    };
    let res = env.arena.union([elem, env.out_of_bounds_ty, atoms]);
    record(env, id, res, vals);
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
    let test_ty = lower_type(env, inputs.ast, inputs.resolved, inputs.interner, ast_ty);
    let atoms = extract_atoms(&mut env.arena, expr_ty);
    let pure = without_atoms(&mut env.arena, expr_ty);
    let bool_res = if is_subtype(&env.arena, pure, test_ty).unwrap_or(false) {
        env.arena.bool_lit(!negated)
    } else if is_disjoint(&env.arena, pure, test_ty).unwrap_or(false) {
        env.arena.bool_lit(negated)
    } else {
        env.arena.bool_ty
    };
    let res = if atoms == env.arena.never {
        bool_res
    } else {
        env.arena.union([bool_res, atoms])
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
        Expr::Bool(b) => record(env, id, env.arena.bool_lit(*b), vals),
        Expr::Atom(sym) => {
            let ty = env.arena.atom(*sym);
            record(env, id, ty, vals);
        }
        Expr::This => record(env, id, fn_ctx.this_ty.unwrap_or(env.arena.any), vals),
        Expr::Name(sym) => enter_name_expr(env, inputs, id, *sym, span, vals),
        Expr::OpFunc(_)
        | Expr::Error
        | Expr::Record(_)
        | Expr::Field { .. }
        | Expr::SafeField { .. }
        | Expr::ReadFacet { .. }
        | Expr::With { .. }
        | Expr::For { .. } => record(env, id, env.arena.any, vals),
        _ => {
            if !enter_op_or_coll(inputs, id, expr, span, work) {
                enter_ctrl_or_call(inputs, id, expr, mode, span, work);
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
    inputs: &CheckInputs<'_>,
    id: ExprId,
    expr: &Expr,
    mode: CheckMode,
    span: Span,
    work: &mut Vec<Step>,
) {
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
            let lspan = inputs.ast.expr_span(*lhs).unwrap_or(span);
            let rspan = inputs.ast.expr_span(*rhs).unwrap_or(span);
            work.push(Step::FinishCall {
                id,
                callee: None,
                callee_name: *op,
                arg_meta: vec![(None, lspan), (None, rspan)],
                has_callee_ty: false,
                span,
            });
            push_synth_rev(&[*lhs, *rhs], work);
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

fn push_synth_rev(items: &[ExprId], work: &mut Vec<Step>) {
    for &it in items.iter().rev() {
        work.push(Step::EnterExpr {
            id: it,
            mode: CheckMode::Synth,
        });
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
            let arm_tys: Vec<TypeId> = inputs
                .resolved
                .overload_set(*set_id)
                .map(|s| {
                    s.candidates
                        .iter()
                        .filter_map(|&d| env.effective_type(d))
                        .collect()
                })
                .unwrap_or_default();
            if arm_tys.is_empty() {
                env.arena.any
            } else {
                env.arena.inter(arm_tys)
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

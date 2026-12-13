//! Iterative bidirectional expression synthesis and checking (`Vec<Step>`,
//! zero native Rust recursion — stack-safe on arbitrarily deep blocks and
//! expression trees).

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_resolve::{DefId, OverloadSetId, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Expr, ExprId};
use zed_types::TypeId;

use crate::env::TypeEnv;
use crate::infer_call::{enter_infix_call, step_lambda_and_calls};
use crate::infer_ctrl::step_block_and_if;
use crate::infer_else::step_else_and_match;
use crate::infer_facet::{
    enter_display_expr, enter_facet_expr, enter_par_or_index, finish_display_expr,
    finish_facet_expr, finish_index_expr, finish_is, is_any_synth_expr,
};
use crate::infer_lit::{check_float_lit, check_int_lit, try_enter_neg_lit};
use crate::infer_local_decl::step_local_decl;
pub(crate) use crate::infer_step::{CallableFrame, Step};
use crate::infer_step::{push_synth_rev, unrouted_step};
use crate::interp::enter_string_interp;
use crate::ops::{BinOpInput, synth_binary, synth_range, synth_unary};
use crate::record_expr::{step_record_expr, try_enter_record_or_with};
use crate::ufcs_buckets::{enter_name_expr, eval_pun_arg, try_finish_alias_call};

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
    let mut callables: Vec<CallableFrame> =
        vec![CallableFrame::with_def(fn_ctx, env.active_fn_def)];
    let mut aliases: FastHashMap<DefId, OverloadSetId> = FastHashMap::default();
    let gen_frame_base = env.gen_plans.frames.len();
    while let Some(step) = work.pop() {
        step_engine(
            env,
            inputs,
            &mut callables,
            &mut aliases,
            step,
            &mut work,
            &mut vals,
        );
        if env.gen_plans.frames.len() > gen_frame_base {
            crate::gen_check::drain_ready_gen_frames(
                env,
                inputs,
                &callables,
                gen_frame_base,
                &mut work,
                &mut vals,
            );
        }
    }
    let body_ty = vals.pop().unwrap_or(env.arena.never);
    debug_assert!(
        vals.is_empty(),
        "check_expr_iter left {} unconsumed values on stack",
        vals.len()
    );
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
    aliases: &mut FastHashMap<DefId, OverloadSetId>,
    step: Step,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    let post_id = step.order_expr_id();
    crate::gen_check::track_block_step(env, inputs, &step);
    route_step(env, inputs, callables, aliases, step, work, vals);
    if let Some(eid) = post_id
        && let Some(ty) = env.expr_types.get(eid.0).copied()
    {
        crate::order::propagate_expr_order(env, inputs, eid, ty);
    }
}

fn route_step(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    callables: &mut Vec<CallableFrame>,
    aliases: &mut FastHashMap<DefId, OverloadSetId>,
    step: Step,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    match step {
        Step::EnterExpr { id, mode } => {
            let fn_ctx = callables.last().map_or_else(FnContext::default, |f| f.ctx);
            enter_expr(env, inputs, fn_ctx, aliases, id, mode, work, vals);
        }
        Step::FinishUnary { .. }
        | Step::FinishBinary { .. }
        | Step::FinishIs { .. }
        | Step::FinishRange { .. }
        | Step::FinishTuple { .. }
        | Step::FinishArray { .. }
        | Step::FinishDisplay { .. }
        | Step::FinishIndex { .. }
        | Step::FinishFacet { .. }
        | Step::PopDiscard => step_finish_op(env, inputs, step, vals),
        Step::AfterReduceLhs { .. } | Step::FinishReduce { .. } => {
            crate::ops_reduce::step_reduce(env, inputs, step, work, vals);
        }
        Step::AfterRemapSource { .. } | Step::FinishRemap(_) => {
            crate::remap_expr::step_remap_expr(env, inputs, step, work, vals);
        }
        Step::EnterBlock { .. }
        | Step::ExecStmt(_)
        | Step::FinishBindStmt { .. }
        | Step::FinishReturnStmt { .. }
        | Step::FinishBlock { .. }
        | Step::EnterIf { .. }
        | Step::AfterIfCond { .. }
        | Step::AfterIfThen { .. }
        | Step::AfterIfElse(_) => step_block_and_if(env, inputs, callables, step, work, vals),
        Step::EnterLocalFnBody(_)
        | Step::FinishLocalFn(_)
        | Step::FinishLocalContractPred { .. } => {
            step_local_decl(env, inputs, callables, step, work, vals);
        }
        Step::EnterRecord { .. }
        | Step::FinishRecord { .. }
        | Step::FinishField { .. }
        | Step::EnterWith { .. }
        | Step::FinishWith { .. } => step_record_expr(env, inputs, step, work, vals),
        Step::FinishCall { .. } if try_finish_alias_call(env, inputs, aliases, &step, vals) => {}
        Step::EvalPunArg {
            name,
            span,
            site,
            mode,
        } => eval_pun_arg(env, inputs, aliases, name, span, site, mode, vals),
        Step::FinishLambdaInterBranch(frame) => {
            crate::infer_lambda_inter::finish_lambda_inter_branch(
                env, inputs, callables, *frame, work, vals,
            );
        }
        Step::EnterLambda { .. }
        | Step::FinishLambda { .. }
        | Step::EnterCall { .. }
        | Step::AfterCallCallee { .. }
        | Step::EnterMethodCall { .. }
        | Step::AfterMethodRecv { .. }
        | Step::FinishCall { .. } => {
            step_lambda_and_calls(env, inputs, callables, step, work, vals);
        }
        Step::FinishStringInterp { .. }
        | Step::AfterShortCircuitLhs { .. }
        | Step::FinishShortCircuit { .. }
        | Step::FinishParBool { .. }
        | Step::FinishAnnotated { .. }
        | Step::EnterElse { .. }
        | Step::AfterElseBase { .. }
        | Step::NextElseArm { .. }
        | Step::AfterElseArm { .. }
        | Step::EnterMatch { .. }
        | Step::AfterMatchScrutinee { .. }
        | Step::NextMatchArm(_)
        | Step::AfterMatchGuard { .. }
        | Step::AfterMatchArm { .. } => step_else_and_match(env, inputs, step, work, vals),
    }
}

fn step_finish_op(env: &mut TypeEnv, inputs: &CheckInputs<'_>, step: Step, vals: &mut Vec<TypeId>) {
    if let Step::FinishFacet {
        id,
        arg_count,
        keep_base,
        facet,
    } = step
    {
        finish_facet_expr(env, inputs, id, arg_count, keep_base, facet, vals);
        return;
    }
    if matches!(step, Step::PopDiscard) {
        let _ = vals.pop();
        return;
    }
    let (id, res) = match step {
        Step::FinishUnary { id, op, span } => {
            let arg = vals.pop().unwrap_or(env.arena.never);
            (id, synth_unary(env, inputs.interner, op, arg, span))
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
            (id, synth_binary(env, inputs.interner, input))
        }
        Step::FinishIs {
            id,
            negated,
            ast_ty,
        } => (id, finish_is(env, inputs, id, negated, ast_ty, vals)),
        Step::FinishRange {
            id,
            kind,
            has_end,
            span,
        } => {
            let end_ty = if has_end { vals.pop() } else { None };
            let start_ty = vals.pop().unwrap_or(env.arena.never);
            (
                id,
                synth_range(env, inputs.interner, start_ty, kind, end_ty, span),
            )
        }
        Step::FinishTuple { id, count } | Step::FinishArray { id, count } => {
            let start = vals.len().saturating_sub(count);
            let items: Vec<TypeId> = vals.drain(start..).collect();
            let res = if matches!(step, Step::FinishArray { .. }) {
                let elem = env.arena.union(items);
                env.arena.array_exact_len(elem, count)
            } else {
                crate::arrow_names::extract::finish_tuple_shape(env, inputs, id);
                env.arena.tuple(items)
            };
            (id, res)
        }
        Step::FinishDisplay { id, is_map, spans } => (
            id,
            finish_display_expr(env, inputs.interner, id, is_map, &spans, vals),
        ),
        Step::FinishIndex { id } => (id, finish_index_expr(env, inputs, id, vals)),
        other => {
            unrouted_step("step_finish_op", &other);
            return;
        }
    };
    record(env, id, res, vals);
}

#[expect(
    clippy::too_many_arguments,
    reason = "expression entry threads env, inputs, fn context, overload aliases, id, mode, worklist, and stack"
)]
fn enter_expr(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    fn_ctx: FnContext,
    aliases: &mut FastHashMap<DefId, OverloadSetId>,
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
    if crate::gen_check::try_enter_gen_expr(env, inputs, id, expr, mode, span, work) {
        return;
    }
    let ty = match expr {
        Expr::Int(sym) => check_int_lit(env, inputs, *sym, mode, span),
        Expr::Rat(_) => env.arena.rat_ty,
        Expr::Float(sym) => check_float_lit(env, inputs, *sym, mode),
        Expr::String(_) => env.arena.str_ty,
        Expr::Bool(b) => env.arena.bool_lit(*b),
        Expr::Atom(sym) => env.arena.atom(*sym),
        Expr::This => fn_ctx.this_ty.unwrap_or(env.arena.any),
        Expr::Hole => crate::typed_holes::check_expr_hole(env, inputs, mode, span),
        Expr::Unary {
            op: zed_syntax::ast::UnaryOp::Neg,
            operand,
        } if try_enter_neg_lit(env, inputs, (id, *operand, mode, span), vals) => return,
        Expr::StringInterp { parts, .. } => return enter_string_interp(id, parts, span, work),
        Expr::Name(sym) => {
            if !env.gen_plans.dirty_families.is_empty() {
                crate::gen_check::materialize_dirty_family(env, *sym);
            }
            return enter_name_expr(env, inputs, aliases, (id, *sym, mode, span), work, vals);
        }
        Expr::Display(d) => return enter_display_expr(env, inputs, id, d, mode, work, vals),
        e if enter_facet_expr(env, inputs, id, e, work, vals) => return,
        e if is_any_synth_expr(e) => env.arena.any,
        _ if !enter_op_or_coll(env, inputs, id, expr, span, work) => {
            return enter_ctrl_or_call(env, inputs, id, expr, mode, span, work);
        }
        _ => return,
    };
    record(env, id, ty, vals);
}

fn enter_op_or_coll(
    env: &mut TypeEnv,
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
        Expr::Binary { op, lhs, rhs } => {
            crate::ops_reduce::enter_binary_expr(inputs, id, *op, (*lhs, *rhs), span, work);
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
            work.push(Step::FinishRange {
                id,
                kind: *kind,
                has_end: end.is_some(),
                span,
            });
            match end {
                Some(e) => push_synth_rev(&[*start, *e], work),
                None => push_synth_rev(&[*start], work),
            }
        }
        Expr::Tuple(items) | Expr::Array(items) => {
            let (count, is_arr) = (items.len(), matches!(expr, Expr::Array(_)));
            if !is_arr {
                crate::arrow_names::extract::enter_tuple_shapes(env, id, items);
            }
            work.push(if is_arr {
                Step::FinishArray { id, count }
            } else {
                Step::FinishTuple { id, count }
            });
            push_synth_rev(items, work);
        }
        Expr::ParBool { .. } | Expr::Index { .. } => enter_par_or_index(id, expr, span, work),
        Expr::Remap(r) => crate::remap_expr::enter_remap_expr(id, r, span, work),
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
        Expr::Annotated { expr: inner, .. } => {
            work.push(Step::FinishAnnotated { id });
            work.push(Step::EnterExpr { id: *inner, mode });
        }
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

pub(crate) fn record(env: &mut TypeEnv, id: ExprId, ty: TypeId, vals: &mut Vec<TypeId>) {
    env.set_expr_type(id, ty);
    vals.push(ty);
}

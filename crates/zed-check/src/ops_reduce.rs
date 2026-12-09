//! Bidirectional type checking for surface collection reduction (`lhs >< rhs`).
//!
//! Supports finite collections (`Array`/`Vec`, finite `Range`, `Set`, finite `Map`)
//! reduced by either an operator function `(+)`/`(*)`/`(-)`/`(&&)`/`(||)`/`(++)`/etc.
//! or a 2-argument function/lambda `(acc, elem) -> acc`. Unions `#empty` into the
//! result type whenever non-emptiness is not statically proven.

#![forbid(unsafe_code)]

use zed_span::Span;
use zed_syntax::ast::{BinOp, Expr, ExprId};
use zed_types::{TypeId, TypeNode, extract_atoms, is_subtype, without_atoms};

use crate::atom_bubble::merge_operand_atoms;
use crate::diag::{E_TYPE_MISMATCH, MismatchDiag, invalid_op_diag, type_mismatch_diag};
use crate::diag_constraints::push_constrained_diag;
use crate::env::TypeEnv;
use crate::infer::{CheckInputs, CheckMode, record};
use crate::infer_step::{Step, push_synth_rev};
use crate::ops::{BinOpInput, synth_binary};
use crate::ops_reduce_coll::{extract_reduce_coll, widen_reduce_elem};

/// Pushes the worklist frames to typecheck any binary expression `lhs op rhs`.
pub(crate) fn enter_binary_expr(
    inputs: &CheckInputs<'_>,
    id: ExprId,
    op: BinOp,
    (lhs, rhs): (ExprId, ExprId),
    span: Span,
    work: &mut Vec<Step>,
) {
    match op {
        BinOp::And | BinOp::Or => {
            work.push(Step::AfterShortCircuitLhs {
                id,
                op,
                lhs,
                rhs,
                span,
            });
            push_synth_rev(&[lhs], work);
        }
        BinOp::Reduce => {
            work.push(Step::AfterReduceLhs { id, lhs, rhs, span });
            push_synth_rev(&[lhs], work);
        }
        _ => {
            let rhs_span = inputs.ast.expr_span(rhs).unwrap_or(span);
            work.push(Step::FinishBinary {
                id,
                op,
                rhs_span,
                span,
            });
            push_synth_rev(&[lhs, rhs], work);
        }
    }
}

/// Dispatches `Step::AfterReduceLhs` and `Step::FinishReduce` for `lhs >< rhs`.
pub(crate) fn step_reduce(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    step: Step,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    match step {
        Step::AfterReduceLhs { id, lhs, rhs, span } => {
            let lhs_ty = vals.pop().unwrap_or(env.arena.never);
            let pure_l = without_atoms(&mut env.arena, lhs_ty);
            let coll = extract_reduce_coll(env, inputs, lhs, pure_l, false, span);
            let rhs_mode = match coll {
                Some(c) if c.elem_ty != env.arena.never && c.elem_ty != env.arena.any => {
                    CheckMode::Check(env.arena.func([c.elem_ty, c.elem_ty], env.arena.any))
                }
                _ => CheckMode::Synth,
            };
            work.push(Step::FinishReduce {
                id,
                lhs,
                lhs_ty,
                rhs,
                span,
            });
            work.push(Step::EnterExpr {
                id: rhs,
                mode: rhs_mode,
            });
        }
        Step::FinishReduce {
            id,
            lhs,
            lhs_ty,
            rhs,
            span,
        } => {
            let rhs_ty = vals.pop().unwrap_or(env.arena.never);
            let res = finish_reduce(env, inputs, (id, lhs, lhs_ty, rhs, rhs_ty, span));
            record(env, id, res, vals);
        }
        _ => {}
    }
}

fn finish_reduce(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    args: (ExprId, ExprId, TypeId, ExprId, TypeId, Span),
) -> TypeId {
    let (_id, lhs, lhs_ty, rhs, rhs_ty, span) = args;
    let rhs_op = unwrap_op_func(inputs.ast, rhs);
    let atoms_l = extract_atoms(&mut env.arena, lhs_ty);
    let atoms_r = if rhs_op.is_some() {
        env.arena.never
    } else {
        extract_atoms(&mut env.arena, rhs_ty)
    };
    let bubbled = merge_operand_atoms(&mut env.arena, env.errs_sym, &[atoms_l, atoms_r]);
    let pure_l = without_atoms(&mut env.arena, lhs_ty);
    let pure_r = without_atoms(&mut env.arena, rhs_ty);
    if pure_l == env.arena.never || (rhs_op.is_none() && pure_r == env.arena.never) {
        return bubbled;
    }
    let Some(coll) = extract_reduce_coll(env, inputs, lhs, pure_l, true, span) else {
        return union_with_bubbled(env, env.arena.any, bubbled);
    };
    let rhs_span = inputs.ast.expr_span(rhs).unwrap_or(span);
    let core = if coll.known_empty {
        check_empty_reducer(env, inputs, rhs_op, pure_r, rhs_span);
        env.arena.atom(env.empty_sym)
    } else {
        let non_empty_ty = match rhs_op {
            Some(op) => synth_op_func_reduce(env, inputs, op, coll.elem_ty, rhs_span, span),
            None => synth_fn_reduce(env, inputs, coll.elem_ty, pure_r, rhs_span),
        };
        if coll.provably_non_empty {
            non_empty_ty
        } else {
            let empty_atom = env.arena.atom(env.empty_sym);
            env.arena.union([non_empty_ty, empty_atom])
        }
    };
    union_with_bubbled(env, core, bubbled)
}

fn union_with_bubbled(env: &mut TypeEnv, core: TypeId, bubbled: TypeId) -> TypeId {
    if bubbled == env.arena.never {
        core
    } else {
        env.arena.union([core, bubbled])
    }
}

fn unwrap_op_func(ast: &zed_syntax::ast::AstArena, mut expr: ExprId) -> Option<BinOp> {
    loop {
        match ast.expr(expr) {
            Some(Expr::OpFunc(op)) => return Some(*op),
            Some(Expr::Annotated { expr: inner, .. }) => expr = *inner,
            _ => return None,
        }
    }
}

fn is_reducible_op_func(op: BinOp) -> bool {
    matches!(
        op,
        BinOp::Add
            | BinOp::Sub
            | BinOp::Mul
            | BinOp::Div
            | BinOp::IntDiv
            | BinOp::Mod
            | BinOp::Pow
            | BinOp::Concat
            | BinOp::And
            | BinOp::Or
    )
}

fn check_empty_reducer(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    rhs_op: Option<BinOp>,
    pure_r: TypeId,
    rhs_span: Span,
) {
    if let Some(op) = rhs_op {
        if !is_reducible_op_func(op) {
            emit_invalid(
                env,
                inputs,
                rhs_span,
                op.as_str(),
                &[],
                "operator is not a valid reduction combiner for `><`",
            );
        }
        return;
    }
    match env.arena.get(pure_r) {
        Some(TypeNode::Fn { params, .. }) if params.len() == 2 => {}
        Some(TypeNode::Any) => {}
        _ => {
            let exp = env
                .arena
                .func([env.arena.any, env.arena.any], env.arena.any);
            emit_mismatch(
                env,
                inputs,
                exp,
                pure_r,
                rhs_span,
                "right operand of `><` must be a 2-argument reducer function or operator",
            );
        }
    }
}

fn synth_op_func_reduce(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    op: BinOp,
    elem_ty: TypeId,
    rhs_span: Span,
    span: Span,
) -> TypeId {
    if !is_reducible_op_func(op) {
        emit_invalid(
            env,
            inputs,
            rhs_span,
            op.as_str(),
            &[elem_ty, elem_ty],
            "operator is not a valid reduction combiner for `><`",
        );
        return elem_ty;
    }
    let step_ret = synth_binary(
        env,
        inputs.interner,
        BinOpInput {
            expr_id: ExprId(u32::MAX),
            op,
            lhs_ty: elem_ty,
            rhs_ty: elem_ty,
            rhs_span,
            span,
        },
    );
    let pure_ret = without_atoms(&mut env.arena, step_ret);
    if pure_ret != env.arena.never && elem_ty != env.arena.any {
        check_sub(
            env,
            inputs,
            pure_ret,
            elem_ty,
            span,
            "reduction operator return type must match collection element carrier",
        );
    }
    env.arena.union([elem_ty, step_ret])
}

fn synth_fn_reduce(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    elem_ty: TypeId,
    pure_r: TypeId,
    rhs_span: Span,
) -> TypeId {
    match env.arena.get(pure_r).cloned() {
        Some(TypeNode::Fn { params, ret }) if params.len() == 2 => {
            check_sub(
                env,
                inputs,
                elem_ty,
                params[0],
                rhs_span,
                "reducer first parameter (accumulator)",
            );
            check_sub(
                env,
                inputs,
                elem_ty,
                params[1],
                rhs_span,
                "reducer second parameter (element)",
            );
            let pure_ret = without_atoms(&mut env.arena, ret);
            if pure_ret != env.arena.never {
                check_sub(
                    env,
                    inputs,
                    pure_ret,
                    params[0],
                    rhs_span,
                    "reducer accumulator feedback",
                );
            }
            let widened_ret = if pure_ret == env.arena.never {
                ret
            } else {
                let atoms = extract_atoms(&mut env.arena, ret);
                let w = widen_reduce_elem(&mut env.arena, pure_ret);
                if atoms == env.arena.never {
                    w
                } else {
                    env.arena.union([w, atoms])
                }
            };
            env.arena.union([elem_ty, widened_ret])
        }
        Some(TypeNode::Any) => elem_ty,
        _ => {
            let exp = env.arena.func([elem_ty, elem_ty], elem_ty);
            emit_mismatch(
                env,
                inputs,
                exp,
                pure_r,
                rhs_span,
                "right operand of `><` must be a 2-argument reducer function or operator",
            );
            elem_ty
        }
    }
}

fn check_sub(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    found: TypeId,
    expected: TypeId,
    span: Span,
    context: &'static str,
) {
    if !is_subtype(&env.arena, found, expected).unwrap_or(false) {
        emit_mismatch(env, inputs, expected, found, span, context);
    }
}

pub(crate) fn emit_invalid(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    span: Span,
    op: &str,
    tys: &[TypeId],
    msg: &'static str,
) {
    let d = invalid_op_diag(&env.arena, inputs.interner, span, op, tys, msg);
    push_constrained_diag(env, inputs.interner, d);
}

fn emit_mismatch(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    expected: TypeId,
    found: TypeId,
    span: Span,
    context: &'static str,
) {
    let d = type_mismatch_diag(
        &env.arena,
        inputs.interner,
        MismatchDiag {
            code: E_TYPE_MISMATCH,
            expected,
            found,
            span,
            expected_span: None,
            context,
            repairs: Vec::new(),
        },
    );
    push_constrained_diag(env, inputs.interner, d);
}

//! Nested container element/tuple refinement propagation & checking, and
//! first-class refined-function escape prevention (`design/04-02 §1.2`).

#![forbid(unsafe_code)]

use zed_resolve::Resolution;
use zed_span::Span;
use zed_syntax::ast::{AstArena, DisplayExpr, Expr, ExprId, Type as AstType, TypeId as AstTypeId};

use crate::env::TypeEnv;
use crate::infer::CheckInputs;

use super::ExtraRefinement;
use super::normalize_cmp::extra_implies_scalar;
use super::subtype::{check_extra_refinement, push_unproved_extra};

/// Propagates nested element/tuple `ExtraRefinement`s onto a container `AstTypeId`.
pub(crate) fn propagate_container_refinement(env: &mut TypeEnv, ast: &AstArena, tid: AstTypeId) {
    let Some(ty) = ast.ty(tid) else {
        return;
    };
    match ty {
        AstType::Array(inner) => {
            if let Some(ex) = env.refined_metas.get(inner).cloned() {
                env.refined_metas.entry(tid).or_default().elem_refine = Some(Box::new(ex));
            }
        }
        AstType::Apply { args, .. } if args.len() == 1 => {
            if let Some(ex) = env.refined_metas.get(&args[0].ty).cloned() {
                env.refined_metas.entry(tid).or_default().elem_refine = Some(Box::new(ex));
            }
        }
        AstType::Tuple(items) => {
            for (i, item) in items.iter().enumerate() {
                if let Some(ex) = env.refined_metas.get(item).cloned() {
                    env.refined_metas
                        .entry(tid)
                        .or_default()
                        .tuple_refines
                        .insert(i, ex);
                }
            }
        }
        _ => {}
    }
}

/// Checks nested array/set element and tuple-item `ExtraRefinement`s against `val_expr`.
pub(crate) fn check_container_extra(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    expected: &ExtraRefinement,
    actual: Option<&ExtraRefinement>,
    val_expr: Option<ExprId>,
    (span, ann_span): (Span, Option<Span>),
) {
    if let Some(ref exp_elem) = expected.elem_refine {
        let proved = actual
            .and_then(|a| a.elem_refine.as_deref())
            .is_some_and(|act| extra_implies_scalar(act, exp_elem));
        if !proved {
            if let Some(ve) = val_expr
                && let Some(Expr::Array(es) | Expr::Display(DisplayExpr::Set(es))) =
                    inputs.ast.expr(ve)
            {
                for &e in es {
                    let ety = env.expr_types.get(e.0).copied().unwrap_or(env.arena.any);
                    let esp = inputs.ast.expr_span(e).unwrap_or(span);
                    check_extra_refinement(env, inputs, exp_elem, e, ety, esp, ann_span);
                }
            } else {
                push_unproved_extra(
                    env,
                    span,
                    ann_span,
                    "cannot statically prove element `where` refinement constraint",
                );
            }
        }
    }
    for (idx, exp_item) in &expected.tuple_refines {
        let proved = actual
            .and_then(|a| a.tuple_refines.get(idx))
            .is_some_and(|act| extra_implies_scalar(act, exp_item));
        if !proved {
            if let Some(ve) = val_expr
                && let Some(Expr::Tuple(es)) = inputs.ast.expr(ve)
                && let Some(&e) = es.get(*idx)
            {
                let ety = env.expr_types.get(e.0).copied().unwrap_or(env.arena.any);
                let esp = inputs.ast.expr_span(e).unwrap_or(span);
                check_extra_refinement(env, inputs, exp_item, e, ety, esp, ann_span);
            } else {
                push_unproved_extra(
                    env,
                    span,
                    ann_span,
                    "cannot statically prove tuple element `where` refinement constraint",
                );
            }
        }
    }
}

/// Rejects escaping a function with parameter `where`/measure refinements as an unrefined value.
pub(crate) fn check_refined_fn_value_escape(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    mut expr: ExprId,
    span: Span,
    ann_span: Option<Span>,
) {
    loop {
        match inputs.ast.expr(expr) {
            Some(
                Expr::Annotated { expr: inner, .. }
                | Expr::Block {
                    tail: Some(inner), ..
                },
            ) => {
                expr = *inner;
            }
            Some(Expr::Name(_)) => {
                if let Some(Resolution::Single(def_id)) = inputs.resolved.expr_resolution(expr)
                    && env.param_refined.keys().any(|(d, _)| d == def_id)
                {
                    push_unproved_extra(
                        env,
                        span,
                        ann_span,
                        "cannot pass or bind function with parameter `where` refinement as an unrefined function value",
                    );
                }
                return;
            }
            _ => return,
        }
    }
}

/// Merges `other` into `dst` (scalar, field, element, and tuple refinements).
pub(crate) fn merge_extra_refinement(
    dst: &mut ExtraRefinement,
    mut other: ExtraRefinement,
) -> bool {
    let fields = std::mem::take(&mut other.field_refines);
    let elem = other.elem_refine.take();
    let tuples = std::mem::take(&mut other.tuple_refines);
    if !dst.merge_scalar(other) {
        return false;
    }
    for (p, fx) in fields {
        if let Some(pr) = dst.field_refines.get_mut(&p) {
            if !pr.merge_scalar(fx) {
                return false;
            }
        } else {
            dst.field_refines.insert(p, fx);
        }
    }
    if let Some(ex) = elem {
        if let Some(pr) = dst.elem_refine.as_deref_mut() {
            if !pr.merge(*ex) {
                return false;
            }
        } else {
            dst.elem_refine = Some(ex);
        }
    }
    for (i, tx) in tuples {
        if let Some(pr) = dst.tuple_refines.get_mut(&i) {
            if !pr.merge(tx) {
                return false;
            }
        } else {
            dst.tuple_refines.insert(i, tx);
        }
    }
    true
}

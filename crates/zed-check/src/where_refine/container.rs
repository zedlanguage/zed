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

/// Recursively checks whether `actual` entails `expected`, including nested container
/// element, tuple-item, and record-field refinements.
fn extra_implies(actual: &ExtraRefinement, expected: &ExtraRefinement) -> bool {
    if !extra_implies_scalar(actual, expected) {
        return false;
    }
    if let Some(ref exp_elem) = expected.elem_refine
        && !actual
            .elem_refine
            .as_deref()
            .is_some_and(|act| extra_implies(act, exp_elem))
    {
        return false;
    }
    for (idx, exp_item) in &expected.tuple_refines {
        if !actual
            .tuple_refines
            .get(idx)
            .is_some_and(|act| extra_implies(act, exp_item))
        {
            return false;
        }
    }
    for (field, exp_f) in &expected.field_refines {
        if !actual
            .field_refines
            .get(field)
            .is_some_and(|act| extra_implies(act, exp_f))
        {
            return false;
        }
    }
    true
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
            .is_some_and(|act| extra_implies(act, exp_elem));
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
            .is_some_and(|act| extra_implies(act, exp_item));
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

#[derive(Hash, PartialEq, Eq)]
enum StaticCardKey {
    Int(zed_num::Int),
    Str(String),
    Bool(bool),
    Atom(zed_intern::SymId),
}

fn static_card_key(inputs: &crate::infer::CheckInputs<'_>, expr: ExprId) -> Option<StaticCardKey> {
    let e = super::predicate::unwrap_annot_or_block(inputs.ast, expr);
    match inputs.ast.expr(e)? {
        Expr::Int(_)
        | Expr::Unary {
            op: zed_syntax::ast::UnaryOp::Neg,
            ..
        } => crate::lit::eval_const_int(inputs.ast, inputs.interner, e).map(StaticCardKey::Int),
        Expr::String(sym) => {
            crate::lit::unescape_string_lit(inputs.interner.resolve(*sym)?).map(StaticCardKey::Str)
        }
        Expr::Bool(b) => Some(StaticCardKey::Bool(*b)),
        Expr::Atom(s) => Some(StaticCardKey::Atom(*s)),
        _ => None,
    }
}

pub(super) fn eval_static_card(
    inputs: &crate::infer::CheckInputs<'_>,
    expr: ExprId,
) -> Option<u64> {
    use zed_syntax::ast::DisplayExpr;
    let mut keys = zed_hash::FastHashSet::default();
    match inputs
        .ast
        .expr(super::predicate::unwrap_annot_or_block(inputs.ast, expr))?
    {
        Expr::Display(DisplayExpr::Set(items)) => {
            for &it in items {
                keys.insert(static_card_key(inputs, it)?);
            }
            u64::try_from(keys.len()).ok()
        }
        Expr::Display(DisplayExpr::Map(entries)) => {
            for &(k, _) in entries {
                keys.insert(static_card_key(inputs, k)?);
            }
            u64::try_from(keys.len()).ok()
        }
        _ => None,
    }
}

type RefineEntry = (
    Option<zed_intern::SymId>,
    super::subtype::RefineValSource,
    zed_span::Span,
);

pub(super) fn collect_call_refine_entries(
    env: &crate::env::TypeEnv,
    inputs: &crate::infer::CheckInputs<'_>,
    call_id: zed_syntax::ast::ExprId,
    recv_expr: Option<zed_syntax::ast::ExprId>,
    call_args: &[zed_syntax::ast::CallArg],
) -> Vec<RefineEntry> {
    use super::subtype::RefineValSource::{Expr, PunDef};
    let mut entries = Vec::with_capacity(call_args.len() + usize::from(recv_expr.is_some()));
    if let Some(r) = recv_expr {
        let rsp = inputs
            .ast
            .expr_span(r)
            .unwrap_or_else(zed_span::Span::synthetic);
        entries.push((None, Expr(r), rsp));
    }
    for (idx, a) in call_args.iter().enumerate() {
        if let Some(v) = a.value {
            entries.push((a.label, Expr(v), a.span));
        } else if let Some(lbl) = a.label {
            entries.push((
                Some(lbl),
                PunDef(super::opaque::resolve_pun_arg_def(env, call_id, idx, lbl)),
                a.span,
            ));
        }
    }
    entries
}

#[cfg(test)]
mod tests {
    use super::extra_implies;
    use crate::where_refine::ExtraRefinement;
    use zed_domains::{Congruence, IntDomain, Interval};
    use zed_intern::Interner;
    use zed_num::Int;

    fn len_at_least(n: i64) -> ExtraRefinement {
        let iv = Interval::at_least(Int::from(n));
        let dom = IntDomain::reduce(iv, Congruence::top(), None).unwrap();
        ExtraRefinement {
            len_domain: Some(dom),
            ..ExtraRefinement::default()
        }
    }

    #[test]
    fn extra_implies_checks_scalar_elem_tuple_and_field_refines() {
        assert!(extra_implies(&len_at_least(5), &len_at_least(1)));
        assert!(!extra_implies(&len_at_least(1), &len_at_least(5)));

        let act_elem = ExtraRefinement {
            elem_refine: Some(Box::new(len_at_least(5))),
            ..ExtraRefinement::default()
        };
        let exp_elem_ok = ExtraRefinement {
            elem_refine: Some(Box::new(len_at_least(1))),
            ..ExtraRefinement::default()
        };
        let exp_elem_bad = ExtraRefinement {
            elem_refine: Some(Box::new(len_at_least(10))),
            ..ExtraRefinement::default()
        };
        assert!(extra_implies(&act_elem, &exp_elem_ok));
        assert!(!extra_implies(&act_elem, &exp_elem_bad));
        assert!(!extra_implies(&ExtraRefinement::default(), &exp_elem_ok));

        let mut act_tup = ExtraRefinement::default();
        act_tup.tuple_refines.insert(0, len_at_least(5));
        let mut exp_tup_ok = ExtraRefinement::default();
        exp_tup_ok.tuple_refines.insert(0, len_at_least(1));
        let mut exp_tup_bad = ExtraRefinement::default();
        exp_tup_bad.tuple_refines.insert(0, len_at_least(10));
        assert!(extra_implies(&act_tup, &exp_tup_ok));
        assert!(!extra_implies(&act_tup, &exp_tup_bad));

        let mut interner = Interner::new();
        let f = vec![interner.intern("items")];
        let mut act_rec = ExtraRefinement::default();
        act_rec.field_refines.insert(f.clone(), len_at_least(5));
        let mut exp_rec_ok = ExtraRefinement::default();
        exp_rec_ok.field_refines.insert(f.clone(), len_at_least(1));
        let mut exp_rec_bad = ExtraRefinement::default();
        exp_rec_bad.field_refines.insert(f, len_at_least(10));
        assert!(extra_implies(&act_rec, &exp_rec_ok));
        assert!(!extra_implies(&act_rec, &exp_rec_bad));
    }
}

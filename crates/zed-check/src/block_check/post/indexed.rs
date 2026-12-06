//! Form 0 value-position helpers for indexed definitions and boundary items.

#![forbid(unsafe_code)]

use zed_span::Span;
use zed_syntax::ast::{BoundaryItem, ExprId, IndexKey};

use crate::env::TypeEnv;

use super::{PostCtx, check_slot};

pub(super) fn check_indexed_def_slots(
    env: &mut TypeEnv,
    ctx: &PostCtx<'_>,
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
    site_span: Option<Span>,
    expr_work: &mut Vec<ExprId>,
) {
    check_slot(
        env,
        ctx,
        value,
        site_span,
        "indexed definition requires a value",
    );
    expr_work.push(value);
    check_index_keys_slots(env, ctx, keys, expr_work);
    for b in boundaries {
        check_slot(
            env,
            ctx,
            b.value,
            Some(b.span),
            "boundary item requires a value",
        );
        expr_work.push(b.value);
        check_index_keys_slots(env, ctx, &b.keys, expr_work);
    }
}

fn check_index_keys_slots(
    env: &mut TypeEnv,
    ctx: &PostCtx<'_>,
    keys: &[IndexKey],
    expr_work: &mut Vec<ExprId>,
) {
    for key in keys {
        let (e, label, ksp) = match key {
            IndexKey::Bound { iter, span, .. } => (*iter, "index domain requires a value", *span),
            IndexKey::Expr { expr, span } => (*expr, "index key requires a value", *span),
        };
        check_slot(env, ctx, e, Some(ksp), label);
        expr_work.push(e);
    }
}

fn index_key_expr(key: &IndexKey) -> ExprId {
    match key {
        IndexKey::Bound { iter, .. } => *iter,
        IndexKey::Expr { expr, .. } => *expr,
    }
}

pub(super) fn push_indexed_def_exprs(
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
    expr_work: &mut Vec<ExprId>,
) {
    expr_work.push(value);
    expr_work.extend(keys.iter().map(index_key_expr));
    for b in boundaries {
        expr_work.push(b.value);
        expr_work.extend(b.keys.iter().map(index_key_expr));
    }
}

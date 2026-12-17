//! Post-effect Form 0 validation (`E_DEAD_EFFECTLESS_BLOCK`, `E_EMPTY_BLOCK_VALUE`, `main()` exit-0).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_resolve::{Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Decl, DeclId, Expr, ExprId, Param, Stmt, StmtId};

use super::diags::{emit_dead_effectless_block, emit_empty_block_value};
use crate::effects::{push_non_block_children, push_stmt_body_exprs};
use crate::env::TypeEnv;
mod indexed;
use self::indexed::{check_indexed_def_slots, push_indexed_def_exprs};

struct PostCtx<'a> {
    ast: &'a AstArena,
    resolved: &'a ResolvedUnit,
    interner: &'a Interner,
    source: Option<&'a str>,
}

/// Runs post-effect Form 0 validation across the whole unit.
pub(crate) fn verify_unit_uniform_blocks(
    env: &mut TypeEnv,
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
    source: Option<&str>,
) {
    let ctx = PostCtx {
        ast,
        resolved,
        interner,
        source,
    };
    mark_main_and_empty_defs(env, &ctx, top_decls);
    check_dead_effectless_blocks(env, source);
    check_empty_block_value_positions(env, &ctx, top_decls);
    if super::dot_assign_active(ast) {
        let inputs = crate::infer::CheckInputs {
            ast,
            resolved,
            interner,
            source,
        };
        super::dot_assign::run_unit_passes(env, &inputs, top_decls);
    }
}

fn mark_main_and_empty_defs(env: &mut TypeEnv, ctx: &PostCtx<'_>, top_decls: &[DeclId]) {
    let mut decl_work: Vec<(DeclId, bool)> = top_decls.iter().map(|&d| (d, true)).collect();
    let mut expr_work: Vec<ExprId> = Vec::new();
    while !decl_work.is_empty() || !expr_work.is_empty() {
        while let Some((did, is_top)) = decl_work.pop() {
            mark_decl_empty_def(env, ctx, did, is_top, &mut expr_work);
        }
        while let Some(eid) = expr_work.pop() {
            walk_expr_for_nested_decls(ctx.ast, eid, &mut decl_work, &mut expr_work);
        }
    }
}

fn mark_decl_empty_def(
    env: &mut TypeEnv,
    ctx: &PostCtx<'_>,
    mut did: DeclId,
    is_top: bool,
    expr_work: &mut Vec<ExprId>,
) {
    while let Some(Decl::Annotated { decl, .. }) = ctx.ast.decl(did) {
        did = *decl;
    }
    match ctx.ast.decl(did) {
        Some(
            Decl::Function {
                name, params, body, ..
            }
            | Decl::Method {
                name, params, body, ..
            },
        ) => {
            let inner_body = super::dot_assign::unwrap_annotated(ctx.ast, *body);
            if let Some(def_id) = ctx.resolved.decl_def(did) {
                if env.blocks.is_empty_form(inner_body) {
                    env.blocks.empty_defs.insert(def_id);
                } else if env.blocks.block_form(inner_body).is_some() {
                    env.blocks.empty_defs.remove(&def_id);
                }
            }
            if is_top
                && matches!(ctx.ast.decl(did), Some(Decl::Function { .. }))
                && ctx.interner.resolve(*name) == Some("main")
                && let Some(chk) = env.blocks.deferred_empty_blocks.get_mut(&inner_body)
            {
                chk.is_main_body = true;
            }
            expr_work.extend(params.iter().filter_map(|p| p.default));
            expr_work.push(*body);
        }
        Some(Decl::Bind { value, .. } | Decl::Expr(value)) => expr_work.push(*value),
        Some(Decl::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        }) => {
            push_indexed_def_exprs(keys, *value, boundaries, expr_work);
        }
        Some(Decl::Push { target, value }) => {
            expr_work.push(*value);
            expr_work.extend(target.keys.iter().copied());
        }
        _ => {}
    }
}

fn walk_expr_for_nested_decls(
    ast: &AstArena,
    eid: ExprId,
    decl_work: &mut Vec<(DeclId, bool)>,
    expr_work: &mut Vec<ExprId>,
) {
    let Some(expr) = ast.expr(eid) else {
        return;
    };
    match expr {
        Expr::Lambda { params, body } => {
            expr_work.extend(params.iter().filter_map(|p| p.default));
            expr_work.push(*body);
        }
        Expr::Block { stmts, tail } => {
            expr_work.extend(*tail);
            for &sid in stmts {
                if let Some(Stmt::Decl(did)) = ast.stmt(sid) {
                    decl_work.push((*did, false));
                } else {
                    push_stmt_body_exprs(ast, sid, expr_work);
                }
            }
        }
        _ => push_non_block_children(expr, expr_work),
    }
}

fn check_dead_effectless_blocks(env: &mut TypeEnv, source: Option<&str>) {
    let mut checks: Vec<super::EmptyBlockCheck> =
        env.blocks.deferred_empty_blocks.values().cloned().collect();
    checks.sort_by_key(|c| (c.span.file, c.span.start, c.span.end, c.expr.0));
    for chk in checks {
        let eff = env.effects.expr_effects(chk.expr);
        if eff.writes_external
            || chk.has_loop_or_stream_effect
            || env
                .effects
                .dead_branches
                .has_pruned_effectful_branch(chk.expr)
        {
            continue;
        }
        emit_dead_effectless_block(
            env,
            source,
            chk.span,
            eff.reads_external,
            chk.is_else_branch_with_if_end,
            chk.is_main_body,
        );
    }
}

fn check_empty_block_value_positions(env: &mut TypeEnv, ctx: &PostCtx<'_>, top_decls: &[DeclId]) {
    let mut decl_work: Vec<DeclId> = top_decls.iter().rev().copied().collect();
    let mut expr_work: Vec<ExprId> = Vec::new();
    let mut kids: Vec<ExprId> = Vec::new();
    while !decl_work.is_empty() || !expr_work.is_empty() {
        while let Some(did) = decl_work.pop() {
            check_decl_value_positions(env, ctx, did, &mut expr_work);
        }
        while let Some(eid) = expr_work.pop() {
            check_expr_value_positions(env, ctx, eid, &mut decl_work, &mut expr_work, &mut kids);
        }
    }
}

fn check_decl_value_positions(
    env: &mut TypeEnv,
    ctx: &PostCtx<'_>,
    mut did: DeclId,
    expr_work: &mut Vec<ExprId>,
) {
    while let Some(Decl::Annotated { decl, .. }) = ctx.ast.decl(did) {
        did = *decl;
    }
    let Some(decl) = ctx.ast.decl(did) else {
        return;
    };
    let dspan = ctx.ast.decl_span(did);
    match decl {
        Decl::Bind { value, .. } => {
            check_value_slot(env, ctx, *value, dspan, "binding requires a value", dspan);
            expr_work.push(*value);
        }
        Decl::Function {
            params,
            ret_ty,
            body,
            ..
        }
        | Decl::Method {
            params,
            ret_ty,
            body,
            ..
        } => {
            check_param_defaults(env, ctx, params, expr_work);
            if let Some(rt) = ret_ty {
                let rspan = ctx.ast.type_span(*rt).or(dspan);
                check_slot(
                    env,
                    ctx,
                    *body,
                    rspan,
                    "declared return type requires a value",
                );
            }
            expr_work.push(*body);
        }
        Decl::Expr(e) => expr_work.push(*e),
        Decl::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        } => check_indexed_def_slots(env, ctx, keys, *value, boundaries, dspan, expr_work),
        Decl::Push { target, value } => {
            check_slot(env, ctx, *value, dspan, "push requires a value");
            expr_work.push(*value);
            for &k in &target.keys {
                check_slot(env, ctx, k, dspan, "index key requires a value");
                expr_work.push(k);
            }
        }
        _ => {}
    }
}

fn check_param_defaults(
    env: &mut TypeEnv,
    ctx: &PostCtx<'_>,
    params: &[Param],
    expr_work: &mut Vec<ExprId>,
) {
    for p in params {
        if let Some(d) = p.default {
            check_slot(
                env,
                ctx,
                d,
                Some(p.span),
                "default parameter requires a value",
            );
            expr_work.push(d);
        }
    }
}

fn check_expr_value_positions(
    env: &mut TypeEnv,
    ctx: &PostCtx<'_>,
    eid: ExprId,
    decl_work: &mut Vec<DeclId>,
    expr_work: &mut Vec<ExprId>,
    kids: &mut Vec<ExprId>,
) {
    let Some(expr) = ctx.ast.expr(eid) else {
        return;
    };
    let esp = ctx.ast.expr_span(eid);
    match expr {
        Expr::Block { stmts, tail } => {
            expr_work.extend(*tail);
            for &sid in stmts {
                check_stmt_value_positions(env, ctx, sid, decl_work, expr_work);
            }
        }
        Expr::Lambda { params, body } => {
            check_param_defaults(env, ctx, params, expr_work);
            expr_work.push(*body);
        }
        Expr::If { .. } | Expr::Match { .. } | Expr::For { .. } => {
            check_control_value_positions(env, ctx, expr, esp, expr_work);
        }
        Expr::Loop { body, .. } | Expr::Annotated { expr: body, .. } => expr_work.push(*body),
        _ => {
            kids.clear();
            push_non_block_children(expr, kids);
            for &child in kids.iter() {
                check_slot(env, ctx, child, esp, "expression requires a value");
                expr_work.push(child);
            }
        }
    }
}

fn check_control_value_positions(
    env: &mut TypeEnv,
    ctx: &PostCtx<'_>,
    expr: &Expr,
    esp: Option<Span>,
    expr_work: &mut Vec<ExprId>,
) {
    match expr {
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            check_slot(env, ctx, *cond, esp, "`if` condition requires a value");
            expr_work.push(*cond);
            expr_work.push(*then_branch);
            expr_work.extend(*else_branch);
        }
        Expr::Match { scrutinee, arms } => {
            check_slot(
                env,
                ctx,
                *scrutinee,
                esp,
                "`match` scrutinee requires a value",
            );
            expr_work.push(*scrutinee);
            for arm in arms {
                if let Some(g) = arm.guard {
                    check_slot(
                        env,
                        ctx,
                        g,
                        Some(arm.span),
                        "`match` guard requires a value",
                    );
                    expr_work.push(g);
                }
                expr_work.push(arm.body);
            }
        }
        Expr::For { gens, guard, body } => {
            for g in gens {
                check_slot(
                    env,
                    ctx,
                    g.iter,
                    Some(g.span),
                    "`for` iterator requires a value",
                );
                expr_work.push(g.iter);
            }
            if let Some(gd) = guard {
                check_slot(env, ctx, *gd, esp, "`for` guard requires a value");
                expr_work.push(*gd);
            }
            expr_work.push(*body);
        }
        _ => {}
    }
}

fn check_stmt_value_positions(
    env: &mut TypeEnv,
    ctx: &PostCtx<'_>,
    sid: StmtId,
    decl_work: &mut Vec<DeclId>,
    expr_work: &mut Vec<ExprId>,
) {
    let Some(stmt) = ctx.ast.stmt(sid) else {
        return;
    };
    let sp = ctx.ast.stmt_span(sid);
    match stmt {
        Stmt::Bind { value, .. } => {
            check_value_slot(env, ctx, *value, sp, "binding requires a value", sp);
            expr_work.push(*value);
        }
        Stmt::Initial { value, .. }
        | Stmt::While(value)
        | Stmt::Until(value)
        | Stmt::Emit {
            target: None,
            value,
        } => {
            check_slot(env, ctx, *value, sp, "expression requires a value");
            expr_work.push(*value);
        }
        Stmt::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        } => check_indexed_def_slots(env, ctx, keys, *value, boundaries, sp, expr_work),
        Stmt::Return(vs) => {
            for &v in vs {
                check_slot(env, ctx, v, sp, "`return` requires a value");
                expr_work.push(v);
            }
        }
        Stmt::Push { target, value }
        | Stmt::Emit {
            target: Some(target),
            value,
        } => {
            check_slot(env, ctx, *value, sp, "push requires a value");
            expr_work.push(*value);
            for &k in &target.keys {
                check_slot(env, ctx, k, sp, "index key requires a value");
                expr_work.push(k);
            }
        }
        Stmt::Expr(e) => expr_work.push(*e),
        Stmt::Decl(did) => decl_work.push(*did),
        Stmt::Break | Stmt::Error => {}
    }
}

fn check_slot(env: &mut TypeEnv, ctx: &PostCtx<'_>, val: ExprId, sp: Option<Span>, label: &str) {
    check_value_slot(env, ctx, val, sp, label, None);
}

fn check_value_slot(
    env: &mut TypeEnv,
    ctx: &PostCtx<'_>,
    val_expr: ExprId,
    site_span: Option<Span>,
    site_label: &str,
    bind_stmt_span: Option<Span>,
) {
    let inner_val = super::dot_assign::unwrap_annotated(ctx.ast, val_expr);
    let is_empty_val = env.blocks.is_empty_form(inner_val)
        || is_call_to_empty_def(env, ctx, inner_val)
        || (!env.blocks.block_forms.contains_key(&inner_val)
            && super::prepass::is_unclassified_empty_expr(
                env,
                ctx.ast,
                ctx.resolved,
                ctx.interner,
                inner_val,
            ));
    if !is_empty_val {
        return;
    }
    let expr_span = ctx
        .ast
        .expr_span(val_expr)
        .or(site_span)
        .unwrap_or_else(Span::synthetic);
    let strip_prefix = bind_stmt_span.and_then(|bs| {
        ((env.effects.expr_writes_external(val_expr)
            || env
                .effects
                .dead_branches
                .has_pruned_effectful_branch(val_expr))
            && !bs.is_synthetic()
            && !expr_span.is_synthetic()
            && bs.file == expr_span.file
            && bs.start < expr_span.start)
            .then(|| Span::new(bs.file, bs.start, expr_span.start))
    });
    emit_empty_block_value(
        env,
        ctx.source,
        expr_span,
        site_span,
        site_label,
        strip_prefix,
    );
}

fn is_call_to_empty_def(env: &TypeEnv, ctx: &PostCtx<'_>, eid: ExprId) -> bool {
    match ctx.ast.expr(eid) {
        Some(Expr::Call { callee, .. }) => {
            if let Some(&def_id) = env.selected_calls.get(eid.0) {
                return env.blocks.empty_defs.contains(&def_id);
            }
            match ctx.resolved.expr_resolution(*callee) {
                Some(Resolution::Single(d)) => env.blocks.empty_defs.contains(d),
                Some(Resolution::Overload(set_id)) => {
                    let cands = ctx.resolved.overload_candidates(*set_id);
                    !cands.is_empty() && cands.iter().all(|d| env.blocks.empty_defs.contains(d))
                }
                _ => false,
            }
        }
        Some(Expr::MethodCall { .. }) => env
            .selected_calls
            .get(eid.0)
            .is_some_and(|d| env.blocks.empty_defs.contains(d)),
        _ => false,
    }
}

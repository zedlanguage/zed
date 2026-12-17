//! Nested block-declaration handlers, port/generation push statements, and
//! non-`Empty` expression-statement checks for [`super::UnusedGraph`].

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{Decl, DeclId, Expr, ExprId, Param, PushTarget, TestCase, primed_base_name};

use crate::env::TypeEnv;
use crate::infer::CheckInputs;

use super::super::dot_assign::unwrap_annotated;
use super::super::sinks::{is_builtin_void_sink_call, is_builtin_void_sink_method, is_prelude_def};
use super::collect::CollectCtx;
use super::stmts::{handle_bind, handle_indexed_def};
use super::{BinderKind, BinderRecord, ExprStmtRecord, ROOT_NODE, is_underscore_name};

#[expect(
    clippy::too_many_arguments,
    reason = "push handler distinguishes primed loop-state pushes from external port pushes and ack binders"
)]
pub(super) fn handle_push(
    ctx: &mut CollectCtx<'_>,
    target: &PushTarget,
    value: ExprId,
    ack: Option<(SymId, bool)>,
    stmt_span: Span,
    decl_span: Span,
    owner: u32,
    depth: u32,
    has_bare: bool,
) {
    let primed_base = (target.port.is_none() && target.path.len() == 1)
        .then(|| target.path.first().copied())
        .flatten()
        .and_then(|s| primed_base_name(ctx.inputs.interner, s));
    if let Some(base_str) = primed_base
        && !ctx.loops.is_empty()
    {
        handle_primed_push(ctx, target, value, base_str, stmt_span, owner, depth);
        return;
    }
    if let Some(&root_sym) = target.path.first()
        && let Some(&root_def) = ctx.scope_syms.get(&root_sym)
    {
        ctx.graph.add_def_edge(ctx.inputs, ROOT_NODE, root_def);
    }
    if let Some((sym, false)) = ack
        && !is_underscore_name(ctx.inputs.interner, sym)
        && let Some(d) = ctx.env.binder_def(sym, decl_span)
    {
        ctx.bind_scope_sym(sym, d);
        let _ = register_single_binder(
            ctx,
            (d, sym, stmt_span, decl_span),
            (BinderKind::PlainBind { target_idx: 0 }, has_bare, true),
            depth,
        );
    }
    ctx.push_expr(value, ROOT_NODE, depth);
    for &k in target.keys.iter().rev() {
        ctx.push_expr(k, ROOT_NODE, depth);
    }
}

fn handle_primed_push(
    ctx: &mut CollectCtx<'_>,
    target: &PushTarget,
    value: ExprId,
    base_str: &str,
    stmt_span: Span,
    owner: u32,
    depth: u32,
) {
    let rhs_node = ctx.graph.alloc_node(depth);
    let writes_ext = ctx.env.effects.expr_writes_external(value);
    let target_owner = ctx
        .inputs
        .interner
        .get(base_str)
        .and_then(|bs| ctx.lookup_loop_var(bs))
        .map_or(owner, |(base_def, base_node)| {
            ctx.graph
                .record_loop_update(base_def, stmt_span, !writes_ext);
            base_node
        });
    ctx.graph.add_edge(target_owner, rhs_node);
    if writes_ext {
        ctx.graph.add_edge(ROOT_NODE, rhs_node);
    }
    ctx.push_expr(value, rhs_node, depth + 1);
    for &k in target.keys.iter().rev() {
        ctx.push_expr(k, rhs_node, depth + 1);
    }
}

/// Processes a block-nested `Stmt::Decl(did)` (unwrapping `@annot` wrappers).
pub(super) fn handle_stmt_decl(
    ctx: &mut CollectCtx<'_>,
    mut did: DeclId,
    stmt_span: Span,
    owner: u32,
    depth: u32,
    has_bare: bool,
) {
    let mut is_log_stmt = false;
    while let Some(Decl::Annotated { annots, decl }) = ctx.inputs.ast.decl(did) {
        if annots
            .iter()
            .any(|a| ctx.inputs.interner.resolve(a.name) == Some("log"))
        {
            is_log_stmt = true;
        }
        ctx.push_annots(annots, owner, depth);
        did = *decl;
    }
    let dspan = ctx.inputs.ast.decl_span(did).unwrap_or(stmt_span);
    let Some(decl) = ctx.inputs.ast.decl(did) else {
        return;
    };
    match decl {
        Decl::Bind { targets, value, .. } => {
            let meta = ctx.inputs.ast.decl_dot_meta(did);
            handle_bind(
                ctx, targets, meta, *value, stmt_span, dspan, owner, depth, has_bare,
            );
        }
        Decl::IndexedDef {
            name,
            keys,
            value,
            boundaries,
            ..
        } => {
            let exposed = ctx
                .inputs
                .ast
                .decl_dot_meta(did)
                .is_some_and(|m| m.target_exposed(0));
            let def_id = ctx.env.binder_def(*name, dspan);
            handle_indexed_def(
                ctx,
                (*name, exposed, def_id),
                (keys, *value, boundaries),
                (stmt_span, dspan),
                (owner, depth, has_bare),
            );
        }
        Decl::Function {
            name,
            params,
            body,
            tests,
            ..
        } => handle_local_fn(
            ctx, did, *name, params, *body, tests, stmt_span, dspan, owner, depth,
        ),
        Decl::Expr(e) => {
            if !is_log_stmt {
                check_unused_expr_stmt(ctx, *e, stmt_span);
            }
            ctx.push_expr(*e, owner, depth);
        }
        Decl::Push { target, value } => {
            let ack = ctx.inputs.ast.decl_ack_target(did);
            handle_push(
                ctx, target, *value, ack, stmt_span, dspan, owner, depth, has_bare,
            );
        }
        Decl::Struct { fields, .. } => ctx.push_struct_defaults(fields, owner, depth),
        _ => {}
    }
}

fn register_single_binder(
    ctx: &mut CollectCtx<'_>,
    (def_id, sym, stmt_span, decl_span): (DefId, SymId, Span, Span),
    (kind, has_bare, writes_external): (BinderKind, bool, bool),
    depth: u32,
) -> u32 {
    let node = ctx.graph.set_def_depth(def_id, depth);
    ctx.graph.binders.push(BinderRecord {
        def_id,
        node,
        sym,
        stmt_span,
        decl_span,
        total_targets: 1,
        kind,
        block_has_bare_return: has_bare,
        writes_external,
    });
    node
}

#[expect(
    clippy::too_many_arguments,
    reason = "local function handler registers the callable binder and schedules its body parts"
)]
fn handle_local_fn(
    ctx: &mut CollectCtx<'_>,
    did: DeclId,
    name: SymId,
    params: &[Param],
    body: ExprId,
    tests: &[TestCase],
    stmt_span: Span,
    dspan: Span,
    owner: u32,
    depth: u32,
) {
    let fn_owner = match ctx.inputs.resolved.decl_def(did) {
        Some(d) if is_underscore_name(ctx.inputs.interner, name) => {
            let fnode = ctx.graph.set_def_depth(d, depth);
            ctx.graph.add_edge(owner, fnode);
            fnode
        }
        Some(d) => {
            let fnode = register_single_binder(
                ctx,
                (d, name, stmt_span, dspan),
                (BinderKind::LocalFn, true, false),
                depth,
            );
            ctx.graph.register_scope_owner(fnode, depth + 1);
            fnode
        }
        None => owner,
    };
    ctx.push_callable_parts(params, body, tests, fn_owner, depth + 1);
}

/// Records `expr_id` as an unused expression statement when it is live,
/// non-statement-only, and typed as non-`Empty` (neither `()` nor `never`).
pub(super) fn check_unused_expr_stmt(ctx: &mut CollectCtx<'_>, expr_id: ExprId, stmt_span: Span) {
    let unwrapped = unwrap_annotated(ctx.inputs.ast, expr_id);
    if ctx.env.effects.dead_branches.is_branch_dead(expr_id)
        || ctx.env.effects.dead_branches.is_branch_dead(unwrapped)
        || ctx.env.blocks.dot_unbound_reported.contains(&unwrapped)
        || ctx.env.blocks.dot_unbound_reported.contains(&expr_id)
        || matches!(ctx.inputs.ast.expr(unwrapped), None | Some(Expr::Error))
        || is_statement_only_expr(ctx.env, ctx.inputs, unwrapped)
    {
        return;
    }
    let Some(&ty) = ctx.env.expr_types.get(unwrapped.0) else {
        return;
    };
    if ty == ctx.env.arena.unit || ty == ctx.env.arena.never {
        return;
    }
    let expr_span = ctx.inputs.ast.expr_span(expr_id).unwrap_or(stmt_span);
    let writes_external = ctx.env.effects.expr_writes_external(expr_id);
    ctx.graph.expr_stmts.push(ExprStmtRecord {
        expr_id,
        stmt_span,
        expr_span,
        writes_external,
    });
}

fn is_void_def(env: &TypeEnv, inputs: &CheckInputs<'_>, def_id: DefId, is_sink: bool) -> bool {
    env.blocks.empty_defs.contains(&def_id) || (is_sink && is_prelude_def(inputs.resolved, def_id))
}

/// Returns `true` iff `eid` is an `Empty`/Form 0 or statement-only effect
/// expression (matching `block_check::analyze::is_statement_only_expr` plus
/// diverging expressions).
pub(super) fn is_statement_only_expr(env: &TypeEnv, inputs: &CheckInputs<'_>, eid: ExprId) -> bool {
    let eid = unwrap_annotated(inputs.ast, eid);
    if env.blocks.is_empty_form(eid) || env.blocks.diverging_exprs.contains(&eid) {
        return true;
    }
    match inputs.ast.expr(eid) {
        Some(Expr::MutMethodCall { .. }) => true,
        Some(Expr::Call { callee, .. }) => {
            let sink = is_builtin_void_sink_call(inputs, *callee);
            if let Some(&def_id) = env.selected_calls.get(eid.0) {
                return is_void_def(env, inputs, def_id, sink);
            }
            match inputs.resolved.expr_resolution(*callee) {
                Some(Resolution::Single(def_id)) => is_void_def(env, inputs, *def_id, sink),
                Some(Resolution::Overload(set_id)) => {
                    let cands = inputs.resolved.overload_candidates(*set_id);
                    !cands.is_empty() && cands.iter().all(|d| env.blocks.empty_defs.contains(d))
                }
                _ => sink,
            }
        }
        Some(Expr::MethodCall { method, .. }) => {
            let sink = is_builtin_void_sink_method(inputs.interner, *method);
            env.selected_calls
                .get(eid.0)
                .map_or(sink, |&d| is_void_def(env, inputs, d, sink))
        }
        _ => false,
    }
}

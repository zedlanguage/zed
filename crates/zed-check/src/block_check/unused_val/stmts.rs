//! Block-statement handlers (`Stmt::Bind`, `Stmt::Initial`, `Stmt::IndexedDef`)
//! and loop `initial` pre-binding for [`super::UnusedGraph`].

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{
    BindDestructShape, BindTarget, BoundaryItem, Decl, DeclId, DotBindMeta, Expr, ExprId, IndexKey,
    InitTarget, Stmt, StmtId, primed_base_name,
};

use crate::env::TypeEnv;
use crate::infer::CheckInputs;

use super::super::BlockForm;
use super::super::dot_assign::unwrap_annotated;
use super::collect::{CollectCtx, LoopFrame};
use super::decls::{check_unused_expr_stmt, handle_push, handle_stmt_decl, is_statement_only_expr};
use super::{BinderKind, BinderRecord, ROOT_NODE, RecordFieldMeta, is_underscore_name};

/// Pre-binds same-block `Decl::Function` names into the lexical push-target map.
pub(super) fn prebind_block_local_fns(ctx: &mut CollectCtx<'_>, stmts: &[StmtId]) {
    for &sid in stmts {
        let Some(Stmt::Decl(raw_did)) = ctx.inputs.ast.stmt(sid) else {
            continue;
        };
        let mut did = *raw_did;
        while let Some(Decl::Annotated { decl, .. }) = ctx.inputs.ast.decl(did) {
            did = *decl;
        }
        if let Some(Decl::Function { name, .. }) = ctx.inputs.ast.decl(did)
            && let Some(def_id) = ctx.inputs.resolved.decl_def(did)
        {
            ctx.bind_scope_sym(*name, def_id);
        }
    }
}

/// Pre-scans direct `Stmt::Initial` declarations in a loop body so `while`,
/// `until`, and `x' = ...;` written before `initial x` resolve to `x`'s node.
pub(super) fn prebind_loop_initials(
    ctx: &mut CollectCtx<'_>,
    body: ExprId,
    depth: u32,
    frame: &mut LoopFrame,
) {
    let body = unwrap_annotated(ctx.inputs.ast, body);
    let Some(Expr::Block { stmts, .. }) = ctx.inputs.ast.expr(body) else {
        return;
    };
    for &sid in stmts {
        let Some(Stmt::Initial { target, .. }) = ctx.inputs.ast.stmt(sid) else {
            continue;
        };
        let sspan = ctx
            .inputs
            .ast
            .stmt_span(sid)
            .unwrap_or_else(Span::synthetic);
        match target {
            InitTarget::Typed { name, .. } => {
                register_loop_var_slot(ctx, frame, *name, sspan, depth);
            }
            InitTarget::Names(names) => {
                for &name in names {
                    register_loop_var_slot(ctx, frame, name, sspan, depth);
                }
            }
            InitTarget::Indexed { name, .. } => {
                if !frame.vars.contains_key(name) {
                    register_loop_var_slot(ctx, frame, *name, sspan, depth);
                }
            }
            InitTarget::FrameBoundary { .. } => {}
        }
    }
}

fn register_loop_var_slot(
    ctx: &mut CollectCtx<'_>,
    frame: &mut LoopFrame,
    name: SymId,
    sspan: Span,
    depth: u32,
) {
    if let Some(def_id) = ctx.env.binder_def(name, sspan) {
        let node = ctx.graph.set_def_depth(def_id, depth);
        frame.vars.insert(name, (def_id, node));
    }
}

/// Returns `true` iff the block has a bare return expression (`tail`, `return`,
/// non-statement-only `Stmt::Expr`, or `BareExpr`/`MaskedBareExpr` form),
/// which prohibits exposing a local binding via leading `.`.
pub(super) fn block_has_bare_return(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    block_id: ExprId,
    stmts: &[StmtId],
    tail: Option<ExprId>,
) -> bool {
    matches!(
        env.blocks.block_form(block_id),
        Some(BlockForm::BareExpr | BlockForm::MaskedBareExpr)
    ) || tail.is_some_and(|t| !is_statement_only_expr(env, inputs, t))
        || stmts.iter().any(|&sid| match inputs.ast.stmt(sid) {
            Some(Stmt::Return(_)) => true,
            Some(Stmt::Expr(e)) => !is_statement_only_expr(env, inputs, *e),
            Some(Stmt::Decl(did)) => decl_is_bare_expr(env, inputs, *did),
            _ => false,
        })
}

fn decl_is_bare_expr(env: &TypeEnv, inputs: &CheckInputs<'_>, mut did: DeclId) -> bool {
    while let Some(Decl::Annotated { annots, decl }) = inputs.ast.decl(did) {
        if annots
            .iter()
            .any(|a| inputs.interner.resolve(a.name) == Some("log"))
        {
            return false;
        }
        did = *decl;
    }
    matches!(inputs.ast.decl(did), Some(Decl::Expr(e)) if !is_statement_only_expr(env, inputs, *e))
}

/// Processes a single block statement in source order.
pub(super) fn handle_stmt(
    ctx: &mut CollectCtx<'_>,
    sid: StmtId,
    owner: u32,
    depth: u32,
    has_bare: bool,
) {
    let Some(stmt) = ctx.inputs.ast.stmt(sid) else {
        return;
    };
    let sspan = ctx
        .inputs
        .ast
        .stmt_span(sid)
        .unwrap_or_else(Span::synthetic);
    match stmt {
        Stmt::Bind { targets, value, .. } => {
            let meta = ctx.inputs.ast.stmt_dot_meta(sid);
            handle_bind(
                ctx, targets, meta, *value, sspan, sspan, owner, depth, has_bare,
            );
        }
        Stmt::Initial { target, value, .. } => {
            let meta = ctx.inputs.ast.stmt_dot_meta(sid);
            handle_initial(ctx, target, meta, *value, sspan, owner, depth, has_bare);
        }
        Stmt::IndexedDef {
            name,
            keys,
            value,
            boundaries,
        } => {
            let exposed = ctx.inputs.ast.stmt_target_exposed(sid, 0);
            let def_id = ctx.env.binder_def(*name, sspan);
            handle_indexed_def(
                ctx,
                (*name, exposed, def_id),
                (keys, *value, boundaries),
                (sspan, sspan),
                (owner, depth, has_bare),
            );
        }
        Stmt::Push { target, value } => {
            let ack = ctx.inputs.ast.stmt_ack_target(sid);
            handle_push(
                ctx, target, *value, ack, sspan, sspan, owner, depth, has_bare,
            );
        }
        Stmt::Emit { target, value } => {
            if let Some(t) = target {
                handle_push(ctx, t, *value, None, sspan, sspan, owner, depth, has_bare);
            } else {
                ctx.push_expr(*value, ROOT_NODE, depth);
            }
        }
        Stmt::While(cond) | Stmt::Until(cond) => ctx.push_expr(*cond, owner, depth),
        Stmt::Return(exprs) => {
            for &e in exprs.iter().rev() {
                ctx.push_expr(e, owner, depth);
            }
        }
        Stmt::Expr(e) => {
            check_unused_expr_stmt(ctx, *e, sspan);
            ctx.push_expr(*e, owner, depth);
        }
        Stmt::Decl(did) => handle_stmt_decl(ctx, *did, sspan, owner, depth, has_bare),
        Stmt::Break | Stmt::Error => {}
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "shared binding handler avoids duplicating Stmt::Bind and Decl::Bind logic"
)]
pub(super) fn handle_bind(
    ctx: &mut CollectCtx<'_>,
    targets: &[BindTarget],
    meta: Option<&DotBindMeta>,
    value: ExprId,
    stmt_span: Span,
    decl_span: Span,
    owner: u32,
    depth: u32,
    has_bare: bool,
) {
    let rhs_node = ctx.graph.alloc_node(depth);
    let writes_external = ctx.env.effects.expr_writes_external(value);
    if writes_external {
        ctx.graph.add_edge(ROOT_NODE, rhs_node);
    }
    let mut has_warnable = false;
    let mut loop_bind: Option<(SymId, Option<DefId>)> = None;
    for (i, &target) in targets.iter().enumerate() {
        let BindTarget::Name(sym) = target else {
            ctx.graph.add_edge(owner, rhs_node);
            continue;
        };
        if let Some(base_str) = primed_base_name(ctx.inputs.interner, sym)
            && !ctx.loops.is_empty()
        {
            let exposed = meta.is_some_and(|m| m.target_exposed(i));
            handle_primed_bind_target(
                ctx,
                (sym, base_str),
                (targets.len() == 1 && !writes_external, exposed, stmt_span),
                (owner, depth, rhs_node),
            );
            continue;
        }
        let def_id = ctx.env.binder_def(sym, decl_span);
        if targets.len() == 1 {
            loop_bind = Some((sym, def_id));
        }
        if let Some(d) = def_id {
            ctx.bind_scope_sym(sym, d);
        }
        let exposed = meta.is_some_and(|m| m.target_exposed(i));
        if exposed || is_underscore_name(ctx.inputs.interner, sym) {
            ctx.graph.add_edge(owner, rhs_node);
            if let Some(d) = def_id {
                let dnode = ctx.graph.set_def_depth(d, depth);
                ctx.graph.add_edge(owner, dnode);
                ctx.graph.add_edge(dnode, rhs_node);
            }
            continue;
        }
        let Some(d) = def_id else {
            continue;
        };
        let dnode = ctx.graph.set_def_depth(d, depth);
        ctx.graph.add_edge(dnode, rhs_node);
        has_warnable = true;
        ctx.graph.binders.push(BinderRecord {
            def_id: d,
            node: dnode,
            sym,
            stmt_span,
            decl_span,
            total_targets: targets.len(),
            kind: bind_kind_for(meta, i),
            block_has_bare_return: has_bare,
            writes_external,
        });
    }
    if has_warnable {
        ctx.graph.register_scope_owner(rhs_node, depth + 1);
    }
    ctx.push_expr_with_loop_bind(value, rhs_node, depth + 1, loop_bind);
}

fn handle_primed_bind_target(
    ctx: &mut CollectCtx<'_>,
    (sym, base_str): (SymId, &str),
    (single_target, exposed, stmt_span): (bool, bool, Span),
    (owner, depth, rhs_node): (u32, u32, u32),
) {
    let base_info = ctx
        .inputs
        .interner
        .get(base_str)
        .and_then(|bs| ctx.lookup_loop_var_with_span(bs));
    let mut base_node_opt = None;
    let mut loop_span_opt = None;
    if let Some((base_def, base_node, loop_span)) = base_info {
        base_node_opt = Some(base_node);
        loop_span_opt = Some(loop_span);
        ctx.graph.add_edge(base_node, rhs_node);
        if exposed {
            ctx.graph.add_edge(owner, base_node);
            ctx.graph.add_edge(owner, rhs_node);
        }
        ctx.graph
            .record_loop_update(base_def, stmt_span, single_target);
    } else {
        ctx.graph.add_edge(owner, rhs_node);
    }
    for sp in [Some(stmt_span), loop_span_opt].into_iter().flatten() {
        if let Some(pdef) = ctx.env.binder_def(sym, sp) {
            let pnode = ctx.graph.set_def_depth(pdef, depth);
            ctx.graph.add_edge(pnode, rhs_node);
            if let Some(base_node) = base_node_opt {
                ctx.graph.add_edge(pnode, base_node);
            }
            if exposed {
                ctx.graph.add_edge(owner, pnode);
            }
        }
    }
}

fn bind_kind_for(meta: Option<&DotBindMeta>, idx: usize) -> BinderKind {
    match meta.map(|m| &m.destruct) {
        Some(BindDestructShape::Tuple { .. }) => BinderKind::TupleBind { target_idx: idx },
        Some(BindDestructShape::Record { fields, .. }) => {
            fields
                .get(idx)
                .map_or(BinderKind::PlainBind { target_idx: idx }, |rf| {
                    BinderKind::RecordBind {
                        field: RecordFieldMeta {
                            field: rf.field,
                            renamed: rf.renamed,
                            span: rf.span,
                        },
                    }
                })
        }
        _ => BinderKind::PlainBind { target_idx: idx },
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "loop initial statement handler requires target, dot metadata, spans, and traversal context"
)]
fn handle_initial(
    ctx: &mut CollectCtx<'_>,
    target: &InitTarget,
    meta: Option<&DotBindMeta>,
    value: ExprId,
    stmt_span: Span,
    owner: u32,
    depth: u32,
    has_bare: bool,
) {
    let rhs_node = ctx.graph.alloc_node(depth);
    let writes_external = ctx.env.effects.expr_writes_external(value);
    if writes_external {
        ctx.graph.add_edge(ROOT_NODE, rhs_node);
    }
    let mut has_warnable = false;
    match target {
        InitTarget::Typed { name, .. } => {
            has_warnable |= register_initial_binder(
                ctx,
                (*name, 0, 1),
                meta.is_some_and(|m| m.target_exposed(0)),
                (stmt_span, writes_external, has_bare),
                (owner, depth, rhs_node),
            );
        }
        InitTarget::Names(names) => {
            for (i, &name) in names.iter().enumerate() {
                has_warnable |= register_initial_binder(
                    ctx,
                    (name, i, names.len()),
                    meta.is_some_and(|m| m.target_exposed(i)),
                    (stmt_span, writes_external, has_bare),
                    (owner, depth, rhs_node),
                );
            }
        }
        InitTarget::Indexed { name, keys } => {
            ctx.push_index_keys(keys, rhs_node, depth + 1);
            let is_primary = ctx
                .lookup_loop_var(*name)
                .and_then(|(d, _)| ctx.inputs.resolved.def(d))
                .is_some_and(|info| info.span == stmt_span);
            if is_primary {
                has_warnable |= register_initial_binder(
                    ctx,
                    (*name, 0, 1),
                    meta.is_some_and(|m| m.target_exposed(0)),
                    (stmt_span, writes_external, has_bare),
                    (owner, depth, rhs_node),
                );
            } else {
                let target_node = ctx.lookup_loop_var(*name).map_or(owner, |(_, n)| n);
                ctx.graph.add_edge(target_node, rhs_node);
            }
        }
        InitTarget::FrameBoundary { keys, field, .. } => {
            ctx.push_index_keys(keys, rhs_node, depth + 1);
            let target_node = ctx.lookup_loop_var(*field).map_or(owner, |(_, n)| n);
            ctx.graph.add_edge(target_node, rhs_node);
        }
    }
    if has_warnable {
        ctx.graph.register_scope_owner(rhs_node, depth + 1);
    }
    ctx.push_expr(value, rhs_node, depth + 1);
}

fn register_initial_binder(
    ctx: &mut CollectCtx<'_>,
    (name, idx, total): (SymId, usize, usize),
    exposed: bool,
    (stmt_span, writes_external, has_bare): (Span, bool, bool),
    (owner, depth, rhs_node): (u32, u32, u32),
) -> bool {
    let Some(def_id) = ctx.env.binder_def(name, stmt_span) else {
        ctx.graph.add_edge(owner, rhs_node);
        return false;
    };
    ctx.bind_scope_sym(name, def_id);
    let dnode = ctx.graph.set_def_depth(def_id, depth);
    ctx.graph.add_edge(dnode, rhs_node);
    if exposed || is_underscore_name(ctx.inputs.interner, name) {
        ctx.graph.add_edge(owner, dnode);
        return false;
    }
    ctx.graph.binders.push(BinderRecord {
        def_id,
        node: dnode,
        sym: name,
        stmt_span,
        decl_span: stmt_span,
        total_targets: total,
        kind: BinderKind::Initial { target_idx: idx },
        block_has_bare_return: has_bare,
        writes_external,
    });
    true
}

pub(super) fn handle_indexed_def(
    ctx: &mut CollectCtx<'_>,
    (name, exposed, def_id): (SymId, bool, Option<DefId>),
    (keys, value, boundaries): (&[IndexKey], ExprId, &[BoundaryItem]),
    (stmt_span, decl_span): (Span, Span),
    (owner, depth, has_bare): (u32, u32, bool),
) {
    let rhs_node = ctx.graph.alloc_node(depth);
    let writes_external = ctx.env.effects.expr_writes_external(value)
        || keys.iter().any(|k| match k {
            IndexKey::Expr { expr, .. } => ctx.env.effects.expr_writes_external(*expr),
            IndexKey::Bound { iter, .. } => ctx.env.effects.expr_writes_external(*iter),
        })
        || boundaries.iter().any(|b| {
            ctx.env.effects.expr_writes_external(b.value)
                || b.keys.iter().any(|k| match k {
                    IndexKey::Expr { expr, .. } => ctx.env.effects.expr_writes_external(*expr),
                    IndexKey::Bound { iter, .. } => ctx.env.effects.expr_writes_external(*iter),
                })
        });
    if writes_external {
        ctx.graph.add_edge(ROOT_NODE, rhs_node);
    }
    if let Some(d) = def_id {
        ctx.bind_scope_sym(name, d);
        let dnode = ctx.graph.set_def_depth(d, depth);
        ctx.graph.add_edge(dnode, rhs_node);
        if exposed || is_underscore_name(ctx.inputs.interner, name) {
            ctx.graph.add_edge(owner, dnode);
        } else {
            ctx.graph.register_scope_owner(rhs_node, depth + 1);
            ctx.graph.binders.push(BinderRecord {
                def_id: d,
                node: dnode,
                sym: name,
                stmt_span,
                decl_span,
                total_targets: 1,
                kind: BinderKind::IndexedDef,
                block_has_bare_return: has_bare,
                writes_external,
            });
        }
    }
    for b in boundaries.iter().rev() {
        ctx.push_expr(b.value, rhs_node, depth + 1);
        ctx.push_index_keys(&b.keys, rhs_node, depth + 1);
    }
    ctx.push_expr(value, rhs_node, depth + 1);
    ctx.push_index_keys(keys, rhs_node, depth + 1);
}

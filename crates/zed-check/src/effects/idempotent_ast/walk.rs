//! Strictly `O(|AST|)` iterative evaluation-order body walker and memoized
//! read-taint tracker for `idempotentWrite` AST inference (`design/05-09 §2`).

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{
    BindTarget, BoundaryItem, Decl, Expr, ExprId, IndexKey, InitTarget, PushTarget, Stmt, StmtId,
};

use super::{IdempBodyCtx, MethodCallSite, record_call_op, record_method_op, record_push_op};
use crate::effects::direct::is_primed_loop_push;
use crate::effects::idempotent::{EffectOpNode, IdempotentWriteSummary, compose_effect_sequence};
use crate::effects::walk::push_non_block_children;

#[derive(Default)]
pub(super) struct WalkState {
    pub(super) tainted_syms: FastHashSet<SymId>,
    pub(super) tainted_exprs: FastHashSet<ExprId>,
    pub(super) loop_depth: usize,
}

enum WalkItem {
    Enter(ExprId),
    Exit(ExprId),
    BindTaint(StmtId),
    RecordPush {
        port_sym: Option<SymId>,
        value: ExprId,
        span: Span,
    },
    EnterLoop,
    LeaveLoop,
}

pub(super) fn analyze_body_ops(ctx: &IdempBodyCtx<'_>, body: ExprId) -> IdempotentWriteSummary {
    let mut ops: Vec<EffectOpNode> = Vec::new();
    let mut state = WalkState::default();
    let mut stack = vec![WalkItem::Enter(body)];
    let mut kids: Vec<ExprId> = Vec::new();

    while let Some(item) = stack.pop() {
        match item {
            WalkItem::Enter(eid) => enter_expr(ctx, eid, &mut stack, &mut kids),
            WalkItem::Exit(eid) => exit_expr(ctx, eid, &mut state, &mut kids, &mut ops),
            WalkItem::BindTaint(sid) => apply_stmt_bind_taint(ctx, sid, &mut state),
            WalkItem::RecordPush {
                port_sym,
                value,
                span,
            } => record_push_op(ctx, port_sym, value, span, &state, &mut ops),
            WalkItem::EnterLoop => state.loop_depth += 1,
            WalkItem::LeaveLoop => state.loop_depth = state.loop_depth.saturating_sub(1),
        }
    }
    compose_effect_sequence(&ops)
}

fn enter_expr(
    ctx: &IdempBodyCtx<'_>,
    eid: ExprId,
    stack: &mut Vec<WalkItem>,
    kids: &mut Vec<ExprId>,
) {
    stack.push(WalkItem::Exit(eid));
    let Some(expr) = ctx.ast.expr(eid) else {
        return;
    };
    match expr {
        Expr::Lambda { .. } => {}
        Expr::Block { stmts, tail } => {
            if let Some(t) = tail {
                stack.push(WalkItem::Enter(*t));
            }
            for &sid in stmts.iter().rev() {
                push_stmt_walk_items(ctx, sid, stack);
            }
        }
        Expr::Loop { body, .. } => {
            stack.push(WalkItem::LeaveLoop);
            stack.push(WalkItem::Enter(*body));
            stack.push(WalkItem::EnterLoop);
        }
        Expr::For { gens, guard, body } => {
            stack.push(WalkItem::LeaveLoop);
            stack.push(WalkItem::Enter(*body));
            if let Some(g) = guard {
                stack.push(WalkItem::Enter(*g));
            }
            for g in gens.iter().skip(1).rev() {
                stack.push(WalkItem::Enter(g.iter));
            }
            stack.push(WalkItem::EnterLoop);
            if let Some(first) = gens.first() {
                stack.push(WalkItem::Enter(first.iter));
            }
        }
        Expr::Remap(r) => {
            stack.push(WalkItem::LeaveLoop);
            if let Some(red) = r.reducer {
                stack.push(WalkItem::Enter(red));
            }
            stack.push(WalkItem::Enter(r.out_val));
            for k in r.out_keys.iter().rev() {
                stack.push(WalkItem::Enter(k.expr));
            }
            stack.push(WalkItem::EnterLoop);
            stack.push(WalkItem::Enter(r.source));
        }
        _ => {
            kids.clear();
            push_non_block_children(expr, kids);
            for &k in kids.iter().rev() {
                stack.push(WalkItem::Enter(k));
            }
        }
    }
}

fn push_stmt_walk_items(ctx: &IdempBodyCtx<'_>, sid: StmtId, stack: &mut Vec<WalkItem>) {
    match ctx.ast.stmt(sid) {
        Some(Stmt::Bind { value, .. } | Stmt::Initial { value, .. }) => {
            stack.push(WalkItem::BindTaint(sid));
            stack.push(WalkItem::Enter(*value));
        }
        Some(Stmt::While(value) | Stmt::Until(value) | Stmt::Expr(value)) => {
            stack.push(WalkItem::Enter(*value));
        }
        Some(Stmt::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        }) => {
            push_indexed_def_items(keys, *value, boundaries, stack);
        }
        Some(Stmt::Return(vs)) => {
            for &v in vs.iter().rev() {
                stack.push(WalkItem::Enter(v));
            }
        }
        Some(Stmt::Push { target, value }) => {
            push_push_walk_items(ctx, target, *value, stack);
        }
        Some(&Stmt::Decl(mut did)) => {
            while let Some(Decl::Annotated { decl, .. }) = ctx.ast.decl(did) {
                did = *decl;
            }
            match ctx.ast.decl(did) {
                Some(Decl::Bind { value, .. }) => {
                    stack.push(WalkItem::BindTaint(sid));
                    stack.push(WalkItem::Enter(*value));
                }
                Some(Decl::Push { target, value }) => {
                    push_push_walk_items(ctx, target, *value, stack);
                }
                Some(Decl::IndexedDef {
                    keys,
                    value,
                    boundaries,
                    ..
                }) => {
                    push_indexed_def_items(keys, *value, boundaries, stack);
                }
                _ => {
                    let mut sub = Vec::new();
                    crate::effects::walk::push_stmt_body_exprs(ctx.ast, sid, &mut sub);
                    for e in sub.into_iter().rev() {
                        stack.push(WalkItem::Enter(e));
                    }
                }
            }
        }
        _ => {}
    }
}

fn push_index_key_expr(key: IndexKey, stack: &mut Vec<WalkItem>) {
    let eid = match key {
        IndexKey::Bound { iter, .. } => iter,
        IndexKey::Expr { expr, .. } => expr,
    };
    stack.push(WalkItem::Enter(eid));
}

fn push_indexed_def_items(
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
    stack: &mut Vec<WalkItem>,
) {
    stack.push(WalkItem::LeaveLoop);
    stack.push(WalkItem::Enter(value));
    for boundary in boundaries.iter().rev() {
        stack.push(WalkItem::Enter(boundary.value));
        for &key in boundary.keys.iter().rev() {
            push_index_key_expr(key, stack);
        }
    }
    for &key in keys.iter().rev() {
        push_index_key_expr(key, stack);
    }
    stack.push(WalkItem::EnterLoop);
}

fn push_push_walk_items(
    ctx: &IdempBodyCtx<'_>,
    target: &PushTarget,
    value: ExprId,
    stack: &mut Vec<WalkItem>,
) {
    if !is_primed_loop_push(target, ctx.interner) {
        let port_sym = target.port.or_else(|| target.path.last().copied());
        let span = ctx.ast.expr_span(value).unwrap_or_else(Span::synthetic);
        stack.push(WalkItem::RecordPush {
            port_sym,
            value,
            span,
        });
    }
    stack.push(WalkItem::Enter(value));
    for &k in target.keys.iter().rev() {
        stack.push(WalkItem::Enter(k));
    }
}

fn exit_expr(
    ctx: &IdempBodyCtx<'_>,
    eid: ExprId,
    state: &mut WalkState,
    kids: &mut Vec<ExprId>,
    ops: &mut Vec<EffectOpNode>,
) {
    let Some(expr) = ctx.ast.expr(eid) else {
        return;
    };
    let mut tainted = ctx.effects.expr_reads_order_dependent_external(eid);
    if !tainted {
        tainted = match expr {
            Expr::Name(sym) => state.tainted_syms.contains(sym),
            Expr::Block { tail, .. } => tail.is_some_and(|t| state.tainted_exprs.contains(&t)),
            Expr::Lambda { .. } => false,
            _ => {
                kids.clear();
                push_non_block_children(expr, kids);
                kids.iter().any(|k| state.tainted_exprs.contains(k))
            }
        };
    }
    if tainted {
        state.tainted_exprs.insert(eid);
    }
    match expr {
        Expr::Call { callee, args } => record_call_op(ctx, eid, *callee, args, state, ops),
        Expr::MethodCall {
            receiver,
            method,
            args,
        } => record_method_op(
            ctx,
            MethodCallSite {
                call_eid: eid,
                receiver: *receiver,
                method: *method,
                args,
                is_mut: false,
            },
            state,
            ops,
        ),
        Expr::MutMethodCall {
            receiver,
            method,
            args,
        } => record_method_op(
            ctx,
            MethodCallSite {
                call_eid: eid,
                receiver: *receiver,
                method: *method,
                args,
                is_mut: true,
            },
            state,
            ops,
        ),
        _ => {}
    }
}

fn apply_stmt_bind_taint(ctx: &IdempBodyCtx<'_>, sid: StmtId, state: &mut WalkState) {
    match ctx.ast.stmt(sid) {
        Some(Stmt::Bind { targets, value, .. }) if state.tainted_exprs.contains(value) => {
            taint_bind_targets(targets, state);
        }
        Some(Stmt::Initial { target, value, .. }) if state.tainted_exprs.contains(value) => {
            match target {
                InitTarget::Typed { name, .. } => {
                    state.tainted_syms.insert(*name);
                }
                InitTarget::Names(names) => {
                    for &sym in names {
                        state.tainted_syms.insert(sym);
                    }
                }
                _ => {}
            }
        }
        Some(&Stmt::Decl(mut did)) => {
            while let Some(Decl::Annotated { decl, .. }) = ctx.ast.decl(did) {
                did = *decl;
            }
            if let Some(Decl::Bind { targets, value, .. }) = ctx.ast.decl(did)
                && state.tainted_exprs.contains(value)
            {
                taint_bind_targets(targets, state);
            }
        }
        _ => {}
    }
}

fn taint_bind_targets(targets: &[BindTarget], state: &mut WalkState) {
    for target in targets {
        if let BindTarget::Name(sym) = *target {
            state.tainted_syms.insert(sym);
        }
    }
}

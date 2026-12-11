//! Linear `mustConsume(by: [commit, rollback])` static verification over
//! `StoreTxn` handles produced by `store_begin` / threaded through `store_put`
//! and `store_delete` (`R7-03b/persist-store`, `design/03-06 §6.8`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId, Expr, ExprId, Stmt};

use super::StoreOpKind;
use super::linear_ctrl::{
    check_lambda_no_txn_capture, push_simple_children, walk_if_branches, walk_loop_body,
    walk_match_arms,
};
use super::schema_check::{build_defs_by_name, find_def_in_span};
use crate::env::TypedUnit;
use crate::ports::E_UNCONSUMED_RESOURCE;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum TxnState {
    Live(Span),
    Consumed(Span),
}

pub(super) struct LinearCtx<'a> {
    pub(super) typed: &'a TypedUnit,
    pub(super) ast: &'a AstArena,
    pub(super) resolved: &'a ResolvedUnit,
    pub(super) interner: &'a Interner,
    defs_by_name: FastHashMap<SymId, Vec<(Span, DefId)>>,
}

impl LinearCtx<'_> {
    pub(super) fn find_stmt_def(&self, name: SymId, span: Span) -> Option<DefId> {
        find_def_in_span(&self.defs_by_name, name, span)
    }
}

/// Checks linear `StoreTxn` consumption across all top-level functions and bindings.
pub(crate) fn check_unit_store_txn_linearity(
    typed: &mut TypedUnit,
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
) {
    let mut diags = Vec::new();
    let ctx = LinearCtx {
        typed,
        ast,
        resolved,
        interner,
        defs_by_name: build_defs_by_name(resolved),
    };
    for &raw_id in top_decls {
        let mut did = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
            did = *decl;
        }
        match ast.decl(did) {
            Some(Decl::Function { body, .. } | Decl::Method { body, .. }) => {
                let mut state: FastHashMap<DefId, TxnState> = FastHashMap::default();
                let _ = walk_expr(&ctx, *body, &mut state, &mut diags);
                check_leaked_state(&state, &mut diags);
            }
            Some(Decl::Bind { value, .. } | Decl::Expr(value)) => {
                let mut state: FastHashMap<DefId, TxnState> = FastHashMap::default();
                if let Some(sp) = walk_expr(&ctx, *value, &mut state, &mut diags) {
                    diags.push(unconsumed_diag(
                        sp,
                        "linear `StoreTxn` must be explicitly consumed by `store_commit` or `store_rollback`",
                    ));
                }
                check_leaked_state(&state, &mut diags);
            }
            _ => {}
        }
    }
    for d in diags {
        typed.diags.push(d);
    }
}

pub(super) fn walk_expr(
    ctx: &LinearCtx<'_>,
    eid: ExprId,
    state: &mut FastHashMap<DefId, TxnState>,
    diags: &mut Vec<DiagDoc>,
) -> Option<Span> {
    let span = ctx.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
    if let Some(op) = ctx.typed.r7.store_ops.get(&eid) {
        return check_store_op_expr(ctx, op, state, diags);
    }
    let expr = ctx.ast.expr(eid)?;
    match expr {
        Expr::Block { stmts, tail } => walk_block(ctx, stmts, *tail, state, diags),
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(sp) = walk_expr(ctx, *cond, state, diags) {
                diags.push(unconsumed_diag(
                    sp,
                    "unconsumed `StoreTxn` inside `if` condition",
                ));
            }
            walk_if_branches(ctx, *then_branch, *else_branch, span, state, diags)
        }
        Expr::Match { scrutinee, arms } => {
            if let Some(sp) = walk_expr(ctx, *scrutinee, state, diags) {
                diags.push(unconsumed_diag(
                    sp,
                    "unconsumed `StoreTxn` in `match` scrutinee",
                ));
            }
            walk_match_arms(ctx, arms, span, state, diags)
        }
        Expr::Else { expr: inner, arms } => {
            let produced = walk_expr(ctx, *inner, state, diags);
            for arm in arms {
                let mut arm_state = state.clone();
                let _ = walk_expr(ctx, arm.body, &mut arm_state, diags);
            }
            produced
        }
        Expr::Annotated { expr: inner, .. }
        | Expr::WithFacet { base: inner, .. }
        | Expr::Without { base: inner, .. } => walk_expr(ctx, *inner, state, diags),
        other => walk_leaf_or_misc(ctx, eid, other, span, state, diags),
    }
}

fn walk_leaf_or_misc(
    ctx: &LinearCtx<'_>,
    eid: ExprId,
    expr: &Expr,
    span: Span,
    state: &mut FastHashMap<DefId, TxnState>,
    diags: &mut Vec<DiagDoc>,
) -> Option<Span> {
    match expr {
        Expr::Lambda { body, .. } => {
            check_lambda_no_txn_capture(ctx.ast, ctx.resolved, *body, state, diags);
            let mut inner_state = FastHashMap::default();
            let _ = walk_expr(ctx, *body, &mut inner_state, diags);
            check_leaked_state(&inner_state, diags);
            None
        }
        Expr::Loop { body, .. } => walk_loop_body(ctx, *body, state, diags),
        Expr::Name(_) => {
            if let Some(Resolution::Single(d)) = ctx.resolved.expr_resolution(eid)
                && matches!(state.get(d), Some(TxnState::Live(_)))
            {
                state.insert(*d, TxnState::Consumed(span));
                return Some(span);
            }
            None
        }
        _ => {
            let mut subs = Vec::new();
            push_simple_children(ctx.ast, expr, &mut subs);
            for sub in subs {
                if let Some(sp) = walk_expr(ctx, sub, state, diags) {
                    diags.push(unconsumed_diag(
                        sp,
                        "linear `StoreTxn` cannot be packed or discarded without calling `store_commit` or `store_rollback`",
                    ));
                }
            }
            None
        }
    }
}

fn check_store_op_expr(
    ctx: &LinearCtx<'_>,
    op: &super::StoreOpCall,
    state: &mut FastHashMap<DefId, TxnState>,
    diags: &mut Vec<DiagDoc>,
) -> Option<Span> {
    match op.kind {
        StoreOpKind::Begin => {
            for &a in &op.arg_exprs {
                let _ = walk_expr(ctx, a, state, diags);
            }
            Some(op.span)
        }
        StoreOpKind::Put | StoreOpKind::Delete => {
            if let Some(&tx_arg) = op.arg_exprs.first() {
                consume_txn_arg(ctx, tx_arg, op.span, state, diags);
            }
            for &a in op.arg_exprs.iter().skip(1) {
                if let Some(sp) = walk_expr(ctx, a, state, diags) {
                    diags.push(unconsumed_diag(sp, "unconsumed `StoreTxn` passed as value"));
                }
            }
            Some(op.span)
        }
        StoreOpKind::Commit | StoreOpKind::Rollback => {
            if let Some(&tx_arg) = op.arg_exprs.first() {
                consume_txn_arg(ctx, tx_arg, op.span, state, diags);
            }
            None
        }
        StoreOpKind::TxnGet => {
            if let Some(&tx_arg) = op.arg_exprs.first()
                && let Some(Resolution::Single(def_id)) = ctx.resolved.expr_resolution(tx_arg)
                && matches!(state.get(def_id), Some(TxnState::Consumed(_)))
            {
                diags.push(unconsumed_diag(
                    op.span,
                    "`StoreTxn` was already consumed by `store_commit`, `store_rollback`, or threaded update",
                ));
            }
            for &a in op.arg_exprs.iter().skip(1) {
                let _ = walk_expr(ctx, a, state, diags);
            }
            None
        }
        _ => {
            for &a in &op.arg_exprs {
                if let Some(sp) = walk_expr(ctx, a, state, diags) {
                    diags.push(unconsumed_diag(
                        sp,
                        "`StoreTxn` must be consumed by `store_commit` or `store_rollback`",
                    ));
                }
            }
            None
        }
    }
}

fn consume_txn_arg(
    ctx: &LinearCtx<'_>,
    arg_expr: ExprId,
    call_span: Span,
    state: &mut FastHashMap<DefId, TxnState>,
    diags: &mut Vec<DiagDoc>,
) {
    if let Some(Resolution::Single(def_id)) = ctx.resolved.expr_resolution(arg_expr) {
        match state.get(def_id).copied() {
            Some(TxnState::Live(_)) => {
                state.insert(*def_id, TxnState::Consumed(call_span));
                return;
            }
            Some(TxnState::Consumed(_)) => {
                diags.push(unconsumed_diag(
                    call_span,
                    "linear `StoreTxn` consumed more than once (`mustConsume(by: [commit, rollback])`)",
                ));
                return;
            }
            None => {}
        }
    }
    let _ = walk_expr(ctx, arg_expr, state, diags);
}

fn walk_block(
    ctx: &LinearCtx<'_>,
    stmts: &[zed_syntax::ast::StmtId],
    tail: Option<ExprId>,
    state: &mut FastHashMap<DefId, TxnState>,
    diags: &mut Vec<DiagDoc>,
) -> Option<Span> {
    let mut local_defs = Vec::new();
    for &sid in stmts {
        let Some(stmt) = ctx.ast.stmt(sid) else {
            continue;
        };
        let sspan = ctx.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
        match stmt {
            Stmt::Bind { targets, value, .. } => {
                let produced = walk_expr(ctx, *value, state, diags);
                if let Some(sp) = produced {
                    if targets.len() == 1
                        && let BindTarget::Name(sym) = targets[0]
                        && let Some(def_id) = ctx.find_stmt_def(sym, sspan)
                    {
                        state.insert(def_id, TxnState::Live(sp));
                        local_defs.push(def_id);
                    } else {
                        diags.push(unconsumed_diag(
                            sp,
                            "linear `StoreTxn` cannot be discarded; call `store_commit` or `store_rollback`",
                        ));
                    }
                }
            }
            Stmt::Expr(e) => {
                if let Some(sp) = walk_expr(ctx, *e, state, diags) {
                    diags.push(unconsumed_diag(
                        sp,
                        "linear `StoreTxn` statement result is unconsumed; call `store_commit` or `store_rollback`",
                    ));
                }
            }
            Stmt::Return(es) => {
                for &e in es {
                    let _ = walk_expr(ctx, e, state, diags);
                }
            }
            _ => {}
        }
    }
    let tail_res = tail.and_then(|t| walk_expr(ctx, t, state, diags));
    for d in local_defs {
        if let Some(TxnState::Live(sp)) = state.remove(&d) {
            diags.push(unconsumed_diag(
                sp,
                "linear `StoreTxn` leaves scope unconsumed (`mustConsume(by: [commit, rollback])`)",
            ));
        }
    }
    tail_res
}

fn check_leaked_state(state: &FastHashMap<DefId, TxnState>, diags: &mut Vec<DiagDoc>) {
    for st in state.values() {
        if let TxnState::Live(sp) = *st {
            diags.push(unconsumed_diag(
                sp,
                "linear `StoreTxn` leaves scope unconsumed (`mustConsume(by: [commit, rollback])`)",
            ));
        }
    }
}

pub(super) fn unconsumed_diag(span: Span, msg: &str) -> DiagDoc {
    DiagDoc::error(E_UNCONSUMED_RESOURCE, span, msg)
}

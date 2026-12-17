//! Expression and statement worklist scheduling helpers for `zed-check::quant`.

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{
    BindTarget, CallArg, Decl, DeclId, DisplayExpr, Expr, ExprId, FieldUpdate, ForGen, IndexKey,
    InitTarget, RecordField, Stmt, StmtId, StringPart, TypeId as AstTyId,
};

use crate::inexact::DeadBranchOracle;
use crate::infer_step::PunSite;

use super::ast_call::QuantWalkCtx;
use super::ast_walk::{QStep, QWalkState};

pub(super) fn sched_q_expr<D: DeadBranchOracle>(
    ctx: &QuantWalkCtx<'_>,
    dead: &D,
    st: &mut QWalkState,
    eid: ExprId,
) {
    if dead.is_dead(eid) {
        st.vals.push(None);
        return;
    }
    let Some(expr) = ctx.ast.expr(eid) else {
        st.vals.push(None);
        return;
    };
    match expr {
        Expr::Name(sym) => st.vals.push(st.env.get(sym).copied()),
        Expr::This => st.vals.push(ctx.this_carrier),
        Expr::Unary { op, operand } => {
            st.stack.push(QStep::FinishUnary(eid, *op));
            st.stack.push(QStep::Eval(*operand));
        }
        Expr::Binary { op, lhs, rhs } => {
            st.stack.push(QStep::FinishBinary(eid, *op));
            st.stack.push(QStep::Eval(*rhs));
            st.stack.push(QStep::Eval(*lhs));
        }
        Expr::Call { callee, args } => sched_q_call(ctx, st, eid, *callee, args),
        Expr::InfixCall { op, lhs, rhs } => {
            st.stack.push(QStep::FinishInfix(eid, *op));
            st.stack.push(QStep::Eval(*rhs));
            st.stack.push(QStep::Eval(*lhs));
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
        }
        | Expr::MutMethodCall {
            receiver,
            method,
            args,
        } => sched_q_method(st, eid, *receiver, *method, args),
        Expr::Index { receiver, index } => {
            st.stack.push(QStep::FinishIndex);
            st.stack.push(QStep::Eval(*index));
            st.stack.push(QStep::Eval(*receiver));
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => sched_q_if(dead, *cond, *then_branch, *else_branch, &mut st.stack),
        Expr::Match { scrutinee, arms } => sched_q_match(dead, *scrutinee, arms, &mut st.stack),
        Expr::Else { expr: base, arms } => sched_q_else(dead, *base, arms, &mut st.stack),
        Expr::Block { stmts, tail } => {
            let span = ctx.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
            sched_q_block(ctx, st, stmts, *tail, span);
        }
        other => sched_q_expr_composite(dead, st, eid, other),
    }
}

fn sched_q_expr_composite<D: DeadBranchOracle>(
    dead: &D,
    st: &mut QWalkState,
    eid: ExprId,
    expr: &Expr,
) {
    match expr {
        Expr::Array(xs) => {
            st.stack.push(QStep::FinishArray(xs.len()));
            for &x in xs.iter().rev() {
                st.stack.push(QStep::Eval(x));
            }
        }
        Expr::Tuple(xs) => sched_q_discard_list(st, xs),
        Expr::Record(fields) => sched_q_record(st, eid, fields),
        Expr::Display(disp) => sched_q_display(st, disp),
        Expr::With { base, updates } => sched_q_with(st, *base, updates),
        Expr::Field { receiver: e, .. }
        | Expr::SafeField { receiver: e, .. }
        | Expr::ReadFacet { receiver: e, .. }
        | Expr::Is { expr: e, .. } => {
            st.stack.push(QStep::FinishDiscard(1));
            st.stack.push(QStep::Eval(*e));
        }
        Expr::Range { start, end, .. } => {
            let n = 1 + usize::from(end.is_some());
            st.stack.push(QStep::FinishDiscard(n));
            if let Some(e) = end {
                st.stack.push(QStep::Eval(*e));
            }
            st.stack.push(QStep::Eval(*start));
        }
        Expr::ParBool { operands, .. } => {
            let live: Vec<ExprId> = operands
                .iter()
                .copied()
                .filter(|e| !dead.is_dead(*e))
                .collect();
            sched_q_discard_list(st, &live);
        }
        Expr::StringInterp { parts, .. } => {
            let holes: Vec<ExprId> = parts
                .iter()
                .filter_map(|p| match p {
                    StringPart::Hole(h) => Some(*h),
                    StringPart::Literal(_) => None,
                })
                .collect();
            sched_q_discard_list(st, &holes);
        }
        Expr::For { gens, guard, body } => sched_q_for(st, gens, *guard, *body),
        Expr::Loop { step_var, body } => sched_q_loop(st, *step_var, *body),
        Expr::Lambda { params, body } => {
            st.stack.push(QStep::FinishLambda(st.undo.len()));
            st.stack.push(QStep::Eval(*body));
            st.stack.push(QStep::EnterLambda(params.clone()));
        }
        Expr::Annotated { expr: inner, .. } | Expr::WithFacet { base: inner, .. } => {
            st.stack.push(QStep::Eval(*inner));
        }
        _ => st.vals.push(None),
    }
}

fn push_q_call_args(st: &mut QWalkState, eid: ExprId, args: &[CallArg]) {
    for (idx, a) in args.iter().enumerate().rev() {
        match a.value {
            Some(aid) => st.stack.push(QStep::Eval(aid)),
            None => st.stack.push(QStep::EvalPun {
                sym: a.label,
                site: PunSite::CallArg(eid, u32::try_from(idx).unwrap_or(u32::MAX)),
            }),
        }
    }
}

fn sched_q_call(
    ctx: &QuantWalkCtx<'_>,
    st: &mut QWalkState,
    eid: ExprId,
    callee: ExprId,
    args: &[CallArg],
) {
    let labels: Vec<Option<SymId>> = args.iter().map(|a| a.label).collect();
    st.stack.push(QStep::FinishCall {
        eid,
        callee,
        labels,
    });
    push_q_call_args(st, eid, args);
    if !matches!(ctx.ast.expr(callee), Some(Expr::Name(_) | Expr::Atom(_))) {
        st.stack.push(QStep::Discard);
        st.stack.push(QStep::Eval(callee));
    }
}

fn sched_q_method(
    st: &mut QWalkState,
    eid: ExprId,
    receiver: ExprId,
    method: SymId,
    args: &[CallArg],
) {
    let labels: Vec<Option<SymId>> = args.iter().map(|a| a.label).collect();
    st.stack.push(QStep::FinishMethod {
        eid,
        method,
        labels,
    });
    push_q_call_args(st, eid, args);
    st.stack.push(QStep::Eval(receiver));
}

fn sched_q_discard_list(st: &mut QWalkState, xs: &[ExprId]) {
    st.stack.push(QStep::FinishDiscard(xs.len()));
    for &x in xs.iter().rev() {
        st.stack.push(QStep::Eval(x));
    }
}

fn sched_q_record(st: &mut QWalkState, eid: ExprId, fields: &[RecordField]) {
    st.stack.push(QStep::FinishDiscard(fields.len()));
    for (idx, f) in fields.iter().enumerate().rev() {
        match f.value {
            Some(v) => st.stack.push(QStep::Eval(v)),
            None => st.stack.push(QStep::EvalPun {
                sym: Some(f.name),
                site: PunSite::RecordField(eid, u32::try_from(idx).unwrap_or(u32::MAX)),
            }),
        }
    }
}

fn sched_q_display(st: &mut QWalkState, disp: &DisplayExpr) {
    match disp {
        DisplayExpr::Empty => st.vals.push(None),
        DisplayExpr::Set(xs) => sched_q_discard_list(st, xs),
        DisplayExpr::Map(pairs) | DisplayExpr::BiMap(pairs) => {
            st.stack.push(QStep::FinishDiscard(pairs.len() * 2));
            for &(k, v) in pairs.iter().rev() {
                st.stack.push(QStep::Eval(v));
                st.stack.push(QStep::Eval(k));
            }
        }
    }
}

fn sched_q_with(st: &mut QWalkState, base: ExprId, updates: &[FieldUpdate]) {
    st.stack.push(QStep::FinishWith(updates.len()));
    for u in updates.iter().rev() {
        st.stack.push(QStep::Eval(u.value));
    }
    st.stack.push(QStep::Eval(base));
}

fn sched_q_if<D: DeadBranchOracle>(
    dead: &D,
    cond: ExprId,
    then_branch: ExprId,
    else_branch: Option<ExprId>,
    stack: &mut Vec<QStep>,
) {
    let mut live = Vec::with_capacity(2);
    if !dead.is_dead(then_branch) {
        live.push(then_branch);
    }
    if let Some(eb) = else_branch
        && !dead.is_dead(eb)
    {
        live.push(eb);
    }
    stack.push(QStep::FinishJoin(live.len()));
    for br in live.into_iter().rev() {
        stack.push(QStep::Eval(br));
    }
    stack.push(QStep::Discard);
    stack.push(QStep::Eval(cond));
}

fn sched_q_match<D: DeadBranchOracle>(
    dead: &D,
    scrutinee: ExprId,
    arms: &[zed_syntax::ast::MatchArm],
    stack: &mut Vec<QStep>,
) {
    let live: Vec<(Option<ExprId>, ExprId)> = arms
        .iter()
        .filter(|a| !dead.is_dead(a.body))
        .map(|a| (a.guard.filter(|g| !dead.is_dead(*g)), a.body))
        .collect();
    stack.push(QStep::FinishJoin(live.len()));
    for (guard, body) in live.into_iter().rev() {
        stack.push(QStep::Eval(body));
        if let Some(g) = guard {
            stack.push(QStep::Discard);
            stack.push(QStep::Eval(g));
        }
    }
    stack.push(QStep::Discard);
    stack.push(QStep::Eval(scrutinee));
}

fn sched_q_else<D: DeadBranchOracle>(
    dead: &D,
    base: ExprId,
    arms: &[zed_syntax::ast::ElseArm],
    stack: &mut Vec<QStep>,
) {
    let mut live = vec![base];
    live.extend(
        arms.iter()
            .filter(|a| !dead.is_dead(a.body))
            .map(|a| a.body),
    );
    stack.push(QStep::FinishJoin(live.len()));
    for b in live.into_iter().rev() {
        stack.push(QStep::Eval(b));
    }
}

fn sched_q_for(st: &mut QWalkState, gens: &[ForGen], guard: Option<ExprId>, body: ExprId) {
    st.stack.push(QStep::ExitScope(st.undo.len()));
    st.stack.push(QStep::Eval(body));
    if let Some(g) = guard {
        st.stack.push(QStep::Discard);
        st.stack.push(QStep::Eval(g));
    }
    for gen_clause in gens.iter().rev() {
        let syms: Vec<SymId> = gen_clause
            .binders
            .iter()
            .filter_map(|b| match b {
                BindTarget::Name(s) => Some(*s),
                BindTarget::Wild => None,
            })
            .collect();
        st.stack.push(QStep::BindIter(syms));
        st.stack.push(QStep::Eval(gen_clause.iter));
    }
}

fn sched_q_loop(st: &mut QWalkState, step_var: Option<SymId>, body: ExprId) {
    st.stack.push(QStep::ExitScope(st.undo.len()));
    st.stack.push(QStep::Eval(body));
    if let Some(sv) = step_var {
        st.stack.push(QStep::ShadowNames(vec![sv]));
        st.stack.push(QStep::PushNone);
    }
}

fn sched_q_block(
    ctx: &QuantWalkCtx<'_>,
    st: &mut QWalkState,
    stmts: &[StmtId],
    tail: Option<ExprId>,
    fallback_span: Span,
) {
    st.stack.push(QStep::ExitScope(st.undo.len()));
    match tail {
        Some(t) => st.stack.push(QStep::Eval(t)),
        None => st.stack.push(QStep::PushNone),
    }
    for &sid in stmts.iter().rev() {
        let s_span = ctx.ast.stmt_span(sid).unwrap_or(fallback_span);
        match ctx.ast.stmt(sid) {
            Some(Stmt::Bind {
                targets, ty, value, ..
            }) => {
                sched_q_bind(st, targets, *ty, *value, s_span);
            }
            Some(Stmt::Decl(raw_did)) => {
                sched_q_decl_stmt(ctx, st, *raw_did, s_span);
            }
            Some(Stmt::Return(exprs)) => {
                st.stack.push(QStep::FinishReturn(exprs.len(), s_span));
                for &e in exprs.iter().rev() {
                    st.stack.push(QStep::Eval(e));
                }
            }
            Some(Stmt::Expr(e) | Stmt::While(e) | Stmt::Until(e)) => {
                st.stack.push(QStep::Discard);
                st.stack.push(QStep::Eval(*e));
            }
            Some(Stmt::Push { target, value }) => {
                st.stack.push(QStep::Discard);
                st.stack.push(QStep::Eval(*value));
                for &k in target.keys.iter().rev() {
                    st.stack.push(QStep::Discard);
                    st.stack.push(QStep::Eval(k));
                }
            }
            Some(stmt) => sched_q_loop_stmt(st, stmt, s_span),
            None => {}
        }
    }
}

fn sched_q_loop_stmt(st: &mut QWalkState, stmt: &Stmt, s_span: Span) {
    match stmt {
        Stmt::Initial { target, value, .. } => match target {
            InitTarget::Typed { name, ty } => {
                st.stack.push(QStep::BindLocal {
                    sym: *name,
                    decl_ty: Some(*ty),
                    value_eid: *value,
                    span: s_span,
                });
                st.stack.push(QStep::Eval(*value));
            }
            InitTarget::Names(syms) => {
                st.stack.push(QStep::ShadowNames(syms.clone()));
                st.stack.push(QStep::Eval(*value));
            }
            InitTarget::FrameBoundary { keys, .. } | InitTarget::Indexed { keys, .. } => {
                st.stack.push(QStep::Discard);
                st.stack.push(QStep::Eval(*value));
                push_q_index_keys(st, keys);
            }
        },
        Stmt::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        } => {
            st.stack.push(QStep::Discard);
            st.stack.push(QStep::Eval(*value));
            push_q_index_keys(st, keys);
            for b in boundaries.iter().rev() {
                st.stack.push(QStep::Discard);
                st.stack.push(QStep::Eval(b.value));
                push_q_index_keys(st, &b.keys);
            }
        }
        _ => {}
    }
}

fn sched_q_bind(
    st: &mut QWalkState,
    targets: &[BindTarget],
    decl_ty: Option<AstTyId>,
    value: ExprId,
    span: Span,
) {
    if let [BindTarget::Name(sym)] = targets {
        st.stack.push(QStep::BindLocal {
            sym: *sym,
            decl_ty,
            value_eid: value,
            span,
        });
    } else {
        let syms: Vec<SymId> = targets
            .iter()
            .filter_map(|t| match t {
                BindTarget::Name(s) => Some(*s),
                BindTarget::Wild => None,
            })
            .collect();
        st.stack.push(QStep::ShadowNames(syms));
    }
    st.stack.push(QStep::Eval(value));
}

fn sched_q_decl_stmt(ctx: &QuantWalkCtx<'_>, st: &mut QWalkState, raw_did: DeclId, fallback: Span) {
    let mut did = raw_did;
    while let Some(Decl::Annotated { decl, .. }) = ctx.ast.decl(did) {
        did = *decl;
    }
    let s_span = ctx.ast.decl_span(did).unwrap_or(fallback);
    match ctx.ast.decl(did) {
        Some(Decl::Bind {
            targets, ty, value, ..
        }) => sched_q_bind(st, targets, *ty, *value, s_span),
        Some(Decl::Function { .. } | Decl::Method { .. }) => {
            st.stack.push(QStep::Decl(raw_did));
        }
        Some(Decl::Push { target, value }) => {
            st.stack.push(QStep::Discard);
            st.stack.push(QStep::Eval(*value));
            for &k in target.keys.iter().rev() {
                st.stack.push(QStep::Discard);
                st.stack.push(QStep::Eval(k));
            }
        }
        Some(Decl::Expr(e)) => {
            st.stack.push(QStep::Discard);
            st.stack.push(QStep::Eval(*e));
        }
        Some(Decl::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        }) => {
            st.stack.push(QStep::Discard);
            st.stack.push(QStep::Eval(*value));
            push_q_index_keys(st, keys);
            for b in boundaries.iter().rev() {
                st.stack.push(QStep::Discard);
                st.stack.push(QStep::Eval(b.value));
                push_q_index_keys(st, &b.keys);
            }
        }
        _ => {}
    }
}

fn push_q_index_keys(st: &mut QWalkState, keys: &[IndexKey]) {
    for k in keys.iter().rev() {
        let e = match k {
            IndexKey::Bound { iter, .. } => *iter,
            IndexKey::Expr { expr, .. } => *expr,
        };
        st.stack.push(QStep::Discard);
        st.stack.push(QStep::Eval(e));
    }
}

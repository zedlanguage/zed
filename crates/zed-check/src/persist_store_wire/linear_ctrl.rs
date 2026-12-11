//! Control-flow (`if`, `match`, `loop`, `lambda`) linear `StoreTxn` branch join
//! and capture-rejection helpers for [`super::linear`].

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::FastHashMap;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BindTarget, Expr, ExprId, InitTarget, MatchArm, Stmt};

use super::linear::{LinearCtx, TxnState, unconsumed_diag, walk_expr};

pub(super) fn walk_if_branches(
    ctx: &LinearCtx<'_>,
    then_br: ExprId,
    else_br: Option<ExprId>,
    span: Span,
    state: &mut FastHashMap<DefId, TxnState>,
    diags: &mut Vec<DiagDoc>,
) -> Option<Span> {
    let mut then_state = state.clone();
    let then_prod = walk_expr(ctx, then_br, &mut then_state, diags);
    let mut else_state = state.clone();
    let else_prod = else_br.and_then(|eb| walk_expr(ctx, eb, &mut else_state, diags));
    for (&def_id, &orig) in state.iter() {
        if matches!(orig, TxnState::Live(_)) {
            let t_cons = matches!(then_state.get(&def_id), Some(TxnState::Consumed(_)));
            let e_cons = matches!(else_state.get(&def_id), Some(TxnState::Consumed(_)));
            if t_cons != e_cons {
                diags.push(unconsumed_diag(
                    span,
                    "branches disagree on consuming linear `StoreTxn` (`mustConsume(by: [commit, rollback])`)",
                ));
            }
        }
    }
    for (def_id, st) in then_state {
        if matches!(st, TxnState::Consumed(_)) {
            state.insert(def_id, st);
        }
    }
    then_prod.or(else_prod)
}

pub(super) fn walk_match_arms(
    ctx: &LinearCtx<'_>,
    arms: &[MatchArm],
    span: Span,
    state: &mut FastHashMap<DefId, TxnState>,
    diags: &mut Vec<DiagDoc>,
) -> Option<Span> {
    if arms.is_empty() {
        return None;
    }
    let mut arm_states = Vec::with_capacity(arms.len());
    let mut produced = None;
    for arm in arms {
        let mut st = state.clone();
        if let Some(sp) = walk_expr(ctx, arm.body, &mut st, diags) {
            produced = Some(sp);
        }
        arm_states.push(st);
    }
    for (&def_id, &orig) in state.iter() {
        if matches!(orig, TxnState::Live(_)) {
            let first = matches!(arm_states[0].get(&def_id), Some(TxnState::Consumed(_)));
            if arm_states
                .iter()
                .skip(1)
                .any(|s| matches!(s.get(&def_id), Some(TxnState::Consumed(_))) != first)
            {
                diags.push(unconsumed_diag(
                    span,
                    "match arms disagree on consuming linear `StoreTxn` (`mustConsume(by: [commit, rollback])`)",
                ));
            }
        }
    }
    for (def_id, st) in &arm_states[0] {
        if matches!(st, TxnState::Consumed(_)) {
            state.insert(*def_id, *st);
        }
    }
    produced
}

pub(super) fn walk_loop_body(
    ctx: &LinearCtx<'_>,
    body: ExprId,
    state: &mut FastHashMap<DefId, TxnState>,
    diags: &mut Vec<DiagDoc>,
) -> Option<Span> {
    let Some(Expr::Block { stmts, tail }) = ctx.ast.expr(body) else {
        return None;
    };
    let mut loop_state = state.clone();
    let mut init_txns = Vec::new();
    for &sid in stmts {
        step_loop_stmt(ctx, sid, &mut loop_state, &mut init_txns, diags);
    }
    let _ = tail.and_then(|t| walk_expr(ctx, t, &mut loop_state, diags));
    for (def_id, st) in &loop_state {
        if !state.contains_key(def_id)
            && !init_txns.contains(def_id)
            && let TxnState::Live(sp) = *st
        {
            diags.push(unconsumed_diag(
                sp,
                "linear `StoreTxn` leaked inside loop (`mustConsume(by: [commit, rollback])`)",
            ));
        }
    }
    None
}

fn step_loop_stmt(
    ctx: &LinearCtx<'_>,
    sid: zed_syntax::ast::StmtId,
    loop_state: &mut FastHashMap<DefId, TxnState>,
    init_txns: &mut Vec<DefId>,
    diags: &mut Vec<DiagDoc>,
) {
    match ctx.ast.stmt(sid) {
        Some(Stmt::Initial { target, value, .. }) => {
            let sp = ctx.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
            if let Some(tsp) = walk_expr(ctx, *value, loop_state, diags) {
                let single_sym = match target {
                    InitTarget::Typed { name, .. } => Some(*name),
                    InitTarget::Names(ns) if ns.len() == 1 => ns.first().copied(),
                    _ => None,
                };
                if let Some(sym) = single_sym
                    && let Some(def_id) = ctx.find_stmt_def(sym, sp)
                {
                    loop_state.insert(def_id, TxnState::Live(tsp));
                    init_txns.push(def_id);
                }
            }
        }
        Some(Stmt::Bind { targets, value, .. }) => {
            let produced = walk_expr(ctx, *value, loop_state, diags);
            let is_primed = targets.first().is_some_and(|t| match *t {
                BindTarget::Name(sym) => {
                    ctx.interner.resolve(sym).is_some_and(|s| s.ends_with('\''))
                }
                BindTarget::Wild => false,
            });
            if let Some(sp) = produced
                && !is_primed
            {
                let sspan = ctx.ast.stmt_span(sid).unwrap_or(sp);
                if targets.len() == 1
                    && let BindTarget::Name(sym) = targets[0]
                    && let Some(def_id) = ctx.find_stmt_def(sym, sspan)
                {
                    loop_state.insert(def_id, TxnState::Live(sp));
                } else {
                    diags.push(unconsumed_diag(
                        sp,
                        "linear `StoreTxn` leaked inside loop iteration",
                    ));
                }
            }
        }
        Some(Stmt::Expr(e) | Stmt::While(e) | Stmt::Until(e)) => {
            if let Some(sp) = walk_expr(ctx, *e, loop_state, diags) {
                diags.push(unconsumed_diag(
                    sp,
                    "linear `StoreTxn` leaked inside loop iteration",
                ));
            }
        }
        _ => {}
    }
}

pub(super) fn check_lambda_no_txn_capture(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    body: ExprId,
    outer_state: &FastHashMap<DefId, TxnState>,
    diags: &mut Vec<DiagDoc>,
) {
    if outer_state.is_empty() {
        return;
    }
    let mut stack = vec![body];
    while let Some(eid) = stack.pop() {
        if let Some(Resolution::Single(def_id)) = resolved.expr_resolution(eid)
            && matches!(outer_state.get(def_id), Some(TxnState::Live(_)))
        {
            let sp = ast.expr_span(eid).unwrap_or_else(Span::synthetic);
            diags.push(unconsumed_diag(
                sp,
                "linear `StoreTxn` cannot be captured by a closure (`mustConsume(by: [commit, rollback])`)",
            ));
        }
        if let Some(expr) = ast.expr(eid) {
            push_simple_children(ast, expr, &mut stack);
        }
    }
}

pub(super) fn push_simple_children(ast: &AstArena, expr: &Expr, out: &mut Vec<ExprId>) {
    match expr {
        Expr::Unary { operand, .. } => out.push(*operand),
        Expr::Binary { lhs, rhs, .. } | Expr::InfixCall { lhs, rhs, .. } => {
            out.push(*lhs);
            out.push(*rhs);
        }
        Expr::Tuple(xs) | Expr::Array(xs) | Expr::ParBool { operands: xs, .. } => {
            out.extend(xs.iter().copied());
        }
        Expr::Call { callee, args } => {
            out.push(*callee);
            out.extend(args.iter().filter_map(|a| a.value));
        }
        Expr::MethodCall { receiver, args, .. } => {
            out.push(*receiver);
            out.extend(args.iter().filter_map(|a| a.value));
        }
        Expr::Field { receiver, .. } | Expr::SafeField { receiver, .. } => out.push(*receiver),
        Expr::Index { receiver, index } => {
            out.push(*receiver);
            out.push(*index);
        }
        Expr::Record(fs) => out.extend(fs.iter().filter_map(|f| f.value)),
        Expr::Match { scrutinee, arms } => {
            out.push(*scrutinee);
            out.extend(arms.iter().map(|a| a.body));
        }
        Expr::Block { stmts, tail } => {
            for &sid in stmts {
                if let Some(Stmt::Bind { value, .. } | Stmt::Expr(value)) = ast.stmt(sid) {
                    out.push(*value);
                }
            }
            if let Some(t) = tail {
                out.push(*t);
            }
        }
        _ => {}
    }
}

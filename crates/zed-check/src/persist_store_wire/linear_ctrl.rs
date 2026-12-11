//! Iterative control-flow (`if`, `match`, `else`, `loop`, `lambda`) linear
//! `StoreTxn` branch join and capture-rejection helpers for [`super::linear`].

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_intern::SymId;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BindTarget, DisplayExpr, Expr, ExprId, InitTarget, Stmt};

use super::StoreOpKind;
use super::linear::{LinearCtx, TxnState, TxnStateMap, Walker, unconsumed_diag};

pub(super) enum LinStep {
    Eval(ExprId),
    PushVal(Option<Span>),
    DiscardOrDiag(&'static str),
    DiscardSilent,
    BindBlock {
        sym: Option<SymId>,
        sspan: Span,
        single_name: bool,
    },
    BindLoopInit {
        sym: Option<SymId>,
        sspan: Span,
    },
    BindLoopStmt {
        sym: Option<SymId>,
        sspan: Span,
        single_name: bool,
        is_primed: bool,
    },
    CloseBlock,
    IfAfterCond {
        then_br: ExprId,
        else_br: Option<ExprId>,
        span: Span,
    },
    IfAfterThen,
    IfFinish,
    MatchAfterScrutinee {
        arms: Vec<ExprId>,
        span: Span,
    },
    MatchAfterArm,
    ElseAfterInner {
        arms: Vec<ExprId>,
    },
    ElseAfterArm,
    LambdaFinish,
    LoopFinish,
}

pub(super) struct BranchFrame {
    pub(super) orig: TxnStateMap,
    pub(super) then_state: Option<TxnStateMap>,
    pub(super) then_prod: Option<Span>,
    pub(super) else_br: Option<ExprId>,
    pub(super) span: Span,
}

pub(super) struct MatchFrame {
    pub(super) orig: TxnStateMap,
    pub(super) arm_states: Vec<TxnStateMap>,
    pub(super) produced: Option<Span>,
    pub(super) remaining: Vec<ExprId>,
    pub(super) span: Span,
}

pub(super) struct ElseFrame {
    pub(super) saved: TxnStateMap,
    pub(super) produced: Option<Span>,
    pub(super) remaining: Vec<ExprId>,
}

pub(super) struct LoopFrame {
    pub(super) outer: TxnStateMap,
    pub(super) init_txns: Vec<DefId>,
}

pub(super) fn schedule_store_op(ctx: &LinearCtx<'_>, w: &mut Walker, op: &super::StoreOpCall) {
    match op.kind {
        StoreOpKind::Begin => {
            w.work.push(LinStep::PushVal(Some(op.span)));
            for &a in op.arg_exprs.iter().rev() {
                w.work.push(LinStep::DiscardSilent);
                w.work.push(LinStep::Eval(a));
            }
        }
        StoreOpKind::Put | StoreOpKind::Delete => {
            w.work.push(LinStep::PushVal(Some(op.span)));
            for &a in op.arg_exprs.iter().skip(1).rev() {
                w.work.push(LinStep::DiscardOrDiag(
                    "unconsumed `StoreTxn` passed as value",
                ));
                w.work.push(LinStep::Eval(a));
            }
            if let Some(&tx_arg) = op.arg_exprs.first() {
                consume_txn_arg(ctx, w, tx_arg, op.span);
            }
        }
        StoreOpKind::Commit | StoreOpKind::Rollback => {
            w.work.push(LinStep::PushVal(None));
            if let Some(&tx_arg) = op.arg_exprs.first() {
                consume_txn_arg(ctx, w, tx_arg, op.span);
            }
        }
        StoreOpKind::TxnGet => {
            if let Some(&tx_arg) = op.arg_exprs.first()
                && let Some(Resolution::Single(def_id)) = ctx.resolved.expr_resolution(tx_arg)
                && matches!(w.state.get(def_id), Some(TxnState::Consumed(_)))
            {
                w.diags.push(unconsumed_diag(
                    op.span,
                    "`StoreTxn` was already consumed by `store_commit`, `store_rollback`, or threaded update",
                ));
            }
            w.work.push(LinStep::PushVal(None));
            for &a in op.arg_exprs.iter().skip(1).rev() {
                w.work.push(LinStep::DiscardSilent);
                w.work.push(LinStep::Eval(a));
            }
        }
        _ => {
            w.work.push(LinStep::PushVal(None));
            for &a in op.arg_exprs.iter().rev() {
                w.work.push(LinStep::DiscardOrDiag(
                    "`StoreTxn` must be consumed by `store_commit` or `store_rollback`",
                ));
                w.work.push(LinStep::Eval(a));
            }
        }
    }
}

fn consume_txn_arg(ctx: &LinearCtx<'_>, w: &mut Walker, arg_expr: ExprId, call_span: Span) {
    if let Some(Resolution::Single(def_id)) = ctx.resolved.expr_resolution(arg_expr) {
        match w.state.get(def_id).copied() {
            Some(TxnState::Live(_)) => {
                w.state.insert(*def_id, TxnState::Consumed(call_span));
                return;
            }
            Some(TxnState::Consumed(_)) => {
                w.diags.push(unconsumed_diag(
                    call_span,
                    "linear `StoreTxn` consumed more than once (`mustConsume(by: [commit, rollback])`)",
                ));
                return;
            }
            None => {}
        }
    }
    w.work.push(LinStep::DiscardSilent);
    w.work.push(LinStep::Eval(arg_expr));
}

pub(super) fn schedule_loop(ctx: &LinearCtx<'_>, w: &mut Walker, body: ExprId) {
    let Some(Expr::Block { stmts, tail }) = ctx.ast.expr(body) else {
        w.vals.push(None);
        return;
    };
    let outer = w.state.clone();
    w.loop_frames.push(LoopFrame {
        outer,
        init_txns: Vec::new(),
    });
    w.work.push(LinStep::LoopFinish);
    if let Some(t) = tail {
        w.work.push(LinStep::DiscardSilent);
        w.work.push(LinStep::Eval(*t));
    }
    for &sid in stmts.iter().rev() {
        let sspan = ctx.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
        match ctx.ast.stmt(sid) {
            Some(Stmt::Initial { target, value, .. }) => {
                let sym = match target {
                    InitTarget::Typed { name, .. } => Some(*name),
                    InitTarget::Names(ns) if ns.len() == 1 => ns.first().copied(),
                    _ => None,
                };
                w.work.push(LinStep::BindLoopInit { sym, sspan });
                w.work.push(LinStep::Eval(*value));
            }
            Some(Stmt::Bind { targets, value, .. }) => {
                let sym = match targets.first() {
                    Some(BindTarget::Name(s)) => Some(*s),
                    _ => None,
                };
                let is_primed = sym
                    .and_then(|s| ctx.interner.resolve(s))
                    .is_some_and(|s| s.ends_with('\''));
                w.work.push(LinStep::BindLoopStmt {
                    sym,
                    sspan,
                    single_name: targets.len() == 1 && sym.is_some(),
                    is_primed,
                });
                w.work.push(LinStep::Eval(*value));
            }
            Some(Stmt::Expr(e) | Stmt::While(e) | Stmt::Until(e)) => {
                w.work.push(LinStep::DiscardOrDiag(
                    "linear `StoreTxn` leaked inside loop iteration",
                ));
                w.work.push(LinStep::Eval(*e));
            }
            _ => {}
        }
    }
}

pub(super) fn finish_if_branches(w: &mut Walker) {
    if let Some(frame) = w.branch_frames.pop() {
        let else_prod = w.vals.pop().flatten();
        let else_state = std::mem::replace(&mut w.state, frame.orig);
        let then_state = frame.then_state.unwrap_or_default();
        for (&def_id, &orig) in &w.state {
            if matches!(orig, TxnState::Live(_)) {
                let t_cons = matches!(then_state.get(&def_id), Some(TxnState::Consumed(_)));
                let e_cons = matches!(else_state.get(&def_id), Some(TxnState::Consumed(_)));
                if t_cons != e_cons {
                    w.diags.push(unconsumed_diag(
                        frame.span,
                        "branches disagree on consuming linear `StoreTxn` (`mustConsume(by: [commit, rollback])`)",
                    ));
                }
            }
        }
        for (def_id, st) in then_state {
            if matches!(st, TxnState::Consumed(_)) {
                w.state.insert(def_id, st);
            }
        }
        w.vals.push(frame.then_prod.or(else_prod));
    }
}

pub(super) fn finish_match_arm(w: &mut Walker) {
    if let Some(frame) = w.match_frames.last_mut() {
        if let Some(sp) = w.vals.pop().flatten() {
            frame.produced = Some(sp);
        }
        let finished = std::mem::replace(&mut w.state, frame.orig.clone());
        frame.arm_states.push(finished);
        if let Some(next) = frame.remaining.pop() {
            w.work.push(LinStep::MatchAfterArm);
            w.work.push(LinStep::Eval(next));
            return;
        }
    }
    if let Some(frame) = w.match_frames.pop() {
        w.state = frame.orig;
        for (&def_id, &orig) in &w.state {
            if matches!(orig, TxnState::Live(_)) {
                let first = matches!(
                    frame.arm_states[0].get(&def_id),
                    Some(TxnState::Consumed(_))
                );
                if frame
                    .arm_states
                    .iter()
                    .skip(1)
                    .any(|s| matches!(s.get(&def_id), Some(TxnState::Consumed(_))) != first)
                {
                    w.diags.push(unconsumed_diag(
                        frame.span,
                        "match arms disagree on consuming linear `StoreTxn` (`mustConsume(by: [commit, rollback])`)",
                    ));
                }
            }
        }
        for (def_id, st) in &frame.arm_states[0] {
            if matches!(st, TxnState::Consumed(_)) {
                w.state.insert(*def_id, *st);
            }
        }
        w.vals.push(frame.produced);
    }
}

pub(super) fn finish_else_expr(w: &mut Walker) {
    let _ = w.vals.pop();
    if let Some(frame) = w.else_frames.last_mut() {
        w.state = frame.saved.clone();
        if let Some(next) = frame.remaining.pop() {
            w.work.push(LinStep::ElseAfterArm);
            w.work.push(LinStep::Eval(next));
            return;
        }
    }
    if let Some(frame) = w.else_frames.pop() {
        w.state = frame.saved;
        w.vals.push(frame.produced);
    }
}

pub(super) fn finish_loop_body(w: &mut Walker) {
    if let Some(frame) = w.loop_frames.pop() {
        let loop_state = std::mem::replace(&mut w.state, frame.outer);
        for (def_id, st) in &loop_state {
            if !w.state.contains_key(def_id)
                && !frame.init_txns.contains(def_id)
                && let TxnState::Live(sp) = *st
            {
                w.diags.push(unconsumed_diag(
                    sp,
                    "linear `StoreTxn` leaked inside loop (`mustConsume(by: [commit, rollback])`)",
                ));
            }
        }
        w.vals.push(None);
    }
}

pub(super) fn check_lambda_no_txn_capture(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    body: ExprId,
    outer_state: &TxnStateMap,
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
        Expr::Tuple(xs)
        | Expr::Array(xs)
        | Expr::Display(DisplayExpr::Set(xs))
        | Expr::ParBool { operands: xs, .. } => {
            out.extend(xs.iter().copied());
        }
        Expr::Display(DisplayExpr::Map(kvs)) => {
            for &(k, v) in kvs {
                out.push(k);
                out.push(v);
            }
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

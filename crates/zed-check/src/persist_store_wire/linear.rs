//! Strictly iterative linear `mustConsume(by: [commit, rollback])` static
//! verification over `StoreTxn` handles produced by `store_begin` / threaded
//! through `store_put` and `store_delete` (`R7-03b/persist-store`, `design/03-06 §6.8`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_diag::DiagDoc;
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId, Expr, ExprId, Stmt, StmtId};

use super::linear_ctrl::{
    BranchFrame, ElseFrame, LinStep, LoopFrame, MatchFrame, check_lambda_no_txn_capture,
    finish_else_expr, finish_if_branches, finish_loop_body, finish_match_arm, push_simple_children,
    schedule_loop, schedule_store_op,
};
use super::schema_check::{build_defs_by_name, find_def_in_span};
use crate::env::TypedUnit;
use crate::ports::E_UNCONSUMED_RESOURCE;

pub(super) type TxnStateMap = BTreeMap<DefId, TxnState>;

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

pub(super) struct Walker {
    pub(super) state: TxnStateMap,
    pub(super) vals: Vec<Option<Span>>,
    pub(super) work: Vec<LinStep>,
    pub(super) block_locals: Vec<Vec<DefId>>,
    pub(super) branch_frames: Vec<BranchFrame>,
    pub(super) match_frames: Vec<MatchFrame>,
    pub(super) else_frames: Vec<ElseFrame>,
    pub(super) loop_frames: Vec<LoopFrame>,
    pub(super) saved_states: Vec<TxnStateMap>,
    pub(super) diags: Vec<DiagDoc>,
}

impl Walker {
    fn new() -> Self {
        Self {
            state: TxnStateMap::new(),
            vals: Vec::new(),
            work: Vec::new(),
            block_locals: Vec::new(),
            branch_frames: Vec::new(),
            match_frames: Vec::new(),
            else_frames: Vec::new(),
            loop_frames: Vec::new(),
            saved_states: Vec::new(),
            diags: Vec::new(),
        }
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
                let (mut w, _) = run_iterative(&ctx, *body);
                check_leaked_state(&w.state, &mut w.diags);
                diags.extend(w.diags);
            }
            Some(Decl::Bind { value, .. } | Decl::Expr(value)) => {
                let (mut w, prod) = run_iterative(&ctx, *value);
                if let Some(sp) = prod {
                    w.diags.push(unconsumed_diag(
                        sp,
                        "linear `StoreTxn` must be explicitly consumed by `store_commit` or `store_rollback`",
                    ));
                }
                check_leaked_state(&w.state, &mut w.diags);
                diags.extend(w.diags);
            }
            _ => {}
        }
    }
    typed.diags.extend_docs(diags);
}

fn run_iterative(ctx: &LinearCtx<'_>, root: ExprId) -> (Walker, Option<Span>) {
    let mut w = Walker::new();
    w.work.push(LinStep::Eval(root));
    while let Some(step) = w.work.pop() {
        dispatch_step(ctx, &mut w, step);
    }
    let res = w.vals.pop().flatten();
    (w, res)
}

fn dispatch_step(ctx: &LinearCtx<'_>, w: &mut Walker, step: LinStep) {
    match step {
        LinStep::Eval(eid) => eval_expr_step(ctx, w, eid),
        LinStep::PushVal(v) => w.vals.push(v),
        LinStep::DiscardOrDiag(msg) => {
            if let Some(sp) = w.vals.pop().flatten() {
                w.diags.push(unconsumed_diag(sp, msg));
            }
        }
        LinStep::DiscardSilent => {
            let _ = w.vals.pop();
        }
        LinStep::BindBlock {
            sym,
            sspan,
            single_name,
        } => {
            step_bind_block(ctx, w, sym, sspan, single_name);
        }
        LinStep::BindLoopInit { sym, sspan } => step_bind_loop_init(ctx, w, sym, sspan),
        LinStep::BindLoopStmt {
            sym,
            sspan,
            single_name,
            is_primed,
        } => {
            step_bind_loop_stmt(ctx, w, sym, sspan, single_name, is_primed);
        }
        LinStep::CloseBlock => step_close_block(w),
        LinStep::IfAfterCond {
            then_br,
            else_br,
            span,
        } => {
            step_if_after_cond(w, then_br, else_br, span);
        }
        LinStep::IfAfterThen => step_if_after_then(w),
        LinStep::IfFinish => finish_if_branches(w),
        LinStep::MatchAfterScrutinee { arms, span } => step_match_after_scrutinee(w, arms, span),
        LinStep::MatchAfterArm => finish_match_arm(w),
        LinStep::ElseAfterInner { arms } => step_else_after_inner(w, arms),
        LinStep::ElseAfterArm => finish_else_expr(w),
        LinStep::LambdaFinish => {
            let _ = w.vals.pop();
            check_leaked_state(&w.state, &mut w.diags);
            if let Some(outer) = w.saved_states.pop() {
                w.state = outer;
            }
            w.vals.push(None);
        }
        LinStep::LoopFinish => finish_loop_body(w),
    }
}

fn step_bind_block(
    ctx: &LinearCtx<'_>,
    w: &mut Walker,
    sym: Option<SymId>,
    sspan: Span,
    single_name: bool,
) {
    let Some(sp) = w.vals.pop().flatten() else {
        return;
    };
    if single_name
        && let Some(sym) = sym
        && let Some(def_id) = ctx.find_stmt_def(sym, sspan)
    {
        w.state.insert(def_id, TxnState::Live(sp));
        if let Some(locals) = w.block_locals.last_mut() {
            locals.push(def_id);
        }
    } else {
        w.diags.push(unconsumed_diag(
            sp,
            "linear `StoreTxn` cannot be discarded; call `store_commit` or `store_rollback`",
        ));
    }
}

fn step_bind_loop_init(ctx: &LinearCtx<'_>, w: &mut Walker, sym: Option<SymId>, sspan: Span) {
    if let Some(sp) = w.vals.pop().flatten()
        && let Some(sym) = sym
        && let Some(def_id) = ctx.find_stmt_def(sym, sspan)
    {
        w.state.insert(def_id, TxnState::Live(sp));
        if let Some(lf) = w.loop_frames.last_mut() {
            lf.init_txns.push(def_id);
        }
    }
}

fn step_bind_loop_stmt(
    ctx: &LinearCtx<'_>,
    w: &mut Walker,
    sym: Option<SymId>,
    sspan: Span,
    single_name: bool,
    is_primed: bool,
) {
    let Some(sp) = w.vals.pop().flatten() else {
        return;
    };
    if is_primed {
        return;
    }
    if single_name
        && let Some(sym) = sym
        && let Some(def_id) = ctx.find_stmt_def(sym, sspan)
    {
        w.state.insert(def_id, TxnState::Live(sp));
    } else {
        w.diags.push(unconsumed_diag(
            sp,
            "linear `StoreTxn` leaked inside loop iteration",
        ));
    }
}

fn step_close_block(w: &mut Walker) {
    if let Some(locals) = w.block_locals.pop() {
        for d in locals {
            if let Some(TxnState::Live(sp)) = w.state.remove(&d) {
                w.diags.push(unconsumed_diag(
                    sp,
                    "linear `StoreTxn` leaves scope unconsumed (`mustConsume(by: [commit, rollback])`)",
                ));
            }
        }
    }
}

fn step_if_after_cond(w: &mut Walker, then_br: ExprId, else_br: Option<ExprId>, span: Span) {
    if let Some(sp) = w.vals.pop().flatten() {
        w.diags.push(unconsumed_diag(
            sp,
            "unconsumed `StoreTxn` inside `if` condition",
        ));
    }
    w.branch_frames.push(BranchFrame {
        orig: w.state.clone(),
        then_state: None,
        then_prod: None,
        else_br,
        span,
    });
    w.work.push(LinStep::IfAfterThen);
    w.work.push(LinStep::Eval(then_br));
}

fn step_if_after_then(w: &mut Walker) {
    if let Some(frame) = w.branch_frames.last_mut() {
        frame.then_prod = w.vals.pop().flatten();
        frame.then_state = Some(std::mem::replace(&mut w.state, frame.orig.clone()));
        let else_br = frame.else_br;
        w.work.push(LinStep::IfFinish);
        if let Some(eb) = else_br {
            w.work.push(LinStep::Eval(eb));
        } else {
            w.work.push(LinStep::PushVal(None));
        }
    }
}

fn step_match_after_scrutinee(w: &mut Walker, arms: Vec<ExprId>, span: Span) {
    if let Some(sp) = w.vals.pop().flatten() {
        w.diags.push(unconsumed_diag(
            sp,
            "unconsumed `StoreTxn` in `match` scrutinee",
        ));
    }
    if arms.is_empty() {
        w.vals.push(None);
        return;
    }
    let first = arms[0];
    let mut remaining: Vec<ExprId> = arms[1..].iter().copied().rev().collect();
    remaining.shrink_to_fit();
    w.match_frames.push(MatchFrame {
        orig: w.state.clone(),
        arm_states: Vec::with_capacity(arms.len()),
        produced: None,
        remaining,
        span,
    });
    w.work.push(LinStep::MatchAfterArm);
    w.work.push(LinStep::Eval(first));
}

fn step_else_after_inner(w: &mut Walker, arms: Vec<ExprId>) {
    let produced = w.vals.pop().flatten();
    if arms.is_empty() {
        w.vals.push(produced);
        return;
    }
    let first = arms[0];
    let remaining: Vec<ExprId> = arms[1..].iter().copied().rev().collect();
    let saved = w.state.clone();
    w.else_frames.push(ElseFrame {
        saved,
        produced,
        remaining,
    });
    w.work.push(LinStep::ElseAfterArm);
    w.work.push(LinStep::Eval(first));
}

fn eval_expr_step(ctx: &LinearCtx<'_>, w: &mut Walker, eid: ExprId) {
    let span = ctx.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
    if let Some(op) = ctx.typed.r7.store_ops.get(&eid) {
        schedule_store_op(ctx, w, op);
        return;
    }
    let Some(expr) = ctx.ast.expr(eid) else {
        w.vals.push(None);
        return;
    };
    match expr {
        Expr::Block { stmts, tail } => schedule_block(ctx, w, stmts, *tail),
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            w.work.push(LinStep::IfAfterCond {
                then_br: *then_branch,
                else_br: *else_branch,
                span,
            });
            w.work.push(LinStep::Eval(*cond));
        }
        Expr::Match { scrutinee, arms } => {
            w.work.push(LinStep::MatchAfterScrutinee {
                arms: arms.iter().map(|a| a.body).collect(),
                span,
            });
            w.work.push(LinStep::Eval(*scrutinee));
        }
        Expr::Else { expr: inner, arms } => {
            w.work.push(LinStep::ElseAfterInner {
                arms: arms.iter().map(|a| a.body).collect(),
            });
            w.work.push(LinStep::Eval(*inner));
        }
        Expr::Annotated { expr: inner, .. }
        | Expr::WithFacet { base: inner, .. }
        | Expr::Without { base: inner, .. } => w.work.push(LinStep::Eval(*inner)),
        Expr::Lambda { body, .. } => {
            check_lambda_no_txn_capture(ctx.ast, ctx.resolved, *body, &w.state, &mut w.diags);
            let outer = std::mem::take(&mut w.state);
            w.saved_states.push(outer);
            w.work.push(LinStep::LambdaFinish);
            w.work.push(LinStep::Eval(*body));
        }
        Expr::Loop { body, .. } => schedule_loop(ctx, w, *body),
        Expr::Name(_) => {
            if let Some(Resolution::Single(d)) = ctx.resolved.expr_resolution(eid)
                && matches!(w.state.get(d), Some(TxnState::Live(_)))
            {
                w.state.insert(*d, TxnState::Consumed(span));
                w.vals.push(Some(span));
                return;
            }
            w.vals.push(None);
        }
        other => {
            let mut subs = Vec::new();
            push_simple_children(ctx.ast, other, &mut subs);
            w.work.push(LinStep::PushVal(None));
            for sub in subs.into_iter().rev() {
                w.work.push(LinStep::DiscardOrDiag(
                    "linear `StoreTxn` cannot be packed or discarded without calling `store_commit` or `store_rollback`",
                ));
                w.work.push(LinStep::Eval(sub));
            }
        }
    }
}

fn schedule_block(ctx: &LinearCtx<'_>, w: &mut Walker, stmts: &[StmtId], tail: Option<ExprId>) {
    w.block_locals.push(Vec::new());
    w.work.push(LinStep::CloseBlock);
    if let Some(t) = tail {
        w.work.push(LinStep::Eval(t));
    } else {
        w.work.push(LinStep::PushVal(None));
    }
    for &sid in stmts.iter().rev() {
        let Some(stmt) = ctx.ast.stmt(sid) else {
            continue;
        };
        let sspan = ctx.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
        match stmt {
            Stmt::Bind { targets, value, .. } => {
                let sym = match targets.first() {
                    Some(BindTarget::Name(s)) => Some(*s),
                    _ => None,
                };
                w.work.push(LinStep::BindBlock {
                    sym,
                    sspan,
                    single_name: targets.len() == 1 && sym.is_some(),
                });
                w.work.push(LinStep::Eval(*value));
            }
            Stmt::Expr(e) => {
                w.work.push(LinStep::DiscardOrDiag(
                    "linear `StoreTxn` statement result is unconsumed; call `store_commit` or `store_rollback`",
                ));
                w.work.push(LinStep::Eval(*e));
            }
            Stmt::Return(es) => {
                for &e in es.iter().rev() {
                    w.work.push(LinStep::DiscardOrDiag(
                        "linear `StoreTxn` cannot escape via `return` without calling `store_commit` or `store_rollback`",
                    ));
                    w.work.push(LinStep::Eval(e));
                }
            }
            _ => {}
        }
    }
}

pub(super) fn check_leaked_state(state: &TxnStateMap, diags: &mut Vec<DiagDoc>) {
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

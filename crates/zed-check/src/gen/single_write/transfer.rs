//! Strictly iterative forward dataflow transfer over a single loop body
//! (`design/03-05b §3.2`) enforcing the three-point write-count lattice and
//! detecting redundant `x' = x;` self-assignments.

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{
    BinOp, BindDestructShape, BoundaryItem, Decl, DeclId, Expr, ExprId, IndexKey, Stmt, StmtId,
};

use crate::effects::push_non_block_children;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;

use super::LoopEntry;
use super::control::{ControlTask, ElseFrame, IfFrame, MatchFrame};
use super::env::WriteEnv;
use super::nested::{InnerLoopFrame, NestedTask};
use super::trip::collect_direct_initial_exprs;
use super::writes::{BindWriteFrame, PushWriteFrame};

/// Runs the iterative single-mutation lattice over `entry`, pushing any
/// `E_DUPLICATE_NEXT_STATE_ASSIGN` and `W_REDUNDANT_SELF_NEXT_ASSIGN` diagnostics
/// directly into `env`.
pub(super) fn check_loop(env: &mut TypeEnv, inputs: &CheckInputs<'_>, entry: &LoopEntry) {
    if entry.own_vars.is_empty() {
        return;
    }
    let mut engine = LoopTransfer {
        env,
        inputs,
        entry,
        cur: WriteEnv::new(),
        work: vec![Task::EvalExpr(entry.body)],
        child_buf: Vec::new(),
        shadow_counts: FastHashMap::default(),
        if_frames: Vec::new(),
        match_frames: Vec::new(),
        else_frames: Vec::new(),
        bind_frames: Vec::new(),
        push_frames: Vec::new(),
        inner_frames: Vec::new(),
    };
    engine.run();
}

pub(super) enum Task {
    EvalExpr(ExprId),
    EvalExprStmt(ExprId, StmtId),
    EvalStmt(StmtId),
    EvalDecl(DeclId, StmtId),
    TerminateReturn,
    FinishBindWrite,
    FinishPushWrite,
    FinishKeyedPush {
        var: SymId,
        span: Span,
    },
    FinishMutCall {
        var: SymId,
        span: Span,
        stmt: Option<StmtId>,
        keyed: bool,
        was_unwritten: bool,
    },
    Control(ControlTask),
    Nested(NestedTask),
}

pub(super) struct LoopTransfer<'a, 'b> {
    pub(super) env: &'a mut TypeEnv,
    pub(super) inputs: &'a CheckInputs<'b>,
    pub(super) entry: &'a LoopEntry,
    pub(super) cur: WriteEnv,
    pub(super) work: Vec<Task>,
    child_buf: Vec<ExprId>,
    pub(super) shadow_counts: FastHashMap<SymId, u32>,
    pub(super) if_frames: Vec<IfFrame>,
    pub(super) match_frames: Vec<MatchFrame>,
    pub(super) else_frames: Vec<ElseFrame>,
    pub(super) bind_frames: Vec<BindWriteFrame>,
    pub(super) push_frames: Vec<PushWriteFrame>,
    pub(super) inner_frames: Vec<InnerLoopFrame>,
}

impl LoopTransfer<'_, '_> {
    fn run(&mut self) {
        while let Some(task) = self.work.pop() {
            match task {
                Task::EvalExpr(id) => self.eval_expr(id, None),
                Task::EvalExprStmt(id, sid) => self.eval_expr(id, Some(sid)),
                Task::EvalStmt(sid) => self.eval_stmt(sid),
                Task::EvalDecl(did, sid) => self.eval_decl(did, sid),
                Task::TerminateReturn => self.cur.terminate(),
                Task::FinishBindWrite => self.finish_bind_write(),
                Task::FinishPushWrite => self.finish_push_write(),
                Task::FinishKeyedPush { var, span } => self.finish_keyed_write(var, span),
                Task::FinishMutCall {
                    var,
                    span,
                    stmt,
                    keyed,
                    was_unwritten,
                } => self.finish_mut_call(var, span, stmt, keyed, was_unwritten),
                Task::Control(ct) => self.step_control(ct),
                Task::Nested(nt) => self.step_nested(nt),
            }
        }
    }

    pub(super) fn is_dead(&self, expr: ExprId) -> bool {
        self.env.effects.dead_branches.is_branch_dead(expr)
    }

    pub(super) fn is_active_var(&self, var: SymId) -> bool {
        self.entry.own_vars.contains(&var)
            && self.shadow_counts.get(&var).copied().unwrap_or(0) == 0
    }

    fn eval_stmt(&mut self, sid: StmtId) {
        if !self.cur.is_reachable() {
            return;
        }
        let Some(stmt) = self.inputs.ast.stmt(sid) else {
            return;
        };
        let span = self
            .inputs
            .ast
            .stmt_span(sid)
            .unwrap_or_else(Span::synthetic);
        match stmt {
            Stmt::Bind { targets, value, .. } => {
                let is_plain = matches!(
                    self.inputs.ast.stmt_dot_meta(sid).map(|m| &m.destruct),
                    None | Some(BindDestructShape::Plain)
                );
                self.schedule_bind_write(sid, span, targets, *value, is_plain);
            }
            Stmt::Push { target, value }
            | Stmt::Emit {
                target: Some(target),
                value,
            } => self.schedule_push_write(sid, span, target, *value),
            Stmt::IndexedDef {
                keys,
                value,
                boundaries,
                ..
            } => self.push_indexed_exprs(keys, *value, boundaries),
            Stmt::While(cond)
            | Stmt::Until(cond)
            | Stmt::Emit {
                target: None,
                value: cond,
            } => self.work.push(Task::EvalExpr(*cond)),
            Stmt::Break => self.handle_break(),
            Stmt::Return(vals) => {
                self.work.push(Task::TerminateReturn);
                for &v in vals.iter().rev() {
                    self.work.push(Task::EvalExpr(v));
                }
            }
            Stmt::Expr(e) => self.work.push(Task::EvalExprStmt(*e, sid)),
            Stmt::Decl(did) => self.work.push(Task::EvalDecl(*did, sid)),
            Stmt::Initial { .. } | Stmt::Error => {}
        }
    }

    fn eval_decl(&mut self, mut did: DeclId, sid: StmtId) {
        if !self.cur.is_reachable() {
            return;
        }
        while let Some(Decl::Annotated { decl, .. }) = self.inputs.ast.decl(did) {
            did = *decl;
        }
        let span = self
            .inputs
            .ast
            .stmt_span(sid)
            .unwrap_or_else(Span::synthetic);
        match self.inputs.ast.decl(did) {
            Some(Decl::Bind { targets, value, .. }) => {
                let is_plain = matches!(
                    self.inputs.ast.decl_dot_meta(did).map(|m| &m.destruct),
                    None | Some(BindDestructShape::Plain)
                );
                self.schedule_bind_write(sid, span, targets, *value, is_plain);
            }
            Some(Decl::Push { target, value }) => {
                self.schedule_push_write(sid, span, target, *value);
            }
            Some(Decl::IndexedDef {
                keys,
                value,
                boundaries,
                ..
            }) => self.push_indexed_exprs(keys, *value, boundaries),
            Some(Decl::Expr(e)) => self.work.push(Task::EvalExprStmt(*e, sid)),
            _ => {}
        }
    }

    fn push_indexed_exprs(
        &mut self,
        keys: &[IndexKey],
        value: ExprId,
        boundaries: &[BoundaryItem],
    ) {
        for b in boundaries.iter().rev() {
            self.work.push(Task::EvalExpr(b.value));
            self.push_index_keys(&b.keys);
        }
        self.work.push(Task::EvalExpr(value));
        self.push_index_keys(keys);
    }

    fn push_index_keys(&mut self, keys: &[IndexKey]) {
        for key in keys.iter().rev() {
            match *key {
                IndexKey::Bound { iter, .. } => self.work.push(Task::EvalExpr(iter)),
                IndexKey::Expr { expr, .. } => self.work.push(Task::EvalExpr(expr)),
            }
        }
    }

    fn eval_expr(&mut self, id: ExprId, stmt: Option<StmtId>) {
        if !self.cur.is_reachable() {
            return;
        }
        let Some(expr) = self.inputs.ast.expr(id) else {
            return;
        };
        match expr {
            Expr::Block { stmts, tail } => {
                if let Some(t) = *tail {
                    self.work.push(Task::EvalExpr(t));
                }
                for &s in stmts.iter().rev() {
                    self.work.push(Task::EvalStmt(s));
                }
            }
            Expr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.work.push(Task::Control(ControlTask::AfterIfCond {
                    if_id: id,
                    cond: *cond,
                    then_branch: *then_branch,
                    else_branch: *else_branch,
                }));
                self.work.push(Task::EvalExpr(*cond));
            }
            Expr::Match { scrutinee, .. } => {
                self.work
                    .push(Task::Control(ControlTask::AfterMatchScrut { match_id: id }));
                self.work.push(Task::EvalExpr(*scrutinee));
            }
            Expr::Else { expr: base, .. } => {
                self.work.push(Task::Control(ControlTask::AfterElseBase {
                    else_id: id,
                    base: *base,
                }));
                self.work.push(Task::EvalExpr(*base));
            }
            Expr::Binary {
                op: BinOp::And | BinOp::Or,
                lhs,
                rhs,
            } => {
                self.work
                    .push(Task::Control(ControlTask::AfterShortCircuitLhs {
                        rhs: *rhs,
                    }));
                self.work.push(Task::EvalExpr(*lhs));
            }
            _ => self.eval_loop_or_seq_expr(id, expr, stmt),
        }
    }

    fn eval_loop_or_seq_expr(&mut self, id: ExprId, expr: &Expr, stmt: Option<StmtId>) {
        match expr {
            Expr::ParBool { operands, .. } => {
                for &opnd in operands.iter().rev() {
                    if !self.is_dead(opnd) {
                        self.work.push(Task::EvalExpr(opnd));
                    }
                }
            }
            Expr::MutMethodCall { receiver, args, .. } => {
                self.schedule_mut_call(id, *receiver, args, stmt);
            }
            Expr::Loop { body, .. } => {
                self.work
                    .push(Task::Nested(NestedTask::AfterInnerLoopInits {
                        inner_id: id,
                        inner_body: *body,
                    }));
                for e in collect_direct_initial_exprs(self.inputs.ast, *body)
                    .into_iter()
                    .rev()
                {
                    self.work.push(Task::EvalExpr(e));
                }
            }
            Expr::For { gens, guard, body } => {
                self.work.push(Task::Nested(NestedTask::AfterForIters {
                    for_id: id,
                    guard: *guard,
                    body: *body,
                }));
                for g in gens.iter().rev() {
                    self.work.push(Task::EvalExpr(g.iter));
                }
            }
            Expr::Lambda { .. } => {}
            _ => {
                self.child_buf.clear();
                push_non_block_children(expr, &mut self.child_buf);
                for &child in self.child_buf.iter().rev() {
                    self.work.push(Task::EvalExpr(child));
                }
            }
        }
    }
}

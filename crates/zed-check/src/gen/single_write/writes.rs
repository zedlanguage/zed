//! Whole-variable write scheduling, keyed-write accounting, and redundant
//! `x' = x;` self-assignment detection for [`super::transfer::LoopTransfer`]
//! (`design/03-05b §3.1(4), §3.2(1–2)`).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_resolve::Resolution;
use zed_span::Span;
use zed_syntax::ast::{BindTarget, CallArg, Expr, ExprId, PushTarget, StmtId};

use super::diag::{emit_duplicate_write, emit_redundant_self_assign};
use super::lattice::{ConflictCause, canonical_primed_sym, mut_receiver_info};
use super::nested::InnerLoopFrame;
use super::transfer::{LoopTransfer, Task};

pub(super) struct BindWriteFrame {
    stmt_id: StmtId,
    stmt_span: Span,
    targets: Vec<(SymId, bool)>,
    self_assign: Option<(SymId, ExprId)>,
}

pub(super) struct PushWriteFrame {
    var: SymId,
    stmt_id: StmtId,
    stmt_span: Span,
    was_unwritten: bool,
}

impl LoopTransfer<'_, '_> {
    pub(super) fn is_tracked_mut_target(&self, root_sym: SymId, root_expr: ExprId) -> bool {
        if !self.is_active_var(root_sym) {
            return false;
        }
        if let Some(&loop_def) = self.entry.init_defs.get(&root_sym)
            && let Some(Resolution::Single(res_def)) =
                self.inputs.resolved.expr_resolution(root_expr)
        {
            return *res_def == loop_def;
        }
        true
    }

    pub(super) fn record_whole_write(
        &mut self,
        var: SymId,
        span: Span,
        stmt: Option<StmtId>,
        cause: ConflictCause,
    ) {
        if let Some(InnerLoopFrame::MultiTrip {
            whole_writes,
            whole_seen,
            ..
        }) = self
            .inner_frames
            .iter_mut()
            .rev()
            .find(|f| matches!(f, InnerLoopFrame::MultiTrip { .. }))
        {
            if whole_seen.insert(var) {
                whole_writes.push((var, span));
            }
            let _ = self.cur.record_write(var, span, stmt, cause);
            return;
        }
        if let Some(witness) = self.cur.record_write(var, span, stmt, cause) {
            emit_duplicate_write(self.env, self.inputs, witness);
        }
    }

    pub(super) fn finish_keyed_write(&mut self, var: SymId, span: Span) {
        if !self.cur.is_reachable() || !self.is_active_var(var) {
            return;
        }
        match self.inner_frames.last_mut() {
            Some(
                InnerLoopFrame::MultiTrip {
                    is_for: true,
                    keyed_writes,
                    keyed_seen,
                    ..
                }
                | InnerLoopFrame::SingleTrip {
                    keyed_writes,
                    keyed_seen,
                    ..
                },
            ) => {
                if keyed_seen.insert(var) {
                    keyed_writes.push(var);
                }
            }
            Some(InnerLoopFrame::MultiTrip {
                is_for: false,
                whole_writes,
                whole_seen,
                ..
            }) => {
                if whole_seen.insert(var) {
                    whole_writes.push((var, span));
                }
            }
            None => {}
        }
    }

    pub(super) fn schedule_bind_write(
        &mut self,
        stmt_id: StmtId,
        stmt_span: Span,
        targets: &[BindTarget],
        value: ExprId,
        is_plain: bool,
    ) {
        if !self.cur.is_reachable() {
            return;
        }
        let mut tracked = Vec::new();
        for target in targets {
            if let BindTarget::Name(sym) = *target
                && let Some(var) = canonical_primed_sym(self.inputs.interner, sym)
                && self.is_active_var(var)
            {
                tracked.push((var, !self.cur.contains_key(var)));
            }
        }
        if tracked.is_empty() {
            self.work.push(Task::EvalExpr(value));
            return;
        }
        let self_assign =
            (is_plain && targets.len() == 1 && tracked.len() == 1).then(|| (tracked[0].0, value));
        self.bind_frames.push(BindWriteFrame {
            stmt_id,
            stmt_span,
            targets: tracked,
            self_assign,
        });
        self.work.push(Task::FinishBindWrite);
        self.work.push(Task::EvalExpr(value));
    }

    pub(super) fn finish_bind_write(&mut self) {
        let Some(frame) = self.bind_frames.pop() else {
            return;
        };
        if !self.cur.is_reachable() {
            return;
        }
        if let Some((var, rhs)) = frame.self_assign {
            self.check_self_assign(var, rhs, frame.stmt_span);
        }
        let rhs_wrote: Vec<bool> = frame
            .targets
            .iter()
            .map(|&(var, was_unwritten)| was_unwritten && self.cur.contains_key(var))
            .collect();
        for (&(var, _), &nested) in frame.targets.iter().zip(&rhs_wrote) {
            let cause = if nested {
                ConflictCause::NestedExprAndStmt
            } else {
                ConflictCause::Sequential
            };
            self.record_whole_write(var, frame.stmt_span, Some(frame.stmt_id), cause);
        }
    }

    pub(super) fn schedule_push_write(
        &mut self,
        stmt_id: StmtId,
        stmt_span: Span,
        target: &PushTarget,
        value: ExprId,
    ) {
        let tracked = (target.path.len() == 1 && target.port.is_none())
            .then(|| canonical_primed_sym(self.inputs.interner, target.path[0]))
            .flatten()
            .filter(|&v| self.is_active_var(v));
        if let Some(var) = tracked {
            if target.keys.is_empty() {
                let was_unwritten = self.cur.is_reachable() && !self.cur.contains_key(var);
                self.push_frames.push(PushWriteFrame {
                    var,
                    stmt_id,
                    stmt_span,
                    was_unwritten,
                });
                self.work.push(Task::FinishPushWrite);
            } else {
                self.work.push(Task::FinishKeyedPush {
                    var,
                    span: stmt_span,
                });
            }
        }
        self.work.push(Task::EvalExpr(value));
        for &k in target.keys.iter().rev() {
            self.work.push(Task::EvalExpr(k));
        }
    }

    pub(super) fn finish_push_write(&mut self) {
        let Some(frame) = self.push_frames.pop() else {
            return;
        };
        if !self.cur.is_reachable() {
            return;
        }
        let nested = frame.was_unwritten && self.cur.contains_key(frame.var);
        let cause = if nested {
            ConflictCause::NestedExprAndStmt
        } else {
            ConflictCause::Sequential
        };
        self.record_whole_write(frame.var, frame.stmt_span, Some(frame.stmt_id), cause);
    }

    pub(super) fn schedule_mut_call(
        &mut self,
        id: ExprId,
        receiver: ExprId,
        args: &[CallArg],
        stmt: Option<StmtId>,
    ) {
        let span = stmt
            .and_then(|s| self.inputs.ast.stmt_span(s))
            .or_else(|| self.inputs.ast.expr_span(id))
            .unwrap_or_else(Span::synthetic);
        if let Some((root_sym, root_expr, keyed)) = mut_receiver_info(self.inputs.ast, receiver)
            && self.is_tracked_mut_target(root_sym, root_expr)
        {
            let was_unwritten = self.cur.is_reachable() && !self.cur.contains_key(root_sym);
            self.work.push(Task::FinishMutCall {
                var: root_sym,
                span,
                stmt,
                keyed,
                was_unwritten,
            });
        }
        for a in args.iter().rev() {
            if let Some(v) = a.value {
                self.work.push(Task::EvalExpr(v));
            }
        }
        self.work.push(Task::EvalExpr(receiver));
    }

    pub(super) fn finish_mut_call(
        &mut self,
        var: SymId,
        span: Span,
        stmt: Option<StmtId>,
        keyed: bool,
        was_unwritten: bool,
    ) {
        if !self.cur.is_reachable() {
            return;
        }
        if keyed {
            self.finish_keyed_write(var, span);
            return;
        }
        let nested = was_unwritten && self.cur.contains_key(var);
        let cause = if nested {
            ConflictCause::NestedExprAndStmt
        } else {
            ConflictCause::Sequential
        };
        self.record_whole_write(var, span, stmt, cause);
    }

    fn check_self_assign(&mut self, var: SymId, rhs: ExprId, stmt_span: Span) {
        let Some(&loop_def) = self.entry.init_defs.get(&var) else {
            return;
        };
        let Some(Expr::Name(rhs_sym)) = self.inputs.ast.expr(rhs) else {
            return;
        };
        if *rhs_sym != var {
            return;
        }
        if matches!(
            self.inputs.resolved.expr_resolution(rhs),
            Some(Resolution::Single(def_id)) if *def_id == loop_def
        ) {
            emit_redundant_self_assign(self.env, self.inputs, var, stmt_span);
        }
    }
}

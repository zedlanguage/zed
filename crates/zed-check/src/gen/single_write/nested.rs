//! Nested inner `loop` and `for` transfer handlers (owner-loop isolation,
//! multi-trip rejection, single-trip inline transfer, and keyed `for` wave
//! single-write accounting) for [`super::transfer::LoopTransfer`] (`design/03-05b §3.2(8)`).

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::ExprId;

use super::diag::emit_duplicate_write;
use super::env::{WriteDelta, WriteEnv};
use super::lattice::ConflictCause;
use super::transfer::{LoopTransfer, Task};
use super::trip::{TripBound, collect_direct_initial_vars, for_trip_bound, loop_trip_bound};

pub(super) enum NestedTask {
    AfterInnerLoopInits {
        inner_id: ExprId,
        inner_body: ExprId,
    },
    AfterForIters {
        for_id: ExprId,
        guard: Option<ExprId>,
        body: ExprId,
    },
    FinishInnerLoop,
}

pub(super) enum InnerLoopFrame {
    SingleTrip {
        shadowed_here: Vec<SymId>,
        mark: usize,
        may_be_zero: bool,
        break_deltas: Vec<Option<WriteDelta>>,
        keyed_writes: Vec<SymId>,
        keyed_seen: FastHashSet<SymId>,
        span: Span,
    },
    MultiTrip {
        is_for: bool,
        shadowed_here: Vec<SymId>,
        outer_cur: WriteEnv,
        span: Span,
        whole_writes: Vec<(SymId, Span)>,
        whole_seen: FastHashSet<SymId>,
        keyed_writes: Vec<SymId>,
        keyed_seen: FastHashSet<SymId>,
    },
}

impl LoopTransfer<'_, '_> {
    pub(super) fn step_nested(&mut self, task: NestedTask) {
        match task {
            NestedTask::AfterInnerLoopInits {
                inner_id,
                inner_body,
            } => self.after_inner_loop_inits(inner_id, inner_body),
            NestedTask::AfterForIters {
                for_id,
                guard,
                body,
            } => self.after_for_iters(for_id, guard, body),
            NestedTask::FinishInnerLoop => self.finish_inner_loop(),
        }
    }

    pub(super) fn handle_break(&mut self) {
        if let Some(InnerLoopFrame::SingleTrip {
            mark, break_deltas, ..
        }) = self.inner_frames.last_mut()
            && let Some(snap) = self.cur.snapshot_delta_since(*mark)
        {
            break_deltas.push(Some(snap));
        }
        self.cur.terminate();
    }

    fn after_inner_loop_inits(&mut self, inner_id: ExprId, inner_body: ExprId) {
        if !self.cur.is_reachable() {
            return;
        }
        let (trip, may_be_zero) = loop_trip_bound(self.env, inner_id);
        if trip == TripBound::Zero {
            return;
        }
        let shadowed_here: Vec<SymId> = collect_direct_initial_vars(self.inputs.ast, inner_body)
            .into_iter()
            .filter(|v| self.entry.own_vars.contains(v))
            .collect();
        for &v in &shadowed_here {
            *self.shadow_counts.entry(v).or_insert(0) += 1;
        }
        if trip == TripBound::Multi && self.all_vars_shadowed() {
            for v in shadowed_here {
                self.dec_shadow(v);
            }
            return;
        }
        let span = self
            .inputs
            .ast
            .expr_span(inner_id)
            .unwrap_or_else(Span::synthetic);
        self.push_inner_loop_frame(
            trip == TripBound::Multi,
            false,
            may_be_zero,
            shadowed_here,
            span,
        );
        self.work.push(Task::Nested(NestedTask::FinishInnerLoop));
        self.work.push(Task::EvalExpr(inner_body));
    }

    fn after_for_iters(&mut self, for_id: ExprId, guard: Option<ExprId>, body: ExprId) {
        if !self.cur.is_reachable() {
            return;
        }
        let Some(zed_syntax::ast::Expr::For { gens, .. }) = self.inputs.ast.expr(for_id) else {
            return;
        };
        let (trip, may_be_zero) = for_trip_bound(self.env, self.inputs, for_id, gens, guard);
        if trip == TripBound::Zero {
            return;
        }
        let span = self
            .inputs
            .ast
            .expr_span(for_id)
            .unwrap_or_else(Span::synthetic);
        self.push_inner_loop_frame(
            trip == TripBound::Multi,
            true,
            may_be_zero,
            Vec::new(),
            span,
        );
        self.work.push(Task::Nested(NestedTask::FinishInnerLoop));
        self.work.push(Task::EvalExpr(body));
        if let Some(gd) = guard {
            self.work.push(Task::EvalExpr(gd));
        }
    }

    fn finish_inner_loop(&mut self) {
        let Some(frame) = self.inner_frames.pop() else {
            return;
        };
        match frame {
            InnerLoopFrame::SingleTrip {
                shadowed_here,
                mark,
                may_be_zero,
                break_deltas,
                keyed_writes,
                span,
                ..
            } => {
                for v in shadowed_here {
                    self.dec_shadow(v);
                }
                let fall = self.cur.rollback_arm(mark);
                let mut exits = Vec::with_capacity(break_deltas.len() + 2);
                exits.push(fall);
                exits.extend(break_deltas);
                if may_be_zero {
                    exits.push(Some(Vec::new()));
                }
                self.cur.finish_branch_join(exits, None);
                for var in keyed_writes {
                    if self.in_multi_trip() {
                        self.finish_keyed_write(var, span);
                    } else {
                        self.record_whole_write(var, span, None, ConflictCause::Sequential);
                    }
                }
            }
            InnerLoopFrame::MultiTrip {
                shadowed_here,
                outer_cur,
                span,
                whole_writes,
                whole_seen,
                keyed_writes,
                ..
            } => {
                for v in shadowed_here {
                    self.dec_shadow(v);
                }
                self.cur = outer_cur;
                self.merge_multi_trip_results(span, whole_writes, &whole_seen, keyed_writes);
            }
        }
    }

    fn all_vars_shadowed(&self) -> bool {
        self.entry
            .own_vars
            .iter()
            .all(|v| self.shadow_counts.get(v).copied().unwrap_or(0) > 0)
    }

    fn in_multi_trip(&self) -> bool {
        self.inner_frames
            .iter()
            .any(|f| matches!(f, InnerLoopFrame::MultiTrip { .. }))
    }

    fn push_inner_loop_frame(
        &mut self,
        is_multi: bool,
        is_for: bool,
        may_be_zero: bool,
        shadowed_here: Vec<SymId>,
        span: Span,
    ) {
        if is_multi {
            let outer_cur = std::mem::replace(&mut self.cur, WriteEnv::new());
            self.inner_frames.push(InnerLoopFrame::MultiTrip {
                is_for,
                shadowed_here,
                outer_cur,
                span,
                whole_writes: Vec::new(),
                whole_seen: FastHashSet::default(),
                keyed_writes: Vec::new(),
                keyed_seen: FastHashSet::default(),
            });
        } else {
            let mark = self.cur.begin_branch();
            self.inner_frames.push(InnerLoopFrame::SingleTrip {
                shadowed_here,
                mark,
                may_be_zero,
                break_deltas: Vec::new(),
                keyed_writes: Vec::new(),
                keyed_seen: FastHashSet::default(),
                span,
            });
        }
    }

    fn merge_multi_trip_results(
        &mut self,
        span: Span,
        whole_writes: Vec<(SymId, Span)>,
        whole_seen: &FastHashSet<SymId>,
        keyed_writes: Vec<SymId>,
    ) {
        if self.in_multi_trip() {
            for (var, sp) in whole_writes {
                self.record_whole_write(var, sp, None, ConflictCause::InnerLoopMultiTrip(span));
            }
            for var in keyed_writes {
                if !whole_seen.contains(&var) {
                    self.finish_keyed_write(var, span);
                }
            }
            return;
        }
        if !self.cur.is_reachable() {
            return;
        }
        let mut to_emit = Vec::new();
        for (var, write_sp) in whole_writes {
            if let Some(w) = self.cur.record_multi_trip_conflict(var, write_sp, span) {
                to_emit.push(w);
            }
        }
        for var in keyed_writes {
            if !whole_seen.contains(&var)
                && let Some(w) = self
                    .cur
                    .record_write(var, span, None, ConflictCause::Sequential)
            {
                to_emit.push(w);
            }
        }
        for witness in to_emit {
            emit_duplicate_write(self.env, self.inputs, witness);
        }
    }

    fn dec_shadow(&mut self, var: SymId) {
        if let Some(cnt) = self.shadow_counts.get_mut(&var) {
            *cnt = cnt.saturating_sub(1);
        }
    }
}

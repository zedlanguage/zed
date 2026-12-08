//! Branching control-flow transfer handlers (`if`, `match`, `else`, `&&`/`||`)
//! for [`super::transfer::LoopTransfer`] (`design/03-05b §3.2`).

#![forbid(unsafe_code)]

use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId, IfStyle, MatchArm};

use super::env::WriteDelta;
use super::lattice::{expr_can_succeed_normally, is_cond_static_true};
use super::transfer::{LoopTransfer, Task};

pub(super) enum ControlTask {
    AfterIfCond {
        if_id: ExprId,
        cond: ExprId,
        then_branch: ExprId,
        else_branch: Option<ExprId>,
    },
    IfSwitchToElse,
    IfJoin {
        one_armed: bool,
    },
    AfterShortCircuitLhs {
        rhs: ExprId,
    },
    AfterMatchScrut {
        match_id: ExprId,
    },
    MatchStepArm,
    MatchAfterGuard {
        body: ExprId,
    },
    MatchAfterBody,
    AfterElseBase {
        else_id: ExprId,
        base: ExprId,
    },
    ElseStepArm,
    ElseAfterArm,
}

pub(super) struct IfFrame {
    mark: usize,
    then_delta: Option<WriteDelta>,
    one_armed_span: Option<Span>,
}

pub(super) struct MatchFrame {
    arms: Vec<MatchArm>,
    arm_idx: usize,
    base_mark: usize,
    guard_accum: WriteDelta,
    arm_deltas: Vec<Option<WriteDelta>>,
}

pub(super) struct ElseFrame {
    bodies: Vec<ExprId>,
    arm_idx: usize,
    base_mark: usize,
    arm_deltas: Vec<Option<WriteDelta>>,
}

impl LoopTransfer<'_, '_> {
    pub(super) fn step_control(&mut self, task: ControlTask) {
        match task {
            ControlTask::AfterIfCond {
                if_id,
                cond,
                then_branch,
                else_branch,
            } => self.after_if_cond(if_id, cond, then_branch, else_branch),
            ControlTask::IfSwitchToElse => self.if_switch_to_else(),
            ControlTask::IfJoin { one_armed } => self.if_join(one_armed),
            ControlTask::AfterShortCircuitLhs { rhs } => self.after_short_circuit_lhs(rhs),
            ControlTask::AfterMatchScrut { match_id } => self.after_match_scrut(match_id),
            ControlTask::MatchStepArm => self.match_step_arm(),
            ControlTask::MatchAfterGuard { body } => self.match_after_guard(body),
            ControlTask::MatchAfterBody => self.match_after_body(),
            ControlTask::AfterElseBase { else_id, base } => self.after_else_base(else_id, base),
            ControlTask::ElseStepArm => self.else_step_arm(),
            ControlTask::ElseAfterArm => self.else_after_arm(),
        }
    }

    fn after_if_cond(
        &mut self,
        if_id: ExprId,
        cond: ExprId,
        then_branch: ExprId,
        else_branch: Option<ExprId>,
    ) {
        if !self.cur.is_reachable() {
            return;
        }
        let then_dead = self.is_dead(then_branch);
        let else_dead = match else_branch {
            Some(eb) => self.is_dead(eb),
            None => is_cond_static_true(self.env, if_id, cond),
        };
        match (then_dead, else_dead) {
            (true, true) => self.cur.terminate(),
            (false, true) => self.work.push(Task::EvalExpr(then_branch)),
            (true, false) => {
                if let Some(eb) = else_branch {
                    self.work.push(Task::EvalExpr(eb));
                }
            }
            (false, false) => {
                let mark = self.cur.begin_branch();
                if let Some(eb) = else_branch {
                    self.if_frames.push(IfFrame {
                        mark,
                        then_delta: None,
                        one_armed_span: None,
                    });
                    self.work
                        .push(Task::Control(ControlTask::IfJoin { one_armed: false }));
                    self.work.push(Task::EvalExpr(eb));
                    self.work.push(Task::Control(ControlTask::IfSwitchToElse));
                    self.work.push(Task::EvalExpr(then_branch));
                } else {
                    let one_armed_span = (self.inputs.ast.if_style(if_id) == IfStyle::Block)
                        .then(|| self.inputs.ast.expr_span(if_id))
                        .flatten();
                    self.if_frames.push(IfFrame {
                        mark,
                        then_delta: None,
                        one_armed_span,
                    });
                    self.work
                        .push(Task::Control(ControlTask::IfJoin { one_armed: true }));
                    self.work.push(Task::EvalExpr(then_branch));
                }
            }
        }
    }

    fn if_switch_to_else(&mut self) {
        if let Some(frame) = self.if_frames.last_mut() {
            frame.then_delta = self.cur.rollback_arm(frame.mark);
            self.cur.set_reachable(true);
        }
    }

    fn if_join(&mut self, one_armed: bool) {
        if let Some(frame) = self.if_frames.pop() {
            let arm_delta = self.cur.rollback_arm(frame.mark);
            let (deltas, span) = if one_armed {
                (vec![arm_delta, Some(Vec::new())], frame.one_armed_span)
            } else {
                (vec![frame.then_delta, arm_delta], None)
            };
            self.cur.finish_branch_join(deltas, span);
        }
    }

    fn after_short_circuit_lhs(&mut self, rhs: ExprId) {
        if !self.cur.is_reachable() || self.is_dead(rhs) {
            return;
        }
        let mark = self.cur.begin_branch();
        self.if_frames.push(IfFrame {
            mark,
            then_delta: None,
            one_armed_span: None,
        });
        self.work
            .push(Task::Control(ControlTask::IfJoin { one_armed: true }));
        self.work.push(Task::EvalExpr(rhs));
    }

    fn after_match_scrut(&mut self, match_id: ExprId) {
        if !self.cur.is_reachable() {
            return;
        }
        let Some(Expr::Match { arms, .. }) = self
            .inputs
            .ast
            .expr(match_id)
            .filter(|e| matches!(e, Expr::Match { arms, .. } if !arms.is_empty()))
        else {
            return;
        };
        let base_mark = self.cur.begin_branch();
        self.match_frames.push(MatchFrame {
            arm_deltas: Vec::with_capacity(arms.len()),
            arms: arms.clone(),
            arm_idx: 0,
            base_mark,
            guard_accum: Vec::new(),
        });
        self.work.push(Task::Control(ControlTask::MatchStepArm));
    }

    fn match_step_arm(&mut self) {
        let Some(mut frame) = self.match_frames.pop() else {
            return;
        };
        let Some(arm) = frame.arms.get(frame.arm_idx).copied() else {
            self.cur.finish_branch_join(frame.arm_deltas, None);
            return;
        };
        if let Some(g) = arm.guard
            && !self.env.effects.dead_branches.is_branch_dead(g)
        {
            self.cur.set_reachable(true);
            self.cur.apply_delta(&frame.guard_accum);
            self.match_frames.push(frame);
            self.work.push(Task::Control(ControlTask::MatchAfterGuard {
                body: arm.body,
            }));
            self.work.push(Task::EvalExpr(g));
        } else if !self.env.effects.dead_branches.is_branch_dead(arm.body) {
            self.cur.set_reachable(true);
            self.cur.apply_delta(&frame.guard_accum);
            self.match_frames.push(frame);
            self.work.push(Task::Control(ControlTask::MatchAfterBody));
            self.work.push(Task::EvalExpr(arm.body));
        } else {
            frame.arm_idx += 1;
            self.match_frames.push(frame);
            self.work.push(Task::Control(ControlTask::MatchStepArm));
        }
    }

    fn match_after_guard(&mut self, body: ExprId) {
        let body_dead = self.is_dead(body);
        if let Some(frame) = self.match_frames.last_mut() {
            let guard_delta = self.cur.rollback_arm(frame.base_mark);
            if let Some(ref s_g) = guard_delta {
                frame.guard_accum = self.cur.join_delta_pair(&frame.guard_accum, s_g);
            }
            if !body_dead && let Some(s_g) = guard_delta {
                self.cur.set_reachable(true);
                self.cur.apply_delta(&s_g);
                self.work.push(Task::Control(ControlTask::MatchAfterBody));
                self.work.push(Task::EvalExpr(body));
                return;
            }
            frame.arm_idx += 1;
        }
        self.work.push(Task::Control(ControlTask::MatchStepArm));
    }

    fn match_after_body(&mut self) {
        if let Some(frame) = self.match_frames.last_mut() {
            let res = self.cur.rollback_arm(frame.base_mark);
            frame.arm_deltas.push(res);
            frame.arm_idx += 1;
        }
        self.work.push(Task::Control(ControlTask::MatchStepArm));
    }

    fn after_else_base(&mut self, else_id: ExprId, base: ExprId) {
        if !self.cur.is_reachable() {
            return;
        }
        let Some(Expr::Else { arms, .. }) = self.inputs.ast.expr(else_id) else {
            return;
        };
        let bodies: Vec<ExprId> = arms
            .iter()
            .map(|a| a.body)
            .filter(|&b| !self.env.effects.dead_branches.is_branch_dead(b))
            .collect();
        let mut arm_deltas = Vec::with_capacity(bodies.len() + 1);
        if expr_can_succeed_normally(self.env, base) {
            arm_deltas.push(Some(Vec::new()));
        }
        let base_mark = self.cur.begin_branch();
        self.else_frames.push(ElseFrame {
            bodies,
            arm_idx: 0,
            base_mark,
            arm_deltas,
        });
        self.work.push(Task::Control(ControlTask::ElseStepArm));
    }

    fn else_step_arm(&mut self) {
        let Some(frame) = self.else_frames.pop() else {
            return;
        };
        let Some(&b) = frame.bodies.get(frame.arm_idx) else {
            self.cur.finish_branch_join(frame.arm_deltas, None);
            return;
        };
        self.else_frames.push(frame);
        self.cur.set_reachable(true);
        self.work.push(Task::Control(ControlTask::ElseAfterArm));
        self.work.push(Task::EvalExpr(b));
    }

    fn else_after_arm(&mut self) {
        if let Some(frame) = self.else_frames.last_mut() {
            let res = self.cur.rollback_arm(frame.base_mark);
            frame.arm_deltas.push(res);
            frame.arm_idx += 1;
        }
        self.work.push(Task::Control(ControlTask::ElseStepArm));
    }
}

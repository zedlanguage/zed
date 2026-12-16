//! Deterministic iterative trampoline evaluation and α-invariant hashing for
//! [`Term::ParFork`] and [`Term::DagSchedule`] (`R7-02b/par-fork-plan`).

#![forbid(unsafe_code)]

use zed_hash::Hasher;
use zed_intern::{Interner, SymId};

use crate::error::KernelError;
use crate::eval::{EvalSession, FrameResult, StepTarget};
use crate::eval_frames::Frame;
use crate::fix_tx::{fix_pending_atom, value_contains_fix_pending};
use crate::term::{ParBoolOp, ParForkJoinMode, Term, TermId};
use crate::term_hash::TermWork;
use crate::term_hash_nodes::{finish_term_pub, hash_sym_pub};
use crate::value::Value;

impl EvalSession<'_, '_> {
    pub(crate) fn start_par_fork(
        &mut self,
        tid: TermId,
        join_mode: ParForkJoinMode,
        branches: &[TermId],
        frames: &mut Vec<Frame>,
    ) -> Result<StepTarget, KernelError> {
        let Some(&first) = branches.first() else {
            return match join_mode {
                ParForkJoinMode::All => Ok(StepTarget::Apply(Value::Tuple(Vec::new()))),
                ParForkJoinMode::CancelOnFalse => Ok(StepTarget::Apply(Value::Bool(true))),
                ParForkJoinMode::CancelOnTrue => Ok(StepTarget::Apply(Value::Bool(false))),
                ParForkJoinMode::SpeculativeSelect => Err(KernelError::InvalidTerm(tid)),
            };
        };
        if matches!(join_mode, ParForkJoinMode::SpeculativeSelect) && branches.len() < 3 {
            return Err(KernelError::InvalidTerm(tid));
        }
        frames.push(Frame::ParFork {
            join_mode,
            tid,
            next_idx: 1,
            results: Vec::with_capacity(branches.len()),
        });
        Ok(StepTarget::Eval(first))
    }

    pub(crate) fn apply_par_fork_frame(
        &mut self,
        frame: Frame,
        val: Value,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, KernelError> {
        let Frame::ParFork {
            join_mode,
            tid,
            next_idx,
            mut results,
        } = frame
        else {
            return Err(KernelError::InvalidTerm(TermId(0)));
        };
        if self.in_fix_discovery() && value_contains_fix_pending(&val) {
            return Ok(FrameResult::Next(StepTarget::Apply(fix_pending_atom())));
        }
        match join_mode {
            ParForkJoinMode::SpeculativeSelect => self.step_spec_select(tid, val),
            ParForkJoinMode::All => {
                self.step_par_fork_all(tid, next_idx, val, &mut results, frames)
            }
            ParForkJoinMode::CancelOnFalse | ParForkJoinMode::CancelOnTrue => {
                self.step_par_fork_cancel(join_mode, tid, next_idx, val, frames)
            }
        }
    }

    fn step_spec_select(&self, tid: TermId, cond_val: Value) -> Result<FrameResult, KernelError> {
        if cond_val.is_atom() {
            return Ok(FrameResult::Next(StepTarget::Apply(cond_val)));
        }
        let Some(Term::ParFork { branches, .. }) = self.arena.get(tid) else {
            return Err(KernelError::InvalidTerm(tid));
        };
        let arm_idx = match cond_val {
            Value::Bool(true) => 1,
            Value::Bool(false) => 2,
            Value::Int(ref i) => {
                let Some(k) = i.to_i64().and_then(|v| usize::try_from(v).ok()) else {
                    return Err(KernelError::InvalidCondition {
                        context: "par_fork_spec_select",
                    });
                };
                1usize.saturating_add(k)
            }
            _ => {
                return Err(KernelError::InvalidCondition {
                    context: "par_fork_spec_select",
                });
            }
        };
        let Some(&chosen) = branches.get(arm_idx) else {
            return Err(KernelError::InvalidCondition {
                context: "par_fork_spec_select",
            });
        };
        // Non-taken arms are never evaluated, guaranteeing zero leaked speculative failures.
        Ok(FrameResult::Next(StepTarget::Eval(chosen)))
    }

    fn step_par_fork_all(
        &self,
        tid: TermId,
        next_idx: usize,
        val: Value,
        results: &mut Vec<Value>,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, KernelError> {
        if val.is_atom() {
            return Ok(FrameResult::Next(StepTarget::Apply(val)));
        }
        results.push(val);
        let next_branch = match self.arena.get(tid) {
            Some(Term::ParFork { branches, .. }) => branches.get(next_idx).copied(),
            _ => return Err(KernelError::InvalidTerm(tid)),
        };
        if let Some(next_tid) = next_branch {
            frames.push(Frame::ParFork {
                join_mode: ParForkJoinMode::All,
                tid,
                next_idx: next_idx + 1,
                results: std::mem::take(results),
            });
            return Ok(FrameResult::Next(StepTarget::Eval(next_tid)));
        }
        Ok(FrameResult::Next(StepTarget::Apply(Value::Tuple(
            std::mem::take(results),
        ))))
    }

    fn step_par_fork_cancel(
        &self,
        join_mode: ParForkJoinMode,
        tid: TermId,
        next_idx: usize,
        val: Value,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, KernelError> {
        if val.is_atom() {
            return Ok(FrameResult::Next(StepTarget::Apply(val)));
        }
        let Value::Bool(b) = val else {
            return Err(KernelError::InvalidCondition {
                context: "par_fork_cancel",
            });
        };
        let absorb = matches!(join_mode, ParForkJoinMode::CancelOnTrue);
        if b == absorb {
            return Ok(FrameResult::Next(StepTarget::Apply(Value::Bool(absorb))));
        }
        let next_branch = match self.arena.get(tid) {
            Some(Term::ParFork { branches, .. }) => branches.get(next_idx).copied(),
            _ => return Err(KernelError::InvalidTerm(tid)),
        };
        if let Some(next_tid) = next_branch {
            frames.push(Frame::ParFork {
                join_mode,
                tid,
                next_idx: next_idx + 1,
                results: Vec::new(),
            });
            return Ok(FrameResult::Next(StepTarget::Eval(next_tid)));
        }
        Ok(FrameResult::Next(StepTarget::Apply(Value::Bool(!absorb))))
    }

    pub(crate) fn start_dag_schedule(
        &mut self,
        tid: TermId,
        frames: &mut Vec<Frame>,
    ) -> Result<StepTarget, KernelError> {
        let Some(Term::DagSchedule { chunks, outputs }) = self.arena.get(tid) else {
            return Err(KernelError::InvalidTerm(tid));
        };
        if let Some(first) = chunks.first() {
            frames.push(Frame::DagSchedule {
                tid,
                cur_idx: 0,
                bind: first.bind,
            });
            return Ok(StepTarget::Eval(first.body));
        }
        self.collect_dag_outputs(outputs)
    }

    pub(crate) fn apply_dag_schedule_frame(
        &mut self,
        frame: Frame,
        val: Value,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, KernelError> {
        let Frame::DagSchedule { tid, cur_idx, bind } = frame else {
            return Err(KernelError::InvalidTerm(TermId(0)));
        };
        if self.in_fix_discovery() && value_contains_fix_pending(&val) {
            return Ok(FrameResult::Next(StepTarget::Apply(fix_pending_atom())));
        }
        if val.is_atom() {
            return Ok(FrameResult::Next(StepTarget::Apply(val)));
        }
        let prev = self.env.insert(bind, val);
        frames.push(Frame::RestoreBind { name: bind, prev });
        let Some(Term::DagSchedule { chunks, outputs }) = self.arena.get(tid) else {
            return Err(KernelError::InvalidTerm(tid));
        };
        let next_idx = cur_idx + 1;
        if let Some(next_chunk) = chunks.get(next_idx) {
            frames.push(Frame::DagSchedule {
                tid,
                cur_idx: next_idx,
                bind: next_chunk.bind,
            });
            return Ok(FrameResult::Next(StepTarget::Eval(next_chunk.body)));
        }
        Ok(FrameResult::Next(self.collect_dag_outputs(outputs)?))
    }

    fn collect_dag_outputs(&self, outputs: &[SymId]) -> Result<StepTarget, KernelError> {
        if outputs.len() == 1 {
            let sym = outputs[0];
            let v = self
                .env
                .get(&sym)
                .cloned()
                .ok_or(KernelError::UnboundVar(sym))?;
            return Ok(StepTarget::Apply(v));
        }
        let mut vals = Vec::with_capacity(outputs.len());
        for &sym in outputs {
            let v = self
                .env
                .get(&sym)
                .cloned()
                .ok_or(KernelError::UnboundVar(sym))?;
            vals.push(v);
        }
        Ok(StepTarget::Apply(Value::Tuple(vals)))
    }
}

/// α-invariantly hashes [`Term::ParBool`], [`Term::ParFork`], and [`Term::DagSchedule`].
pub(crate) fn hash_par_term(
    tid: TermId,
    term: &Term,
    mut h: Hasher,
    entry_depth: usize,
    interner: Option<&Interner>,
    work: &mut Vec<TermWork>,
) {
    match term {
        Term::ParBool {
            op,
            full_scan,
            operands,
        } => {
            h.write_tag(24);
            h.write_tag(match op {
                ParBoolOp::And => 0,
                ParBoolOp::Or => 1,
            });
            h.write_bool(*full_scan);
            h.write_u32(operands.len() as u32);
            finish_term_pub(tid, h, operands.len(), entry_depth, work);
            for &operand in operands.iter().rev() {
                work.push(TermWork::Enter(operand));
            }
        }
        Term::ParFork {
            join_mode,
            branches,
        } => {
            h.write_tag(25);
            h.write_tag(join_mode.to_tag());
            h.write_u32(branches.len() as u32);
            finish_term_pub(tid, h, branches.len(), entry_depth, work);
            for &br in branches.iter().rev() {
                work.push(TermWork::Enter(br));
            }
        }
        Term::DagSchedule { chunks, outputs } => {
            h.write_tag(26);
            h.write_u32(chunks.len() as u32);
            h.write_u32(outputs.len() as u32);
            for &sym in outputs {
                if let Some(idx) = chunks.iter().rposition(|ch| ch.bind == sym) {
                    h.write_tag(0);
                    h.write_u32(idx as u32);
                } else {
                    h.write_tag(1);
                    hash_sym_pub(&mut h, sym, interner);
                }
            }
            finish_term_pub(tid, h, chunks.len(), entry_depth, work);
            if !chunks.is_empty() {
                work.push(TermWork::PopBinds(chunks.len()));
            }
            for ch in chunks.iter().rev() {
                work.push(TermWork::PushBind(ch.bind));
                work.push(TermWork::Enter(ch.body));
            }
        }
        _ => {}
    }
}

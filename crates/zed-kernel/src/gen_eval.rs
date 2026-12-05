//! On-demand generation (`gen`) stepping with atomic guard evaluation,
//! zero-clone capture borrowing (`S2-37`), and transactional undo (`S2-02`).

use std::collections::BTreeMap;

use zed_intern::SymId;
use zed_num::Int;

use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalOutcome, EvalSession};
use crate::family::{GenEnd, LazyFamilyNode};
use crate::keypath::{KeyPath, KeyStep, OriginKind};
use crate::term::{GuardPos, TermId};
use crate::value::{FamilyId, Value};

struct GenStepInfo {
    state_var: SymId,
    step_var: Option<SymId>,
    step: TermId,
    guard: TermId,
    guard_pos: GuardPos,
    step_t: usize,
    last_frame: Value,
}

enum GenProbe {
    Done(Option<Value>),
    Atom(Value),
    Advance(GenStepInfo),
}

impl EvalSession<'_, '_> {
    /// Advances a lazy `Gen` node on demand up to `target_idx` without cloning
    /// its frame history vector or captured environment.
    pub(crate) fn ensure_gen_frame(
        &mut self,
        gen_id: FamilyId,
        target_idx: usize,
    ) -> Result<Option<Value>, EvalBreak> {
        loop {
            let info = match self.probe_gen_frame(gen_id, target_idx) {
                GenProbe::Done(res) => return Ok(res),
                GenProbe::Atom(atom) => return Err(EvalBreak::GenAtom(atom)),
                GenProbe::Advance(info) => info,
            };
            self.consume_fuel()?;
            if self.advance_gen_one_step(gen_id, &info)? {
                return Ok(None);
            }
        }
    }

    fn probe_gen_frame(&self, gen_id: FamilyId, target_idx: usize) -> GenProbe {
        match self.families.get(gen_id) {
            Some(LazyFamilyNode::Gen { frames, .. }) if target_idx < frames.len() => {
                GenProbe::Done(Some(frames[target_idx].clone()))
            }
            Some(LazyFamilyNode::Gen {
                finished: Some(GenEnd::Atom(a)),
                ..
            }) => GenProbe::Atom(a.clone()),
            Some(LazyFamilyNode::Gen {
                finished: Some(GenEnd::Stopped),
                ..
            }) => GenProbe::Done(None),
            Some(LazyFamilyNode::Gen {
                state_var,
                step_var,
                step,
                guard,
                guard_pos,
                frames,
                ..
            }) => GenProbe::Advance(GenStepInfo {
                state_var: *state_var,
                step_var: *step_var,
                step: *step,
                guard: *guard,
                guard_pos: *guard_pos,
                step_t: frames.len().saturating_sub(1),
                last_frame: frames.last().cloned().unwrap_or(Value::Unit),
            }),
            _ => GenProbe::Done(None),
        }
    }

    fn advance_gen_one_step(
        &mut self,
        gen_id: FamilyId,
        info: &GenStepInfo,
    ) -> Result<bool, EvalBreak> {
        match info.guard_pos {
            GuardPos::Before => {
                let cond = self.eval_gen_expr(gen_id, info, &info.last_frame, info.guard)?;
                match cond {
                    Value::Bool(true) => {}
                    Value::Bool(false) => {
                        self.set_gen_finished(gen_id, GenEnd::Stopped);
                        return Ok(true);
                    }
                    Value::Atom { .. } => {
                        self.set_gen_finished(gen_id, GenEnd::Atom(cond.clone()));
                        return Err(EvalBreak::GenAtom(cond));
                    }
                    _ => return Err(KernelError::InvalidCondition { context: "gen" }.into()),
                }
                if info.step_t > 0 {
                    self.charge_active_scc_gen_step(info.step)?;
                }
                let next = self.eval_gen_expr(gen_id, info, &info.last_frame, info.step)?;
                if self.provenance.is_some() && !self.in_fix_discovery() {
                    let t = i64::try_from(info.step_t).unwrap_or(i64::MAX);
                    self.record_entry_provenance(
                        info.step,
                        KeyPath::from_steps(vec![KeyStep::Gen(t)]),
                        vec![KeyPath::from_steps(vec![KeyStep::Gen(t - 1)])],
                        OriginKind::GenFrame,
                        &next,
                    );
                }
                self.push_gen_frame(gen_id, next);
            }
            GuardPos::After => {
                if info.step_t > 0 {
                    self.charge_active_scc_gen_step(info.step)?;
                }
                let next = self.eval_gen_expr(gen_id, info, &info.last_frame, info.step)?;
                let stop_cond = self.eval_gen_expr(gen_id, info, &next, info.guard)?;
                match stop_cond {
                    Value::Bool(true) => {
                        if self.provenance.is_some() && !self.in_fix_discovery() {
                            let t = i64::try_from(info.step_t).unwrap_or(i64::MAX);
                            self.record_entry_provenance(
                                info.step,
                                KeyPath::from_steps(vec![KeyStep::Gen(t)]),
                                vec![KeyPath::from_steps(vec![KeyStep::Gen(t - 1)])],
                                OriginKind::GenFrame,
                                &next,
                            );
                        }
                        self.push_gen_frame(gen_id, next);
                        self.set_gen_finished(gen_id, GenEnd::Stopped);
                    }
                    Value::Bool(false) => {
                        if self.provenance.is_some() && !self.in_fix_discovery() {
                            let t = i64::try_from(info.step_t).unwrap_or(i64::MAX);
                            self.record_entry_provenance(
                                info.step,
                                KeyPath::from_steps(vec![KeyStep::Gen(t)]),
                                vec![KeyPath::from_steps(vec![KeyStep::Gen(t - 1)])],
                                OriginKind::GenFrame,
                                &next,
                            );
                        }
                        self.push_gen_frame(gen_id, next);
                    }
                    Value::Atom { .. } => {
                        self.set_gen_finished(gen_id, GenEnd::Atom(stop_cond.clone()));
                        return Err(EvalBreak::GenAtom(stop_cond));
                    }
                    _ => return Err(KernelError::InvalidCondition { context: "gen" }.into()),
                }
            }
        }
        Ok(false)
    }

    fn eval_gen_expr(
        &mut self,
        gen_id: FamilyId,
        info: &GenStepInfo,
        state_val: &Value,
        expr: TermId,
    ) -> Result<Value, EvalBreak> {
        let mut gen_env = BTreeMap::new();
        gen_env.insert(info.state_var, state_val.clone());
        if let Some(sv) = info.step_var {
            let t = i64::try_from(info.step_t).unwrap_or(i64::MAX);
            gen_env.insert(sv, Value::Int(Int::from(t)));
        }
        let saved = std::mem::replace(&mut self.env, gen_env);
        self.active_cap_fids.push(Some(gen_id));
        let outcome = self.eval_term_internal(expr);
        self.active_cap_fids.pop();
        self.env = saved;
        if let Some(atom) = self.tripped_fuel_atom() {
            return Err(EvalBreak::GenAtom(atom));
        }
        match outcome? {
            EvalOutcome::Value(v) => Ok(v),
            EvalOutcome::UndefinedDep { fix_id, key } => {
                Err(EvalBreak::UndefinedDep { fix_id, key })
            }
        }
    }

    fn push_gen_frame(&mut self, gen_id: FamilyId, frame: Value) {
        self.journal_gen_snapshot(gen_id);
        if let Some(LazyFamilyNode::Gen { frames, .. }) = self.families.get_mut(gen_id) {
            frames.push(frame);
        }
    }

    fn set_gen_finished(&mut self, gen_id: FamilyId, end: GenEnd) {
        self.journal_gen_snapshot(gen_id);
        if let Some(LazyFamilyNode::Gen { finished, .. }) = self.families.get_mut(gen_id) {
            *finished = Some(end);
        }
    }
}

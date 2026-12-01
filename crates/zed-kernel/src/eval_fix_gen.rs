//! `Fix`, `Gen`, `Port`, and primitive dispatch helpers for the iterative evaluator.

use zed_hash::FastHashMap;
use zed_intern::SymId;

use crate::error::KernelError;
use crate::eval::{
    EvalBreak, EvalOutcome, EvalSession, FrameResult, StepTarget, break_to_frame_result,
};
use crate::eval_frames::Frame;
use crate::family::LazyFamilyNode;
use crate::keypath::{KeyPath, KeyStep, OriginKind};
use crate::port::check_port_in_pure_regions;
use crate::term::{FixKind, GuardPos, PortOp, Prim, Term, TermId};
use crate::value::{FamilyId, Value};

impl EvalSession<'_, '_> {
    pub(crate) fn step_eval_fix_gen_port(
        &mut self,
        term: &Term,
        frames: &mut Vec<Frame>,
    ) -> Result<StepTarget, KernelError> {
        match term {
            Term::Fix {
                self_var,
                init,
                step,
                kind,
            } => {
                frames.push(Frame::FixInit {
                    self_var: *self_var,
                    step: *step,
                    kind: *kind,
                });
                Ok(StepTarget::Eval(*init))
            }
            Term::Gen {
                state_var,
                step_var,
                init,
                step,
                guard,
                guard_pos,
            } => {
                frames.push(Frame::GenInit {
                    state_var: *state_var,
                    step_var: *step_var,
                    step: *step,
                    guard: *guard,
                    guard_pos: *guard_pos,
                });
                Ok(StepTarget::Eval(*init))
            }
            Term::Port(op) => self.step_eval_port(*op, frames),
            _ => Err(KernelError::NotYetRunnable("term")),
        }
    }

    pub(crate) fn step_apply_fix_gen_frame(
        &mut self,
        frame: Frame,
        val: Value,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, KernelError> {
        match frame {
            Frame::FixInit {
                self_var,
                step,
                kind,
            } => break_to_frame_result(self.apply_fix_init(val, self_var, step, kind, frames)),
            Frame::FixAux {
                self_var,
                init_val,
                step,
                kind,
            } => break_to_frame_result(self.apply_fix_aux(val, self_var, init_val, step, kind)),
            Frame::GenInit {
                state_var,
                step_var,
                step,
                guard,
                guard_pos,
            } => self.apply_gen_init(val, state_var, step_var, step, guard, guard_pos),
            Frame::PortLookupKey { port } => {
                if val.is_atom() {
                    return Ok(FrameResult::Next(StepTarget::Apply(val)));
                }
                let kp = self.current_keypath();
                let res =
                    self.ports
                        .lookup_with_interner(port, &val, &kp, self.atoms, self.interner)?;
                Ok(FrameResult::Next(StepTarget::Apply(res)))
            }
            Frame::PortPushKey { port, value_term } => {
                if val.is_atom() {
                    return Ok(FrameResult::Next(StepTarget::Apply(val)));
                }
                frames.push(Frame::PortPushVal {
                    port,
                    key: Some(val),
                });
                Ok(FrameResult::Next(StepTarget::Eval(value_term)))
            }
            Frame::PortPushVal { port, key } => {
                if self.in_fix_discovery() {
                    return Ok(FrameResult::Next(StepTarget::Apply(Value::atom(
                        self.atoms.ok,
                    ))));
                }
                let kp = self.current_keypath();
                let ack = self.ports.push(port, key, val, &kp, self.atoms)?;
                Ok(FrameResult::Next(StepTarget::Apply(ack)))
            }
            _ => Err(KernelError::NotYetRunnable("frame")),
        }
    }

    fn apply_fix_init(
        &mut self,
        val: Value,
        self_var: SymId,
        step: TermId,
        kind: FixKind,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, EvalBreak> {
        match kind {
            FixKind::Lattice { join } => {
                frames.push(Frame::FixAux {
                    self_var,
                    init_val: val,
                    step,
                    kind,
                });
                Ok(FrameResult::Next(StepTarget::Eval(join)))
            }
            FixKind::Definedness {
                key_var,
                domain: Some(dom_term),
            } => {
                if val.is_atom() {
                    return Ok(FrameResult::Next(StepTarget::Apply(val)));
                }
                frames.push(Frame::FixAux {
                    self_var,
                    init_val: val,
                    step,
                    kind: FixKind::Definedness {
                        key_var,
                        domain: Some(dom_term),
                    },
                });
                Ok(FrameResult::Next(StepTarget::Eval(dom_term)))
            }
            FixKind::Definedness {
                key_var,
                domain: None,
            } => {
                if val.is_atom() {
                    return Ok(FrameResult::Next(StepTarget::Apply(val)));
                }
                let fam_id = self.create_definedness_fix(self_var, key_var, val, None, step)?;
                Ok(FrameResult::Next(StepTarget::Apply(Value::Lazy(fam_id))))
            }
        }
    }

    fn apply_fix_aux(
        &mut self,
        val: Value,
        self_var: SymId,
        init_val: Value,
        step: TermId,
        kind: FixKind,
    ) -> Result<FrameResult, EvalBreak> {
        match kind {
            FixKind::Lattice { .. } => {
                match self.eval_lattice_fix(self_var, init_val, step, val)? {
                    EvalOutcome::Value(v) => Ok(FrameResult::Next(StepTarget::Apply(v))),
                    dep @ EvalOutcome::UndefinedDep { .. } => Ok(FrameResult::Suspend(dep)),
                }
            }
            FixKind::Definedness { key_var, .. } => {
                if val.is_atom() {
                    return Ok(FrameResult::Next(StepTarget::Apply(val)));
                }
                let Some(dom_id) = self.families.ensure_family_id(val) else {
                    return Err(KernelError::TypeMismatch { prim: Prim::At }.into());
                };
                let fam_id =
                    self.create_definedness_fix(self_var, key_var, init_val, Some(dom_id), step)?;
                Ok(FrameResult::Next(StepTarget::Apply(Value::Lazy(fam_id))))
            }
        }
    }

    fn apply_gen_init(
        &mut self,
        val: Value,
        state_var: SymId,
        step_var: Option<SymId>,
        step: TermId,
        guard: TermId,
        guard_pos: GuardPos,
    ) -> Result<FrameResult, KernelError> {
        let mut bound = vec![state_var];
        if let Some(sv) = step_var {
            bound.push(sv);
        }
        let mut captures = self.capture_free_vars(step, &bound);
        captures.extend(self.capture_free_vars(guard, &bound));
        if self.provenance.is_some() {
            self.record_entry_provenance(
                step,
                KeyPath::from_steps(vec![KeyStep::Gen(-1)]),
                Vec::new(),
                OriginKind::GenFrame,
                &val,
            );
        }
        let fam_id = self.families.alloc(LazyFamilyNode::Gen {
            state_var,
            step_var,
            step,
            guard,
            guard_pos,
            captures,
            frames: vec![val],
            finished: None,
        });
        Ok(FrameResult::Next(StepTarget::Apply(Value::Lazy(fam_id))))
    }

    fn create_definedness_fix(
        &mut self,
        self_var: SymId,
        key_var: SymId,
        mut init_val: Value,
        domain: Option<FamilyId>,
        step: TermId,
    ) -> Result<FamilyId, EvalBreak> {
        let seed_map = match init_val {
            Value::Family(ref mut m) => std::mem::take(m),
            Value::Lazy(id) if self.families.is_family_value(&Value::Lazy(id)) => {
                self.materialize_family_id(id)?
            }
            Value::Range(ref r) => {
                let rid = self.families.alloc(LazyFamilyNode::Range(r.clone()));
                self.materialize_family_id(rid)?
            }
            _ => return Err(KernelError::TypeMismatch { prim: Prim::At }.into()),
        };
        let captures = self.capture_free_vars(step, &[self_var, key_var]);
        let defined: FastHashMap<Value, Value> = seed_map.into_iter().collect();
        let fix_id = self.families.alloc(LazyFamilyNode::DefinednessFix {
            self_var,
            key_var,
            domain,
            step,
            captures,
            defined,
            schedule: self.config.fix_schedule,
        });
        if !self.pure_stack.is_empty() {
            let kp = self.current_keypath();
            self.families.record_origin_keypath(fix_id, kp);
        }
        Ok(fix_id)
    }

    pub(crate) fn step_eval_port(
        &mut self,
        op: PortOp,
        frames: &mut Vec<Frame>,
    ) -> Result<StepTarget, KernelError> {
        match op {
            PortOp::Read { port } => {
                check_port_in_pure_regions(&self.pure_stack, port, false, self.ports)?;
                let kp = self.current_keypath();
                self.ports
                    .read_with_interner(port, &kp, self.interner)
                    .map(StepTarget::Apply)
            }
            PortOp::Lookup { port, key } => {
                check_port_in_pure_regions(&self.pure_stack, port, false, self.ports)?;
                frames.push(Frame::PortLookupKey { port });
                Ok(StepTarget::Eval(key))
            }
            PortOp::Push { port, key, value } => {
                check_port_in_pure_regions(&self.pure_stack, port, true, self.ports)?;
                if let Some(key_term) = key {
                    frames.push(Frame::PortPushKey {
                        port,
                        value_term: value,
                    });
                    Ok(StepTarget::Eval(key_term))
                } else {
                    frames.push(Frame::PortPushVal { port, key: None });
                    Ok(StepTarget::Eval(value))
                }
            }
        }
    }
}

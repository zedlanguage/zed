//! `Fix`, `Gen`, `Port`, and primitive dispatch helpers for the iterative evaluator.

use zed_hash::FastHashMap;
use zed_intern::SymId;

use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalSession, FrameResult, StepTarget, break_to_frame_result};
use crate::eval_frames::Frame;
use crate::family::LazyFamilyNode;
use crate::keypath::{KeyPath, KeyStep, OriginKind};
use crate::port::check_port_in_pure_regions;
use crate::port_policy::check_port_push_in_pure_regions;
use crate::term::{FixKind, GuardPos, PortOp, Prim, Term, TermId};
use crate::value::{FamilyId, Value};
use crate::value_ord::value_has_lazy;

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
            } => break_to_frame_result(
                self.apply_fix_aux(val, self_var, init_val, step, kind, frames),
            ),
            Frame::GenInit {
                state_var,
                step_var,
                step,
                guard,
                guard_pos,
            } => self.apply_gen_init(val, state_var, step_var, step, guard, guard_pos),
            Frame::PortRead { port } => break_to_frame_result(self.apply_port_read(port)),
            Frame::PortLookupKey { port } => {
                if val.is_atom() {
                    return Ok(FrameResult::Next(StepTarget::Apply(val)));
                }
                break_to_frame_result(self.apply_port_lookup_key(port, val))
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
                break_to_frame_result(self.apply_port_push_val(port, key, val))
            }
            Frame::PortSyncArgs { port, op } => {
                if val.is_atom() {
                    return Ok(FrameResult::Next(StepTarget::Apply(val)));
                }
                break_to_frame_result(self.apply_port_sync_args(port, op, val))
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

    fn materialize_current_keypath(&mut self) -> Result<Vec<Value>, EvalBreak> {
        let mut kp = self.current_keypath();
        for item in &mut kp {
            if value_has_lazy(item) {
                let owned = std::mem::replace(item, Value::Unit);
                *item = self.materialize_value(owned)?;
            }
        }
        Ok(kp)
    }

    fn materialize_if_lazy(&mut self, val: Value) -> Result<Value, EvalBreak> {
        if value_has_lazy(&val) {
            self.materialize_value(val)
        } else {
            Ok(val)
        }
    }

    fn apply_port_read(&mut self, port: SymId) -> Result<FrameResult, EvalBreak> {
        let kp = self.materialize_current_keypath()?;
        let res = self.ports.read_with_interner(port, &kp, self.interner)?;
        Ok(FrameResult::Next(StepTarget::Apply(res)))
    }

    fn apply_port_lookup_key(&mut self, port: SymId, val: Value) -> Result<FrameResult, EvalBreak> {
        let kp = self.materialize_current_keypath()?;
        let key = self.materialize_if_lazy(val)?;
        let res = self
            .ports
            .lookup_with_interner(port, &key, &kp, self.atoms, self.interner)?;
        Ok(FrameResult::Next(StepTarget::Apply(res)))
    }

    fn apply_port_push_val(
        &mut self,
        port: SymId,
        key: Option<Value>,
        val: Value,
    ) -> Result<FrameResult, EvalBreak> {
        let kp = self.materialize_current_keypath()?;
        let key = match key {
            Some(k) => Some(self.materialize_if_lazy(k)?),
            None => None,
        };
        let ack = self.ports.push(port, key, val, &kp, self.atoms)?;
        Ok(FrameResult::Next(StepTarget::Apply(ack)))
    }

    fn apply_port_sync_args(
        &mut self,
        port: SymId,
        op: u32,
        args_val: Value,
    ) -> Result<FrameResult, EvalBreak> {
        let kp = self.materialize_current_keypath()?;
        let mat = self.materialize_if_lazy(args_val)?;
        let args: &[Value] = match &mat {
            Value::Unit => &[],
            Value::Tuple(vs) => vs.as_slice(),
            other => std::slice::from_ref(other),
        };
        let res = self.ports.sync(port, op, args, &kp, self.atoms)?;
        Ok(FrameResult::Next(StepTarget::Apply(res)))
    }

    fn apply_fix_aux(
        &mut self,
        val: Value,
        self_var: SymId,
        init_val: Value,
        step: TermId,
        kind: FixKind,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, EvalBreak> {
        match kind {
            FixKind::Lattice { .. } => {
                self.start_lattice_fix(self_var, init_val, step, val, frames)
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
        if self.value_trace.is_some() {
            self.trace_var_bind(state_var, &val);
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
                frames.push(Frame::PortRead { port });
                Ok(StepTarget::Apply(Value::Unit))
            }
            PortOp::Lookup { port, key } => {
                check_port_in_pure_regions(&self.pure_stack, port, false, self.ports)?;
                frames.push(Frame::PortLookupKey { port });
                Ok(StepTarget::Eval(key))
            }
            PortOp::Push { port, key, value } => {
                check_port_push_in_pure_regions(&self.pure_stack, port, key.is_some(), self.ports)?;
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
            PortOp::Sync { port, op, args } => {
                check_port_in_pure_regions(&self.pure_stack, port, false, self.ports)?;
                frames.push(Frame::PortSyncArgs { port, op });
                Ok(StepTarget::Eval(args))
            }
        }
    }
}

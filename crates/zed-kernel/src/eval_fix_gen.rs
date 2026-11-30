//! `Fix`, `Gen`, `Port`, and primitive dispatch helpers for the iterative evaluator.

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_num::Int;

use crate::error::KernelError;
use crate::eval::{
    EvalBreak, EvalOutcome, EvalSession, FrameResult, StepTarget, break_to_frame_result,
    break_to_outcome,
};
use crate::eval_frames::Frame;
use crate::family::{LazyFamilyNode, is_contiguous_int_interval};
use crate::fix_tx::{fix_pending_atom, is_fix_pending, value_contains_fix_pending};
use crate::keypath::{KeyPath, KeyStep, OriginKind};
use crate::port::check_port_in_pure_regions;
use crate::prim::eval_prim_scalar;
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
                let res = self.ports.lookup(port, &val, &kp, self.atoms)?;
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
        init_val: Value,
        domain: Option<FamilyId>,
        step: TermId,
    ) -> Result<FamilyId, EvalBreak> {
        let seed_map = match init_val {
            Value::Family(m) => m,
            Value::Lazy(id) => self.materialize_family_id(id)?,
            Value::Range(r) => {
                let rid = self.families.alloc(LazyFamilyNode::Range(r));
                self.materialize_family_id(rid)?
            }
            _ => return Err(KernelError::TypeMismatch { prim: Prim::At }.into()),
        };
        let captures = self.capture_free_vars(step, &[self_var, key_var]);
        let defined: FastHashMap<Value, Value> = seed_map.into_iter().collect();
        Ok(self.families.alloc(LazyFamilyNode::DefinednessFix {
            self_var,
            key_var,
            domain,
            step,
            captures,
            defined,
            schedule: self.config.fix_schedule,
        }))
    }

    pub(crate) fn eval_prim_dispatch(
        &mut self,
        prim: Prim,
        args: Vec<Value>,
    ) -> Result<EvalOutcome, KernelError> {
        if self.in_fix_discovery() && args.iter().any(is_fix_pending) {
            return Ok(EvalOutcome::Value(fix_pending_atom()));
        }
        match prim {
            Prim::Eq | Prim::Ne => break_to_outcome(self.eval_prim_eq_ne(prim, &args)),
            Prim::At
            | Prim::ContainsKey
            | Prim::Count
            | Prim::Union
            | Prim::First
            | Prim::Last
            | Prim::Take
            | Prim::Drop
            | Prim::Slice
            | Prim::Find
            | Prim::Any
            | Prim::All
            | Prim::OrderedValues
            | Prim::Group
            | Prim::Sum
            | Prim::Refine => self.eval_family_prim(prim, args),
            p if p.is_coll_prim() => self.eval_coll_prim(p, args),
            _ => eval_prim_scalar(prim, &args, self.atoms).map(EvalOutcome::Value),
        }
    }

    fn eval_prim_eq_ne(&mut self, prim: Prim, args: &[Value]) -> Result<EvalOutcome, EvalBreak> {
        let [lhs, rhs] = args else {
            return Err(KernelError::TypeMismatch { prim }.into());
        };
        if self.in_fix_discovery()
            && (value_contains_fix_pending(lhs) || value_contains_fix_pending(rhs))
        {
            return Ok(EvalOutcome::Value(fix_pending_atom()));
        }
        let lhs_m = self.materialize_finite_lazy_deep(lhs.clone())?;
        let rhs_m = self.materialize_finite_lazy_deep(rhs.clone())?;
        if self.in_fix_discovery()
            && (value_contains_fix_pending(&lhs_m) || value_contains_fix_pending(&rhs_m))
        {
            return Ok(EvalOutcome::Value(fix_pending_atom()));
        }
        eval_prim_scalar(prim, &[lhs_m, rhs_m], self.atoms)
            .map(EvalOutcome::Value)
            .map_err(EvalBreak::Err)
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
                self.ports.read(port, &kp).map(StepTarget::Apply)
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

    /// Evaluates `var[idx_val]` for `TupleGet`, `At`, `MapGet`, and `BytesGet`
    /// by borrowing `var` directly without cloning `n`-element containers (`S2-37`).
    pub(crate) fn apply_var_index_fast(
        &mut self,
        prim: Prim,
        var: SymId,
        idx_val: Value,
    ) -> Result<FrameResult, KernelError> {
        if self.in_fix_discovery() && is_fix_pending(&idx_val) {
            return Ok(FrameResult::Next(StepTarget::Apply(fix_pending_atom())));
        }
        let Some(base_ref) = self.lookup_var_ref(var) else {
            return Err(KernelError::UnboundVar(var));
        };
        if let Some(res) = self.try_borrowed_var_index(prim, base_ref, &idx_val) {
            return res.map(|v| FrameResult::Next(StepTarget::Apply(v)));
        }
        if let Value::Lazy(fid) = *base_ref
            && matches!(prim, Prim::At | Prim::MapGet)
        {
            let outcome = match prim {
                Prim::At => {
                    break_to_outcome(self.demand_lookup(fid, &idx_val).map(EvalOutcome::Value))?
                }
                _ => self.eval_coll_prim(Prim::MapGet, vec![Value::Lazy(fid), idx_val])?,
            };
            return Ok(match outcome {
                EvalOutcome::Value(v) => FrameResult::Next(StepTarget::Apply(v)),
                dep @ EvalOutcome::UndefinedDep { .. } => FrameResult::Suspend(dep),
            });
        }
        let base = base_ref.clone();
        match self.eval_prim_dispatch(prim, vec![base, idx_val])? {
            EvalOutcome::Value(v) => Ok(FrameResult::Next(StepTarget::Apply(v))),
            dep @ EvalOutcome::UndefinedDep { .. } => Ok(FrameResult::Suspend(dep)),
        }
    }

    fn try_borrowed_var_index(
        &self,
        prim: Prim,
        base: &Value,
        idx_val: &Value,
    ) -> Option<Result<Value, KernelError>> {
        match (prim, base) {
            (Prim::TupleGet, Value::Tuple(xs)) if !idx_val.is_atom() => {
                let Value::Int(idx) = idx_val else {
                    return Some(Err(KernelError::TypeMismatch { prim }));
                };
                let val = idx
                    .to_i64()
                    .and_then(|v| usize::try_from(v).ok())
                    .and_then(|i| xs.get(i))
                    .cloned()
                    .unwrap_or_else(|| Value::atom(self.atoms.out_of_bounds));
                Some(Ok(val))
            }
            (Prim::BytesGet, Value::Bytes(bs)) if !idx_val.is_atom() => {
                let Value::Int(idx) = idx_val else {
                    return Some(Err(KernelError::TypeMismatch { prim }));
                };
                let val = idx
                    .to_i64()
                    .and_then(|v| usize::try_from(v).ok())
                    .and_then(|i| bs.get(i).copied())
                    .map_or_else(
                        || Value::atom(self.atoms.out_of_bounds),
                        |b| Value::Int(Int::from(i64::from(b))),
                    );
                Some(Ok(val))
            }
            (Prim::At, Value::Family(entries)) => {
                if let Some(v) = entries.get(idx_val) {
                    return Some(Ok(v.clone()));
                }
                let miss = if is_contiguous_int_interval(entries) {
                    self.atoms.out_of_bounds
                } else {
                    self.atoms.not_found
                };
                Some(Ok(Value::atom(miss)))
            }
            (Prim::MapGet, Value::Family(entries)) => Some(Ok(entries
                .get(idx_val)
                .cloned()
                .unwrap_or_else(|| Value::atom(self.atoms.not_found)))),
            (Prim::At, Value::Range(r)) => Some(Ok(match idx_val {
                Value::Int(k) if r.contains_int(k) => Value::Int(k.clone()),
                _ => Value::atom(self.atoms.out_of_bounds),
            })),
            _ => None,
        }
    }
}

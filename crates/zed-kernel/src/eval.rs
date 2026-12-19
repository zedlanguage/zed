//! Explicit iterative stack-machine evaluator for the 7-generator Zed kernel.
//! Uses a flat heap `Vec<Frame>` worklist with tail-call frame reuse.

use std::collections::{BTreeMap, BTreeSet};

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};

use crate::error::{BuiltinAtoms, KernelError};
pub(crate) use crate::eval_frames::{EvalBreak, break_to_frame_result, break_to_outcome};
use crate::eval_frames::{
    Frame, apply_match_arms, apply_range_start, range_end, seq_term_len_and_item, start_seq_term,
};
use crate::eval_fuel::FuncFuelState;
use crate::eval_memo::FuncMemoState;
use crate::eval_trace::EvalValueTrace;
use crate::family::FamilyArena;
use crate::fix::FixSchedule;
use crate::fix_tx::{
    CacheUndo, FixDiscovery, fix_pending_atom, restore_env_binding, value_contains_fix_pending,
};
use crate::keypath::{KeyPath, OriginKind};
use crate::lineage_hooks::ProvenanceTracker;
use crate::port::{PortHost, PureRegionCtx};
use crate::term::{Prim, Term, TermArena, TermId};
use crate::value::{Closure, FamilyId, Value};

/// Configuration for a kernel evaluation session.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EvalConfig {
    /// Optional evaluation step budget (`None` = unlimited).
    pub fuel: Option<u64>,
    /// Evaluation schedule for definedness `fix` regions.
    pub fix_schedule: FixSchedule,
}

impl Default for EvalConfig {
    fn default() -> Self {
        Self {
            fuel: None,
            fix_schedule: FixSchedule::Pull,
        }
    }
}

/// Internal evaluation outcome distinguishing completed values from a
/// definedness-`fix` suspension on an undefined dependency.
#[derive(Clone, Debug)]
pub(crate) enum EvalOutcome {
    Value(Value),
    UndefinedDep { fix_id: FamilyId, key: Value },
}

/// Mutable evaluation session owning the lexical environment, lazy family
/// arena, port host reference, and fixpoint contexts.
pub struct EvalSession<'a, 'p> {
    pub(crate) arena: &'a TermArena,
    pub(crate) interner: Option<&'a Interner>,
    pub(crate) env: BTreeMap<SymId, Value>,
    pub(crate) families: FamilyArena,
    pub(crate) ports: &'p mut dyn PortHost,
    pub(crate) atoms: BuiltinAtoms,
    pub(crate) config: EvalConfig,
    pub(crate) fuel_left: Option<u64>,
    pub(crate) pure_stack: Vec<PureRegionCtx>,
    pub(crate) pure_stack_is_abs: Vec<bool>,
    pub(crate) active_fixes: Vec<(FamilyId, Value)>,
    pub(crate) active_cap_fids: Vec<Option<FamilyId>>,
    pub(crate) fix_discovery: Option<FixDiscovery>,
    pub(crate) outer_pending_count: u32,
    pub(crate) fix_trace: Option<Vec<Value>>,
    pub(crate) tx_journal_depth: usize,
    pub(crate) cache_journal: Vec<CacheUndo>,
    pub(crate) intrinsic_fv_cache: FastHashMap<TermId, BTreeSet<SymId>>,
    pub(crate) provenance: Option<Box<ProvenanceTracker>>,
    pub(crate) func_fuel: Option<Box<FuncFuelState>>,
    pub(crate) func_memo: Option<Box<FuncMemoState>>,
    pub(crate) value_trace: Option<Box<EvalValueTrace>>,
    pub(crate) ext_store_state: Option<Box<dyn std::any::Any>>,
    pub(crate) scratch_frames: Vec<Frame>,
}

pub(crate) enum FoldOpEval {
    Prim(Prim),
    Closure { func: Value, consumes_atoms: bool },
}

pub(crate) enum StepTarget {
    Eval(TermId),
    Apply(Value),
}

pub(crate) enum FrameResult {
    Next(StepTarget),
    Suspend(EvalOutcome),
}

impl<'a, 'p> EvalSession<'a, 'p> {
    /// Creates a new evaluation session over `arena` with explicit environment,
    /// port host, built-in atoms, and configuration.
    pub fn new(
        arena: &'a TermArena,
        env: BTreeMap<SymId, Value>,
        ports: &'p mut dyn PortHost,
        atoms: BuiltinAtoms,
        config: EvalConfig,
    ) -> Self {
        Self {
            arena,
            interner: None,
            env,
            families: FamilyArena::new(),
            ports,
            atoms,
            config,
            fuel_left: config.fuel,
            pure_stack: Vec::new(),
            pure_stack_is_abs: Vec::new(),
            active_fixes: Vec::new(),
            active_cap_fids: Vec::new(),
            fix_discovery: None,
            outer_pending_count: 0,
            fix_trace: None,
            tx_journal_depth: 0,
            cache_journal: Vec::new(),
            intrinsic_fv_cache: FastHashMap::default(),
            provenance: None,
            func_fuel: None,
            func_memo: None,
            value_trace: None,
            ext_store_state: None,
            scratch_frames: Vec::new(),
        }
    }

    /// Evaluates `root` and materializes any finite lazy family in the result.
    pub fn eval(&mut self, root: TermId) -> Result<Value, KernelError> {
        let raw = self.eval_raw(root)?;
        let result = match self.materialize_value(raw) {
            Ok(v) | Err(EvalBreak::GenAtom(v)) => Ok(v),
            Err(EvalBreak::Err(err)) => Err(err),
            Err(EvalBreak::UndefinedDep { key, .. }) => {
                Err(KernelError::UndefinedCycle { keys: vec![key] })
            }
        }?;
        if self.provenance.is_some() && !self.has_recorded_provenance(&KeyPath::root()) {
            self.record_entry_provenance(
                root,
                KeyPath::root(),
                Vec::new(),
                OriginKind::Root,
                &result,
            );
        }
        Ok(result)
    }

    /// Evaluates `root` without forcing top-level lazy families.
    pub fn eval_raw(&mut self, root: TermId) -> Result<Value, KernelError> {
        match self.eval_term_internal(root)? {
            EvalOutcome::Value(v) => Ok(v),
            EvalOutcome::UndefinedDep { key, .. } => {
                Err(KernelError::UndefinedCycle { keys: vec![key] })
            }
        }
    }

    /// Returns a reference to the current lexical environment.
    #[must_use]
    pub const fn env(&self) -> &BTreeMap<SymId, Value> {
        &self.env
    }

    /// Extracts the final environment after evaluation.
    #[must_use]
    pub fn into_env(self) -> BTreeMap<SymId, Value> {
        self.env
    }

    /// Installs a pre-populated lazy family arena.
    #[must_use]
    pub fn with_families(mut self, families: FamilyArena) -> Self {
        self.families = families;
        self
    }

    /// Extracts `(env, families)` so callers can drop owned state outside timed windows.
    #[must_use]
    pub fn into_parts(self) -> (BTreeMap<SymId, Value>, FamilyArena) {
        (self.env, self.families)
    }

    pub(crate) fn consume_fuel(&mut self) -> Result<(), KernelError> {
        if let Some(rem) = &mut self.fuel_left {
            if *rem == 0 {
                return Err(KernelError::OutOfFuel);
            }
            *rem -= 1;
        }
        Ok(())
    }

    /// Core explicit iterative stack-machine loop (zero native recursion).
    pub(crate) fn eval_term_internal(&mut self, root: TermId) -> Result<EvalOutcome, KernelError> {
        let mut frames = std::mem::take(&mut self.scratch_frames);
        let mut target = StepTarget::Eval(root);

        let outcome = loop {
            match target {
                StepTarget::Eval(term_id) => {
                    if let Err(err) = self.consume_fuel() {
                        break Err(err);
                    }
                    let Some(term) = self.arena.get(term_id) else {
                        break Err(KernelError::InvalidTerm(term_id));
                    };
                    match self.step_eval_term(term_id, term, &mut frames) {
                        Ok(next) => target = next,
                        Err(err) => break Err(err),
                    }
                }
                StepTarget::Apply(val) => {
                    let Some(frame) = frames.pop() else {
                        break Ok(EvalOutcome::Value(val));
                    };
                    match self.step_apply_frame(frame, val, &mut frames) {
                        Ok(FrameResult::Next(next)) => {
                            target = self
                                .take_tripped_fuel_unwind(&mut frames)
                                .map_or(next, StepTarget::Apply);
                        }
                        Ok(FrameResult::Suspend(dep)) => break Ok(dep),
                        Err(err) => break Err(err),
                    }
                }
            }
        };

        self.unwind_all_eval_frames(&mut frames);
        self.scratch_frames = frames;
        outcome
    }

    fn step_eval_term(
        &mut self,
        tid: TermId,
        term: &Term,
        frames: &mut Vec<Frame>,
    ) -> Result<StepTarget, KernelError> {
        match term {
            Term::Lit(val) => Ok(StepTarget::Apply(val.clone())),
            Term::Var(sym) => self
                .lookup_var_ref(*sym)
                .cloned()
                .map(StepTarget::Apply)
                .ok_or(KernelError::UnboundVar(*sym)),
            Term::Let { name, value, body } => {
                frames.push(Frame::LetValue {
                    name: *name,
                    body: *body,
                });
                Ok(StepTarget::Eval(*value))
            }
            Term::Lambda { params, body } => {
                let captures = self.capture_free_vars(*body, params);
                Ok(StepTarget::Apply(Value::Closure(Closure {
                    params: params.clone(),
                    body: *body,
                    captures,
                })))
            }
            Term::App { callee, .. } => {
                frames.push(Frame::AppCallee { tid });
                Ok(StepTarget::Eval(*callee))
            }
            Term::Tuple(_)
            | Term::KeyPath(_)
            | Term::Atom { .. }
            | Term::Record(_)
            | Term::RecordWith { .. } => start_seq_term(self.arena, tid, None, frames),
            Term::Field { target, field } => {
                frames.push(Frame::FieldAccess { field: *field });
                Ok(StepTarget::Eval(*target))
            }
            Term::Prim { prim, args } => {
                if let [base_tid, idx_tid] = args.as_slice()
                    && matches!(
                        prim,
                        Prim::TupleGet | Prim::At | Prim::MapGet | Prim::BytesGet
                    )
                    && let Some(Term::Var(var)) = self.arena.get(*base_tid)
                    && self.lookup_var_ref(*var).is_some()
                {
                    frames.push(Frame::VarIndex {
                        prim: *prim,
                        var: *var,
                    });
                    return Ok(StepTarget::Eval(*idx_tid));
                }
                if args.is_empty() {
                    if *prim == Prim::SeqMake {
                        return Ok(StepTarget::Apply(self.make_pvec(Vec::new())));
                    }
                    if *prim == Prim::SetMake {
                        return Ok(StepTarget::Apply(self.make_pset(BTreeMap::new())));
                    }
                }
                if let Some(next) = Self::try_start_scalar_prim(*prim, args, frames) {
                    return Ok(next);
                }
                start_seq_term(self.arena, tid, None, frames)
            }
            _ => self.step_eval_control(tid, term, frames),
        }
    }

    fn step_apply_frame(
        &mut self,
        frame: Frame,
        mut val: Value,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, KernelError> {
        match frame {
            Frame::RestoreBind { name, prev } => {
                restore_env_binding(&mut self.env, name, prev);
                Ok(FrameResult::Next(StepTarget::Apply(val)))
            }
            Frame::RestoreEnv(saved) => {
                self.env = saved;
                self.active_cap_fids.pop();
                Ok(FrameResult::Next(StepTarget::Apply(val)))
            }
            Frame::FuelBoundary(boundary) => {
                self.exit_fuel_boundary(boundary);
                Ok(FrameResult::Next(StepTarget::Apply(val)))
            }
            Frame::ExitLoopScope { .. } => Ok(FrameResult::Next(StepTarget::Apply(val))),
            Frame::LetValue { name, body } => {
                self.bind_traced_var(name, val, frames);
                Ok(FrameResult::Next(StepTarget::Eval(body)))
            }
            Frame::IfCond { then_br, else_br } => match val {
                Value::Bool(true) => Ok(FrameResult::Next(StepTarget::Eval(then_br))),
                Value::Bool(false) => Ok(FrameResult::Next(StepTarget::Eval(else_br))),
                Value::Atom { .. } => Ok(FrameResult::Next(StepTarget::Apply(val))),
                _ => Err(KernelError::InvalidCondition { context: "if" }),
            },
            Frame::ElseExpr { tid } => self.apply_else_frame(tid, val, frames),
            Frame::MatchScrutinee { tid } => self.apply_match_frame(tid, &val, frames),
            Frame::FieldAccess { field } => match val {
                Value::Atom { .. } => Ok(FrameResult::Next(StepTarget::Apply(val))),
                Value::Record(ref mut fields) => fields
                    .remove(&field)
                    .map(|v| FrameResult::Next(StepTarget::Apply(v)))
                    .ok_or(KernelError::MissingField(field)),
                other => self.eval_collection_field(other, field),
            },
            Frame::VarIndex { prim, var } => self.apply_var_index_fast(prim, var, val),
            Frame::Prim1(prim) => self.apply_prim1_fast(prim, val),
            Frame::Prim2Lhs(prim, rhs) => {
                frames.push(Frame::Prim2Rhs(prim, val));
                Ok(FrameResult::Next(StepTarget::Eval(rhs)))
            }
            Frame::Prim2Rhs(prim, lhs) => self.apply_prim2_fast(prim, lhs, val),
            Frame::RangeStart { end, inclusive } => apply_range_start(val, end, inclusive, frames),
            Frame::RangeEnd { start, inclusive } => range_end(start, val, inclusive, self.atoms),
            Frame::SeqEval {
                tid,
                callee,
                mut done,
                next_idx,
            } => {
                done.push(val);
                let (_, next_opt) = seq_term_len_and_item(self.arena, tid, next_idx);
                if let Some(next_term) = next_opt {
                    frames.push(Frame::SeqEval {
                        tid,
                        callee,
                        done,
                        next_idx: next_idx + 1,
                    });
                    return Ok(FrameResult::Next(StepTarget::Eval(next_term)));
                }
                self.finish_seq(tid, callee, done, frames)
            }
            Frame::AppCallee { tid } => self.apply_app_callee(val, tid, frames),
            f @ Frame::ParBool { .. } => self.apply_par_bool_frame(f, val, frames),
            other => self.step_apply_trampoline_frame(other, val, frames),
        }
    }

    fn apply_else_frame(
        &mut self,
        tid: TermId,
        val: Value,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, KernelError> {
        if let Some(Term::Else {
            atoms,
            bind,
            fallback,
            ..
        }) = self.arena.get(tid)
            && let Value::Atom { name, .. } = &val
            && atoms.contains(name)
        {
            if let Some(sym) = *bind {
                self.bind_traced_var(sym, val, frames);
            }
            return Ok(FrameResult::Next(StepTarget::Eval(*fallback)));
        }
        Ok(FrameResult::Next(StepTarget::Apply(val)))
    }

    fn apply_match_frame(
        &mut self,
        tid: TermId,
        val: &Value,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, KernelError> {
        if self.in_fix_discovery() && value_contains_fix_pending(val) {
            return Ok(FrameResult::Next(StepTarget::Apply(fix_pending_atom())));
        }
        let Some(Term::Match { arms, .. }) = self.arena.get(tid) else {
            return Err(KernelError::InvalidTerm(tid));
        };
        let base = frames.len();
        let res = apply_match_arms(&mut self.env, &self.families, arms, val, frames)?;
        if self.value_trace.is_some() {
            self.trace_restored_binds(&frames[base..]);
        }
        Ok(res)
    }

    fn apply_app_callee(
        &mut self,
        val: Value,
        tid: TermId,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, KernelError> {
        if val.is_atom() {
            return Ok(FrameResult::Next(StepTarget::Apply(val)));
        }
        let Some(Term::App { args, .. }) = self.arena.get(tid) else {
            return Err(KernelError::InvalidTerm(tid));
        };
        if args.is_empty() {
            return self.invoke_closure_frame(val, Vec::new(), frames);
        }
        start_seq_term(self.arena, tid, Some(val), frames).map(FrameResult::Next)
    }

    fn finish_seq(
        &mut self,
        tid: TermId,
        callee: Option<Value>,
        vals: Vec<Value>,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, KernelError> {
        match self.arena.get(tid) {
            Some(Term::Tuple(_)) => Ok(FrameResult::Next(StepTarget::Apply(Value::Tuple(vals)))),
            Some(Term::KeyPath(_)) => {
                Ok(FrameResult::Next(StepTarget::Apply(Value::KeyPath(vals))))
            }
            Some(Term::Atom { name, .. }) => {
                Ok(FrameResult::Next(StepTarget::Apply(Value::Atom {
                    name: *name,
                    payload: vals,
                })))
            }
            Some(Term::Record(fields)) => {
                let map = fields.iter().map(|(n, _)| *n).zip(vals).collect();
                Ok(FrameResult::Next(StepTarget::Apply(Value::Record(map))))
            }
            Some(Term::RecordWith { updates, .. }) => {
                crate::eval_dispatch::apply_record_with(updates, vals)
            }
            Some(Term::Prim { prim, .. }) => {
                if matches!(
                    prim,
                    Prim::Refine | Prim::Find | Prim::Any | Prim::All | Prim::Group
                ) {
                    return self.start_trampoline_prim(*prim, vals, frames);
                }
                match self.eval_prim_dispatch(*prim, vals)? {
                    EvalOutcome::Value(v) => Ok(FrameResult::Next(StepTarget::Apply(v))),
                    dep @ EvalOutcome::UndefinedDep { .. } => Ok(FrameResult::Suspend(dep)),
                }
            }
            Some(Term::App { .. }) => {
                let callee = callee.ok_or(KernelError::NotCallable)?;
                self.invoke_closure_frame(callee, vals, frames)
            }
            _ => Err(KernelError::InvalidTerm(tid)),
        }
    }
}

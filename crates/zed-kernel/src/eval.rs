//! Explicit iterative stack-machine evaluator for the 7-generator Zed kernel.
//!
//! Uses a flat heap `Vec<Frame>` worklist with tail-call frame reuse so
//! arbitrarily deep expressions and calls (50,000+ depth) never overflow the
//! call stack and require zero fake-`async` trampolines.

use std::collections::BTreeMap;

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};

use crate::error::{BuiltinAtoms, KernelError};
pub(crate) use crate::eval_frames::{EvalBreak, break_to_frame_result, break_to_outcome};
use crate::eval_frames::{
    Frame, SeqKind, apply_match_arms, apply_range_end, apply_range_start, start_seq,
};
use crate::family::FamilyArena;
use crate::fix::FixSchedule;
use crate::fix_tx::{
    CacheUndo, FixDiscovery, fix_pending_atom, restore_env_binding, value_contains_fix_pending,
};
use crate::keypath::{KeyPath, OriginKind};
use crate::lineage::ProvenanceTracker;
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
    pub(crate) active_fixes: Vec<(FamilyId, Value)>,
    pub(crate) active_cap_fids: Vec<Option<FamilyId>>,
    pub(crate) fix_discovery: Option<FixDiscovery>,
    pub(crate) fix_trace: Option<Vec<Value>>,
    pub(crate) tx_journal_depth: usize,
    pub(crate) cache_journal: Vec<CacheUndo>,
    pub(crate) fv_cache: FastHashMap<(TermId, Vec<SymId>), Vec<SymId>>,
    pub(crate) provenance: Option<Box<ProvenanceTracker>>,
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
            active_fixes: Vec::new(),
            active_cap_fids: Vec::new(),
            fix_discovery: None,
            fix_trace: None,
            tx_journal_depth: 0,
            cache_journal: Vec::new(),
            fv_cache: FastHashMap::default(),
            provenance: None,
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

    pub(crate) fn consume_fuel(&mut self) -> Result<(), KernelError> {
        if let Some(rem) = &mut self.fuel_left {
            if *rem == 0 {
                return Err(KernelError::OutOfFuel);
            }
            *rem -= 1;
        }
        Ok(())
    }

    pub(crate) fn current_keypath(&self) -> Vec<Value> {
        let mut out = Vec::new();
        for ctx in &self.pure_stack {
            out.extend(ctx.keypath.iter().cloned());
        }
        out
    }

    /// Core explicit iterative stack-machine loop (zero native recursion).
    pub(crate) fn eval_term_internal(&mut self, root: TermId) -> Result<EvalOutcome, KernelError> {
        let mut frames: Vec<Frame> = Vec::new();
        let mut target = StepTarget::Eval(root);

        let outcome = loop {
            match target {
                StepTarget::Eval(term_id) => {
                    self.consume_fuel()?;
                    let Some(term) = self.arena.get(term_id) else {
                        break Err(KernelError::InvalidTerm(term_id));
                    };
                    match self.step_eval_term(term, &mut frames) {
                        Ok(next) => target = next,
                        Err(err) => break Err(err),
                    }
                }
                StepTarget::Apply(val) => {
                    let Some(frame) = frames.pop() else {
                        break Ok(EvalOutcome::Value(val));
                    };
                    match self.step_apply_frame(frame, val, &mut frames) {
                        Ok(FrameResult::Next(next)) => target = next,
                        Ok(FrameResult::Suspend(dep)) => break Ok(dep),
                        Err(err) => break Err(err),
                    }
                }
            }
        };

        while let Some(frame) = frames.pop() {
            match frame {
                Frame::RestoreBind { name, prev } => {
                    restore_env_binding(&mut self.env, name, prev);
                }
                Frame::RestoreEnv(saved) => {
                    self.env = saved;
                    self.active_cap_fids.pop();
                }
                _ => {}
            }
        }
        outcome
    }

    fn step_eval_term(
        &mut self,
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
            Term::App { callee, args } => {
                frames.push(Frame::AppCallee { args: args.clone() });
                Ok(StepTarget::Eval(*callee))
            }
            Term::Tuple(items) => start_seq(SeqKind::Tuple, items, frames),
            Term::KeyPath(items) => start_seq(SeqKind::KeyPath, items, frames),
            Term::Atom { name, payload } => start_seq(SeqKind::Atom(*name), payload, frames),
            Term::Record(fields) => {
                let names: Vec<SymId> = fields.iter().map(|(n, _)| *n).collect();
                let vals: Vec<TermId> = fields.iter().map(|(_, v)| *v).collect();
                start_seq(SeqKind::Record(names), &vals, frames)
            }
            Term::RecordWith { target, updates } => {
                let mut names = Vec::with_capacity(updates.len());
                let mut items = Vec::with_capacity(updates.len() + 1);
                items.push(*target);
                for &(n, v) in updates {
                    names.push(n);
                    items.push(v);
                }
                start_seq(SeqKind::RecordWith(names), &items, frames)
            }
            Term::Field { target, field } => {
                frames.push(Frame::FieldAccess { field: *field });
                Ok(StepTarget::Eval(*target))
            }
            Term::Prim { prim, args } => {
                if matches!(
                    prim,
                    Prim::TupleGet | Prim::At | Prim::MapGet | Prim::BytesGet
                ) && let [base_tid, idx_tid] = args.as_slice()
                    && let Some(Term::Var(var)) = self.arena.get(*base_tid)
                    && self.lookup_var_ref(*var).is_some()
                {
                    frames.push(Frame::VarIndex {
                        prim: *prim,
                        var: *var,
                    });
                    return Ok(StepTarget::Eval(*idx_tid));
                }
                start_seq(SeqKind::Prim(*prim), args, frames)
            }
            _ => self.step_eval_control(term, frames),
        }
    }

    fn step_eval_control(
        &mut self,
        term: &Term,
        frames: &mut Vec<Frame>,
    ) -> Result<StepTarget, KernelError> {
        match term {
            Term::Range {
                start,
                end,
                inclusive,
            } => {
                frames.push(Frame::RangeStart {
                    end: *end,
                    inclusive: *inclusive,
                });
                Ok(StepTarget::Eval(*start))
            }
            Term::If {
                cond,
                then_br,
                else_br,
            } => {
                frames.push(Frame::IfCond {
                    then_br: *then_br,
                    else_br: *else_br,
                });
                Ok(StepTarget::Eval(*cond))
            }
            Term::Else {
                expr,
                atoms,
                bind,
                fallback,
            } => {
                frames.push(Frame::ElseExpr {
                    atoms: atoms.clone(),
                    bind: *bind,
                    fallback: *fallback,
                });
                Ok(StepTarget::Eval(*expr))
            }
            Term::Match { scrutinee, arms } => {
                frames.push(Frame::MatchScrutinee { arms: arms.clone() });
                Ok(StepTarget::Eval(*scrutinee))
            }
            _ => self.step_eval_generator(term, frames),
        }
    }

    fn step_apply_frame(
        &mut self,
        frame: Frame,
        val: Value,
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
            Frame::LetValue { name, body } => {
                let prev = self.env.insert(name, val);
                frames.push(Frame::RestoreBind { name, prev });
                Ok(FrameResult::Next(StepTarget::Eval(body)))
            }
            Frame::IfCond { then_br, else_br } => match val {
                Value::Bool(true) => Ok(FrameResult::Next(StepTarget::Eval(then_br))),
                Value::Bool(false) => Ok(FrameResult::Next(StepTarget::Eval(else_br))),
                Value::Atom { .. } => Ok(FrameResult::Next(StepTarget::Apply(val))),
                _ => Err(KernelError::InvalidCondition { context: "if" }),
            },
            Frame::ElseExpr {
                atoms,
                bind,
                fallback,
            } => {
                if let Value::Atom { name, .. } = &val
                    && atoms.contains(name)
                {
                    if let Some(sym) = bind {
                        let prev = self.env.insert(sym, val);
                        frames.push(Frame::RestoreBind { name: sym, prev });
                    }
                    return Ok(FrameResult::Next(StepTarget::Eval(fallback)));
                }
                Ok(FrameResult::Next(StepTarget::Apply(val)))
            }
            Frame::MatchScrutinee { arms } => self.apply_match_frame(arms, &val, frames),
            Frame::FieldAccess { field } => match val {
                Value::Atom { .. } => Ok(FrameResult::Next(StepTarget::Apply(val))),
                Value::Record(mut fields) => fields
                    .remove(&field)
                    .map(|v| FrameResult::Next(StepTarget::Apply(v)))
                    .ok_or(KernelError::MissingField(field)),
                _ => Err(KernelError::MissingField(field)),
            },
            Frame::VarIndex { prim, var } => self.apply_var_index_fast(prim, var, val),
            Frame::RangeStart { end, inclusive } => apply_range_start(val, end, inclusive, frames),
            Frame::RangeEnd { start, inclusive } => apply_range_end(start, val, inclusive),
            Frame::SeqEval {
                kind,
                mut done,
                rest,
                next_idx,
            } => {
                done.push(val);
                if next_idx < rest.len() {
                    let next_term = rest[next_idx];
                    frames.push(Frame::SeqEval {
                        kind,
                        done,
                        rest,
                        next_idx: next_idx + 1,
                    });
                    return Ok(FrameResult::Next(StepTarget::Eval(next_term)));
                }
                self.finish_seq(kind, done, frames)
            }
            Frame::AppCallee { args } => self.apply_app_callee(val, args, frames),
            other => self.step_apply_generator_frame(other, val, frames),
        }
    }

    fn apply_match_frame(
        &mut self,
        arms: Vec<crate::term::MatchArm>,
        val: &Value,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, KernelError> {
        if self.in_fix_discovery() && value_contains_fix_pending(val) {
            return Ok(FrameResult::Next(StepTarget::Apply(fix_pending_atom())));
        }
        apply_match_arms(&mut self.env, arms, val, frames)
    }

    fn apply_app_callee(
        &mut self,
        val: Value,
        args: Vec<TermId>,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, KernelError> {
        if val.is_atom() {
            return Ok(FrameResult::Next(StepTarget::Apply(val)));
        }
        if args.is_empty() {
            return self.invoke_closure_frame(val, Vec::new(), frames);
        }
        let first = args[0];
        frames.push(Frame::SeqEval {
            kind: SeqKind::App(val),
            done: Vec::with_capacity(args.len()),
            rest: args,
            next_idx: 1,
        });
        Ok(FrameResult::Next(StepTarget::Eval(first)))
    }

    fn finish_seq(
        &mut self,
        kind: SeqKind,
        vals: Vec<Value>,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, KernelError> {
        match kind {
            SeqKind::Tuple => Ok(FrameResult::Next(StepTarget::Apply(Value::Tuple(vals)))),
            SeqKind::KeyPath => Ok(FrameResult::Next(StepTarget::Apply(Value::KeyPath(vals)))),
            SeqKind::Atom(name) => Ok(FrameResult::Next(StepTarget::Apply(Value::Atom {
                name,
                payload: vals,
            }))),
            SeqKind::Record(names) => {
                let map = names.into_iter().zip(vals).collect();
                Ok(FrameResult::Next(StepTarget::Apply(Value::Record(map))))
            }
            SeqKind::RecordWith(names) => crate::eval_frames::apply_record_with(names, vals),
            SeqKind::Prim(prim) => match self.eval_prim_dispatch(prim, vals)? {
                EvalOutcome::Value(v) => Ok(FrameResult::Next(StepTarget::Apply(v))),
                dep @ EvalOutcome::UndefinedDep { .. } => Ok(FrameResult::Suspend(dep)),
            },
            SeqKind::App(callee) => self.invoke_closure_frame(callee, vals, frames),
        }
    }
}

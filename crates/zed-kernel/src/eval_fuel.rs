//! Per-function and intra-SCC `@fuel(n)` runtime budget enforcement for
//! `zed-kernel` (`design/03-04 §4.5`, exact parity with native JIT/AOT).

use zed_hash::FastHashMap;
use zed_intern::SymId;

use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalSession, FrameResult, StepTarget};
use crate::eval_frames::{Frame, tail_reaches_restore_env};
use crate::fix_tx::restore_env_binding;
use crate::term::TermId;
use crate::value::Value;

/// Per-function `@fuel(n)` SCC metadata attached to a closure body [`TermId`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FuncFuelEntry {
    /// Dense strongly connected component ID shared by mutually recursive peers.
    pub scc_id: u32,
    /// Step budget allocated when entering this SCC from an external caller.
    pub limit: u64,
    /// Interned failure atom returned on exhaustion (e.g. `#fuelExhausted`).
    pub exhaust_atom: SymId,
}

/// Per-function and per-loop `@fuel(n)` runtime budget table for [`EvalSession`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FuncFuelTable {
    /// Maps a fueled function's closure body [`TermId`] to its SCC budget entry.
    pub fn_bodies: FastHashMap<TermId, FuncFuelEntry>,
    /// Maps a loop `step_fn` closure body [`TermId`] inside a fueled function to
    /// its owning SCC ID (charged on back-edges, zero on initial entry).
    pub loop_step_bodies: FastHashMap<TermId, u32>,
    /// Maps a `Term::Gen`'s `step` [`TermId`] defined inside a fueled function
    /// to its owning SCC ID (so unfueled helpers' `Term::Gen` are never charged).
    pub gen_terms: FastHashMap<TermId, u32>,
}

impl FuncFuelTable {
    /// Creates an empty per-function fuel table.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Returns `true` when neither functions, loops, nor gens carry `@fuel(n)` budgets.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.fn_bodies.is_empty() && self.loop_step_bodies.is_empty() && self.gen_terms.is_empty()
    }
}

#[derive(Clone, Copy, Debug)]
struct ActiveFuelScope {
    scc_id: u32,
    rem: u64,
    tripped: bool,
    exhaust_atom: SymId,
}

/// Active per-session `@fuel(n)` runtime stack stored boxed on [`EvalSession`].
#[derive(Clone, Debug)]
pub(crate) struct FuncFuelState {
    table: FuncFuelTable,
    scopes: Vec<ActiveFuelScope>,
}

impl FuncFuelState {
    pub(crate) fn new(table: FuncFuelTable) -> Self {
        Self {
            table,
            scopes: Vec::new(),
        }
    }
}

/// Result of checking per-function/SCC `@fuel(n)` on closure entry.
pub(crate) enum FuelCallAction {
    /// Normal closure invocation (allow tail-call reuse if caller is in tail position).
    Proceed,
    /// Entering a new fueled SCC or loop scope: caller must push `RestoreEnv` above `frame`.
    PushBoundary(Frame),
    /// Fuel exhausted: already unwound to the SCC entry boundary, yield `#fuelExhausted`.
    Exhausted(Value),
}

fn is_loop_backedge(frames: &[Frame], step_body: TermId) -> bool {
    let mut iter = frames.iter().rev();
    for frame in &mut iter {
        match frame {
            Frame::RestoreBind { .. } => continue,
            Frame::RestoreEnv(_) => break,
            _ => return false,
        }
    }
    matches!(iter.next(), Some(Frame::ExitLoopScope { step_body: s }) if *s == step_body)
}

impl EvalSession<'_, '_> {
    /// Attaches per-function/SCC `@fuel(n)` runtime budgets to this session.
    #[must_use]
    pub fn with_func_fuel(mut self, table: FuncFuelTable) -> Self {
        if !table.is_empty() {
            self.func_fuel = Some(Box::new(FuncFuelState::new(table)));
        }
        self
    }

    /// Invokes `callee` on `args`, enforcing per-function/SCC `@fuel(n)` budgets
    /// with exact native JIT/AOT step parity and `O(1)` tail-call stack usage.
    pub(crate) fn invoke_closure_with_fuel(
        &mut self,
        callee: Value,
        args: Vec<Value>,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, KernelError> {
        if callee.is_atom() {
            return Ok(FrameResult::Next(StepTarget::Apply(callee)));
        }
        let Ok(closure) = callee.into_closure() else {
            return Err(KernelError::NotCallable);
        };
        if closure.params.len() != args.len() {
            return Err(KernelError::ArityMismatch {
                expected: closure.params.len(),
                got: args.len(),
            });
        }
        let action = self.check_func_fuel_on_call(closure.body, frames);
        let boundary = match action {
            FuelCallAction::Exhausted(atom) => {
                return Ok(FrameResult::Next(StepTarget::Apply(atom)));
            }
            FuelCallAction::Proceed => None,
            FuelCallAction::PushBoundary(frame) => Some(frame),
        };
        let mut callee_env = closure.captures;
        for (param, arg) in closure.params.into_iter().zip(args) {
            callee_env.insert(param, arg);
        }
        if boundary.is_none() && tail_reaches_restore_env(frames) {
            while matches!(frames.last(), Some(Frame::RestoreBind { .. })) {
                frames.pop();
            }
            self.env = callee_env;
        } else {
            if let Some(bf) = boundary {
                frames.push(bf);
            }
            let saved = std::mem::replace(&mut self.env, callee_env);
            self.active_cap_fids.push(None);
            frames.push(Frame::RestoreEnv(saved));
        }
        Ok(FrameResult::Next(StepTarget::Eval(closure.body)))
    }

    fn check_func_fuel_on_call(&mut self, body: TermId, frames: &mut Vec<Frame>) -> FuelCallAction {
        let Some(state) = self.func_fuel.as_mut() else {
            return FuelCallAction::Proceed;
        };
        if let Some(&entry) = state.table.fn_bodies.get(&body) {
            if let Some(top) = state.scopes.last_mut()
                && top.scc_id == entry.scc_id
            {
                if top.tripped || top.rem == 0 {
                    top.tripped = true;
                    let atom = Value::atom(top.exhaust_atom);
                    let target_scc = top.scc_id;
                    self.unwind_to_fuel_scope(frames, target_scc);
                    return FuelCallAction::Exhausted(atom);
                }
                top.rem -= 1;
                return FuelCallAction::Proceed;
            }
            state.scopes.push(ActiveFuelScope {
                scc_id: entry.scc_id,
                rem: entry.limit,
                tripped: false,
                exhaust_atom: entry.exhaust_atom,
            });
            return FuelCallAction::PushBoundary(Frame::ExitFuelScope {
                scc_id: entry.scc_id,
            });
        }
        if let Some(&owner_scc) = state.table.loop_step_bodies.get(&body)
            && let Some(top) = state.scopes.last_mut()
            && top.scc_id == owner_scc
        {
            if is_loop_backedge(frames, body) {
                if top.tripped || top.rem == 0 {
                    top.tripped = true;
                    let atom = Value::atom(top.exhaust_atom);
                    self.unwind_to_fuel_scope(frames, owner_scc);
                    return FuelCallAction::Exhausted(atom);
                }
                top.rem -= 1;
                return FuelCallAction::Proceed;
            }
            return FuelCallAction::PushBoundary(Frame::ExitLoopScope { step_body: body });
        }
        FuelCallAction::Proceed
    }

    /// Charges one step against the active fueled SCC when stepping a `Term::Gen`
    /// registered under `step_tid` (leaving unfueled helpers' `Term::Gen` untouched).
    pub(crate) fn charge_active_scc_gen_step(&mut self, step_tid: TermId) -> Result<(), EvalBreak> {
        if let Some(state) = self.func_fuel.as_mut()
            && let Some(&owner_scc) = state.table.gen_terms.get(&step_tid)
            && let Some(top) = state.scopes.last_mut()
            && top.scc_id == owner_scc
        {
            if top.tripped || top.rem == 0 {
                top.tripped = true;
                return Err(EvalBreak::GenAtom(Value::atom(top.exhaust_atom)));
            }
            top.rem -= 1;
        }
        Ok(())
    }

    /// Returns the exhaustion atom if the active fueled SCC has tripped.
    pub(crate) fn tripped_fuel_atom(&self) -> Option<Value> {
        self.func_fuel
            .as_ref()
            .and_then(|st| st.scopes.last())
            .filter(|top| top.tripped)
            .map(|top| Value::atom(top.exhaust_atom))
    }

    /// If the active fueled SCC tripped during a `Term::Gen` step, unwinds `frames`
    /// straight to its `Frame::ExitFuelScope` boundary (bypassing inner `Term::Else`)
    /// and yields the `#fuelExhausted` atom to the SCC's caller.
    pub(crate) fn take_tripped_fuel_unwind(&mut self, frames: &mut Vec<Frame>) -> Option<Value> {
        let (scc_id, atom) = self
            .func_fuel
            .as_ref()
            .and_then(|st| st.scopes.last())
            .filter(|top| top.tripped)
            .map(|top| (top.scc_id, Value::atom(top.exhaust_atom)))?;
        self.unwind_to_fuel_scope(frames, scc_id);
        Some(atom)
    }

    pub(crate) fn pop_fuel_scope(&mut self, scc_id: u32) {
        if let Some(state) = self.func_fuel.as_mut()
            && state.scopes.last().is_some_and(|s| s.scc_id == scc_id)
        {
            state.scopes.pop();
        }
    }

    pub(crate) fn unwind_all_eval_frames(&mut self, frames: &mut Vec<Frame>) {
        while let Some(frame) = frames.pop() {
            self.unwind_single_frame(frame);
        }
    }

    fn unwind_to_fuel_scope(&mut self, frames: &mut Vec<Frame>, target_scc: u32) {
        while let Some(frame) = frames.pop() {
            let matched = matches!(frame, Frame::ExitFuelScope { scc_id } if scc_id == target_scc);
            self.unwind_single_frame(frame);
            if matched {
                break;
            }
        }
    }

    fn unwind_single_frame(&mut self, frame: Frame) {
        match frame {
            Frame::RestoreBind { name, prev } => {
                restore_env_binding(&mut self.env, name, prev);
            }
            Frame::RestoreEnv(saved) => {
                self.env = saved;
                self.active_cap_fids.pop();
            }
            Frame::PopPureCtx => {
                self.pop_pure_ctx();
            }
            Frame::FoldNested(st) => {
                self.unwind_nested_prov(st.pushed_steps);
            }
            Frame::ExitFuelScope { scc_id } => {
                self.pop_fuel_scope(scc_id);
            }
            _ => {}
        }
    }
}

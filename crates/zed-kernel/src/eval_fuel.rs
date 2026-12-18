//! Per-function and intra-SCC `@fuel(n)` runtime budget enforcement for
//! `zed-kernel` (`design/03-04 §4.5`, exact parity with native JIT/AOT).

use zed_hash::FastHashMap;
use zed_intern::SymId;

use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalOutcome, EvalSession, FrameResult, StepTarget};
use crate::eval_frames::{Frame, FuelBoundary, tail_reaches_restore_env};
use crate::eval_memo::MemoLookup;
use crate::fix_tx::restore_env_binding;
use crate::term::{Term, TermArena, TermId};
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

/// Active per-session `@fuel(n)` runtime stack stored boxed on [`EvalSession`]
/// with an `O(1)` `scope_idx` side map eliminating `O(D^2)` scans on deep nesting.
#[derive(Clone, Debug)]
pub(crate) struct FuncFuelState {
    table: FuncFuelTable,
    scopes: Vec<ActiveFuelScope>,
    scope_idx: FastHashMap<u32, usize>,
    current_scc: Option<u32>,
}

impl FuncFuelState {
    pub(crate) fn new(table: FuncFuelTable) -> Self {
        Self {
            table,
            scopes: Vec::new(),
            scope_idx: FastHashMap::default(),
            current_scc: None,
        }
    }

    fn scope_mut(&mut self, scc_id: u32) -> Option<&mut ActiveFuelScope> {
        let &idx = self.scope_idx.get(&scc_id)?;
        self.scopes.get_mut(idx)
    }

    fn scope_ref(&self, scc_id: u32) -> Option<&ActiveFuelScope> {
        let &idx = self.scope_idx.get(&scc_id)?;
        self.scopes.get(idx)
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

fn is_self_app(arena: &TermArena, tid: TermId) -> bool {
    matches!(
        arena.get(tid),
        Some(Term::App { callee, args })
            if args.len() == 1
                && matches!(
                    (arena.get(*callee), arena.get(args[0])),
                    (Some(Term::Var(a)), Some(Term::Var(b))) if a == b
                )
    )
}

fn is_z_eta_body(arena: &TermArena, tid: TermId) -> bool {
    is_self_app(arena, tid)
        || matches!(
            arena.get(tid),
            Some(Term::App { callee, .. }) if is_self_app(arena, *callee)
        )
}

/// Returns `true` when `body` is internal Z-combinator recursion plumbing
/// (`z_half`, `z_eta`, `z_thunk`, or a pure closure-pack generator) so
/// direct intra-SCC calls and `loop` back-edges preserve `current_scc` and
/// `O(1)` tail-call frame reuse without pushing spurious `AfterCall` barriers.
fn is_z_plumbing_body(arena: &TermArena, body: TermId) -> bool {
    match arena.get(body) {
        Some(Term::Lambda { .. }) => true,
        Some(Term::Tuple(es)) => es
            .iter()
            .all(|&e| matches!(arena.get(e), Some(Term::Lambda { .. }))),
        Some(Term::App { callee, args }) => {
            is_z_eta_body(arena, body)
                || (args.len() == 1
                    && matches!(arena.get(*callee), Some(Term::Var(_)))
                    && matches!(
                        arena.get(args[0]),
                        Some(Term::Lambda { body: b, .. }) if is_z_eta_body(arena, *b)
                    ))
        }
        _ => false,
    }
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
        let memo_store =
            match self.lookup_memo_call_with_captures(closure.body, &closure.captures, &args) {
                MemoLookup::Hit(cached) => return Ok(FrameResult::Next(StepTarget::Apply(cached))),
                MemoLookup::Miss { fn_id, key_digest } => {
                    Some(Frame::MemoStore { fn_id, key_digest })
                }
                MemoLookup::NotMemoized | MemoLookup::Skip => None,
            };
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
            if self.value_trace.is_some() {
                self.trace_var_bind(param, &arg);
            }
            callee_env.insert(param, arg);
        }
        if boundary.is_none() && memo_store.is_none() && tail_reaches_restore_env(frames) {
            while matches!(frames.last(), Some(Frame::RestoreBind { .. })) {
                frames.pop();
            }
            self.env = callee_env;
        } else {
            if let Some(bf) = boundary {
                frames.push(bf);
            }
            if let Some(ms) = memo_store {
                frames.push(ms);
            }
            let saved = std::mem::replace(&mut self.env, callee_env);
            self.active_cap_fids.push(None);
            frames.push(Frame::RestoreEnv(saved));
        }
        Ok(FrameResult::Next(StepTarget::Eval(closure.body)))
    }

    /// Invokes a closure directly from collection/family/fold helpers (`order`,
    /// `chunkBy`, `scan`, `join`, `discard`) with full `@fuel(n)` scope entry,
    /// re-entry accounting, `@memoized` lookup/store, and `current_scc` isolation.
    pub(crate) fn apply_closure_with_fuel(
        &mut self,
        callee: Value,
        args: Vec<Value>,
    ) -> Result<EvalOutcome, KernelError> {
        if callee.is_atom() {
            return Ok(EvalOutcome::Value(callee));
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
        let memo_miss =
            match self.lookup_memo_call_with_captures(closure.body, &closure.captures, &args) {
                MemoLookup::Hit(cached) => return Ok(EvalOutcome::Value(cached)),
                MemoLookup::Miss { fn_id, key_digest } => Some((fn_id, key_digest)),
                MemoLookup::NotMemoized | MemoLookup::Skip => None,
            };
        let prev_scc = self.swap_fuel_scc(None);
        let mut dummy_frames = Vec::new();
        let boundary = match self.check_func_fuel_on_call(closure.body, &mut dummy_frames) {
            FuelCallAction::Exhausted(atom) => {
                self.swap_fuel_scc(prev_scc);
                return Ok(EvalOutcome::Value(atom));
            }
            FuelCallAction::Proceed => None,
            FuelCallAction::PushBoundary(frame) => Some(frame),
        };
        let mut callee_env = closure.captures;
        for (param, arg) in closure.params.into_iter().zip(args) {
            if self.value_trace.is_some() {
                self.trace_var_bind(param, &arg);
            }
            callee_env.insert(param, arg);
        }
        let saved = std::mem::replace(&mut self.env, callee_env);
        self.active_cap_fids.push(None);
        let outcome = self.eval_term_internal(closure.body);
        self.active_cap_fids.pop();
        self.env = saved;
        if let (Some((fn_id, key_digest)), Ok(EvalOutcome::Value(val))) = (memo_miss, &outcome) {
            self.store_memo_result(fn_id, key_digest, val);
        }
        if let Some(Frame::FuelBoundary(b)) = boundary {
            self.exit_fuel_boundary(b);
        }
        self.swap_fuel_scc(prev_scc);
        outcome
    }

    fn check_func_fuel_on_call(&mut self, body: TermId, frames: &mut Vec<Frame>) -> FuelCallAction {
        let Some(state) = self.func_fuel.as_mut() else {
            return FuelCallAction::Proceed;
        };
        let caller_scc = state.current_scc;
        if let Some(&entry) = state.table.fn_bodies.get(&body) {
            if let Some(scope) = state.scope_mut(entry.scc_id) {
                if scope.tripped || scope.rem == 0 {
                    scope.tripped = true;
                    let atom = Value::atom(scope.exhaust_atom);
                    let target_scc = scope.scc_id;
                    if caller_scc == Some(target_scc) {
                        self.unwind_current_scc_activation(frames, target_scc);
                    }
                    return FuelCallAction::Exhausted(atom);
                }
                scope.rem -= 1;
                if caller_scc == Some(entry.scc_id) {
                    return FuelCallAction::Proceed;
                }
                state.current_scc = Some(entry.scc_id);
                return FuelCallAction::PushBoundary(Frame::FuelBoundary(
                    FuelBoundary::ExitReentry {
                        scc_id: entry.scc_id,
                        prev_scc: caller_scc,
                    },
                ));
            }
            let idx = state.scopes.len();
            state.scopes.push(ActiveFuelScope {
                scc_id: entry.scc_id,
                rem: entry.limit,
                tripped: false,
                exhaust_atom: entry.exhaust_atom,
            });
            state.scope_idx.insert(entry.scc_id, idx);
            state.current_scc = Some(entry.scc_id);
            return FuelCallAction::PushBoundary(Frame::FuelBoundary(FuelBoundary::ExitScope {
                scc_id: entry.scc_id,
                prev_scc: caller_scc,
            }));
        }
        if let Some(&owner_scc) = state.table.loop_step_bodies.get(&body)
            && let Some(scope) = state.scope_mut(owner_scc)
        {
            if is_loop_backedge(frames, body) {
                if scope.tripped || scope.rem == 0 {
                    scope.tripped = true;
                    let atom = Value::atom(scope.exhaust_atom);
                    self.unwind_current_scc_activation(frames, owner_scc);
                    return FuelCallAction::Exhausted(atom);
                }
                scope.rem -= 1;
                return FuelCallAction::Proceed;
            }
            return FuelCallAction::PushBoundary(Frame::ExitLoopScope { step_body: body });
        }
        if let Some(scc_id) = caller_scc
            && !is_z_plumbing_body(self.arena, body)
        {
            state.current_scc = None;
            return FuelCallAction::PushBoundary(Frame::FuelBoundary(FuelBoundary::AfterCall {
                caller_scc: scc_id,
            }));
        }
        FuelCallAction::Proceed
    }

    /// Charges one step against the active fueled SCC when stepping a `Term::Gen`
    /// registered under `step_tid` (leaving unfueled helpers' `Term::Gen` untouched).
    pub(crate) fn charge_active_scc_gen_step(&mut self, step_tid: TermId) -> Result<(), EvalBreak> {
        if let Some(state) = self.func_fuel.as_mut()
            && let Some(&owner_scc) = state.table.gen_terms.get(&step_tid)
            && let Some(scope) = state.scope_mut(owner_scc)
        {
            if scope.tripped || scope.rem == 0 {
                scope.tripped = true;
                return Err(EvalBreak::GenAtom(Value::atom(scope.exhaust_atom)));
            }
            scope.rem -= 1;
        }
        Ok(())
    }

    /// Returns `true` if any active `@fuel(n)` SCC scope on the call stack has tripped.
    pub(crate) fn any_fuel_scope_tripped(&self) -> bool {
        self.func_fuel
            .as_ref()
            .is_some_and(|st| st.scopes.iter().any(|s| s.tripped))
    }

    /// Returns the exhaustion atom if the currently executing fueled SCC frame has tripped.
    pub(crate) fn tripped_fuel_atom(&self) -> Option<Value> {
        let state = self.func_fuel.as_ref()?;
        let cur = state.current_scc?;
        state
            .scope_ref(cur)
            .filter(|s| s.tripped)
            .map(|s| Value::atom(s.exhaust_atom))
    }

    /// If the currently executing fueled SCC frame has tripped (after a non-SCC call
    /// or `Term::Gen` step), unwinds `frames` straight to its enclosing activation
    /// boundary (`ExitScope` or `ExitReentry`, bypassing inner `Term::Else` inside
    /// the fueled SCC itself) and yields `#fuelExhausted`.
    pub(crate) fn take_tripped_fuel_unwind(&mut self, frames: &mut Vec<Frame>) -> Option<Value> {
        let (scc_id, atom) = {
            let state = self.func_fuel.as_ref()?;
            let cur = state.current_scc?;
            state
                .scope_ref(cur)
                .filter(|s| s.tripped)
                .map(|s| (s.scc_id, Value::atom(s.exhaust_atom)))?
        };
        self.unwind_current_scc_activation(frames, scc_id);
        Some(atom)
    }

    pub(crate) fn swap_fuel_scc(&mut self, next: Option<u32>) -> Option<u32> {
        self.func_fuel
            .as_mut()
            .and_then(|st| std::mem::replace(&mut st.current_scc, next))
    }

    pub(crate) fn exit_fuel_boundary(&mut self, boundary: FuelBoundary) {
        match boundary {
            FuelBoundary::ExitScope { scc_id, prev_scc } => {
                self.pop_fuel_scope(scc_id);
                self.restore_fuel_scc(prev_scc);
            }
            FuelBoundary::ExitReentry { prev_scc, .. } => {
                self.restore_fuel_scc(prev_scc);
            }
            FuelBoundary::AfterCall { caller_scc } => {
                self.restore_fuel_scc(Some(caller_scc));
            }
        }
    }

    fn restore_fuel_scc(&mut self, prev: Option<u32>) {
        if let Some(state) = self.func_fuel.as_mut() {
            state.current_scc = prev;
        }
    }

    fn pop_fuel_scope(&mut self, scc_id: u32) {
        if let Some(state) = self.func_fuel.as_mut()
            && state.scopes.last().is_some_and(|s| s.scc_id == scc_id)
        {
            state.scopes.pop();
            state.scope_idx.remove(&scc_id);
        }
    }

    pub(crate) fn unwind_all_eval_frames(&mut self, frames: &mut Vec<Frame>) {
        while let Some(frame) = frames.pop() {
            self.unwind_single_frame(frame);
        }
    }

    fn unwind_current_scc_activation(&mut self, frames: &mut Vec<Frame>, target_scc: u32) {
        while let Some(frame) = frames.pop() {
            let matched = matches!(
                frame,
                Frame::FuelBoundary(
                    FuelBoundary::ExitScope { scc_id, .. }
                        | FuelBoundary::ExitReentry { scc_id, .. }
                ) if scc_id == target_scc
            );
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
            Frame::FuelBoundary(boundary) => {
                self.exit_fuel_boundary(boundary);
            }
            _ => {}
        }
    }
}

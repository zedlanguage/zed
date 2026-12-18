//! Stack frames, sequence helpers, range constructors, and iterative pattern
//! matching for the kernel evaluator.

use std::collections::BTreeMap;

use zed_intern::SymId;

use crate::error::{BuiltinAtoms, KernelError};
use crate::eval::{EvalOutcome, EvalSession, FoldOpEval, FrameResult, StepTarget};
use crate::eval_fold_trampoline::{FoldFlatState, FoldNestedState};
use crate::eval_trampoline::{CursorPredState, GroupStepState, LatticeFixState};
use crate::family::LazyFamilyNode;
use crate::term::{
    DiscardMode, FixKind, FoldOp, FoldPolicy, GuardPos, MatchArm, ParBoolOp, ParForkJoinMode,
    Pattern, Prim, ReindexWitness, Term, TermArena, TermId,
};
use crate::value::{FamilyId, IntRange, Value, merge_failure_atoms, surface_eq};

/// Internal control-flow break propagated via `?` through family demand,
/// cursors, materialization, folds, `gen`, and `fix`.
pub(crate) enum EvalBreak {
    /// Hard runtime error.
    Err(KernelError),
    /// Suspended on an undefined entry of an active definedness `fix` family.
    UndefinedDep { fix_id: FamilyId, key: Value },
    /// A `Gen` guard yielded a failure atom that bubbles out of family consumers.
    GenAtom(Value),
}

impl From<KernelError> for EvalBreak {
    fn from(err: KernelError) -> Self {
        Self::Err(err)
    }
}

pub(crate) fn break_to_outcome(
    res: Result<EvalOutcome, EvalBreak>,
) -> Result<EvalOutcome, KernelError> {
    match res {
        Ok(out) => Ok(out),
        Err(EvalBreak::Err(err)) => Err(err),
        Err(EvalBreak::UndefinedDep { fix_id, key }) => {
            Ok(EvalOutcome::UndefinedDep { fix_id, key })
        }
        Err(EvalBreak::GenAtom(atom)) => Ok(EvalOutcome::Value(atom)),
    }
}

pub(crate) fn break_to_frame_result(
    res: Result<FrameResult, EvalBreak>,
) -> Result<FrameResult, KernelError> {
    match res {
        Ok(fr) => Ok(fr),
        Err(EvalBreak::Err(err)) => Err(err),
        Err(EvalBreak::UndefinedDep { fix_id, key }) => {
            Ok(FrameResult::Suspend(EvalOutcome::UndefinedDep {
                fix_id,
                key,
            }))
        }
        Err(EvalBreak::GenAtom(atom)) => Ok(FrameResult::Next(StepTarget::Apply(atom))),
    }
}

/// Fuel scope / call boundary marker on the kernel evaluation stack (`R4-R7-U5`).
#[derive(Clone, Copy, Debug)]
pub(crate) enum FuelBoundary {
    /// Exits a freshly opened `@fuel(n)` SCC scope and restores caller SCC ownership.
    ExitScope { scc_id: u32, prev_scc: Option<u32> },
    /// Exits a re-entrant activation of an already-active `@fuel(n)` SCC without
    /// popping the outer scope, restoring caller SCC ownership.
    ExitReentry { scc_id: u32, prev_scc: Option<u32> },
    /// Post-call barrier pushed when a fueled SCC frame invokes a non-intra-SCC
    /// callee; restores `caller_scc` so `take_tripped_fuel_unwind` aborts `caller_scc`
    /// if its scope tripped during the call (matching native `emit_post_non_scc_fuel_check`).
    AfterCall { caller_scc: u32 },
}

pub(crate) enum Frame {
    RestoreBind {
        name: SymId,
        prev: Option<Value>,
    },
    RestoreEnv(BTreeMap<SymId, Value>),
    FuelBoundary(FuelBoundary),
    MemoStore {
        fn_id: u32,
        key_digest: zed_hash::Digest,
    },
    ExitLoopScope {
        step_body: TermId,
    },
    PopPureCtx,
    LetValue {
        name: SymId,
        body: TermId,
    },
    IfCond {
        then_br: TermId,
        else_br: TermId,
    },
    ParBool {
        op: ParBoolOp,
        full_scan: bool,
        tid: TermId,
        next_idx: usize,
        acc_bool: bool,
        first_atom: Option<Value>,
    },
    ParFork {
        join_mode: ParForkJoinMode,
        tid: TermId,
        next_idx: usize,
        results: Vec<Value>,
    },
    DagSchedule {
        tid: TermId,
        cur_idx: usize,
        bind: SymId,
    },
    ElseExpr {
        tid: TermId,
    },
    MatchScrutinee {
        tid: TermId,
    },
    FieldAccess {
        field: SymId,
    },
    VarIndex {
        prim: Prim,
        var: SymId,
    },
    RangeStart {
        end: Option<TermId>,
        inclusive: bool,
    },
    RangeEnd {
        start: Value,
        inclusive: bool,
    },
    SeqEval {
        tid: TermId,
        callee: Option<Value>,
        done: Vec<Value>,
        next_idx: usize,
    },
    AppCallee {
        tid: TermId,
    },
    RefineWait(Value),
    CursorPred(Box<CursorPredState>),
    GroupStep(Box<GroupStepState>),
    FoldFlat(Box<FoldFlatState>),
    FoldNested(Box<FoldNestedState>),
    LatticeStep(Box<LatticeFixState>),
    LatticeJoin(Box<LatticeFixState>),
    FamDomain {
        key_var: SymId,
        body: TermId,
    },
    ReindexSource {
        key_var: SymId,
        val_var: Option<SymId>,
        new_key: TermId,
        new_val: Option<TermId>,
        witness: ReindexWitness,
    },
    DiscardSource {
        key_var: SymId,
        val_var: SymId,
        pred: TermId,
        mode: DiscardMode,
    },
    FoldSource {
        fold_tid: TermId,
        op: FoldOp,
        identity: Option<TermId>,
        depth: u32,
        policy: FoldPolicy,
    },
    FoldOpVal {
        fold_tid: TermId,
        source: Value,
        consumes_atoms: bool,
        identity: Option<TermId>,
        depth: u32,
        policy: FoldPolicy,
    },
    FoldIdentity {
        fold_tid: TermId,
        source: Value,
        op_kind: FoldOpEval,
        depth: u32,
        policy: FoldPolicy,
    },
    FixInit {
        self_var: SymId,
        step: TermId,
        kind: FixKind,
    },
    FixAux {
        self_var: SymId,
        init_val: Value,
        step: TermId,
        kind: FixKind,
    },
    GenInit {
        state_var: SymId,
        step_var: Option<SymId>,
        step: TermId,
        guard: TermId,
        guard_pos: GuardPos,
    },
    PortRead {
        port: SymId,
    },
    PortLookupKey {
        port: SymId,
    },
    PortPushKey {
        port: SymId,
        value_term: TermId,
    },
    PortPushVal {
        port: SymId,
        key: Option<Value>,
    },
    PortSyncArgs {
        port: SymId,
        op: u32,
    },
}

pub(crate) fn seq_term_len_and_item(
    arena: &TermArena,
    tid: TermId,
    idx: usize,
) -> (usize, Option<TermId>) {
    match arena.get(tid) {
        Some(
            Term::Tuple(xs)
            | Term::KeyPath(xs)
            | Term::Atom { payload: xs, .. }
            | Term::Prim { args: xs, .. }
            | Term::App { args: xs, .. },
        ) => (xs.len(), xs.get(idx).copied()),
        Some(Term::Record(fields)) => (fields.len(), fields.get(idx).map(|(_, v)| *v)),
        Some(Term::RecordWith { target, updates }) => {
            let item = if idx == 0 {
                Some(*target)
            } else {
                updates.get(idx - 1).map(|(_, v)| *v)
            };
            (updates.len() + 1, item)
        }
        _ => (0, None),
    }
}

pub(crate) fn start_seq_term(
    arena: &TermArena,
    tid: TermId,
    callee: Option<Value>,
    frames: &mut Vec<Frame>,
) -> Result<StepTarget, KernelError> {
    let (len, first_opt) = seq_term_len_and_item(arena, tid, 0);
    if let Some(first) = first_opt {
        frames.push(Frame::SeqEval {
            tid,
            callee,
            done: Vec::with_capacity(len),
            next_idx: 1,
        });
        return Ok(StepTarget::Eval(first));
    }
    match arena.get(tid) {
        Some(Term::Tuple(_)) => Ok(StepTarget::Apply(Value::Tuple(Vec::new()))),
        Some(Term::KeyPath(_)) => Ok(StepTarget::Apply(Value::KeyPath(Vec::new()))),
        Some(Term::Atom { name, .. }) => Ok(StepTarget::Apply(Value::atom(*name))),
        Some(Term::Record(_)) => Ok(StepTarget::Apply(Value::Record(BTreeMap::new()))),
        Some(Term::Prim { prim, .. }) => match prim {
            Prim::MapMake | Prim::SetMake => Ok(StepTarget::Apply(Value::Family(BTreeMap::new()))),
            Prim::BytesMake => Ok(StepTarget::Apply(Value::Bytes(Vec::new()))),
            Prim::IntervalSetMake => Ok(StepTarget::Apply(Value::IntervalSet(Vec::new()))),
            _ => Err(KernelError::TypeMismatch { prim: *prim }),
        },
        _ => Err(KernelError::NotCallable),
    }
}

pub(crate) fn tail_reaches_restore_env(frames: &[Frame]) -> bool {
    for frame in frames.iter().rev() {
        match frame {
            Frame::RestoreBind { .. } => continue,
            Frame::RestoreEnv(_) => return true,
            _ => return false,
        }
    }
    false
}

pub(crate) fn apply_range_start(
    val: Value,
    end: Option<TermId>,
    inclusive: bool,
    frames: &mut Vec<Frame>,
) -> Result<FrameResult, KernelError> {
    if let Some(end_term) = end {
        frames.push(Frame::RangeEnd {
            start: val,
            inclusive,
        });
        return Ok(FrameResult::Next(StepTarget::Eval(end_term)));
    }
    if val.is_atom() {
        return Ok(FrameResult::Next(StepTarget::Apply(val)));
    }
    let start = val
        .into_int()
        .map_err(|_| KernelError::TypeMismatch { prim: Prim::Lt })?;
    Ok(FrameResult::Next(StepTarget::Apply(Value::Range(
        IntRange::open(start),
    ))))
}

pub(crate) fn range_end(
    start: Value,
    val: Value,
    inclusive: bool,
    atoms: BuiltinAtoms,
) -> Result<FrameResult, KernelError> {
    if start.is_atom() || val.is_atom() {
        let mut found = Vec::new();
        for v in [start, val] {
            match v {
                Value::Atom { .. } => found.push(v),
                Value::Int(_) => {}
                _ => return Err(KernelError::TypeMismatch { prim: Prim::Lt }),
            }
        }
        return Ok(FrameResult::Next(StepTarget::Apply(merge_failure_atoms(
            found, atoms,
        ))));
    }
    let lo = start
        .into_int()
        .map_err(|_| KernelError::TypeMismatch { prim: Prim::Lt })?;
    let hi = val
        .into_int()
        .map_err(|_| KernelError::TypeMismatch { prim: Prim::Lt })?;
    let range = if inclusive {
        IntRange::closed(lo, hi)
    } else {
        IntRange::half_open(lo, hi)
    };
    Ok(FrameResult::Next(StepTarget::Apply(Value::Range(range))))
}

pub(crate) fn apply_match_arms(
    env: &mut BTreeMap<SymId, Value>,
    families: &crate::family::FamilyArena,
    arms: &[MatchArm],
    val: &Value,
    frames: &mut Vec<Frame>,
) -> Result<FrameResult, KernelError> {
    for arm in arms {
        let mut bindings = Vec::new();
        if match_pattern(&arm.pattern, val, families, &mut bindings) {
            for (sym, bval) in bindings {
                let prev = env.insert(sym, bval);
                frames.push(Frame::RestoreBind { name: sym, prev });
            }
            return Ok(FrameResult::Next(StepTarget::Eval(arm.body)));
        }
    }
    Err(KernelError::NonExhaustiveMatch)
}

fn match_pattern(
    pattern: &Pattern,
    value: &Value,
    families: &crate::family::FamilyArena,
    bindings: &mut Vec<(SymId, Value)>,
) -> bool {
    let mut work: Vec<(&Pattern, &Value)> = vec![(pattern, value)];
    while let Some((pat, val)) = work.pop() {
        match pat {
            Pattern::Wildcard => {}
            Pattern::Bind(sym) => bindings.push((*sym, val.clone())),
            Pattern::Lit(lit) => {
                let eq = match (lit, val) {
                    (Value::Tuple(_), Value::Lazy(fid)) => families
                        .pvec_root(*fid)
                        .is_some_and(|r| surface_eq(lit, &Value::Tuple(families.pvecs.to_vec(r)))),
                    (Value::Bytes(_), Value::Lazy(fid)) => families
                        .pbytes_root(*fid)
                        .is_some_and(|r| surface_eq(lit, &Value::Bytes(families.pbytes.to_vec(r)))),
                    (Value::Family(_), Value::Lazy(fid)) => match families.get(*fid) {
                        Some(LazyFamilyNode::PMap { root }) => {
                            surface_eq(lit, &Value::Family(families.pmaps.to_btree(*root)))
                        }
                        _ => false,
                    },
                    _ => surface_eq(lit, val),
                };
                if !eq {
                    return false;
                }
            }
            Pattern::AnyAtom(maybe_sym) => {
                if !val.is_atom() {
                    return false;
                }
                if let Some(sym) = maybe_sym {
                    bindings.push((*sym, val.clone()));
                }
            }
            Pattern::Atom { name, payload } => {
                let Value::Atom {
                    name: vn,
                    payload: vp,
                } = val
                else {
                    return false;
                };
                if name != vn || !Pattern::match_payload(payload, vp, bindings, &mut work) {
                    return false;
                }
            }
            Pattern::Tuple(pats) => match val {
                Value::Tuple(vals) => {
                    if pats.len() != vals.len() {
                        return false;
                    }
                    for (sp, sv) in pats.iter().zip(vals.iter()).rev() {
                        work.push((sp, sv));
                    }
                }
                Value::Lazy(fid) => {
                    let Some(root) = families.pvec_root(*fid) else {
                        return false;
                    };
                    if pats.len() != families.pvecs.len(root) {
                        return false;
                    }
                    for (idx, sp) in pats.iter().enumerate().rev() {
                        let Some(sv) = families.pvecs.get(root, idx) else {
                            return false;
                        };
                        work.push((sp, sv));
                    }
                }
                _ => return false,
            },
        }
    }
    true
}

impl EvalSession<'_, '_> {
    pub(crate) fn invoke_closure_frame(
        &mut self,
        callee: Value,
        args: Vec<Value>,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, KernelError> {
        self.invoke_closure_with_fuel(callee, args, frames)
    }

    /// Calls a closure value directly from family/fold/fix/collection helpers
    /// with full `@fuel(n)` SCC scope entry/re-entry enforcement (`R4-R7-U5`).
    pub(crate) fn apply_value_call(
        &mut self,
        callee: Value,
        args: Vec<Value>,
    ) -> Result<EvalOutcome, KernelError> {
        self.apply_closure_with_fuel(callee, args)
    }
}

pub(crate) fn apply_record_with(
    updates: &[(SymId, TermId)],
    vals: Vec<Value>,
) -> Result<FrameResult, KernelError> {
    let mut iter = vals.into_iter();
    let fallback_sym = updates.first().map_or(SymId(0), |&(n, _)| n);
    let mut base = iter.next().ok_or(KernelError::MissingField(fallback_sym))?;
    match base {
        Value::Atom { .. } => Ok(FrameResult::Next(StepTarget::Apply(base))),
        Value::Record(ref mut map) => {
            for (&(name, _), val) in updates.iter().zip(iter) {
                *map.get_mut(&name).ok_or(KernelError::MissingField(name))? = val;
            }
            Ok(FrameResult::Next(StepTarget::Apply(base)))
        }
        _ => Err(KernelError::MissingField(fallback_sym)),
    }
}

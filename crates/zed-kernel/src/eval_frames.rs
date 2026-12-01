//! Stack frames, sequence helpers, range constructors, and iterative pattern
//! matching for the kernel evaluator.

use std::collections::BTreeMap;

use zed_intern::SymId;

use crate::error::KernelError;
use crate::eval::{EvalOutcome, EvalSession, FoldOpEval, FrameResult, StepTarget};
use crate::term::{
    DiscardMode, FixKind, FoldOp, FoldPolicy, GuardPos, MatchArm, Pattern, Prim, ReindexWitness,
    TermId,
};
use crate::value::{FamilyId, IntRange, Value, surface_eq};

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

pub(crate) enum Frame {
    RestoreBind {
        name: SymId,
        prev: Option<Value>,
    },
    RestoreEnv(BTreeMap<SymId, Value>),
    LetValue {
        name: SymId,
        body: TermId,
    },
    IfCond {
        then_br: TermId,
        else_br: TermId,
    },
    ElseExpr {
        atoms: Vec<SymId>,
        bind: Option<SymId>,
        fallback: TermId,
    },
    MatchScrutinee {
        arms: Vec<MatchArm>,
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
        kind: SeqKind,
        done: Vec<Value>,
        rest: Vec<TermId>,
        next_idx: usize,
    },
    AppCallee {
        args: Vec<TermId>,
    },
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
}

pub(crate) enum SeqKind {
    Tuple,
    KeyPath,
    Atom(SymId),
    Record(Vec<SymId>),
    RecordWith(Vec<SymId>),
    Prim(Prim),
    App(Value),
}

pub(crate) fn start_seq(
    kind: SeqKind,
    items: &[TermId],
    frames: &mut Vec<Frame>,
) -> Result<StepTarget, KernelError> {
    if items.is_empty() {
        return match kind {
            SeqKind::Tuple => Ok(StepTarget::Apply(Value::Tuple(Vec::new()))),
            SeqKind::KeyPath => Ok(StepTarget::Apply(Value::KeyPath(Vec::new()))),
            SeqKind::Atom(name) => Ok(StepTarget::Apply(Value::atom(name))),
            SeqKind::Record(_) | SeqKind::RecordWith(_) => {
                Ok(StepTarget::Apply(Value::Record(BTreeMap::new())))
            }
            SeqKind::Prim(Prim::MapMake | Prim::SetMake) => {
                Ok(StepTarget::Apply(Value::Family(BTreeMap::new())))
            }
            SeqKind::Prim(Prim::BytesMake) => Ok(StepTarget::Apply(Value::Bytes(Vec::new()))),
            SeqKind::Prim(prim) => Err(KernelError::TypeMismatch { prim }),
            SeqKind::App(_) => Err(KernelError::NotCallable),
        };
    }
    let first = items[0];
    frames.push(Frame::SeqEval {
        kind,
        done: Vec::with_capacity(items.len()),
        rest: items.to_vec(),
        next_idx: 1,
    });
    Ok(StepTarget::Eval(first))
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
    if val.is_atom() {
        return Ok(FrameResult::Next(StepTarget::Apply(val)));
    }
    let Ok(start) = val.into_int() else {
        return Err(KernelError::TypeMismatch { prim: Prim::Lt });
    };
    match end {
        None => Ok(FrameResult::Next(StepTarget::Apply(Value::Range(
            IntRange::open(start),
        )))),
        Some(end_term) => {
            frames.push(Frame::RangeEnd {
                start: Value::Int(start),
                inclusive,
            });
            Ok(FrameResult::Next(StepTarget::Eval(end_term)))
        }
    }
}

pub(crate) fn apply_range_end(
    start: Value,
    val: Value,
    inclusive: bool,
) -> Result<FrameResult, KernelError> {
    if val.is_atom() {
        return Ok(FrameResult::Next(StepTarget::Apply(val)));
    }
    let (Ok(lo), Ok(hi)) = (start.into_int(), val.into_int()) else {
        return Err(KernelError::TypeMismatch { prim: Prim::Lt });
    };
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
    arms: Vec<MatchArm>,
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
                if name != vn || payload.len() != vp.len() {
                    return false;
                }
                for (sp, sv) in payload.iter().zip(vp.iter()).rev() {
                    work.push((sp, sv));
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
        let mut callee_env = closure.captures;
        for (param, arg) in closure.params.into_iter().zip(args) {
            callee_env.insert(param, arg);
        }
        if tail_reaches_restore_env(frames) {
            while matches!(frames.last(), Some(Frame::RestoreBind { .. })) {
                frames.pop();
            }
            self.env = callee_env;
        } else {
            let saved = std::mem::replace(&mut self.env, callee_env);
            self.active_cap_fids.push(None);
            frames.push(Frame::RestoreEnv(saved));
        }
        Ok(FrameResult::Next(StepTarget::Eval(closure.body)))
    }

    /// Calls a closure value directly from family/fold/fix helpers.
    pub(crate) fn apply_value_call(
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
        let mut callee_env = closure.captures;
        for (param, arg) in closure.params.into_iter().zip(args) {
            callee_env.insert(param, arg);
        }
        let saved = std::mem::replace(&mut self.env, callee_env);
        self.active_cap_fids.push(None);
        let outcome = self.eval_term_internal(closure.body);
        self.active_cap_fids.pop();
        self.env = saved;
        outcome
    }
}

pub(crate) fn apply_record_with(
    names: Vec<SymId>,
    vals: Vec<Value>,
) -> Result<FrameResult, KernelError> {
    let mut iter = vals.into_iter();
    let Some(base) = iter.next() else {
        return Err(KernelError::MissingField(
            names.first().copied().unwrap_or(SymId(0)),
        ));
    };
    let mut base = base;
    match base {
        Value::Atom { .. } => Ok(FrameResult::Next(StepTarget::Apply(base))),
        Value::Record(ref mut map) => {
            for (name, val) in names.into_iter().zip(iter) {
                map.insert(name, val);
            }
            Ok(FrameResult::Next(StepTarget::Apply(base)))
        }
        _ => Err(KernelError::MissingField(
            names.first().copied().unwrap_or(SymId(0)),
        )),
    }
}

//! Flat-trampoline evaluation frames for higher-order primitives (`Refine`,
//! `Find`, `Any`, `All`, `Group`) and monotone lattice `fix` (zero native Rust
//! recursion across arbitrary closure re-entry depth).

use std::collections::BTreeMap;

use zed_intern::SymId;
use zed_num::Int;

use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalSession, FrameResult, StepTarget, break_to_frame_result};
use crate::eval_frames::Frame;
use crate::family::LazyFamilyNode;
use crate::family_prims::propagate_two_atoms;
use crate::family_stream::StreamCursor;
use crate::fix_tx::{fix_pending_atom, value_contains_fix_pending};
use crate::port::PureRegionKind;
use crate::term::{Prim, TermId};
use crate::value::{FamilyId, IntRange, Value};

#[derive(Clone, Copy)]
pub(crate) enum CursorPredMode {
    Find,
    Any,
    All,
}

impl CursorPredMode {
    const fn prim(self) -> Prim {
        match self {
            Self::Find => Prim::Find,
            Self::Any => Prim::Any,
            Self::All => Prim::All,
        }
    }
}

pub(crate) struct CursorPredState {
    pub(crate) mode: CursorPredMode,
    pub(crate) cursor: StreamCursor,
    pub(crate) pred: Value,
    pub(crate) two_arg: bool,
    pub(crate) cur_val: Value,
}

pub(crate) struct GroupStepState {
    pub(crate) iter: std::collections::btree_map::IntoIter<Value, Value>,
    pub(crate) key_fn: Value,
    pub(crate) two_arg: bool,
    pub(crate) cur_k: Value,
    pub(crate) cur_v: Value,
    pub(crate) groups: BTreeMap<Value, Vec<(Value, Value)>>,
}

pub(crate) struct LatticeFixState {
    pub(crate) self_var: SymId,
    pub(crate) current: Value,
    pub(crate) step: TermId,
    pub(crate) join: Value,
}

fn check_unary_or_binary_closure(fn_val: &Value) -> Result<bool, KernelError> {
    let Value::Closure(cl) = fn_val else {
        return Err(KernelError::NotCallable);
    };
    match cl.params.len() {
        1 => Ok(false),
        2 => Ok(true),
        n => Err(KernelError::ArityMismatch {
            expected: n,
            got: 1,
        }),
    }
}

impl EvalSession<'_, '_> {
    pub(crate) fn bind_traced_var(
        &mut self,
        name: zed_intern::SymId,
        val: Value,
        frames: &mut Vec<Frame>,
    ) {
        if self.value_trace.is_some() {
            self.trace_var_bind(name, &val);
        }
        let prev = self.env.insert(name, val);
        frames.push(Frame::RestoreBind { name, prev });
    }

    pub(crate) fn start_trampoline_prim(
        &mut self,
        prim: Prim,
        args: Vec<Value>,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, KernelError> {
        if self.in_fix_discovery() && args.iter().any(value_contains_fix_pending) {
            return Ok(FrameResult::Next(StepTarget::Apply(fix_pending_atom())));
        }
        match prim {
            Prim::Refine => self.start_prim_refine(args, frames),
            Prim::Find => {
                break_to_frame_result(self.start_cursor_pred(CursorPredMode::Find, args, frames))
            }
            Prim::Any => {
                break_to_frame_result(self.start_cursor_pred(CursorPredMode::Any, args, frames))
            }
            Prim::All => {
                break_to_frame_result(self.start_cursor_pred(CursorPredMode::All, args, frames))
            }
            _ => break_to_frame_result(self.start_prim_group(args, frames)),
        }
    }

    pub(crate) fn step_apply_trampoline_frame(
        &mut self,
        frame: Frame,
        val: Value,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, KernelError> {
        match frame {
            Frame::PopPureCtx => {
                self.pop_pure_ctx();
                Ok(FrameResult::Next(StepTarget::Apply(val)))
            }
            Frame::MemoStore { fn_id, key_digest } => {
                self.store_memo_result(fn_id, key_digest, &val);
                Ok(FrameResult::Next(StepTarget::Apply(val)))
            }
            Frame::RefineWait(orig) => self.step_refine_wait(orig, val),
            Frame::CursorPred(st) => break_to_frame_result(self.step_cursor_pred(st, val, frames)),
            Frame::GroupStep(st) => break_to_frame_result(self.step_group_entry(st, val, frames)),
            Frame::FoldFlat(st) => break_to_frame_result(self.step_fold_flat(st, val, frames)),
            Frame::FoldNested(st) => break_to_frame_result(self.step_fold_nested(st, val, frames)),
            Frame::LatticeStep(st) => self.step_lattice_step(st, val, frames),
            Frame::LatticeJoin(st) => {
                break_to_frame_result(self.step_lattice_join(st, val, frames))
            }
            f @ Frame::ParFork { .. } => self.apply_par_fork_frame(f, val, frames),
            f @ Frame::DagSchedule { .. } => self.apply_dag_schedule_frame(f, val, frames),
            other => self.step_apply_generator_frame(other, val, frames),
        }
    }

    fn start_prim_refine(
        &mut self,
        args: Vec<Value>,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, KernelError> {
        let mut iter = args.into_iter();
        let (Some(val), Some(pred), None) = (iter.next(), iter.next(), iter.next()) else {
            return Err(KernelError::TypeMismatch { prim: Prim::Refine });
        };
        if val.is_atom() || pred.is_atom() {
            let mut found = Vec::new();
            if val.is_atom() {
                found.push(val);
            }
            if pred.is_atom() {
                found.push(pred);
            } else if !matches!(pred, Value::Closure(_)) {
                return Err(KernelError::TypeMismatch { prim: Prim::Refine });
            }
            return Ok(FrameResult::Next(StepTarget::Apply(
                crate::value::merge_failure_atoms(found, self.atoms),
            )));
        }
        frames.push(Frame::RefineWait(val.clone()));
        self.invoke_closure_frame(pred, vec![val], frames)
    }

    fn step_refine_wait(&self, orig: Value, res: Value) -> Result<FrameResult, KernelError> {
        match res {
            Value::Bool(true) => Ok(FrameResult::Next(StepTarget::Apply(orig))),
            Value::Bool(false) => Ok(FrameResult::Next(StepTarget::Apply(Value::atom(
                self.atoms.invalid,
            )))),
            a if a.is_atom() => Ok(FrameResult::Next(StepTarget::Apply(a))),
            _ => Err(KernelError::TypeMismatch { prim: Prim::Refine }),
        }
    }

    fn is_cursor_pred_carrier(&self, val: &Value) -> bool {
        self.families.is_family_value(val)
            || matches!(
                val,
                Value::Tuple(_) | Value::Bytes(_) | Value::IntervalSet(_)
            )
            || matches!(
                val,
                Value::Lazy(fid)
                    if self.families.pvec_root(*fid).is_some()
                        || self.families.pbytes_root(*fid).is_some()
            )
    }

    fn ensure_cursor_pred_fid(&mut self, val: Value, prim: Prim) -> Result<FamilyId, EvalBreak> {
        if let Some(fid) = self.families.ensure_family_id(val.clone()) {
            return Ok(fid);
        }
        if let Value::IntervalSet(ref ivs) = val
            && let [(lo, hi)] = ivs.as_slice()
        {
            return Ok(self.families.alloc(LazyFamilyNode::Range(IntRange::closed(
                Int::from(*lo),
                Int::from(*hi),
            ))));
        }
        if !self.is_cursor_pred_carrier(&val) {
            return Err(KernelError::TypeMismatch { prim }.into());
        }
        let entries: BTreeMap<Value, Value> = self
            .extract_ordered_kv(prim, "quant", val)?
            .into_iter()
            .collect();
        Ok(self.families.alloc(LazyFamilyNode::Concrete {
            entries,
            is_interval: true,
        }))
    }

    fn start_cursor_pred(
        &mut self,
        mode: CursorPredMode,
        args: Vec<Value>,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, EvalBreak> {
        let prim = mode.prim();
        let [fam_val, pred_val] = args.as_slice() else {
            return Err(KernelError::TypeMismatch { prim }.into());
        };
        if fam_val.is_atom() || pred_val.is_atom() {
            let v = propagate_two_atoms(
                prim,
                fam_val,
                pred_val,
                self.is_cursor_pred_carrier(fam_val),
                matches!(pred_val, Value::Closure(cl) if matches!(cl.params.len(), 1 | 2)),
                self.atoms,
            )?;
            return Ok(FrameResult::Next(StepTarget::Apply(v)));
        }
        let fid = self.ensure_cursor_pred_fid(fam_val.clone(), prim)?;
        let two_arg = check_unary_or_binary_closure(pred_val)?;
        let cursor = self.open_cursor(fid)?;
        self.advance_cursor_pred(mode, cursor, pred_val.clone(), two_arg, frames)
    }

    fn advance_cursor_pred(
        &mut self,
        mode: CursorPredMode,
        mut cursor: StreamCursor,
        pred: Value,
        two_arg: bool,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, EvalBreak> {
        let Some((key, val)) = self.next_cursor_item(&mut cursor)? else {
            let done = match mode {
                CursorPredMode::Find => Value::atom(self.atoms.none),
                CursorPredMode::Any => Value::Bool(false),
                CursorPredMode::All => Value::Bool(true),
            };
            return Ok(FrameResult::Next(StepTarget::Apply(done)));
        };
        frames.push(Frame::CursorPred(Box::new(CursorPredState {
            mode,
            cursor,
            pred: pred.clone(),
            two_arg,
            cur_val: val.clone(),
        })));
        let call_args = if two_arg { vec![key, val] } else { vec![val] };
        self.invoke_closure_frame(pred, call_args, frames)
            .map_err(EvalBreak::Err)
    }

    fn step_cursor_pred(
        &mut self,
        mut st: Box<CursorPredState>,
        res: Value,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, EvalBreak> {
        match (st.mode, res) {
            (CursorPredMode::Find, Value::Bool(true)) => {
                Ok(FrameResult::Next(StepTarget::Apply(st.cur_val)))
            }
            (CursorPredMode::Any, Value::Bool(true)) => {
                Ok(FrameResult::Next(StepTarget::Apply(Value::Bool(true))))
            }
            (CursorPredMode::All, Value::Bool(false)) => {
                Ok(FrameResult::Next(StepTarget::Apply(Value::Bool(false))))
            }
            (_, Value::Bool(_)) => {
                let Some((key, val)) = self.next_cursor_item(&mut st.cursor)? else {
                    let done = match st.mode {
                        CursorPredMode::Find => Value::atom(self.atoms.none),
                        CursorPredMode::Any => Value::Bool(false),
                        CursorPredMode::All => Value::Bool(true),
                    };
                    return Ok(FrameResult::Next(StepTarget::Apply(done)));
                };
                let pred = st.pred.clone();
                let call_args = if st.two_arg {
                    vec![key, val.clone()]
                } else {
                    vec![val.clone()]
                };
                st.cur_val = val;
                frames.push(Frame::CursorPred(st));
                self.invoke_closure_frame(pred, call_args, frames)
                    .map_err(EvalBreak::Err)
            }
            (_, a) if a.is_atom() => Ok(FrameResult::Next(StepTarget::Apply(a))),
            (mode, _) => Err(KernelError::TypeMismatch { prim: mode.prim() }.into()),
        }
    }

    fn start_prim_group(
        &mut self,
        args: Vec<Value>,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, EvalBreak> {
        let [fam_val, key_fn] = args.as_slice() else {
            return Err(KernelError::TypeMismatch { prim: Prim::Group }.into());
        };
        if fam_val.is_atom() || key_fn.is_atom() {
            let fam_ok = self.families.is_family_value(fam_val)
                || matches!(fam_val, Value::Tuple(_))
                || matches!(fam_val, Value::Lazy(fid) if self.families.pvec_root(*fid).is_some());
            let v = propagate_two_atoms(
                Prim::Group,
                fam_val,
                key_fn,
                fam_ok,
                matches!(key_fn, Value::Closure(cl) if matches!(cl.params.len(), 1 | 2)),
                self.atoms,
            )?;
            return Ok(FrameResult::Next(StepTarget::Apply(v)));
        }
        let map = self.materialize_coll_entries(Prim::Group, "group", fam_val.clone())?;
        let two_arg = check_unary_or_binary_closure(key_fn)?;
        let mut iter = map.into_iter();
        let Some((cur_k, cur_v)) = iter.next() else {
            return Ok(FrameResult::Next(StepTarget::Apply(Value::Family(
                BTreeMap::new(),
            ))));
        };
        let call_args = if two_arg {
            vec![cur_k.clone(), cur_v.clone()]
        } else {
            vec![cur_v.clone()]
        };
        let key_fn = key_fn.clone();
        frames.push(Frame::GroupStep(Box::new(GroupStepState {
            iter,
            key_fn: key_fn.clone(),
            two_arg,
            cur_k,
            cur_v,
            groups: BTreeMap::new(),
        })));
        self.invoke_closure_frame(key_fn, call_args, frames)
            .map_err(EvalBreak::Err)
    }

    fn step_group_entry(
        &mut self,
        mut st: Box<GroupStepState>,
        gv: Value,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, EvalBreak> {
        let gk = self.normalize_key_if_lazy(gv)?;
        let prev_k = std::mem::replace(&mut st.cur_k, Value::Unit);
        let prev_v = std::mem::replace(&mut st.cur_v, Value::Unit);
        st.groups.entry(gk).or_default().push((prev_k, prev_v));
        if let Some((nk, nv)) = st.iter.next() {
            let call_args = if st.two_arg {
                vec![nk.clone(), nv.clone()]
            } else {
                vec![nv.clone()]
            };
            let key_fn = st.key_fn.clone();
            st.cur_k = nk;
            st.cur_v = nv;
            frames.push(Frame::GroupStep(st));
            return self
                .invoke_closure_frame(key_fn, call_args, frames)
                .map_err(EvalBreak::Err);
        }
        let out = st
            .groups
            .into_iter()
            .map(|(gk, inner)| (gk, Value::Family(inner.into_iter().collect())))
            .collect();
        Ok(FrameResult::Next(StepTarget::Apply(Value::Family(out))))
    }

    /// Starts a monotone join-semilattice `fix` directly on the flat evaluator
    /// trampoline, materializing lazy values before fixed-point equality checks.
    pub(crate) fn start_lattice_fix(
        &mut self,
        self_var: SymId,
        init_val: Value,
        step: TermId,
        join: Value,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, EvalBreak> {
        self.consume_fuel()?;
        let current = self.materialize_finite_lazy_deep(init_val)?;
        if self.value_trace.is_some() {
            self.trace_var_bind(self_var, &current);
        }
        self.push_pure_ctx(PureRegionKind::Fix, Vec::new(), false);
        frames.push(Frame::PopPureCtx);
        let prev = self.env.insert(self_var, current.clone());
        frames.push(Frame::LatticeStep(Box::new(LatticeFixState {
            self_var,
            current,
            step,
            join,
        })));
        frames.push(Frame::RestoreBind {
            name: self_var,
            prev,
        });
        Ok(FrameResult::Next(StepTarget::Eval(step)))
    }

    fn step_lattice_step(
        &mut self,
        st: Box<LatticeFixState>,
        next_raw: Value,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, KernelError> {
        let join = st.join.clone();
        let cur = st.current.clone();
        frames.push(Frame::LatticeJoin(st));
        self.invoke_closure_frame(join, vec![cur, next_raw], frames)
    }

    fn step_lattice_join(
        &mut self,
        mut st: Box<LatticeFixState>,
        joined_raw: Value,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, EvalBreak> {
        let joined = self.materialize_finite_lazy_deep(joined_raw)?;
        if joined == st.current {
            return Ok(FrameResult::Next(StepTarget::Apply(st.current)));
        }
        self.consume_fuel()?;
        if self.value_trace.is_some() {
            self.trace_var_bind(st.self_var, &joined);
        }
        st.current = joined.clone();
        let prev = self.env.insert(st.self_var, joined);
        let step = st.step;
        let self_var = st.self_var;
        frames.push(Frame::LatticeStep(st));
        frames.push(Frame::RestoreBind {
            name: self_var,
            prev,
        });
        Ok(FrameResult::Next(StepTarget::Eval(step)))
    }
}

//! Control-term evaluation, primitive dispatch, lazy ordering/equality
//! materialization, and zero-clone borrowed variable indexing.

use zed_intern::SymId;
use zed_num::Int;

use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalOutcome, EvalSession, FrameResult, StepTarget, break_to_outcome};
use crate::eval_frames::Frame;
use crate::family::is_contiguous_int_interval;
use crate::fix_tx::{fix_pending_atom, value_contains_fix_pending};
use crate::port::{PureRegionCtx, PureRegionKind};
use crate::prim::{
    eval_binary_prim_vals, eval_prim_scalar, eval_unary_prim_val, is_fast_binary_scalar,
    is_fast_unary_scalar,
};
use crate::term::{ParBoolOp, Prim, Term, TermId};
use crate::value::Value;
use crate::value_ord::value_has_lazy;

fn parse_seq_index(idx_val: &Value, prim: Prim) -> Result<Option<usize>, KernelError> {
    let Value::Int(idx) = idx_val else {
        return Err(KernelError::TypeMismatch { prim });
    };
    Ok(idx.to_i64().and_then(|v| usize::try_from(v).ok()))
}

impl EvalSession<'_, '_> {
    pub(crate) fn push_pure_ctx(
        &mut self,
        kind: PureRegionKind,
        keypath: Vec<Value>,
        is_abs: bool,
    ) {
        self.pure_stack.push(PureRegionCtx { kind, keypath });
        self.pure_stack_is_abs.push(is_abs);
    }

    pub(crate) fn pop_pure_ctx(&mut self) {
        self.pure_stack.pop();
        self.pure_stack_is_abs.pop();
    }

    pub(crate) fn current_keypath(&self) -> Vec<Value> {
        let start = self
            .pure_stack_is_abs
            .iter()
            .rposition(|&is_abs| is_abs)
            .unwrap_or(0);
        let mut out = Vec::new();
        for ctx in &self.pure_stack[start..] {
            out.extend(ctx.keypath.iter().cloned());
        }
        out
    }

    pub(crate) fn step_eval_control(
        &mut self,
        tid: TermId,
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
            Term::Else { expr, .. } => {
                frames.push(Frame::ElseExpr { tid });
                Ok(StepTarget::Eval(*expr))
            }
            Term::Match { scrutinee, .. } => {
                frames.push(Frame::MatchScrutinee { tid });
                Ok(StepTarget::Eval(*scrutinee))
            }
            Term::ParBool {
                op,
                full_scan,
                operands,
            } => {
                let identity = *op == ParBoolOp::And;
                let Some(&first) = operands.first() else {
                    return Ok(StepTarget::Apply(Value::Bool(identity)));
                };
                frames.push(Frame::ParBool {
                    op: *op,
                    full_scan: *full_scan,
                    tid,
                    next_idx: 1,
                    acc_bool: identity,
                    first_atom: None,
                });
                Ok(StepTarget::Eval(first))
            }
            Term::ParFork {
                join_mode,
                branches,
            } => self.start_par_fork(tid, *join_mode, branches, frames),
            Term::DagSchedule { .. } => self.start_dag_schedule(tid, frames),
            _ => self.step_eval_generator(tid, term, frames),
        }
    }

    pub(crate) fn apply_par_bool_frame(
        &mut self,
        frame: Frame,
        val: Value,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, KernelError> {
        let Frame::ParBool {
            op,
            full_scan,
            tid,
            next_idx,
            mut acc_bool,
            mut first_atom,
        } = frame
        else {
            return Err(KernelError::InvalidTerm(TermId(0)));
        };
        if self.in_fix_discovery() && value_contains_fix_pending(&val) {
            return Ok(FrameResult::Next(StepTarget::Apply(fix_pending_atom())));
        }
        let absorbing = op == ParBoolOp::Or;
        match val {
            Value::Bool(b) => {
                acc_bool = match op {
                    ParBoolOp::And => acc_bool && b,
                    ParBoolOp::Or => acc_bool || b,
                };
                if !full_scan && b == absorbing {
                    return Ok(FrameResult::Next(StepTarget::Apply(Value::Bool(absorbing))));
                }
            }
            Value::Atom { .. } => {
                if !full_scan {
                    return Ok(FrameResult::Next(StepTarget::Apply(val)));
                }
                if first_atom.is_none() {
                    first_atom = Some(val);
                }
            }
            _ => {
                return Err(KernelError::InvalidCondition {
                    context: "par_bool",
                });
            }
        }
        let next_term = match self.arena.get(tid) {
            Some(Term::ParBool { operands, .. }) => operands.get(next_idx).copied(),
            _ => return Err(KernelError::InvalidTerm(tid)),
        };
        if let Some(next_op) = next_term {
            frames.push(Frame::ParBool {
                op,
                full_scan,
                tid,
                next_idx: next_idx + 1,
                acc_bool,
                first_atom,
            });
            return Ok(FrameResult::Next(StepTarget::Eval(next_op)));
        }
        let out = first_atom.unwrap_or(Value::Bool(acc_bool));
        Ok(FrameResult::Next(StepTarget::Apply(out)))
    }

    pub(crate) fn eval_prim_dispatch(
        &mut self,
        prim: Prim,
        args: Vec<Value>,
    ) -> Result<EvalOutcome, KernelError> {
        if self.in_fix_discovery() && args.iter().any(value_contains_fix_pending) {
            return Ok(EvalOutcome::Value(fix_pending_atom()));
        }
        match prim {
            Prim::Eq | Prim::Ne => Err(KernelError::TypeMismatch { prim }),
            Prim::At
            | Prim::ContainsKey
            | Prim::Count
            | Prim::Union
            | Prim::First
            | Prim::Last
            | Prim::Take
            | Prim::Drop
            | Prim::Slice
            | Prim::OrderedValues
            | Prim::Sum => self.eval_family_prim(prim, args),
            p if p.is_coll_prim() => self.eval_coll_prim(p, args),
            p if p.is_r3_prim() => self.eval_r3_prim(p, args),
            Prim::TupleGet => self.eval_tuple_get_prim(args),
            _ => eval_prim_scalar(prim, &args, self.atoms).map(EvalOutcome::Value),
        }
    }

    fn eval_lazy_order_prim(
        &mut self,
        prim: Prim,
        args: Vec<Value>,
    ) -> Result<EvalOutcome, EvalBreak> {
        let mut mat = Vec::with_capacity(args.len());
        for arg in args {
            mat.push(self.materialize_finite_lazy_deep(arg)?);
        }
        eval_prim_scalar(prim, &mat, self.atoms)
            .map(EvalOutcome::Value)
            .map_err(EvalBreak::Err)
    }

    fn eval_tuple_get_prim(&self, args: Vec<Value>) -> Result<EvalOutcome, KernelError> {
        if let [Value::Lazy(fid), idx] = args.as_slice()
            && let Some(root) = self.families.pvec_root(*fid)
        {
            if idx.is_atom() {
                return Ok(EvalOutcome::Value(idx.clone()));
            }
            let pos = parse_seq_index(idx, Prim::TupleGet)?;
            let val = pos
                .and_then(|i| self.families.pvecs.get(root, i))
                .cloned()
                .unwrap_or_else(|| Value::atom(self.atoms.out_of_bounds));
            return Ok(EvalOutcome::Value(val));
        }
        eval_prim_scalar(Prim::TupleGet, &args, self.atoms).map(EvalOutcome::Value)
    }

    fn eval_eq_ne_vals(
        &mut self,
        prim: Prim,
        lhs: &Value,
        rhs: &Value,
    ) -> Result<EvalOutcome, EvalBreak> {
        if !value_has_lazy(lhs) && !value_has_lazy(rhs) {
            let eq =
                crate::value::try_surface_eq(lhs, rhs).ok_or(KernelError::TypeMismatch { prim })?;
            return Ok(EvalOutcome::Value(Value::Bool(if prim == Prim::Eq {
                eq
            } else {
                !eq
            })));
        }
        let lhs_m = self.materialize_finite_lazy_deep(lhs.clone())?;
        let rhs_m = self.materialize_finite_lazy_deep(rhs.clone())?;
        if self.in_fix_discovery()
            && (value_contains_fix_pending(&lhs_m) || value_contains_fix_pending(&rhs_m))
        {
            return Ok(EvalOutcome::Value(fix_pending_atom()));
        }
        let eq = crate::value::try_surface_eq(&lhs_m, &rhs_m)
            .ok_or(KernelError::TypeMismatch { prim })?;
        Ok(EvalOutcome::Value(Value::Bool(if prim == Prim::Eq {
            eq
        } else {
            !eq
        })))
    }

    pub(crate) fn try_start_scalar_prim(
        prim: Prim,
        args: &[TermId],
        frames: &mut Vec<Frame>,
    ) -> Option<StepTarget> {
        match args {
            [a0] if is_fast_unary_scalar(prim) => {
                frames.push(Frame::Prim1(prim));
                Some(StepTarget::Eval(*a0))
            }
            [a0, a1] if is_fast_binary_scalar(prim) => {
                frames.push(Frame::Prim2Lhs(prim, *a1));
                Some(StepTarget::Eval(*a0))
            }
            _ => None,
        }
    }

    pub(crate) fn apply_prim1_fast(
        &mut self,
        prim: Prim,
        val: Value,
    ) -> Result<FrameResult, KernelError> {
        if self.in_fix_discovery() && value_contains_fix_pending(&val) {
            return Ok(FrameResult::Next(StepTarget::Apply(fix_pending_atom())));
        }
        eval_unary_prim_val(prim, &val).map(|v| FrameResult::Next(StepTarget::Apply(v)))
    }

    pub(crate) fn apply_prim2_fast(
        &mut self,
        prim: Prim,
        lhs: Value,
        rhs: Value,
    ) -> Result<FrameResult, KernelError> {
        if self.in_fix_discovery()
            && (value_contains_fix_pending(&lhs) || value_contains_fix_pending(&rhs))
        {
            return Ok(FrameResult::Next(StepTarget::Apply(fix_pending_atom())));
        }
        match prim {
            Prim::Eq | Prim::Ne => {
                break_to_outcome(self.eval_eq_ne_vals(prim, &lhs, &rhs)).map(outcome_to_frame)
            }
            Prim::TupleGet if matches!(lhs, Value::Lazy(_)) => self
                .eval_tuple_get_prim(vec![lhs, rhs])
                .map(outcome_to_frame),
            Prim::Min | Prim::Max | Prim::Lt | Prim::Le | Prim::Gt | Prim::Ge
                if value_has_lazy(&lhs) || value_has_lazy(&rhs) =>
            {
                break_to_outcome(self.eval_lazy_order_prim(prim, vec![lhs, rhs]))
                    .map(outcome_to_frame)
            }
            _ => eval_binary_prim_vals(prim, &lhs, &rhs, self.atoms)
                .map(|v| FrameResult::Next(StepTarget::Apply(v))),
        }
    }

    /// Evaluates `var[idx_val]` for `TupleGet`, `At`, `MapGet`, and `BytesGet`
    /// by borrowing `var` directly without cloning `n`-element containers.
    pub(crate) fn apply_var_index_fast(
        &mut self,
        prim: Prim,
        var: SymId,
        idx_val: Value,
    ) -> Result<FrameResult, KernelError> {
        if self.in_fix_discovery() && value_contains_fix_pending(&idx_val) {
            return Ok(FrameResult::Next(StepTarget::Apply(fix_pending_atom())));
        }
        let idx_val = if matches!(prim, Prim::At | Prim::MapGet) && value_has_lazy(&idx_val) {
            match break_to_outcome(self.normalize_key_if_lazy(idx_val).map(EvalOutcome::Value))? {
                EvalOutcome::Value(v) => v,
                dep @ EvalOutcome::UndefinedDep { .. } => return Ok(FrameResult::Suspend(dep)),
            }
        } else {
            idx_val
        };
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
                    if !self.families.is_family_value(&Value::Lazy(fid)) {
                        return Err(KernelError::TypeMismatch { prim: Prim::At });
                    }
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
        if let Some(seq_res) = self.try_borrowed_seq_index(prim, base, idx_val) {
            return Some(seq_res);
        }
        match (prim, base) {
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
                Value::Atom { .. } => idx_val.clone(),
                Value::Int(k) if r.contains_int(k) => Value::Int(k.clone()),
                _ => Value::atom(self.atoms.out_of_bounds),
            })),
            _ => None,
        }
    }

    fn try_borrowed_seq_index(
        &self,
        prim: Prim,
        base: &Value,
        idx_val: &Value,
    ) -> Option<Result<Value, KernelError>> {
        if idx_val.is_atom() {
            return None;
        }
        match (prim, base) {
            (Prim::TupleGet, Value::Tuple(xs)) => Some(parse_seq_index(idx_val, prim).map(|p| {
                p.and_then(|i| xs.get(i))
                    .cloned()
                    .unwrap_or_else(|| Value::atom(self.atoms.out_of_bounds))
            })),
            (Prim::TupleGet, Value::Lazy(fid)) => {
                let root = self.families.pvec_root(*fid)?;
                Some(parse_seq_index(idx_val, prim).map(|p| {
                    p.and_then(|i| self.families.pvecs.get(root, i))
                        .cloned()
                        .unwrap_or_else(|| Value::atom(self.atoms.out_of_bounds))
                }))
            }
            (Prim::BytesGet, Value::Lazy(fid)) => {
                let root = self.families.pbytes_root(*fid)?;
                Some(parse_seq_index(idx_val, prim).map(|p| {
                    p.and_then(|i| self.families.pbytes.get(root, i).copied())
                        .map_or_else(
                            || Value::atom(self.atoms.out_of_bounds),
                            |b| Value::Int(Int::from(i64::from(b))),
                        )
                }))
            }
            (Prim::BytesGet, Value::Bytes(bs)) => Some(parse_seq_index(idx_val, prim).map(|p| {
                p.and_then(|i| bs.get(i).copied()).map_or_else(
                    || Value::atom(self.atoms.out_of_bounds),
                    |b| Value::Int(Int::from(i64::from(b))),
                )
            })),
            _ => None,
        }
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

fn outcome_to_frame(outcome: EvalOutcome) -> FrameResult {
    match outcome {
        EvalOutcome::Value(v) => FrameResult::Next(StepTarget::Apply(v)),
        dep @ EvalOutcome::UndefinedDep { .. } => FrameResult::Suspend(dep),
    }
}

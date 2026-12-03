//! Control-term evaluation, primitive dispatch, lazy ordering/equality
//! materialization, and zero-clone borrowed variable indexing.

use zed_intern::SymId;
use zed_num::Int;

use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalOutcome, EvalSession, FrameResult, StepTarget, break_to_outcome};
use crate::eval_frames::Frame;
use crate::family::is_contiguous_int_interval;
use crate::fix_tx::{fix_pending_atom, value_contains_fix_pending};
use crate::prim::eval_prim_scalar;
use crate::term::{Prim, Term, TermId};
use crate::value::Value;
use crate::value_ord::value_has_lazy;

fn parse_seq_index(idx_val: &Value, prim: Prim) -> Result<Option<usize>, KernelError> {
    let Value::Int(idx) = idx_val else {
        return Err(KernelError::TypeMismatch { prim });
    };
    Ok(idx.to_i64().and_then(|v| usize::try_from(v).ok()))
}

impl EvalSession<'_, '_> {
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
            _ => self.step_eval_generator(tid, term, frames),
        }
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
            p if p.is_r3_prim() => self.eval_r3_prim(p, args),
            Prim::TupleGet => self.eval_tuple_get_prim(args),
            Prim::Min | Prim::Max | Prim::Lt | Prim::Le | Prim::Gt | Prim::Ge
                if args.iter().any(value_has_lazy) =>
            {
                break_to_outcome(self.eval_lazy_order_prim(prim, args))
            }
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

    fn eval_prim_eq_ne(&mut self, prim: Prim, args: &[Value]) -> Result<EvalOutcome, EvalBreak> {
        let [lhs, rhs] = args else {
            return Err(KernelError::TypeMismatch { prim }.into());
        };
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

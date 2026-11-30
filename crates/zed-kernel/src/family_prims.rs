//! Family-oriented kernel primitives (`At`, `ContainsKey`, `Count`, `Union`,
//! `First`, `Last`, `Take`, `Drop`, `Slice`, `Find`, `Any`, `All`,
//! `OrderedValues`, `Group`, `Sum`, `Refine`).

use std::collections::BTreeMap;

use zed_num::Int;

use crate::error::{BuiltinAtoms, KernelError};
use crate::eval::{EvalBreak, EvalOutcome, EvalSession, FoldOpEval, break_to_outcome};
use crate::family::{LazyFamilyNode, disjoint_union_maps};
use crate::term::{FoldPolicy, Prim};
use crate::value::{FamilyId, IntRange, Value, merge_failure_atoms};

impl EvalSession<'_, '_> {
    /// Returns the appropriate missing-key atom (`#outOfBounds` for integer
    /// interval domains, `#notFound` for general keyed domains).
    pub(crate) fn miss_atom_for(&self, id: FamilyId) -> Value {
        if self.families.is_interval_domain(id) {
            Value::atom(self.atoms.out_of_bounds)
        } else {
            Value::atom(self.atoms.not_found)
        }
    }

    /// Evaluates family-oriented kernel primitives, translating internal
    /// `EvalBreak` (`GenAtom` / `UndefinedDep`) cleanly to [`EvalOutcome`].
    pub(crate) fn eval_family_prim(
        &mut self,
        prim: Prim,
        args: Vec<Value>,
    ) -> Result<EvalOutcome, KernelError> {
        break_to_outcome(self.eval_family_prim_inner(prim, args))
    }

    fn eval_family_prim_inner(
        &mut self,
        prim: Prim,
        args: Vec<Value>,
    ) -> Result<EvalOutcome, EvalBreak> {
        match prim {
            Prim::At => self.eval_prim_at(args),
            Prim::ContainsKey => self.eval_prim_contains_key(args),
            Prim::Count => self.eval_prim_count(args),
            Prim::Union => self.eval_prim_union(args),
            Prim::First => self.eval_prim_first(args),
            Prim::Last => self.eval_prim_last(args),
            Prim::Take => self.eval_prim_take(args),
            Prim::Drop => self.eval_prim_drop(args),
            Prim::Slice => self.eval_prim_slice(args),
            Prim::Find => self.eval_prim_find(args),
            Prim::Any => self.eval_prim_any_all(args, true),
            Prim::All => self.eval_prim_any_all(args, false),
            Prim::OrderedValues => self.eval_prim_ordered_values(args),
            Prim::Group => self.eval_prim_group(args),
            Prim::Sum => self.eval_prim_sum(args),
            Prim::Refine => self.eval_prim_refine(args),
            _ => Err(KernelError::TypeMismatch { prim }.into()),
        }
    }

    fn eval_prim_at(&mut self, args: Vec<Value>) -> Result<EvalOutcome, EvalBreak> {
        let [fam_val, key] = args.as_slice() else {
            return Err(KernelError::TypeMismatch { prim: Prim::At }.into());
        };
        if fam_val.is_atom() {
            return Ok(EvalOutcome::Value(fam_val.clone()));
        }
        if let Value::Lazy(fid) = fam_val
            && self.active_fixes.contains(fid)
        {
            return self.lookup_active_fix_entry(*fid, key);
        }
        let Some(fid) = self.families.ensure_family_id(fam_val.clone()) else {
            return Err(KernelError::TypeMismatch { prim: Prim::At }.into());
        };
        self.demand_lookup(fid, key).map(EvalOutcome::Value)
    }

    fn eval_prim_contains_key(&mut self, args: Vec<Value>) -> Result<EvalOutcome, EvalBreak> {
        let [key, fam_val] = args.as_slice() else {
            return Err(KernelError::TypeMismatch {
                prim: Prim::ContainsKey,
            }
            .into());
        };
        if fam_val.is_atom() {
            return Ok(EvalOutcome::Value(fam_val.clone()));
        }
        let Some(fid) = self.families.ensure_family_id(fam_val.clone()) else {
            return Err(KernelError::TypeMismatch {
                prim: Prim::ContainsKey,
            }
            .into());
        };
        self.family_contains_key(fid, key)
            .map(|b| EvalOutcome::Value(Value::Bool(b)))
    }

    fn eval_prim_count(&mut self, args: Vec<Value>) -> Result<EvalOutcome, EvalBreak> {
        let [fam_val] = args.as_slice() else {
            return Err(KernelError::TypeMismatch { prim: Prim::Count }.into());
        };
        if fam_val.is_atom() {
            return Ok(EvalOutcome::Value(fam_val.clone()));
        }
        if let Value::Range(r) = fam_val {
            let len = r.len().ok_or(KernelError::UnboundedFamily("count"))?;
            return Ok(EvalOutcome::Value(Value::Int(len)));
        }
        let Some(fid) = self.families.ensure_family_id(fam_val.clone()) else {
            return Err(KernelError::TypeMismatch { prim: Prim::Count }.into());
        };
        if self.families.is_unbounded(fid) {
            return Err(KernelError::UnboundedFamily("count").into());
        }
        let map = self.materialize_family_id(fid)?;
        let n = i64::try_from(map.len()).unwrap_or(i64::MAX);
        Ok(EvalOutcome::Value(Value::Int(Int::from(n))))
    }

    fn eval_prim_union(&mut self, args: Vec<Value>) -> Result<EvalOutcome, EvalBreak> {
        let [lhs, rhs] = args.as_slice() else {
            return Err(KernelError::TypeMismatch { prim: Prim::Union }.into());
        };
        if lhs.is_atom() || rhs.is_atom() {
            return propagate_two_atoms(
                Prim::Union,
                lhs,
                rhs,
                lhs.is_family_like(),
                rhs.is_family_like(),
                self.atoms,
            );
        }
        let (Some(lid), Some(rid)) = (
            self.families.ensure_family_id(lhs.clone()),
            self.families.ensure_family_id(rhs.clone()),
        ) else {
            return Err(KernelError::TypeMismatch { prim: Prim::Union }.into());
        };
        let lm = self.materialize_family_id(lid)?;
        let rm = self.materialize_family_id(rid)?;
        Ok(EvalOutcome::Value(Value::Family(disjoint_union_maps(
            lm, rm,
        )?)))
    }

    fn eval_prim_first(&mut self, args: Vec<Value>) -> Result<EvalOutcome, EvalBreak> {
        let [fam_val] = args.as_slice() else {
            return Err(KernelError::TypeMismatch { prim: Prim::First }.into());
        };
        if fam_val.is_atom() {
            return Ok(EvalOutcome::Value(fam_val.clone()));
        }
        let Some(fid) = self.families.ensure_family_id(fam_val.clone()) else {
            return Err(KernelError::TypeMismatch { prim: Prim::First }.into());
        };
        let mut cursor = self.open_cursor(fid)?;
        match self.next_cursor_item(&mut cursor)? {
            Some((_, v)) => Ok(EvalOutcome::Value(v)),
            None => Ok(EvalOutcome::Value(Value::atom(self.atoms.none))),
        }
    }

    fn eval_prim_last(&mut self, args: Vec<Value>) -> Result<EvalOutcome, EvalBreak> {
        let [fam_val] = args.as_slice() else {
            return Err(KernelError::TypeMismatch { prim: Prim::Last }.into());
        };
        if fam_val.is_atom() {
            return Ok(EvalOutcome::Value(fam_val.clone()));
        }
        if let Value::Range(r) = fam_val {
            if r.is_unbounded() {
                return Err(KernelError::UnboundedFamily("last").into());
            }
            return Ok(EvalOutcome::Value(
                r.last()
                    .map(Value::Int)
                    .unwrap_or_else(|| Value::atom(self.atoms.none)),
            ));
        }
        let Some(fid) = self.families.ensure_family_id(fam_val.clone()) else {
            return Err(KernelError::TypeMismatch { prim: Prim::Last }.into());
        };
        if self.families.is_unbounded(fid) {
            return Err(KernelError::UnboundedFamily("last").into());
        }
        let map = self.materialize_family_id(fid)?;
        Ok(EvalOutcome::Value(
            map.into_values()
                .next_back()
                .unwrap_or_else(|| Value::atom(self.atoms.none)),
        ))
    }

    fn eval_prim_take(&mut self, args: Vec<Value>) -> Result<EvalOutcome, EvalBreak> {
        let [fam_val, count_val] = args.as_slice() else {
            return Err(KernelError::TypeMismatch { prim: Prim::Take }.into());
        };
        if fam_val.is_atom() || count_val.is_atom() {
            return propagate_two_atoms(
                Prim::Take,
                fam_val,
                count_val,
                fam_val.is_family_like(),
                matches!(count_val, Value::Int(_)),
                self.atoms,
            );
        }
        let (Some(fid), Value::Int(n)) =
            (self.families.ensure_family_id(fam_val.clone()), count_val)
        else {
            return Err(KernelError::TypeMismatch { prim: Prim::Take }.into());
        };
        let limit = int_to_nonneg_usize(n, Prim::Take)?;
        let take_id = self
            .families
            .alloc(LazyFamilyNode::Take { source: fid, limit });
        Ok(EvalOutcome::Value(Value::Lazy(take_id)))
    }

    fn eval_prim_drop(&mut self, args: Vec<Value>) -> Result<EvalOutcome, EvalBreak> {
        let [fam_val, count_val] = args.as_slice() else {
            return Err(KernelError::TypeMismatch { prim: Prim::Drop }.into());
        };
        if fam_val.is_atom() || count_val.is_atom() {
            return propagate_two_atoms(
                Prim::Drop,
                fam_val,
                count_val,
                fam_val.is_family_like(),
                matches!(count_val, Value::Int(_)),
                self.atoms,
            );
        }
        let (Some(fid), Value::Int(n)) =
            (self.families.ensure_family_id(fam_val.clone()), count_val)
        else {
            return Err(KernelError::TypeMismatch { prim: Prim::Drop }.into());
        };
        let skip = int_to_nonneg_usize(n, Prim::Drop)?;
        if let Some(LazyFamilyNode::Range(r)) = self.families.get(fid) {
            let shifted = IntRange {
                start: r
                    .start
                    .add(&Int::from(i64::try_from(skip).unwrap_or(i64::MAX))),
                end: r.end.clone(),
                inclusive: r.inclusive,
            };
            let id = self.families.alloc(LazyFamilyNode::Range(shifted));
            return Ok(EvalOutcome::Value(Value::Lazy(id)));
        }
        let drop_id = self
            .families
            .alloc(LazyFamilyNode::Drop { source: fid, skip });
        Ok(EvalOutcome::Value(Value::Lazy(drop_id)))
    }

    fn eval_prim_slice(&mut self, args: Vec<Value>) -> Result<EvalOutcome, EvalBreak> {
        let [fam_val, start_val, end_val] = args.as_slice() else {
            return Err(KernelError::TypeMismatch { prim: Prim::Slice }.into());
        };
        if fam_val.is_atom() || start_val.is_atom() || end_val.is_atom() {
            let mut found = Vec::new();
            for (ok_kind, v) in [
                (fam_val.is_family_like(), fam_val),
                (matches!(start_val, Value::Int(_)), start_val),
                (matches!(end_val, Value::Int(_)), end_val),
            ] {
                if v.is_atom() {
                    found.push(v.clone());
                } else if !ok_kind {
                    return Err(KernelError::TypeMismatch { prim: Prim::Slice }.into());
                }
            }
            return Ok(EvalOutcome::Value(merge_failure_atoms(found, self.atoms)));
        }
        let (Some(fid), Value::Int(lo), Value::Int(hi)) = (
            self.families.ensure_family_id(fam_val.clone()),
            start_val,
            end_val,
        ) else {
            return Err(KernelError::TypeMismatch { prim: Prim::Slice }.into());
        };
        let start = int_to_nonneg_usize(lo, Prim::Slice)?;
        let end = int_to_nonneg_usize(hi, Prim::Slice)?;
        let slice_id = self.families.alloc(LazyFamilyNode::Slice {
            source: fid,
            start,
            end,
        });
        Ok(EvalOutcome::Value(Value::Lazy(slice_id)))
    }

    fn eval_prim_find(&mut self, args: Vec<Value>) -> Result<EvalOutcome, EvalBreak> {
        let [fam_val, pred_val] = args.as_slice() else {
            return Err(KernelError::TypeMismatch { prim: Prim::Find }.into());
        };
        if fam_val.is_atom() || pred_val.is_atom() {
            return propagate_two_atoms(
                Prim::Find,
                fam_val,
                pred_val,
                fam_val.is_family_like(),
                matches!(pred_val, Value::Closure(_)),
                self.atoms,
            );
        }
        let Some(fid) = self.families.ensure_family_id(fam_val.clone()) else {
            return Err(KernelError::TypeMismatch { prim: Prim::Find }.into());
        };
        let mut cursor = self.open_cursor(fid)?;
        while let Some((_, val)) = self.next_cursor_item(&mut cursor)? {
            match self.apply_value_call(pred_val.clone(), vec![val.clone()])? {
                EvalOutcome::Value(Value::Bool(true)) => return Ok(EvalOutcome::Value(val)),
                EvalOutcome::Value(Value::Bool(false)) => continue,
                EvalOutcome::Value(a) if a.is_atom() => return Ok(EvalOutcome::Value(a)),
                EvalOutcome::Value(_) => {
                    return Err(KernelError::TypeMismatch { prim: Prim::Find }.into());
                }
                dep @ EvalOutcome::UndefinedDep { .. } => return Ok(dep),
            }
        }
        Ok(EvalOutcome::Value(Value::atom(self.atoms.none)))
    }

    fn eval_prim_any_all(
        &mut self,
        args: Vec<Value>,
        is_any: bool,
    ) -> Result<EvalOutcome, EvalBreak> {
        let prim = if is_any { Prim::Any } else { Prim::All };
        let [fam_val, pred_val] = args.as_slice() else {
            return Err(KernelError::TypeMismatch { prim }.into());
        };
        if fam_val.is_atom() || pred_val.is_atom() {
            return propagate_two_atoms(
                prim,
                fam_val,
                pred_val,
                fam_val.is_family_like(),
                matches!(pred_val, Value::Closure(_)),
                self.atoms,
            );
        }
        let Some(fid) = self.families.ensure_family_id(fam_val.clone()) else {
            return Err(KernelError::TypeMismatch { prim }.into());
        };
        let mut cursor = self.open_cursor(fid)?;
        while let Some((_, val)) = self.next_cursor_item(&mut cursor)? {
            match self.apply_value_call(pred_val.clone(), vec![val])? {
                EvalOutcome::Value(Value::Bool(b)) if b == is_any => {
                    return Ok(EvalOutcome::Value(Value::Bool(is_any)));
                }
                EvalOutcome::Value(Value::Bool(_)) => continue,
                EvalOutcome::Value(a) if a.is_atom() => return Ok(EvalOutcome::Value(a)),
                EvalOutcome::Value(_) => return Err(KernelError::TypeMismatch { prim }.into()),
                dep @ EvalOutcome::UndefinedDep { .. } => return Ok(dep),
            }
        }
        Ok(EvalOutcome::Value(Value::Bool(!is_any)))
    }

    fn eval_prim_ordered_values(&mut self, args: Vec<Value>) -> Result<EvalOutcome, EvalBreak> {
        let [fam_val] = args.as_slice() else {
            return Err(KernelError::TypeMismatch {
                prim: Prim::OrderedValues,
            }
            .into());
        };
        if fam_val.is_atom() {
            return Ok(EvalOutcome::Value(fam_val.clone()));
        }
        let Some(fid) = self.families.ensure_family_id(fam_val.clone()) else {
            return Err(KernelError::TypeMismatch {
                prim: Prim::OrderedValues,
            }
            .into());
        };
        let map = self.materialize_family_id(fid)?;
        let mut out = BTreeMap::new();
        for (rank, val) in map.into_values().enumerate() {
            let r = i64::try_from(rank).unwrap_or(i64::MAX);
            out.insert(Value::Int(Int::from(r)), val);
        }
        Ok(EvalOutcome::Value(Value::Family(out)))
    }

    fn eval_prim_group(&mut self, args: Vec<Value>) -> Result<EvalOutcome, EvalBreak> {
        let [fam_val, key_fn] = args.as_slice() else {
            return Err(KernelError::TypeMismatch { prim: Prim::Group }.into());
        };
        if fam_val.is_atom() || key_fn.is_atom() {
            return propagate_two_atoms(
                Prim::Group,
                fam_val,
                key_fn,
                fam_val.is_family_like() || matches!(fam_val, Value::Tuple(_)),
                matches!(key_fn, Value::Closure(_)),
                self.atoms,
            );
        }
        let map = self.materialize_coll_entries(Prim::Group, "group", fam_val.clone())?;
        let two_arg = matches!(key_fn, Value::Closure(cl) if cl.params.len() == 2);
        let mut groups: BTreeMap<Value, BTreeMap<Value, Value>> = BTreeMap::new();
        for (k, v) in map {
            let call_args = if two_arg {
                vec![k.clone(), v.clone()]
            } else {
                vec![v.clone()]
            };
            let gk = match self.apply_value_call(key_fn.clone(), call_args)? {
                EvalOutcome::Value(gv) => gv,
                dep @ EvalOutcome::UndefinedDep { .. } => return Ok(dep),
            };
            groups.entry(gk).or_default().insert(k, v);
        }
        let out = groups
            .into_iter()
            .map(|(gk, inner)| (gk, Value::Family(inner)))
            .collect();
        Ok(EvalOutcome::Value(Value::Family(out)))
    }

    fn eval_prim_sum(&mut self, args: Vec<Value>) -> Result<EvalOutcome, EvalBreak> {
        let [fam_val] = args.as_slice() else {
            return Err(KernelError::TypeMismatch { prim: Prim::Sum }.into());
        };
        if fam_val.is_atom() {
            return Ok(EvalOutcome::Value(fam_val.clone()));
        }
        let res = self.eval_fold_value(
            fam_val.clone(),
            FoldOpEval::Prim(Prim::Add),
            None,
            1,
            FoldPolicy::Default,
        )?;
        Ok(EvalOutcome::Value(res))
    }

    fn eval_prim_refine(&mut self, args: Vec<Value>) -> Result<EvalOutcome, EvalBreak> {
        let [val, pred] = args.as_slice() else {
            return Err(KernelError::TypeMismatch { prim: Prim::Refine }.into());
        };
        if val.is_atom() {
            return Ok(EvalOutcome::Value(val.clone()));
        }
        if pred.is_atom() {
            return Ok(EvalOutcome::Value(pred.clone()));
        }
        match self.apply_value_call(pred.clone(), vec![val.clone()])? {
            EvalOutcome::Value(Value::Bool(true)) => Ok(EvalOutcome::Value(val.clone())),
            EvalOutcome::Value(Value::Bool(false)) => {
                Ok(EvalOutcome::Value(Value::atom(self.atoms.invalid)))
            }
            EvalOutcome::Value(a) if a.is_atom() => Ok(EvalOutcome::Value(a)),
            EvalOutcome::Value(_) => Err(KernelError::TypeMismatch { prim: Prim::Refine }.into()),
            dep @ EvalOutcome::UndefinedDep { .. } => Ok(dep),
        }
    }
}

fn int_to_nonneg_usize(n: &Int, prim: Prim) -> Result<usize, KernelError> {
    n.to_i64()
        .map(|x| usize::try_from(x.max(0)).unwrap_or(0))
        .ok_or(KernelError::TypeMismatch { prim })
}

fn propagate_two_atoms(
    prim: Prim,
    lhs: &Value,
    rhs: &Value,
    lhs_valid: bool,
    rhs_valid: bool,
    atoms: BuiltinAtoms,
) -> Result<EvalOutcome, EvalBreak> {
    let mut found = Vec::new();
    for (valid, val) in [(lhs_valid, lhs), (rhs_valid, rhs)] {
        if val.is_atom() {
            found.push(val.clone());
        } else if !valid {
            return Err(KernelError::TypeMismatch { prim }.into());
        }
    }
    Ok(EvalOutcome::Value(merge_failure_atoms(found, atoms)))
}

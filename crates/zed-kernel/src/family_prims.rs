//! Family-oriented kernel primitives (`At`, `ContainsKey`, `Count`, `Union`,
//! `First`, `Last`, `Take`, `Drop`, `Slice`, `Find`, `Any`, `All`,
//! `OrderedValues`, `Group`, `Sum`, `Refine`).

use std::collections::BTreeMap;

use zed_num::Int;

use crate::error::{BuiltinAtoms, KernelError};
use crate::eval::{EvalBreak, EvalOutcome, EvalSession, FoldOpEval, break_to_outcome};
use crate::family::{LazyFamilyNode, disjoint_union_maps, is_contiguous_int_interval};
use crate::term::{FoldPolicy, Prim};
use crate::value::{FamilyId, IntRange, Value, merge_failure_atoms};
use crate::value_ord::{canonical_first_entry, canonical_last_entry, value_variant_rank};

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
        match fam_val {
            Value::Family(entries) => {
                if let Some(v) = entries.get(key) {
                    return Ok(EvalOutcome::Value(v.clone()));
                }
                let miss = if is_contiguous_int_interval(entries) {
                    self.atoms.out_of_bounds
                } else {
                    self.atoms.not_found
                };
                Ok(EvalOutcome::Value(Value::atom(miss)))
            }
            Value::Range(r) => Ok(EvalOutcome::Value(match key {
                Value::Int(k) if r.contains_int(k) => Value::Int(k.clone()),
                _ => Value::atom(self.atoms.out_of_bounds),
            })),
            Value::Lazy(fid) if self.families.is_family_value(fam_val) => {
                self.demand_lookup(*fid, key).map(EvalOutcome::Value)
            }
            _ => Err(KernelError::TypeMismatch { prim: Prim::At }.into()),
        }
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
        match fam_val {
            Value::Family(entries) => {
                Ok(EvalOutcome::Value(Value::Bool(entries.contains_key(key))))
            }
            Value::Range(r) => {
                if key.is_atom() {
                    return Ok(EvalOutcome::Value(key.clone()));
                }
                Ok(EvalOutcome::Value(Value::Bool(
                    matches!(key, Value::Int(k) if r.contains_int(k)),
                )))
            }
            Value::Lazy(fid) if self.families.is_family_value(fam_val) => self
                .family_contains_key(*fid, key)
                .map(|b| EvalOutcome::Value(Value::Bool(b))),
            _ => Err(KernelError::TypeMismatch {
                prim: Prim::ContainsKey,
            }
            .into()),
        }
    }

    fn eval_prim_count(&mut self, args: Vec<Value>) -> Result<EvalOutcome, EvalBreak> {
        let [fam_val] = args.as_slice() else {
            return Err(KernelError::TypeMismatch { prim: Prim::Count }.into());
        };
        if fam_val.is_atom() {
            return Ok(EvalOutcome::Value(fam_val.clone()));
        }
        match fam_val {
            Value::Family(entries) => {
                let n = i64::try_from(entries.len()).unwrap_or(i64::MAX);
                Ok(EvalOutcome::Value(Value::Int(Int::from(n))))
            }
            Value::Range(r) => {
                let len = r.len().ok_or(KernelError::UnboundedFamily("count"))?;
                Ok(EvalOutcome::Value(Value::Int(len)))
            }
            Value::Lazy(fid) if self.families.is_family_value(fam_val) => self
                .count_family_domain(*fid)
                .map(|n| EvalOutcome::Value(Value::Int(n))),
            _ => Err(KernelError::TypeMismatch { prim: Prim::Count }.into()),
        }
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
                self.families.is_family_value(lhs),
                self.families.is_family_value(rhs),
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
        match fam_val {
            Value::Family(entries) => Ok(EvalOutcome::Value(
                canonical_first_entry(entries, self.interner)
                    .map_or_else(|| Value::atom(self.atoms.none), |(_, v)| v.clone()),
            )),
            Value::Range(r) => Ok(EvalOutcome::Value(
                r.nth(0)
                    .map_or_else(|| Value::atom(self.atoms.none), Value::Int),
            )),
            Value::Lazy(fid) if self.families.is_family_value(fam_val) => {
                if let Some(LazyFamilyNode::PMap { root }) = self.families.get(*fid) {
                    let Some((k, v)) = self.families.pmaps.first(*root) else {
                        return Ok(EvalOutcome::Value(Value::atom(self.atoms.none)));
                    };
                    if self.interner.is_none() || value_variant_rank(k) < 7 {
                        return Ok(EvalOutcome::Value(v.clone()));
                    }
                }
                let mut cursor = self.open_cursor(*fid)?;
                match self.next_cursor_item(&mut cursor)? {
                    Some((_, v)) => Ok(EvalOutcome::Value(v)),
                    None => Ok(EvalOutcome::Value(Value::atom(self.atoms.none))),
                }
            }
            _ => Err(KernelError::TypeMismatch { prim: Prim::First }.into()),
        }
    }

    fn eval_prim_last(&mut self, args: Vec<Value>) -> Result<EvalOutcome, EvalBreak> {
        let [fam_val] = args.as_slice() else {
            return Err(KernelError::TypeMismatch { prim: Prim::Last }.into());
        };
        if fam_val.is_atom() {
            return Ok(EvalOutcome::Value(fam_val.clone()));
        }
        match fam_val {
            Value::Family(entries) => Ok(EvalOutcome::Value(
                canonical_last_entry(entries, self.interner)
                    .map_or_else(|| Value::atom(self.atoms.none), |(_, v)| v.clone()),
            )),
            Value::Range(r) => {
                if r.is_unbounded() {
                    return Err(KernelError::UnboundedFamily("last").into());
                }
                Ok(EvalOutcome::Value(
                    r.last()
                        .map_or_else(|| Value::atom(self.atoms.none), Value::Int),
                ))
            }
            Value::Lazy(fid) if self.families.is_family_value(fam_val) => {
                self.last_family_value(*fid).map(EvalOutcome::Value)
            }
            _ => Err(KernelError::TypeMismatch { prim: Prim::Last }.into()),
        }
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
                self.families.is_family_value(fam_val),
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
                self.families.is_family_value(fam_val),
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
                (self.families.is_family_value(fam_val), fam_val),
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
                self.families.is_family_value(fam_val),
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
                self.families.is_family_value(fam_val),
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
        if self.families.is_unbounded(fid) {
            return Err(KernelError::UnboundedFamily("orderedValues").into());
        }
        let mut cursor = self.open_cursor(fid)?;
        let mut out = BTreeMap::new();
        let mut rank: i64 = 0;
        while let Some((_, val)) = self.next_cursor_item(&mut cursor)? {
            let mv = self.materialize_value(val)?;
            out.insert(Value::Int(Int::from(rank)), mv);
            rank = rank.saturating_add(1);
        }
        Ok(EvalOutcome::Value(Value::Family(out)))
    }

    fn eval_prim_sum(&mut self, args: Vec<Value>) -> Result<EvalOutcome, EvalBreak> {
        let (fam_val, identity) = match args.as_slice() {
            [fam] => (fam, None),
            [fam, id] => (fam, Some(id.clone())),
            _ => return Err(KernelError::TypeMismatch { prim: Prim::Sum }.into()),
        };
        if fam_val.is_atom() {
            return Ok(EvalOutcome::Value(fam_val.clone()));
        }
        let res = self.eval_fold_value(
            None,
            fam_val.clone(),
            FoldOpEval::Prim(Prim::Add),
            identity,
            1,
            FoldPolicy::Default,
        )?;
        Ok(EvalOutcome::Value(res))
    }
}

fn int_to_nonneg_usize(n: &Int, prim: Prim) -> Result<usize, KernelError> {
    n.to_i64()
        .map(|x| usize::try_from(x.max(0)).unwrap_or(0))
        .ok_or(KernelError::TypeMismatch { prim })
}

pub(crate) fn propagate_two_atoms(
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

//! Ordered sequence primitives (`SeqMake`, `SeqConcat`, `SeqSlice`,
//! `SeqSliceByKey`, `SeqSort`, `SeqChunkBy`, `SeqRangeSummary`,
//! `SeqOrderedValues`) for the reference kernel (`R3-02b2`).

use std::cmp::Ordering;
use std::collections::BTreeMap;

use zed_num::Int;

use crate::coll_prims::{propagate_args, take_n};
use crate::coll_seq_prims::{eval_array_prim, eval_bytes_prim, eval_range_slice};
use crate::diff_eq::empty_range_summary_identity;
use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalOutcome, EvalSession, break_to_outcome};
use crate::reduce::fold_values_prim;
use crate::term::{FoldPolicy, Prim};
use crate::value::{Value, merge_failure_atoms};
use crate::value_ord::{canonical_sorted_entries, map_has_symbol_key};

pub(crate) const SORT_FLAG_DESC: i64 = 1;
pub(crate) const SORT_FLAG_REVERSE_ONLY: i64 = 2;
pub(crate) const SORT_FLAG_HAS_KEY_FN: i64 = 4;
pub(crate) const SORT_FLAG_ELIDE_NOOP: i64 = 8;

pub(crate) const SLICE_KEY_FLAG_HAS_KEY_FN: i64 = 2;
pub(crate) const SLICE_KEY_FLAG_RANGE_ARG: i64 = 4;
pub(crate) const SLICE_KEY_FLAG_INCLUSIVE_HI: i64 = 8;

impl EvalSession<'_, '_> {
    /// Dispatches all `R3-02b2` sequence, prefix-scan, and join primitives.
    pub(crate) fn eval_r3_prim(
        &mut self,
        prim: Prim,
        args: Vec<Value>,
    ) -> Result<EvalOutcome, KernelError> {
        break_to_outcome(self.eval_r3_prim_inner(prim, args))
    }

    fn eval_r3_prim_inner(
        &mut self,
        prim: Prim,
        args: Vec<Value>,
    ) -> Result<EvalOutcome, EvalBreak> {
        match prim {
            Prim::SeqMake => Ok(EvalOutcome::Value(self.make_pvec(args))),
            Prim::SeqConcat => {
                eval_array_prim(&mut self.families, Prim::ArrayConcat, args, self.atoms)
                    .map(EvalOutcome::Value)
                    .map_err(EvalBreak::Err)
            }
            Prim::SeqSlice => self.eval_seq_slice(args).map(EvalOutcome::Value),
            Prim::SeqSliceByKey => self.eval_seq_slice_by_key(args),
            Prim::SeqSort => self.eval_seq_sort(args),
            Prim::SeqChunkBy => self.eval_seq_chunk_by(args),
            Prim::SeqRangeSummary => self.eval_seq_range_summary(args).map(EvalOutcome::Value),
            Prim::SeqOrderedValues => self.eval_seq_ordered_values(args).map(EvalOutcome::Value),
            Prim::PrefixScan => self.eval_prefix_scan(args),
            Prim::Join3 => self.eval_join3(args),
            Prim::JoinDiff => self.eval_join_diff(args).map(EvalOutcome::Value),
            Prim::JoinNWay => self.eval_join_nway(args).map(EvalOutcome::Value),
            _ => Err(KernelError::TypeMismatch { prim }.into()),
        }
    }

    pub(crate) fn extract_ordered_elems(
        &mut self,
        prim: Prim,
        op_name: &'static str,
        mut val: Value,
    ) -> Result<Vec<Value>, EvalBreak> {
        match val {
            Value::Tuple(ref mut elems) => Ok(std::mem::take(elems)),
            Value::Lazy(fid) if self.families.pvec_root(fid).is_some() => {
                let root = self
                    .families
                    .pvec_root(fid)
                    .unwrap_or(crate::pseq::EMPTY_SEQ);
                Ok(self.families.pvecs.to_vec(root))
            }
            other => {
                let map = self.materialize_coll_entries(prim, op_name, other)?;
                if let Some(interner) = self.interner
                    && map_has_symbol_key(&map)
                {
                    Ok(canonical_sorted_entries(&map, interner)
                        .into_iter()
                        .map(|(_, v)| v)
                        .collect())
                } else {
                    Ok(map.into_values().collect())
                }
            }
        }
    }

    fn eval_seq_ordered_values(&mut self, args: Vec<Value>) -> Result<Value, EvalBreak> {
        let [coll] = take_n::<1>(args, Prim::SeqOrderedValues)?;
        if coll.is_atom() {
            return Ok(coll);
        }
        let elems = self.extract_ordered_elems(Prim::SeqOrderedValues, "orderedValues", coll)?;
        Ok(self.make_pvec(elems))
    }

    fn eval_seq_slice(&mut self, args: Vec<Value>) -> Result<Value, EvalBreak> {
        let prim = Prim::SeqSlice;
        let [seq, a1, a2] = take_n::<3>(args, prim)?;
        if seq.is_atom() || a1.is_atom() || a2.is_atom() {
            let seq_ok = is_sliceable(&self.families, &seq);
            let a1_ok = matches!(a1, Value::Int(_) | Value::Range(_));
            let a2_ok = matches!(a2, Value::Int(_) | Value::Unit);
            return propagate_args(
                prim,
                &[(&seq, seq_ok), (&a1, a1_ok), (&a2, a2_ok)],
                self.atoms,
            )
            .map_err(EvalBreak::Err);
        }
        let (lo_val, hi_val) = resolve_positional_bounds(prim, a1, a2)?;
        if matches!(seq, Value::Range(_)) {
            return eval_range_slice(vec![seq, lo_val, hi_val], self.atoms).map_err(EvalBreak::Err);
        }
        if matches!(seq, Value::Bytes(_))
            || matches!(seq, Value::Lazy(fid) if self.families.pbytes_root(fid).is_some())
        {
            return eval_bytes_prim(
                &mut self.families,
                Prim::BytesSlice,
                vec![seq, lo_val, hi_val],
                self.atoms,
            )
            .map_err(EvalBreak::Err);
        }
        if matches!(seq, Value::Tuple(_))
            || matches!(seq, Value::Lazy(fid) if self.families.pvec_root(fid).is_some())
        {
            return eval_array_prim(
                &mut self.families,
                Prim::ArraySlice,
                vec![seq, lo_val, hi_val],
                self.atoms,
            )
            .map_err(EvalBreak::Err);
        }
        let elems = self.extract_ordered_elems(prim, "slice", seq)?;
        let (lo, hi) = clamp_range_bounds(&lo_val, &hi_val, elems.len(), prim)?;
        Ok(self.make_pvec(elems[lo..hi].to_vec()))
    }

    fn eval_seq_range_summary(&mut self, args: Vec<Value>) -> Result<Value, EvalBreak> {
        let prim = Prim::SeqRangeSummary;
        let mut it = args.into_iter();
        let (Some(seq), Some(a1), Some(a2)) = (it.next(), it.next(), it.next()) else {
            return Err(KernelError::TypeMismatch { prim }.into());
        };
        let carrier_hint = match (it.next(), it.next()) {
            (None, _) => 0,
            (Some(v), None) => u8::try_from(expect_i64(&v, prim)?)
                .map_err(|_| KernelError::TypeMismatch { prim })?,
            _ => return Err(KernelError::TypeMismatch { prim }.into()),
        };
        if seq.is_atom() || a1.is_atom() || a2.is_atom() {
            let seq_ok = is_sliceable(&self.families, &seq);
            let a1_ok = matches!(a1, Value::Int(_) | Value::Range(_));
            let a2_ok = matches!(a2, Value::Int(_) | Value::Unit);
            return propagate_args(
                prim,
                &[(&seq, seq_ok), (&a1, a1_ok), (&a2, a2_ok)],
                self.atoms,
            )
            .map_err(EvalBreak::Err);
        }
        let (lo_val, hi_val) = resolve_positional_bounds(prim, a1, a2)?;
        let elems = self.extract_ordered_elems(prim, "rangeSummary", seq)?;
        let (lo, hi) = clamp_range_bounds(&lo_val, &hi_val, elems.len(), prim)?;
        let slice = elems[lo..hi].to_vec();
        if slice.is_empty() {
            return empty_range_summary_identity(&elems, carrier_hint, prim)
                .map_err(EvalBreak::Err);
        }
        fold_values_prim(
            Prim::Add,
            slice,
            None,
            FoldPolicy::CanonicalTree,
            self.atoms,
        )
        .map_err(|err| match err {
            KernelError::TypeMismatch { .. } => EvalBreak::Err(KernelError::TypeMismatch { prim }),
            other => EvalBreak::Err(other),
        })
    }

    fn eval_seq_sort(&mut self, args: Vec<Value>) -> Result<EvalOutcome, EvalBreak> {
        let prim = Prim::SeqSort;
        let mut it = args.into_iter();
        let (Some(coll), Some(flags_val)) = (it.next(), it.next()) else {
            return Err(KernelError::TypeMismatch { prim }.into());
        };
        let key_fn = it.next();
        if it.next().is_some() {
            return Err(KernelError::TypeMismatch { prim }.into());
        }
        let flags = expect_i64(&flags_val, prim)?;
        if (flags & SORT_FLAG_ELIDE_NOOP) != 0 {
            return Ok(EvalOutcome::Value(coll));
        }
        if coll.is_atom() {
            return Ok(EvalOutcome::Value(coll));
        }
        if let Some(ref kf) = key_fn
            && kf.is_atom()
        {
            return Ok(EvalOutcome::Value(kf.clone()));
        }
        if (flags & SORT_FLAG_REVERSE_ONLY) != 0 {
            return self
                .eval_seq_reverse_only(prim, coll)
                .map(EvalOutcome::Value);
        }
        let elems = self.extract_ordered_elems(prim, "sort", coll)?;
        let desc = (flags & SORT_FLAG_DESC) != 0;
        let has_key = (flags & SORT_FLAG_HAS_KEY_FN) != 0;
        let mut keyed: Vec<(Value, Value)> = Vec::with_capacity(elems.len());
        if has_key {
            let kf = key_fn.ok_or(KernelError::TypeMismatch { prim })?;
            let two_arg = matches!(kf, Value::Closure(ref c) if c.params.len() == 2);
            for (idx, elem) in elems.into_iter().enumerate() {
                let call_args = if two_arg {
                    vec![
                        Value::Int(Int::from(i64::try_from(idx).unwrap_or(i64::MAX))),
                        elem.clone(),
                    ]
                } else {
                    vec![elem.clone()]
                };
                let key = match self.apply_value_call(kf.clone(), call_args)? {
                    EvalOutcome::Value(v) => v,
                    dep @ EvalOutcome::UndefinedDep { .. } => return Ok(dep),
                };
                if key.is_atom() {
                    return Ok(EvalOutcome::Value(key));
                }
                let key = self.normalize_key_if_lazy(key)?;
                keyed.push((key, elem));
            }
        } else {
            for elem in elems {
                let key = self.normalize_key_if_lazy(elem.clone())?;
                keyed.push((key, elem));
            }
        }
        keyed.sort_by(|(ka, _), (kb, _)| {
            let ord = self.cmp_keys(ka, kb);
            if desc { ord.reverse() } else { ord }
        });
        let out = keyed.into_iter().map(|(_, e)| e).collect();
        Ok(EvalOutcome::Value(self.make_pvec(out)))
    }

    fn eval_seq_reverse_only(&mut self, prim: Prim, mut coll: Value) -> Result<Value, EvalBreak> {
        match coll {
            Value::Bytes(ref mut bs) => {
                let mut out = std::mem::take(bs);
                out.reverse();
                Ok(Value::Bytes(out))
            }
            Value::Lazy(fid) if self.families.pbytes_root(fid).is_some() => {
                let root = self
                    .families
                    .pbytes_root(fid)
                    .unwrap_or(crate::pseq::EMPTY_SEQ);
                let mut bs = self.families.pbytes.to_vec(root);
                bs.reverse();
                Ok(Value::Bytes(bs))
            }
            other => {
                let mut elems = self.extract_ordered_elems(prim, "reverse", other)?;
                elems.reverse();
                Ok(self.make_pvec(elems))
            }
        }
    }

    fn eval_seq_chunk_by(&mut self, args: Vec<Value>) -> Result<EvalOutcome, EvalBreak> {
        let prim = Prim::SeqChunkBy;
        let [coll, key_fn] = take_n::<2>(args, prim)?;
        if coll.is_atom() || key_fn.is_atom() {
            let coll_ok = is_sliceable(&self.families, &coll);
            return propagate_args(
                prim,
                &[
                    (&coll, coll_ok),
                    (&key_fn, matches!(key_fn, Value::Closure(_))),
                ],
                self.atoms,
            )
            .map(EvalOutcome::Value)
            .map_err(EvalBreak::Err);
        }
        let elems = self.extract_ordered_elems(prim, "chunkBy", coll)?;
        let two_arg = matches!(key_fn, Value::Closure(ref c) if c.params.len() == 2);
        let mut chunks: Vec<Value> = Vec::new();
        let mut cur_key: Option<Value> = None;
        let mut cur_run: Vec<Value> = Vec::new();
        for (idx, elem) in elems.into_iter().enumerate() {
            let call_args = if two_arg {
                vec![
                    Value::Int(Int::from(i64::try_from(idx).unwrap_or(i64::MAX))),
                    elem.clone(),
                ]
            } else {
                vec![elem.clone()]
            };
            let key = match self.apply_value_call(key_fn.clone(), call_args)? {
                EvalOutcome::Value(v) => v,
                dep @ EvalOutcome::UndefinedDep { .. } => return Ok(dep),
            };
            if key.is_atom() {
                return Ok(EvalOutcome::Value(key));
            }
            let key = self.normalize_key_if_lazy(key)?;
            if let Some(ref prev) = cur_key
                && self.cmp_keys(prev, &key) == Ordering::Equal
            {
                cur_run.push(elem);
            } else {
                if !cur_run.is_empty() {
                    let run = std::mem::take(&mut cur_run);
                    chunks.push(self.make_pvec(run));
                }
                cur_key = Some(key);
                cur_run.push(elem);
            }
        }
        if !cur_run.is_empty() {
            chunks.push(self.make_pvec(cur_run));
        }
        Ok(EvalOutcome::Value(self.make_pvec(chunks)))
    }

    fn eval_seq_slice_by_key(&mut self, args: Vec<Value>) -> Result<EvalOutcome, EvalBreak> {
        let prim = Prim::SeqSliceByKey;
        let mut it = args.into_iter();
        let (Some(coll), Some(flags_val)) = (it.next(), it.next()) else {
            return Err(KernelError::TypeMismatch { prim }.into());
        };
        let rest: Vec<Value> = it.collect();
        if rest.is_empty() || rest.len() > 3 {
            return Err(KernelError::TypeMismatch { prim }.into());
        }
        let flags = expect_i64(&flags_val, prim)?;
        if let Some(atom_res) = check_slice_by_key_atoms(&coll, &rest, self.atoms) {
            return Ok(EvalOutcome::Value(atom_res));
        }
        let has_key_fn = (flags & SLICE_KEY_FLAG_HAS_KEY_FN) != 0;
        let is_range = (flags & SLICE_KEY_FLAG_RANGE_ARG) != 0;
        let inclusive_hi = (flags & SLICE_KEY_FLAG_INCLUSIVE_HI) != 0;
        let (mut bounds, key_fn) =
            parse_key_slice_args(rest, has_key_fn, is_range, inclusive_hi, prim)?;
        bounds.lo = self.normalize_key_if_lazy(bounds.lo)?;
        if let Some(hi) = bounds.hi.take() {
            bounds.hi = Some(self.normalize_key_if_lazy(hi)?);
        }
        let is_map_like = matches!(coll, Value::Family(_))
            || matches!(coll, Value::Lazy(fid) if self.families.pvec_root(fid).is_none() && self.families.pbytes_root(fid).is_none());
        if is_map_like && key_fn.is_none() {
            let map = self.materialize_coll_entries(prim, "sliceByKey", coll)?;
            let mut out = BTreeMap::new();
            for (k, v) in map {
                if self.key_in_bounds(&k, &bounds) {
                    out.insert(k, v);
                }
            }
            return Ok(EvalOutcome::Value(Value::Family(out)));
        }
        let elems = self.extract_ordered_elems(prim, "sliceByKey", coll)?;
        let mut out = Vec::new();
        let two_arg = matches!(key_fn, Some(Value::Closure(ref c)) if c.params.len() == 2);
        for (idx, elem) in elems.into_iter().enumerate() {
            let key = match key_fn {
                Some(ref kf) => {
                    let call_args = if two_arg {
                        vec![
                            Value::Int(Int::from(i64::try_from(idx).unwrap_or(i64::MAX))),
                            elem.clone(),
                        ]
                    } else {
                        vec![elem.clone()]
                    };
                    match self.apply_value_call(kf.clone(), call_args)? {
                        EvalOutcome::Value(v) => {
                            if v.is_atom() {
                                return Ok(EvalOutcome::Value(v));
                            }
                            self.normalize_key_if_lazy(v)?
                        }
                        dep @ EvalOutcome::UndefinedDep { .. } => return Ok(dep),
                    }
                }
                None => self.normalize_key_if_lazy(elem.clone())?,
            };
            if self.key_in_bounds(&key, &bounds) {
                out.push(elem);
            }
        }
        Ok(EvalOutcome::Value(self.make_pvec(out)))
    }

    fn key_in_bounds(&self, key: &Value, bounds: &KeySliceBounds) -> bool {
        if self.cmp_keys(key, &bounds.lo) == Ordering::Less {
            return false;
        }
        match &bounds.hi {
            None => true,
            Some(hi) => match self.cmp_keys(key, hi) {
                Ordering::Less => true,
                Ordering::Equal => bounds.inclusive_hi,
                Ordering::Greater => false,
            },
        }
    }
}

struct KeySliceBounds {
    lo: Value,
    hi: Option<Value>,
    inclusive_hi: bool,
}

fn check_slice_by_key_atoms(
    coll: &Value,
    rest: &[Value],
    atoms: crate::error::BuiltinAtoms,
) -> Option<Value> {
    let mut found = Vec::new();
    if coll.is_atom() {
        found.push(coll.clone());
    }
    for v in rest {
        if v.is_atom() {
            found.push(v.clone());
        }
    }
    if found.is_empty() {
        None
    } else {
        Some(merge_failure_atoms(found, atoms))
    }
}

fn parse_key_slice_args(
    mut rest: Vec<Value>,
    has_key_fn: bool,
    is_range: bool,
    inclusive_hi: bool,
    prim: Prim,
) -> Result<(KeySliceBounds, Option<Value>), KernelError> {
    let key_fn = if has_key_fn {
        Some(rest.pop().ok_or(KernelError::TypeMismatch { prim })?)
    } else {
        None
    };
    if is_range {
        let [rng] = take_n::<1>(rest, prim)?;
        let Value::Range(ref r) = rng else {
            return Err(KernelError::TypeMismatch { prim });
        };
        let bounds = KeySliceBounds {
            lo: Value::Int(r.start.clone()),
            hi: r.end.clone().map(Value::Int),
            inclusive_hi: r.inclusive,
        };
        Ok((bounds, key_fn))
    } else {
        let [lo, hi] = take_n::<2>(rest, prim)?;
        Ok((
            KeySliceBounds {
                lo,
                hi: Some(hi),
                inclusive_hi,
            },
            key_fn,
        ))
    }
}

pub(crate) use crate::scan_prims::expect_i64;
use crate::scan_prims::{clamp_range_bounds, resolve_positional_bounds};

fn is_sliceable(families: &crate::family::FamilyArena, val: &Value) -> bool {
    matches!(
        val,
        Value::Tuple(_) | Value::Bytes(_) | Value::Range(_) | Value::Family(_)
    ) || matches!(val, Value::Lazy(fid) if families.get(*fid).is_some())
}

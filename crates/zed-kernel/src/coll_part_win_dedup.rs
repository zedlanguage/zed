//! Kernel reference evaluator helpers for `isSorted`/`isSortedBy`,
//! `distinct`/`distinctBy`, `dedup`/`dedupBy`, and `frequencies`/`countsBy`
//! (`design/03-03 §3.4.1`, Wave Q3).

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use zed_num::Int;

use crate::KernelError;
use crate::coll_part_win_prims::{
    COUNTS_BY_2, CollKind, DEDUP_BY, DISTINCT_BY_2, IS_SORTED, IS_SORTED_BY_2,
};
use crate::eval::{EvalOutcome, EvalSession};
use crate::eval_frames::EvalBreak;
use crate::term::Prim;
use crate::value::Value;

impl EvalSession<'_, '_> {
    pub(crate) fn eval_cpw_is_sorted(
        &mut self,
        mode: i64,
        recv: Value,
        key_fn: Option<Value>,
    ) -> Result<EvalOutcome, EvalBreak> {
        if mode == IS_SORTED && self.as_range_val(&recv).is_some() {
            return Ok(EvalOutcome::Value(Value::Bool(true)));
        }
        let entries = self.extract_cpw_kv(self.detect_coll_kind(&recv), "isSorted", recv)?;
        let two_arg = mode == IS_SORTED_BY_2;
        let mut prev_k: Option<Value> = None;
        for (k, v) in entries {
            let cur_k = if let Some(ref f) = key_fn {
                match self.call_cb(f, two_arg, &k, &v)? {
                    EvalOutcome::Value(val) => {
                        if val.is_atom() {
                            return Ok(EvalOutcome::Value(val));
                        }
                        self.normalize_key_if_lazy(val)?
                    }
                    dep @ EvalOutcome::UndefinedDep { .. } => return Ok(dep),
                }
            } else {
                self.normalize_key_if_lazy(v)?
            };
            if let Some(ref pk) = prev_k
                && self.cmp_keys(pk, &cur_k) == Ordering::Greater
            {
                return Ok(EvalOutcome::Value(Value::Bool(false)));
            }
            prev_k = Some(cur_k);
        }
        Ok(EvalOutcome::Value(Value::Bool(true)))
    }

    pub(crate) fn eval_cpw_distinct(
        &mut self,
        mode: i64,
        recv: Value,
        key_fn: Option<Value>,
    ) -> Result<EvalOutcome, EvalBreak> {
        let is_bytes = self.extract_bytes_vec(&recv).is_some();
        let kind = if is_bytes {
            CollKind::Bytes
        } else {
            CollKind::Array
        };
        let entries = self.extract_cpw_kv(self.detect_coll_kind(&recv), "distinct", recv)?;
        let two_arg = mode == DISTINCT_BY_2;
        let mut seen: BTreeSet<Value> = BTreeSet::new();
        let mut out: Vec<(Value, Value)> = Vec::new();
        for (k, v) in entries {
            let dk = if let Some(ref f) = key_fn {
                match self.call_cb(f, two_arg, &k, &v)? {
                    EvalOutcome::Value(val) => {
                        if val.is_atom() {
                            return Ok(EvalOutcome::Value(val));
                        }
                        self.normalize_key_if_lazy(val)?
                    }
                    dep @ EvalOutcome::UndefinedDep { .. } => return Ok(dep),
                }
            } else {
                self.normalize_key_if_lazy(v.clone())?
            };
            if seen.insert(dk) {
                out.push((k, v));
            }
        }
        Ok(EvalOutcome::Value(self.rebuild_coll(kind, out)))
    }

    pub(crate) fn eval_cpw_dedup(
        &mut self,
        mode: i64,
        recv: Value,
        eq_fn: Option<Value>,
    ) -> Result<EvalOutcome, EvalBreak> {
        let is_bytes = self.extract_bytes_vec(&recv).is_some();
        let kind = if is_bytes {
            CollKind::Bytes
        } else {
            CollKind::Array
        };
        let entries = self.extract_cpw_kv(self.detect_coll_kind(&recv), "dedup", recv)?;
        let mut out: Vec<(Value, Value)> = Vec::new();
        let mut prev_val: Option<Value> = None;
        for (k, v) in entries {
            let same = if let Some(ref pv) = prev_val {
                if mode == DEDUP_BY {
                    let f = eq_fn.as_ref().ok_or(KernelError::TypeMismatch {
                        prim: Prim::CollPartWin,
                    })?;
                    match self.apply_value_call(f.clone(), vec![pv.clone(), v.clone()])? {
                        EvalOutcome::Value(val) => {
                            if val.is_atom() {
                                return Ok(EvalOutcome::Value(val));
                            }
                            let Value::Bool(b) = val else {
                                return Err(KernelError::TypeMismatch {
                                    prim: Prim::CollPartWin,
                                }
                                .into());
                            };
                            b
                        }
                        dep @ EvalOutcome::UndefinedDep { .. } => return Ok(dep),
                    }
                } else {
                    self.cmp_keys(pv, &v) == Ordering::Equal
                }
            } else {
                false
            };
            if !same {
                prev_val = Some(v.clone());
                out.push((k, v));
            }
        }
        Ok(EvalOutcome::Value(self.rebuild_coll(kind, out)))
    }

    pub(crate) fn eval_cpw_counts(
        &mut self,
        mode: i64,
        recv: Value,
        key_fn: Option<Value>,
    ) -> Result<EvalOutcome, EvalBreak> {
        let entries = self.extract_cpw_kv(self.detect_coll_kind(&recv), "frequencies", recv)?;
        let two_arg = mode == COUNTS_BY_2;
        let mut counts: BTreeMap<Value, i64> = BTreeMap::new();
        for (k, v) in entries {
            let ck = if let Some(ref f) = key_fn {
                match self.call_cb(f, two_arg, &k, &v)? {
                    EvalOutcome::Value(val) => {
                        if val.is_atom() {
                            return Ok(EvalOutcome::Value(val));
                        }
                        self.normalize_key_if_lazy(val)?
                    }
                    dep @ EvalOutcome::UndefinedDep { .. } => return Ok(dep),
                }
            } else {
                self.normalize_key_if_lazy(v)?
            };
            *counts.entry(ck).or_insert(0) += 1;
        }
        let mut out = BTreeMap::new();
        for (k, n) in counts {
            out.insert(k, Value::Int(Int::from(n)));
        }
        Ok(EvalOutcome::Value(Value::Family(out)))
    }
}

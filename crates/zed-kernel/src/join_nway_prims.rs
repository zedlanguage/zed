//! N-way relational joins (`joinN`, `zipN`), interval overlap joins, and
//! canonical range-algebra joins for the reference kernel (`R3-02b2`).

use std::cmp::Ordering;
use std::collections::BTreeMap;

use crate::coll_prims::take_n;
use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalSession};
use crate::seq_prims::expect_i64;
use crate::term::Prim;
use crate::value::{Value, merge_failure_atoms};

const NWAY_JOIN_INNER: i64 = 0;
const NWAY_ZIP: i64 = 1;
const NWAY_INTERVAL_CLOSED: i64 = 2;
const NWAY_INTERVAL_HALF_OPEN: i64 = 3;
const NWAY_RANGE_UNION: i64 = 4;
const NWAY_RANGE_INTERSECT: i64 = 5;
const NWAY_RANGE_DIFF: i64 = 6;

impl EvalSession<'_, '_> {
    /// Evaluates `Prim::JoinNWay` (`joinN`, `zipN`, `intervalJoin`, `rangeUnion/Intersect/Diff`).
    pub(crate) fn eval_join_nway(&mut self, args: Vec<Value>) -> Result<Value, EvalBreak> {
        let prim = Prim::JoinNWay;
        if args.len() < 3 {
            return Err(KernelError::TypeMismatch { prim }.into());
        }
        let mut it = args.into_iter();
        let mode_val = it.next().ok_or(KernelError::TypeMismatch { prim })?;
        let mode = expect_i64(&mode_val, prim)?;
        let colls: Vec<Value> = it.collect();
        let atoms_found: Vec<Value> = colls.iter().filter(|v| v.is_atom()).cloned().collect();
        if !atoms_found.is_empty() {
            return Ok(merge_failure_atoms(atoms_found, self.atoms));
        }
        match mode {
            NWAY_JOIN_INNER => self.eval_nway_inner(colls, false),
            NWAY_ZIP => self.eval_nway_inner(colls, true),
            NWAY_INTERVAL_CLOSED => self.eval_interval_join(colls, false),
            NWAY_INTERVAL_HALF_OPEN => self.eval_interval_join(colls, true),
            NWAY_RANGE_UNION | NWAY_RANGE_INTERSECT | NWAY_RANGE_DIFF => {
                self.eval_range_algebra(colls, mode)
            }
            _ => Err(KernelError::TypeMismatch { prim }.into()),
        }
    }

    fn eval_nway_inner(
        &mut self,
        colls: Vec<Value>,
        assert_equal: bool,
    ) -> Result<Value, EvalBreak> {
        let mut maps = Vec::with_capacity(colls.len());
        for c in colls {
            maps.push(self.materialize_coll_entries(Prim::JoinNWay, "joinN", c)?);
        }
        if assert_equal {
            let first = &maps[0];
            for other in &maps[1..] {
                if other.len() != first.len() || !first.keys().all(|k| other.contains_key(k)) {
                    return Ok(Value::atom(self.atoms.assert_empty));
                }
            }
        }
        let mut out = BTreeMap::new();
        for (k, v0) in &maps[0] {
            let mut row = Vec::with_capacity(maps.len());
            row.push(v0.clone());
            let mut present_all = true;
            for other in &maps[1..] {
                if let Some(v) = other.get(k) {
                    row.push(v.clone());
                } else {
                    present_all = false;
                    break;
                }
            }
            if present_all {
                out.insert(k.clone(), Value::Tuple(row));
            }
        }
        Ok(Value::Family(out))
    }

    fn eval_interval_join(
        &mut self,
        colls: Vec<Value>,
        half_open: bool,
    ) -> Result<Value, EvalBreak> {
        let [lhs, rhs] = take_n::<2>(colls, Prim::JoinNWay)?;
        let l_items = self.extract_ordered_elems(Prim::JoinNWay, "intervalJoin", lhs)?;
        let r_items = self.extract_ordered_elems(Prim::JoinNWay, "intervalJoin", rhs)?;
        let mut l_iv: Vec<_> = self
            .parse_interval_triples(l_items)?
            .into_iter()
            .filter(|(lo, hi, _, _)| self.interval_nonempty(lo, hi, half_open))
            .collect();
        let mut r_iv: Vec<_> = self
            .parse_interval_triples(r_items)?
            .into_iter()
            .filter(|(lo, hi, _, _)| self.interval_nonempty(lo, hi, half_open))
            .collect();
        l_iv.sort_by(|a, b| {
            self.cmp_keys(&a.0, &b.0)
                .then_with(|| self.cmp_keys(&a.1, &b.1))
                .then_with(|| a.2.cmp(&b.2))
        });
        r_iv.sort_by(|a, b| {
            self.cmp_keys(&a.0, &b.0)
                .then_with(|| self.cmp_keys(&a.1, &b.1))
                .then_with(|| a.2.cmp(&b.2))
        });
        let mut r_prefix_max_hi: Vec<&Value> = Vec::with_capacity(r_iv.len());
        for (_, rhi, _, _) in &r_iv {
            let next_max = match r_prefix_max_hi.last().copied() {
                Some(prev) if self.cmp_keys(prev, rhi) == Ordering::Greater => prev,
                _ => rhi,
            };
            r_prefix_max_hi.push(next_max);
        }
        let mut out = Vec::new();
        for (llo, lhi, _, lv) in &l_iv {
            let r_end = r_iv.partition_point(|(rlo, _, _, _)| {
                let ord = self.cmp_keys(rlo, lhi);
                if half_open {
                    ord == Ordering::Less
                } else {
                    ord != Ordering::Greater
                }
            });
            let r_start = r_prefix_max_hi[..r_end].partition_point(|&max_hi| {
                let ord = self.cmp_keys(max_hi, llo);
                if half_open {
                    ord != Ordering::Greater
                } else {
                    ord == Ordering::Less
                }
            });
            for (rlo, rhi, _, rv) in &r_iv[r_start..r_end] {
                if self.intervals_overlap(llo, lhi, rlo, rhi, half_open) {
                    out.push(Value::Tuple(vec![lv.clone(), rv.clone()]));
                }
            }
        }
        Ok(Value::Tuple(out))
    }

    fn eval_range_algebra(&mut self, colls: Vec<Value>, mode: i64) -> Result<Value, EvalBreak> {
        let [lhs, rhs] = take_n::<2>(colls, Prim::JoinNWay)?;
        let l_raw = self.extract_ordered_elems(Prim::JoinNWay, "rangeAlgebra", lhs)?;
        let r_raw = self.extract_ordered_elems(Prim::JoinNWay, "rangeAlgebra", rhs)?;
        let a = self.canonicalize_half_open(l_raw)?;
        let b = self.canonicalize_half_open(r_raw)?;
        let spans = match mode {
            NWAY_RANGE_UNION => self.range_union_spans(&a, &b),
            NWAY_RANGE_INTERSECT => self.range_intersect_spans(&a, &b),
            _ => self.range_diff_spans(&a, &b),
        };
        Ok(Value::Tuple(
            spans
                .into_iter()
                .map(|(lo, hi)| Value::Tuple(vec![lo, hi]))
                .collect(),
        ))
    }

    fn parse_interval_triples(
        &mut self,
        items: Vec<Value>,
    ) -> Result<Vec<(Value, Value, u64, Value)>, EvalBreak> {
        let mut out = Vec::with_capacity(items.len());
        for (idx, item) in items.into_iter().enumerate() {
            let elems = self.extract_ordered_elems(Prim::JoinNWay, "intervalJoin", item)?;
            let [lo, hi, val] = take_n::<3>(elems, Prim::JoinNWay)?;
            out.push((lo, hi, idx as u64, val));
        }
        Ok(out)
    }

    fn canonicalize_half_open(
        &mut self,
        items: Vec<Value>,
    ) -> Result<Vec<(Value, Value)>, EvalBreak> {
        let mut valid = Vec::with_capacity(items.len());
        for item in items {
            let elems = self.extract_ordered_elems(Prim::JoinNWay, "rangeAlgebra", item)?;
            let [lo, hi] = take_n::<2>(elems, Prim::JoinNWay)?;
            if self.cmp_keys(&lo, &hi) == Ordering::Less {
                valid.push((lo, hi));
            }
        }
        valid.sort_by(|a, b| {
            self.cmp_keys(&a.0, &b.0)
                .then_with(|| self.cmp_keys(&a.1, &b.1))
        });
        let mut merged: Vec<(Value, Value)> = Vec::new();
        for (lo, hi) in valid {
            if let Some(last) = merged.last_mut()
                && self.cmp_keys(&lo, &last.1) != Ordering::Greater
            {
                if self.cmp_keys(&hi, &last.1) == Ordering::Greater {
                    last.1 = hi;
                }
                continue;
            }
            merged.push((lo, hi));
        }
        Ok(merged)
    }

    fn range_union_spans(&self, a: &[(Value, Value)], b: &[(Value, Value)]) -> Vec<(Value, Value)> {
        let mut all = Vec::with_capacity(a.len() + b.len());
        all.extend(a.iter().cloned());
        all.extend(b.iter().cloned());
        all.sort_by(|x, y| {
            self.cmp_keys(&x.0, &y.0)
                .then_with(|| self.cmp_keys(&x.1, &y.1))
        });
        let mut out: Vec<(Value, Value)> = Vec::new();
        for (lo, hi) in all {
            if let Some(last) = out.last_mut()
                && self.cmp_keys(&lo, &last.1) != Ordering::Greater
            {
                if self.cmp_keys(&hi, &last.1) == Ordering::Greater {
                    last.1 = hi;
                }
                continue;
            }
            out.push((lo, hi));
        }
        out
    }

    fn range_intersect_spans(
        &self,
        a: &[(Value, Value)],
        b: &[(Value, Value)],
    ) -> Vec<(Value, Value)> {
        let (mut i, mut j) = (0usize, 0usize);
        let mut out = Vec::new();
        while i < a.len() && j < b.len() {
            let (alo, ahi) = &a[i];
            let (blo, bhi) = &b[j];
            let lo = if self.cmp_keys(alo, blo) != Ordering::Less {
                alo
            } else {
                blo
            };
            let hi = if self.cmp_keys(ahi, bhi) != Ordering::Greater {
                ahi
            } else {
                bhi
            };
            if self.cmp_keys(lo, hi) == Ordering::Less {
                out.push((lo.clone(), hi.clone()));
            }
            match self.cmp_keys(ahi, bhi) {
                Ordering::Less => i += 1,
                Ordering::Greater => j += 1,
                Ordering::Equal => {
                    i += 1;
                    j += 1;
                }
            }
        }
        out
    }

    fn range_diff_spans(&self, a: &[(Value, Value)], b: &[(Value, Value)]) -> Vec<(Value, Value)> {
        let mut out = Vec::new();
        let mut j = 0usize;
        for (alo, ahi) in a {
            let mut lo = alo.clone();
            while j < b.len() {
                let (blo, bhi) = &b[j];
                if self.cmp_keys(bhi, &lo) != Ordering::Greater {
                    j += 1;
                    continue;
                }
                if self.cmp_keys(blo, ahi) != Ordering::Less {
                    break;
                }
                if self.cmp_keys(blo, &lo) == Ordering::Greater {
                    out.push((lo.clone(), blo.clone()));
                }
                if self.cmp_keys(bhi, ahi) != Ordering::Less {
                    lo = ahi.clone();
                    break;
                }
                lo = bhi.clone();
                j += 1;
            }
            if self.cmp_keys(&lo, ahi) == Ordering::Less {
                out.push((lo, ahi.clone()));
            }
        }
        out
    }

    fn interval_nonempty(&self, lo: &Value, hi: &Value, half_open: bool) -> bool {
        match self.cmp_keys(lo, hi) {
            Ordering::Less => true,
            Ordering::Equal => !half_open,
            Ordering::Greater => false,
        }
    }

    fn intervals_overlap(
        &self,
        lo1: &Value,
        hi1: &Value,
        lo2: &Value,
        hi2: &Value,
        half_open: bool,
    ) -> bool {
        if half_open {
            self.cmp_keys(lo1, hi2) == Ordering::Less && self.cmp_keys(lo2, hi1) == Ordering::Less
        } else {
            self.cmp_keys(lo1, hi2) != Ordering::Greater
                && self.cmp_keys(lo2, hi1) != Ordering::Greater
        }
    }
}

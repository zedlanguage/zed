//! Iterative canonical structural equality for `Map.diff` preserving the
//! `Tuple` vs sequence (`PVec`) distinction while resolving independently
//! allocated persistent containers (`PVec`, `PBytes`, `PMap`, lazy families).

use std::cmp::Ordering;
use std::collections::BTreeMap;

use zed_num::{CanonF64, Int, Rat};

use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalOutcome, EvalSession};
use crate::family::LazyFamilyNode;
use crate::remap_prims::tuple_to_family_map;
use crate::term::Prim;
use crate::value::{FamilyId, Value};
use crate::value_ord::value_has_lazy;

#[derive(Debug)]
enum NormVal {
    Tuple(Vec<Value>),
    Seq(Vec<Value>),
    Bytes(Vec<u8>),
    Map(Vec<(Value, Value)>),
    Other(Value),
}

impl EvalSession<'_, '_> {
    /// Wraps `elems` in an arena-backed persistent sequence (`LazyFamilyNode::PVec`)
    /// so sequences remain distinct from fixed-arity tuples during evaluation.
    pub(crate) fn make_pvec(&mut self, elems: Vec<Value>) -> Value {
        let root = self.families.pvecs.build_from_vec(elems);
        Value::Lazy(self.families.alloc_pvec(root))
    }

    /// Wraps `map` (`{ e -> e }`) in an arena-backed persistent set (`alloc_pset`)
    /// so `Set` remains distinct from `Map` during dynamic type tests and `whereMap`.
    pub(crate) fn make_pset(&mut self, map: BTreeMap<Value, Value>) -> Value {
        let root = self.families.pmaps.build_from_btree(&map);
        Value::Lazy(self.families.alloc_pset(root))
    }

    /// Materializes any nested lazy containers in a lookup/sort key in `O(1)`
    /// fast path for scalar keys so structurally equal keys compare identically.
    pub(crate) fn normalize_key_if_lazy(&mut self, key: Value) -> Result<Value, EvalBreak> {
        if value_has_lazy(&key) {
            self.materialize_finite_lazy_deep(key)
        } else {
            Ok(key)
        }
    }

    /// Returns `true` iff `lhs` and `rhs` are canonically equal for `Map.diff`,
    /// distinguishing fixed-arity `Tuple` from sequence (`Array`/`Seq`/`PVec`),
    /// comparing `f64` by exact canonical bit pattern (`-0.0 != +0.0`,
    /// `NaN == NaN`), and resolving independently allocated lazy containers.
    pub(crate) fn diff_values_equal(
        &mut self,
        lhs: &Value,
        rhs: &Value,
    ) -> Result<bool, EvalBreak> {
        let mut stack: Vec<(Value, Value)> = vec![(lhs.clone(), rhs.clone())];
        while let Some((a, b)) = stack.pop() {
            if let (Value::Lazy(fa), Value::Lazy(fb)) = (&a, &b)
                && self.same_lazy_root(*fa, *fb)
            {
                continue;
            }
            if !self.step_diff_eq(a, b, &mut stack)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn same_lazy_root(&self, fa: FamilyId, fb: FamilyId) -> bool {
        fa == fb
            || match (self.families.get(fa), self.families.get(fb)) {
                (
                    Some(LazyFamilyNode::PVec { root: a }),
                    Some(LazyFamilyNode::PVec { root: b }),
                )
                | (
                    Some(LazyFamilyNode::PBytes { root: a }),
                    Some(LazyFamilyNode::PBytes { root: b }),
                ) => a == b,
                (
                    Some(LazyFamilyNode::PMap { root: a }),
                    Some(LazyFamilyNode::PMap { root: b }),
                ) => a == b && self.families.is_pset(fa) == self.families.is_pset(fb),
                _ => false,
            }
    }

    fn step_diff_eq(
        &mut self,
        a: Value,
        b: Value,
        stack: &mut Vec<(Value, Value)>,
    ) -> Result<bool, EvalBreak> {
        match (self.normalize_diff_val(a)?, self.normalize_diff_val(b)?) {
            (NormVal::Tuple(xs), NormVal::Tuple(ys)) | (NormVal::Seq(xs), NormVal::Seq(ys)) => {
                Ok(push_seq_pairs(xs, ys, stack))
            }
            (NormVal::Bytes(xa), NormVal::Bytes(xb)) => Ok(xa == xb),
            (NormVal::Map(ma), NormVal::Map(mb)) => Ok(self.push_map_pairs(ma, mb, stack)),
            (NormVal::Other(va), NormVal::Other(vb)) => Ok(step_other_diff_eq(va, vb, stack)),
            _ => Ok(false),
        }
    }

    fn normalize_diff_val(&mut self, mut val: Value) -> Result<NormVal, EvalBreak> {
        match val {
            Value::Tuple(ref mut xs) => Ok(NormVal::Tuple(std::mem::take(xs))),
            Value::Bytes(ref mut bs) => Ok(NormVal::Bytes(std::mem::take(bs))),
            Value::Family(ref mut map) => {
                let mut entries: Vec<(Value, Value)> = std::mem::take(map).into_iter().collect();
                entries.sort_by(|(ka, _), (kb, _)| self.cmp_keys(ka, kb));
                Ok(NormVal::Map(entries))
            }
            Value::Lazy(fid) => {
                if let Some(root) = self.families.pvec_root(fid) {
                    return Ok(NormVal::Seq(self.families.pvecs.to_vec(root)));
                }
                if let Some(root) = self.families.pbytes_root(fid) {
                    return Ok(NormVal::Bytes(self.families.pbytes.to_vec(root)));
                }
                if let Some(LazyFamilyNode::Range(r)) = self.families.get(fid) {
                    return Ok(NormVal::Other(Value::Range(r.clone())));
                }
                let entries =
                    self.sorted_diff_entries_of(Prim::JoinDiff, "diff", Value::Lazy(fid))?;
                Ok(NormVal::Map(entries))
            }
            other => Ok(NormVal::Other(other)),
        }
    }

    /// Extracts canonically sorted `(key, value)` entries for `Map.diff`
    /// without collapsing nested `LazyFamilyNode::PVec` values into `Tuple`.
    pub(crate) fn sorted_diff_entries_of(
        &mut self,
        prim: Prim,
        op_name: &'static str,
        mut val: Value,
    ) -> Result<Vec<(Value, Value)>, EvalBreak> {
        let mut entries: Vec<(Value, Value)> = match val {
            Value::Tuple(ref mut elems) => tuple_to_family_map(std::mem::take(elems))
                .into_iter()
                .collect(),
            Value::Lazy(fid) if self.families.pvec_root(fid).is_some() => {
                let root = self
                    .families
                    .pvec_root(fid)
                    .unwrap_or(crate::pseq::EMPTY_SEQ);
                tuple_to_family_map(self.families.pvecs.to_vec(root))
                    .into_iter()
                    .collect()
            }
            Value::Lazy(fid) if self.families.pbytes_root(fid).is_some() => {
                return Err(KernelError::TypeMismatch { prim }.into());
            }
            Value::Family(ref mut map) => std::mem::take(map).into_iter().collect(),
            Value::Lazy(fid) => self.shallow_lazy_entries(fid, op_name)?,
            other => {
                let fid = self
                    .families
                    .ensure_family_id(other)
                    .ok_or(KernelError::TypeMismatch { prim })?;
                self.shallow_lazy_entries(fid, op_name)?
            }
        };
        entries.sort_by(|(ka, _), (kb, _)| self.cmp_keys(ka, kb));
        Ok(entries)
    }

    fn shallow_lazy_entries(
        &mut self,
        fid: FamilyId,
        op_name: &'static str,
    ) -> Result<Vec<(Value, Value)>, EvalBreak> {
        if self.families.is_unbounded(fid) {
            return Err(KernelError::UnboundedFamily(op_name).into());
        }
        if let Some(LazyFamilyNode::PMap { root }) = self.families.get(fid) {
            let root = *root;
            return Ok(self.families.pmaps.to_btree(root).into_iter().collect());
        }
        if let Some(LazyFamilyNode::Concrete { entries, .. }) = self.families.get(fid) {
            return Ok(entries.clone().into_iter().collect());
        }
        let mut cursor = self.open_cursor(fid)?;
        let mut out = Vec::new();
        while let Some((k, v)) = self.next_cursor_item(&mut cursor)? {
            let nk = self.normalize_key_if_lazy(k)?;
            out.push((nk, v));
        }
        Ok(out)
    }

    fn push_map_pairs(
        &self,
        ma: Vec<(Value, Value)>,
        mb: Vec<(Value, Value)>,
        stack: &mut Vec<(Value, Value)>,
    ) -> bool {
        if ma.len() != mb.len() {
            return false;
        }
        for ((ka, va), (kb, vb)) in ma.into_iter().zip(mb) {
            if self.cmp_keys(&ka, &kb) != Ordering::Equal {
                return false;
            }
            stack.push((va, vb));
        }
        true
    }
}

fn push_seq_pairs(xs: Vec<Value>, ys: Vec<Value>, stack: &mut Vec<(Value, Value)>) -> bool {
    if xs.len() != ys.len() {
        return false;
    }
    for pair in xs.into_iter().zip(ys) {
        stack.push(pair);
    }
    true
}

fn step_other_diff_eq(mut a: Value, mut b: Value, stack: &mut Vec<(Value, Value)>) -> bool {
    match (&mut a, &mut b) {
        (Value::Unit, Value::Unit) | (Value::UnboundKey, Value::UnboundKey) => true,
        (Value::Bool(x), Value::Bool(y)) => x == y,
        (Value::Int(x), Value::Int(y)) => x == y,
        (Value::Rat(x), Value::Rat(y)) => x == y,
        (Value::F64(x), Value::F64(y)) => x.get().to_bits() == y.get().to_bits(),
        (Value::Str(x), Value::Str(y)) => x == y,
        (Value::Range(x), Value::Range(y)) => x == y,
        (Value::IntervalSet(x), Value::IntervalSet(y)) => x == y,
        (Value::Closure(x), Value::Closure(y)) => x == y,
        (
            Value::Atom {
                name: na,
                payload: pa,
            },
            Value::Atom {
                name: nb,
                payload: pb,
            },
        ) => na == nb && push_seq_pairs(std::mem::take(pa), std::mem::take(pb), stack),
        (Value::KeyPath(xs), Value::KeyPath(ys)) => {
            push_seq_pairs(std::mem::take(xs), std::mem::take(ys), stack)
        }
        (Value::Record(xs), Value::Record(ys)) => {
            let (xs, ys) = (std::mem::take(xs), std::mem::take(ys));
            xs.len() == ys.len()
                && xs
                    .into_iter()
                    .zip(ys)
                    .all(|((kx, vx), (ky, vy))| (kx == ky).then(|| stack.push((vx, vy))).is_some())
        }
        _ => false,
    }
}

/// Returns the additive identity for an empty `SeqRangeSummary` slice based on
/// the sequence's carrier (`int -> 0`, `f64 -> -0.0`, `rat -> 0r`), rejecting
/// non-numeric carriers with `KernelError::TypeMismatch`.
///
/// When `elems` contains no non-atom elements, `carrier_hint` (`0 = infer`,
/// `1 = int`, `2 = f64`, `3 = rat`) supplies the static scalar carrier.
pub(crate) fn empty_range_summary_identity(
    elems: &[Value],
    carrier_hint: u8,
    prim: Prim,
) -> Result<Value, KernelError> {
    for elem in elems {
        if elem.is_atom() {
            continue;
        }
        return match elem {
            Value::Int(_) => Ok(Value::Int(Int::zero())),
            Value::F64(_) => Ok(Value::F64(CanonF64::new(-0.0))),
            Value::Rat(_) => Ok(Value::Rat(Rat::zero())),
            _ => Err(KernelError::TypeMismatch { prim }),
        };
    }
    match carrier_hint {
        0 | 1 => Ok(Value::Int(Int::zero())),
        2 => Ok(Value::F64(CanonF64::new(-0.0))),
        3 => Ok(Value::Rat(Rat::zero())),
        _ => Err(KernelError::TypeMismatch { prim }),
    }
}

pub(crate) struct KeySliceBounds {
    pub(crate) lo: Value,
    pub(crate) hi: Option<Value>,
    pub(crate) inclusive_hi: bool,
    pub(crate) desc: bool,
}

pub(crate) enum SliceStop {
    Break(EvalBreak),
    Early(EvalOutcome),
}

impl From<EvalBreak> for SliceStop {
    fn from(b: EvalBreak) -> Self {
        Self::Break(b)
    }
}

impl From<KernelError> for SliceStop {
    fn from(e: KernelError) -> Self {
        Self::Break(EvalBreak::Err(e))
    }
}

impl EvalSession<'_, '_> {
    pub(crate) fn bsearch_seq_bounds(
        &mut self,
        n: usize,
        bounds: &KeySliceBounds,
        key_fn: Option<&Value>,
        get_pair: impl Fn(&Self, usize) -> (Value, Value),
    ) -> Result<(usize, usize), SliceStop> {
        let two_arg = matches!(key_fn, Some(Value::Closure(c)) if c.params.len() == 2);
        let below_hi = |s: &Self, k: &Value, hi: &Value| match s.cmp_keys(k, hi) {
            Ordering::Less => true,
            Ordering::Equal => bounds.inclusive_hi,
            Ordering::Greater => false,
        };
        let (s, e) = if !bounds.desc {
            let s = self.bsearch_part(n, key_fn, two_arg, &get_pair, |s, k| {
                s.cmp_keys(k, &bounds.lo) == Ordering::Less
            })?;
            let e = match &bounds.hi {
                None => n,
                Some(hi) => {
                    self.bsearch_part(n, key_fn, two_arg, &get_pair, |s, k| below_hi(s, k, hi))?
                }
            };
            (s, e)
        } else {
            let s = match &bounds.hi {
                None => 0,
                Some(hi) => {
                    self.bsearch_part(n, key_fn, two_arg, &get_pair, |s, k| !below_hi(s, k, hi))?
                }
            };
            let e = self.bsearch_part(n, key_fn, two_arg, &get_pair, |s, k| {
                s.cmp_keys(k, &bounds.lo) != Ordering::Less
            })?;
            (s, e)
        };
        Ok((s, e.max(s)))
    }

    fn bsearch_part(
        &mut self,
        n: usize,
        key_fn: Option<&Value>,
        two_arg: bool,
        get_pair: &impl Fn(&Self, usize) -> (Value, Value),
        pred_left: impl Fn(&Self, &Value) -> bool,
    ) -> Result<usize, SliceStop> {
        let (mut lo, mut hi) = (0usize, n);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let (k_val, elem) = get_pair(self, mid);
            let key = self.eval_slice_key_opt(key_fn, two_arg, k_val, elem, false)?;
            if pred_left(self, &key) {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        Ok(lo)
    }

    fn eval_slice_key_opt(
        &mut self,
        key_fn: Option<&Value>,
        two_arg: bool,
        k_val: Value,
        elem: Value,
        preserve_map: bool,
    ) -> Result<Value, SliceStop> {
        match key_fn {
            Some(kf) => {
                let args = if two_arg {
                    vec![k_val, elem]
                } else {
                    vec![elem]
                };
                match self.apply_value_call(kf.clone(), args)? {
                    EvalOutcome::Value(v) if v.is_atom() => {
                        Err(SliceStop::Early(EvalOutcome::Value(v)))
                    }
                    EvalOutcome::Value(v) => Ok(self.normalize_key_if_lazy(v)?),
                    dep @ EvalOutcome::UndefinedDep { .. } => Err(SliceStop::Early(dep)),
                }
            }
            None if preserve_map => Ok(k_val),
            None => Ok(self.normalize_key_if_lazy(elem)?),
        }
    }

    pub(crate) fn slice_scan_by_key(
        &mut self,
        coll: Value,
        bounds: &KeySliceBounds,
        key_fn: Option<&Value>,
        preserve_map: bool,
    ) -> Result<EvalOutcome, EvalBreak> {
        let entries = self.extract_ordered_kv(Prim::SeqSliceByKey, "sliceByKey", coll)?;
        let two_arg = matches!(key_fn, Some(Value::Closure(c)) if c.params.len() == 2);
        let (mut out_map, mut out_vec) = (BTreeMap::new(), Vec::new());
        for (k_val, elem) in entries {
            let key = match self.eval_slice_key_opt(
                key_fn,
                two_arg,
                k_val.clone(),
                elem.clone(),
                preserve_map,
            ) {
                Ok(k) => k,
                Err(SliceStop::Early(o)) => return Ok(o),
                Err(SliceStop::Break(b)) => return Err(b),
            };
            if self.key_in_bounds(&key, bounds) {
                if preserve_map {
                    out_map.insert(k_val, elem);
                } else {
                    out_vec.push(elem);
                }
            }
        }
        Ok(EvalOutcome::Value(if preserve_map {
            Value::Family(out_map)
        } else {
            self.make_pvec(out_vec)
        }))
    }

    pub(crate) fn key_in_bounds(&self, key: &Value, bounds: &KeySliceBounds) -> bool {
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

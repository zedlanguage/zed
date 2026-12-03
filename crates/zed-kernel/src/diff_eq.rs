//! Iterative canonical structural equality for `Map.diff` preserving the
//! `Tuple` vs sequence (`PVec`) distinction while resolving independently
//! allocated persistent containers (`PVec`, `PBytes`, `PMap`, lazy families).

use std::cmp::Ordering;

use zed_num::{CanonF64, Int, Rat};

use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalSession};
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
        if fa == fb {
            return true;
        }
        match (self.families.get(fa), self.families.get(fb)) {
            (Some(LazyFamilyNode::PVec { root: ra }), Some(LazyFamilyNode::PVec { root: rb }))
            | (
                Some(LazyFamilyNode::PBytes { root: ra }),
                Some(LazyFamilyNode::PBytes { root: rb }),
            )
            | (Some(LazyFamilyNode::PMap { root: ra }), Some(LazyFamilyNode::PMap { root: rb })) => {
                ra == rb
            }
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
                let Some(fid) = self.families.ensure_family_id(other) else {
                    return Err(KernelError::TypeMismatch { prim }.into());
                };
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
            let xs = std::mem::take(xs);
            let ys = std::mem::take(ys);
            if xs.len() != ys.len() {
                return false;
            }
            for ((kx, vx), (ky, vy)) in xs.into_iter().zip(ys) {
                if kx != ky {
                    return false;
                }
                stack.push((vx, vy));
            }
            true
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

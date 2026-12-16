//! Canonical balanced-tree float reductions, Neumaier compensated summation,
//! and strict unlifted-carrier primitive folds.
//!
//! All reductions run iteratively in `O(n)` time and `O(log n)` stack space
//! using the binary-decomposition tree. Sibling type errors are checked across
//! every non-atom element so failure atoms never swallow type mismatches.

use zed_num::{CanonF64, Int};

use crate::error::{BuiltinAtoms, KernelError};
use crate::prim::{CarrierKind, eval_prim_scalar, validate_prim_carrier};
use crate::reduce_exact::ExactSum;
use crate::term::{FoldPolicy, Prim};
use crate::value::{Value, merge_failure_atoms};

/// Iterative binary-decomposition canonical balanced tree reducer.
///
/// For `n` elements in order, maintains complete power-of-two blocks from
/// largest to smallest (`<= 64` entries) and combines remaining blocks right to
/// left (smallest upward) on [`Self::finish`] matching `design/03-03 §3.4`
/// (`reduce_tree(x[0..<n]) = op(reduce_tree(x[0..<p]), reduce_tree(x[p..<n]))`).
/// Exact cost: `n - 1` combines, `O(log n)` space.
#[derive(Clone, Debug, Default)]
pub struct CanonicalTreeFold {
    blocks: Vec<(u32, Value)>,
}

impl CanonicalTreeFold {
    /// Creates an empty canonical-tree accumulator.
    #[must_use]
    pub const fn new() -> Self {
        Self { blocks: Vec::new() }
    }

    /// Pushes the next element in level order, merging equal-height blocks.
    pub fn push(
        &mut self,
        val: Value,
        combine: &mut impl FnMut(Value, Value) -> Result<Value, KernelError>,
    ) -> Result<(), KernelError> {
        let mut height = 0u32;
        let mut cur = val;
        while let Some((_, left)) = self.blocks.pop_if(|(top_h, _)| *top_h == height) {
            cur = combine(left, cur)?;
            height = height.saturating_add(1);
        }
        self.blocks.push((height, cur));
        Ok(())
    }

    /// Finishes the reduction by combining remaining power-of-two blocks right to left
    /// (smallest upward) matching `design/03-03 §3.4`.
    pub fn finish(
        self,
        combine: &mut impl FnMut(Value, Value) -> Result<Value, KernelError>,
    ) -> Result<Option<Value>, KernelError> {
        let mut iter = self.blocks.into_iter().rev().map(|(_, v)| v);
        let Some(mut acc) = iter.next() else {
            return Ok(None);
        };
        for left in iter {
            acc = combine(left, acc)?;
        }
        Ok(Some(acc))
    }

    /// Evaluates the current prefix reduction without consuming the tree
    /// (used for canonical-tree prefix scans), combining blocks right to left.
    pub fn current_prefix(
        &self,
        combine: &mut impl FnMut(Value, Value) -> Result<Value, KernelError>,
    ) -> Result<Option<Value>, KernelError> {
        let mut iter = self.blocks.iter().rev().map(|(_, v)| v.clone());
        let Some(mut acc) = iter.next() else {
            return Ok(None);
        };
        for left in iter {
            acc = combine(left, acc)?;
        }
        Ok(Some(acc))
    }
}

/// Neumaier compensated summation on the exact same canonical balanced tree.
#[derive(Clone, Debug, Default)]
pub struct CompensatedSum {
    blocks: Vec<(u32, (f64, f64))>,
}

impl CompensatedSum {
    /// Creates an empty compensated-sum accumulator.
    #[must_use]
    pub const fn new() -> Self {
        Self { blocks: Vec::new() }
    }

    /// Pushes one `f64` leaf into the canonical tree.
    pub fn push(&mut self, value: f64) {
        let mut height = 0u32;
        let mut cur = (value, 0.0f64);
        while let Some((_, left)) = self.blocks.pop_if(|(top_h, _)| *top_h == height) {
            cur = neumaier_combine(left, cur);
            height = height.saturating_add(1);
        }
        self.blocks.push((height, cur));
    }

    /// Finishes the compensated sum right-to-left (smallest upward), preserving
    /// IEEE `-0.0` when compensation is zero, and canonicalizes any NaN result.
    #[must_use]
    pub fn finish(self) -> Option<CanonF64> {
        let mut iter = self.blocks.into_iter().rev().map(|(_, pair)| pair);
        let mut acc = iter.next()?;
        for left in iter {
            acc = neumaier_combine(left, acc);
        }
        let (s, c) = acc;
        let final_val = if s.is_finite() && c != 0.0 { s + c } else { s };
        Some(CanonF64::new(final_val))
    }
}

fn neumaier_combine((s1, c1): (f64, f64), (s2, c2): (f64, f64)) -> (f64, f64) {
    let s = s1 + s2;
    let err = if s1.abs() >= s2.abs() {
        (s1 - s) + s2
    } else {
        (s2 - s) + s1
    };
    (s, (c1 + c2) + err)
}

const fn is_associative_fold_prim(prim: Prim) -> bool {
    matches!(
        prim,
        Prim::Add
            | Prim::Mul
            | Prim::Min
            | Prim::Max
            | Prim::And
            | Prim::Or
            | Prim::BitAnd
            | Prim::BitOr
            | Prim::BitXor
            | Prim::Concat
    )
}

/// Evaluates a built-in `Fold` over a vector of already-evaluated level values.
///
/// Validates that `prim` is an associative reduction operator and validates
/// EVERY non-atom element against `prim`'s carrier before merging failure atoms
/// so sibling type errors are never swallowed.
/// Folds a borrowed slice of values with an associative primitive without
/// dropping caller-owned inputs.
pub fn fold_values_prim_slice(
    prim: Prim,
    values: &[Value],
    identity: Option<&Value>,
    policy: FoldPolicy,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    if !is_associative_fold_prim(prim) {
        return Err(KernelError::TypeMismatch { prim });
    }
    if matches!(policy, FoldPolicy::Compensated | FoldPolicy::Exact) && prim != Prim::Add {
        return Err(KernelError::TypeMismatch { prim });
    }
    let mut found_atoms = Vec::new();
    let mut expected_kind: Option<CarrierKind> = None;
    if let Some(id_val) = identity {
        if id_val.is_atom() {
            found_atoms.push(id_val.clone());
        } else {
            let id_kind = validate_prim_carrier(prim, id_val)?;
            if matches!(policy, FoldPolicy::Compensated | FoldPolicy::Exact)
                && id_kind != CarrierKind::F64
            {
                return Err(KernelError::TypeMismatch { prim });
            }
            expected_kind = Some(id_kind);
        }
    }
    for val in values {
        if val.is_atom() {
            found_atoms.push(val.clone());
            continue;
        }
        let kind = validate_prim_carrier(prim, val)?;
        if let Some(ref prev) = expected_kind {
            if prev != &kind {
                return Err(KernelError::TypeMismatch { prim });
            }
        } else {
            expected_kind = Some(kind);
        }
    }
    if !found_atoms.is_empty() {
        return Ok(merge_failure_atoms(found_atoms, atoms));
    }
    if values.is_empty() {
        return Ok(identity.cloned().unwrap_or_else(|| {
            if matches!(policy, FoldPolicy::Compensated | FoldPolicy::Exact) {
                Value::F64(CanonF64::new(-0.0))
            } else {
                default_empty_identity(prim, atoms)
            }
        }));
    }

    if matches!(expected_kind, Some(CarrierKind::F64)) {
        return fold_f64_values(prim, values.iter().cloned(), policy, atoms);
    }
    if matches!(policy, FoldPolicy::Compensated | FoldPolicy::Exact) {
        return Err(KernelError::TypeMismatch { prim });
    }
    if prim == Prim::Concat && matches!(expected_kind, Some(CarrierKind::Str)) {
        return Ok(fold_concat_strings(values));
    }
    if matches!(policy, FoldPolicy::CanonicalTree) {
        return fold_canonical_tree(prim, values.iter().cloned(), atoms);
    }
    let mut acc = values[0].clone();
    for next in &values[1..] {
        acc = eval_prim_scalar(prim, &[acc, next.clone()], atoms)?;
    }
    Ok(acc)
}

/// Folds an owned vector of values with an associative primitive.
pub fn fold_values_prim(
    prim: Prim,
    values: Vec<Value>,
    identity: Option<Value>,
    policy: FoldPolicy,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    fold_values_prim_slice(prim, &values, identity.as_ref(), policy, atoms)
}

fn fold_canonical_tree(
    prim: Prim,
    values: impl Iterator<Item = Value>,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    let mut tree = CanonicalTreeFold::new();
    let mut combine = |a: Value, b: Value| eval_prim_scalar(prim, &[a, b], atoms);
    for val in values {
        tree.push(val, &mut combine)?;
    }
    tree.finish(&mut combine)?
        .ok_or(KernelError::TypeMismatch { prim })
}

fn fold_concat_strings(values: &[Value]) -> Value {
    let mut total_len = 0usize;
    for v in values {
        if let Value::Str(s) = v {
            total_len += s.len();
        }
    }
    let mut out = String::with_capacity(total_len);
    for v in values {
        if let Value::Str(s) = v {
            out.push_str(s);
        }
    }
    Value::Str(out)
}

fn fold_f64_values(
    prim: Prim,
    values: impl Iterator<Item = Value>,
    policy: FoldPolicy,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    if matches!(policy, FoldPolicy::Compensated) {
        let mut comp = CompensatedSum::new();
        for val in values {
            if let Value::F64(x) = val {
                comp.push(x.get());
            }
        }
        return comp
            .finish()
            .map(Value::F64)
            .ok_or(KernelError::TypeMismatch { prim });
    }
    if matches!(policy, FoldPolicy::Exact) {
        let mut exact = ExactSum::new();
        for val in values {
            if let Value::F64(x) = val {
                exact.push(x.get());
            }
        }
        return Ok(Value::F64(exact.finish()));
    }
    fold_canonical_tree(prim, values, atoms)
}

fn default_empty_identity(prim: Prim, atoms: BuiltinAtoms) -> Value {
    match prim {
        Prim::Add | Prim::BitOr | Prim::BitXor => Value::Int(Int::zero()),
        Prim::Mul => Value::Int(Int::one()),
        Prim::BitAnd => Value::Int(Int::from(-1)),
        Prim::And => Value::Bool(true),
        Prim::Or => Value::Bool(false),
        Prim::Concat => Value::Str(String::new()),
        _ => Value::atom(atoms.empty),
    }
}

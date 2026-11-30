//! Multi-depth `fold` and `reindex` keypath materialization helpers.

use std::collections::BTreeMap;

use zed_num::Int;

use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalOutcome, EvalSession, FoldOpEval};
use crate::family::{LazyFamilyNode, cut_unbound_keypath, flatten_keypaths, insert_keypath};
use crate::fix_tx::{fix_pending_atom, is_fix_pending};
use crate::keypath::KeyStep;
use crate::port::{PureRegionCtx, PureRegionKind};
use crate::reduce::{CanonicalTreeFold, fold_values_prim};
use crate::term::{FoldPolicy, Prim};
use crate::value::{FamilyId, Value, merge_failure_atoms};
use crate::value_ord::{canonical_last_entry, map_has_lazy, value_has_lazy, value_variant_rank};

impl EvalSession<'_, '_> {
    /// Materializes a key-transforming `Reindex` node in place once.
    pub(crate) fn ensure_reindex_materialized(&mut self, fid: FamilyId) -> Result<(), EvalBreak> {
        let (source, key_var, val_var, new_key, new_val) = match self.families.get(fid) {
            Some(LazyFamilyNode::Reindex {
                materialized: Some(_),
                ..
            }) => return Ok(()),
            Some(LazyFamilyNode::Reindex {
                source,
                key_var,
                val_var,
                new_key,
                new_val,
                ..
            }) => (*source, *key_var, *val_var, *new_key, *new_val),
            _ => return Err(KernelError::TypeMismatch { prim: Prim::At }.into()),
        };
        if self.families.is_unbounded(source) {
            return Err(KernelError::UnboundedFamily("reindex").into());
        }
        let src_map = self.materialize_family_id(source)?;
        let mut flat = flatten_keypaths(&src_map);
        if self.interner.is_some() {
            flat.sort_by(|(pa, _), (pb, _)| {
                for (a, b) in pa.iter().zip(pb.iter()) {
                    let o = self.cmp_keys(a, b);
                    if o != std::cmp::Ordering::Equal {
                        return o;
                    }
                }
                pa.len().cmp(&pb.len())
            });
        }
        let mut out = BTreeMap::new();

        for (path, leaf) in flat {
            let key_arg = if path.len() == 1 {
                path[0].clone()
            } else {
                Value::KeyPath(path.clone())
            };
            let mut binds = vec![(key_var, key_arg.clone())];
            if let Some(vv) = val_var {
                binds.push((vv, leaf.clone()));
            }
            let raw_new_key =
                self.eval_entry_body(PureRegionKind::Reindex, fid, &key_arg, &binds, new_key)?;
            let Some((target_path, hit_unbound)) = cut_unbound_keypath(raw_new_key) else {
                continue;
            };
            let out_leaf = if hit_unbound || matches!(leaf, Value::UnboundKey) {
                Value::Family(BTreeMap::new())
            } else if let Some(nv_term) = new_val {
                self.eval_entry_body(PureRegionKind::Reindex, fid, &key_arg, &binds, nv_term)?
            } else {
                leaf
            };
            let leaf_for_prov = if self.provenance.is_some() && !self.in_fix_discovery() {
                Some(out_leaf.clone())
            } else {
                None
            };
            insert_keypath(&mut out, &target_path, out_leaf)?;
            if let Some(leaf_val) = leaf_for_prov {
                self.record_reindex_provenance(new_key, &path, &target_path, &leaf_val);
            }
        }

        self.cache_reindex_map(fid, out);
        Ok(())
    }

    /// Evaluates a `Fold` at nesting depth `depth` (`1` = direct level).
    pub(crate) fn eval_fold_value(
        &mut self,
        source: Value,
        op: FoldOpEval,
        identity: Option<Value>,
        depth: u32,
        policy: FoldPolicy,
    ) -> Result<Value, EvalBreak> {
        if depth == 0 {
            return Err(KernelError::InvalidDepth {
                expected: depth,
                actual: 0,
            }
            .into());
        }
        let Some(fid) = self.families.ensure_family_id(source) else {
            return Err(KernelError::TypeMismatch { prim: Prim::Add }.into());
        };
        if depth == 1 {
            return self.fold_flat_family(fid, &op, identity, policy);
        }
        let outer = self.materialize_family_id(fid)?;
        self.fold_nested_map(outer, &op, &identity, depth, 1, policy)
    }

    fn fold_nested_map(
        &mut self,
        map: BTreeMap<Value, Value>,
        op: &FoldOpEval,
        identity: &Option<Value>,
        target_depth: u32,
        current_depth: u32,
        policy: FoldPolicy,
    ) -> Result<Value, EvalBreak> {
        let mut out = BTreeMap::new();
        for (k, v) in map {
            let Some(child_id) = self.families.ensure_family_id(v) else {
                return Err(KernelError::InvalidDepth {
                    expected: target_depth,
                    actual: current_depth,
                }
                .into());
            };
            if self.provenance.is_some() {
                self.push_provenance_step(KeyStep::Key(k.clone()));
            }
            let folded = if current_depth + 1 == target_depth {
                self.fold_flat_family(child_id, op, identity.clone(), policy)
            } else {
                let child_map = match self.materialize_family_id(child_id) {
                    Ok(m) => m,
                    Err(e) => {
                        self.pop_provenance_step();
                        return Err(e);
                    }
                };
                self.fold_nested_map(
                    child_map,
                    op,
                    identity,
                    target_depth,
                    current_depth + 1,
                    policy,
                )
            };
            self.pop_provenance_step();
            out.insert(k, folded?);
        }
        Ok(Value::Family(out))
    }

    fn fold_flat_family(
        &mut self,
        fid: FamilyId,
        op: &FoldOpEval,
        identity: Option<Value>,
        policy: FoldPolicy,
    ) -> Result<Value, EvalBreak> {
        if self.families.is_unbounded(fid) {
            return Err(KernelError::UnboundedFamily("fold").into());
        }
        let mut cursor = self.open_cursor(fid)?;
        let mut values = Vec::new();
        let mut folded_keys = Vec::new();
        while let Some((k, v)) = self.next_cursor_item(&mut cursor)? {
            if self.provenance.is_some() {
                folded_keys.push(k);
            }
            values.push(v);
        }
        if self.in_fix_discovery() && values.iter().any(is_fix_pending) {
            return Ok(fix_pending_atom());
        }
        let result = match op {
            FoldOpEval::Prim(prim) => fold_values_prim(*prim, values, identity, policy, self.atoms)
                .map_err(EvalBreak::Err)?,
            FoldOpEval::Closure {
                func,
                consumes_atoms,
            } => {
                self.fold_values_closure(func.clone(), *consumes_atoms, values, identity, policy)?
            }
        };
        if self.provenance.is_some() {
            self.record_fold_provenance(&folded_keys, &result);
        }
        Ok(result)
    }

    fn fold_values_closure(
        &mut self,
        func: Value,
        consumes_atoms: bool,
        values: Vec<Value>,
        identity: Option<Value>,
        policy: FoldPolicy,
    ) -> Result<Value, EvalBreak> {
        let mut iter = values.into_iter();
        let Some(first) = iter.next() else {
            return Ok(identity.unwrap_or_else(|| Value::atom(self.atoms.empty)));
        };
        if iter.as_slice().is_empty() {
            return Ok(first);
        }
        if !consumes_atoms {
            let found_atoms: Vec<Value> = std::iter::once(&first)
                .chain(iter.as_slice())
                .filter(|v| v.is_atom())
                .cloned()
                .collect();
            if !found_atoms.is_empty() {
                return Ok(merge_failure_atoms(found_atoms, self.atoms));
            }
        }
        self.pure_stack.push(PureRegionCtx {
            kind: PureRegionKind::Fold,
            keypath: Vec::new(),
        });
        let result = if matches!(policy, FoldPolicy::CanonicalTree) {
            self.fold_closure_canonical_tree(&func, std::iter::once(first).chain(iter))
        } else {
            iter.try_fold(first, |acc, next| self.call_fold_op(&func, acc, next))
        };
        self.pure_stack.pop();
        result
    }

    fn fold_closure_canonical_tree(
        &mut self,
        func: &Value,
        values: impl Iterator<Item = Value>,
    ) -> Result<Value, EvalBreak> {
        let mut tree = CanonicalTreeFold::new();
        let mut pending_break: Option<EvalBreak> = None;
        for val in values {
            let mut combine = |a: Value, b: Value| match self.call_fold_op(func, a, b) {
                Ok(v) => Ok(v),
                Err(brk) => {
                    pending_break = Some(brk);
                    Err(KernelError::OutOfFuel)
                }
            };
            if let Err(err) = tree.push(val, &mut combine) {
                return Err(pending_break.unwrap_or(EvalBreak::Err(err)));
            }
        }
        let mut combine = |a: Value, b: Value| match self.call_fold_op(func, a, b) {
            Ok(v) => Ok(v),
            Err(brk) => {
                pending_break = Some(brk);
                Err(KernelError::OutOfFuel)
            }
        };
        match tree.finish(&mut combine) {
            Ok(Some(v)) => Ok(v),
            Ok(None) => Err(KernelError::TypeMismatch { prim: Prim::Add }.into()),
            Err(err) => Err(pending_break.unwrap_or(EvalBreak::Err(err))),
        }
    }

    fn call_fold_op(&mut self, func: &Value, a: Value, b: Value) -> Result<Value, EvalBreak> {
        match self.apply_value_call(func.clone(), vec![a, b])? {
            EvalOutcome::Value(v) => Ok(v),
            EvalOutcome::UndefinedDep { fix_id, key } => {
                Err(EvalBreak::UndefinedDep { fix_id, key })
            }
        }
    }

    /// Computes the cardinality of a finite family without forcing `Fam`/`Map`
    /// entry bodies (`S2-14`).
    pub(crate) fn count_family_domain(&mut self, fid: FamilyId) -> Result<Int, EvalBreak> {
        if self.families.is_unbounded(fid) {
            return Err(KernelError::UnboundedFamily("count").into());
        }
        if let Some(len) = self.known_domain_len(fid) {
            return Ok(len);
        }
        let mut cursor = self.open_cursor(fid)?;
        let mut count: i64 = 0;
        while self.next_cursor_item(&mut cursor)?.is_some() {
            count = count.saturating_add(1);
        }
        Ok(Int::from(count))
    }

    fn known_domain_len(&self, mut fid: FamilyId) -> Option<Int> {
        loop {
            match self.families.get(fid)? {
                LazyFamilyNode::Concrete { entries, .. } => {
                    return Some(Int::from(i64::try_from(entries.len()).unwrap_or(i64::MAX)));
                }
                LazyFamilyNode::PMap { root } => {
                    let n = self.families.pmaps.len(*root);
                    return Some(Int::from(i64::try_from(n).unwrap_or(i64::MAX)));
                }
                LazyFamilyNode::Range(r) => return r.len(),
                LazyFamilyNode::Fam { domain, .. } => fid = *domain,
                LazyFamilyNode::Map { source, .. } => fid = *source,
                LazyFamilyNode::Take { source, limit } => {
                    let lim = Int::from(i64::try_from(*limit).unwrap_or(i64::MAX));
                    if let Some(n) = self.known_domain_len(*source) {
                        return Some(if n < lim { n } else { lim });
                    }
                    return self.is_infinite_interval_like(*source).then_some(lim);
                }
                LazyFamilyNode::Drop { source, skip } => {
                    let n = self.known_domain_len(*source)?;
                    let sk = Int::from(i64::try_from(*skip).unwrap_or(i64::MAX));
                    let zero = Int::from(0_i64);
                    let diff = n.sub(&sk);
                    return Some(if diff < zero { zero } else { diff });
                }
                LazyFamilyNode::Slice { source, start, end } => {
                    if *end <= *start {
                        return Some(Int::from(0_i64));
                    }
                    let lo = Int::from(i64::try_from(*start).unwrap_or(i64::MAX));
                    let hi = Int::from(i64::try_from(*end).unwrap_or(i64::MAX));
                    if let Some(n) = self.known_domain_len(*source) {
                        let clamped = if n < hi { n } else { hi };
                        let diff = clamped.sub(&lo);
                        let zero = Int::from(0_i64);
                        return Some(if diff < zero { zero } else { diff });
                    }
                    return self.is_infinite_interval_like(*source).then(|| hi.sub(&lo));
                }
                _ => return None,
            }
        }
    }

    fn is_infinite_interval_like(&self, mut fid: FamilyId) -> bool {
        loop {
            match self.families.get(fid) {
                Some(LazyFamilyNode::Range(r)) => return r.is_unbounded(),
                Some(
                    LazyFamilyNode::Fam { domain: next, .. }
                    | LazyFamilyNode::Map { source: next, .. }
                    | LazyFamilyNode::Drop { source: next, .. },
                ) => fid = *next,
                _ => return false,
            }
        }
    }

    /// Evaluates `last(fid)` by demanding ONLY the canonical last key for
    /// `Fam`/`Map`/`Concrete`/`PMap`/`Range` without forcing earlier entries (`S2-14`, `S2-10`).
    pub(crate) fn last_family_value(&mut self, fid: FamilyId) -> Result<Value, EvalBreak> {
        if self.families.is_unbounded(fid) {
            return Err(KernelError::UnboundedFamily("last").into());
        }
        if let Some(last_key_opt) = self.known_last_key(fid) {
            return match last_key_opt {
                Some(k) => self.demand_lookup(fid, &k),
                None => Ok(Value::atom(self.atoms.none)),
            };
        }
        let mut cursor = self.open_cursor(fid)?;
        let mut last = None;
        while let Some((_, v)) = self.next_cursor_item(&mut cursor)? {
            last = Some(v);
        }
        Ok(last.unwrap_or_else(|| Value::atom(self.atoms.none)))
    }

    fn known_last_key(&self, mut fid: FamilyId) -> Option<Option<Value>> {
        loop {
            match self.families.get(fid)? {
                LazyFamilyNode::Concrete { entries, .. } => {
                    return Some(
                        canonical_last_entry(entries, self.interner).map(|(k, _)| k.clone()),
                    );
                }
                LazyFamilyNode::PMap { root } => {
                    let Some((k, _)) = self.families.pmaps.last(*root) else {
                        return Some(None);
                    };
                    if self.interner.is_none() || value_variant_rank(k) < 7 {
                        return Some(Some(k.clone()));
                    }
                    return None;
                }
                LazyFamilyNode::Range(r) => return Some(r.last().map(Value::Int)),
                LazyFamilyNode::Fam { domain, .. } => fid = *domain,
                LazyFamilyNode::Map { source, .. } => fid = *source,
                _ => return None,
            }
        }
    }

    /// Recursively materializes every finite `Value::Lazy` nested inside `val`
    /// while preserving unbounded `Value::Lazy` handles (`S2-13` for `==`/`!=`).
    pub(crate) fn materialize_finite_lazy_deep(&mut self, val: Value) -> Result<Value, EvalBreak> {
        if !value_has_lazy(&val) {
            return Ok(val);
        }
        match val {
            Value::Lazy(fid) => {
                if self.families.is_unbounded(fid) {
                    Ok(Value::Lazy(fid))
                } else {
                    self.materialize_value(Value::Lazy(fid))
                }
            }
            Value::Tuple(items) => {
                let mut out = Vec::with_capacity(items.len());
                for item in items {
                    out.push(self.materialize_finite_lazy_deep(item)?);
                }
                Ok(Value::Tuple(out))
            }
            Value::Record(fields) => {
                let mut out = BTreeMap::new();
                for (k, v) in fields {
                    out.insert(k, self.materialize_finite_lazy_deep(v)?);
                }
                Ok(Value::Record(out))
            }
            Value::Atom { name, payload } => {
                let mut out = Vec::with_capacity(payload.len());
                for item in payload {
                    out.push(self.materialize_finite_lazy_deep(item)?);
                }
                Ok(Value::Atom { name, payload: out })
            }
            Value::Family(map) => {
                if !map_has_lazy(&map) {
                    return Ok(Value::Family(map));
                }
                let mut out = BTreeMap::new();
                for (k, v) in map {
                    out.insert(
                        self.materialize_finite_lazy_deep(k)?,
                        self.materialize_finite_lazy_deep(v)?,
                    );
                }
                Ok(Value::Family(out))
            }
            Value::KeyPath(items) => {
                let mut out = Vec::with_capacity(items.len());
                for item in items {
                    out.push(self.materialize_finite_lazy_deep(item)?);
                }
                Ok(Value::KeyPath(out))
            }
            other => Ok(other),
        }
    }
}

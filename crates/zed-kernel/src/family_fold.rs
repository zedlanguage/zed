//! Multi-depth `fold` and `reindex` keypath materialization helpers.

use std::collections::BTreeMap;

use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalOutcome, EvalSession, FoldOpEval};
use crate::family::{LazyFamilyNode, cut_unbound_keypath, flatten_keypaths, insert_keypath};
use crate::keypath::KeyStep;
use crate::port::{PureRegionCtx, PureRegionKind};
use crate::reduce::{CanonicalTreeFold, fold_values_prim};
use crate::term::{FoldPolicy, Prim};
use crate::value::{FamilyId, Value, merge_failure_atoms};

impl EvalSession<'_, '_> {
    /// Materializes a key-transforming `Reindex` node in place once.
    pub(crate) fn ensure_reindex_materialized(&mut self, fid: FamilyId) -> Result<(), EvalBreak> {
        let (source, key_var, val_var, new_key, new_val, captures) = match self.families.get(fid) {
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
                captures,
                ..
            }) => (
                *source,
                *key_var,
                *val_var,
                *new_key,
                *new_val,
                captures.clone(),
            ),
            _ => return Err(KernelError::TypeMismatch { prim: Prim::At }.into()),
        };
        if self.families.is_unbounded(source) {
            return Err(KernelError::UnboundedFamily("reindex").into());
        }
        let src_map = self.materialize_family_id(source)?;
        let flat = flatten_keypaths(&src_map);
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
            let raw_new_key = self.eval_entry_body(
                PureRegionKind::Reindex,
                &key_arg,
                &captures,
                &binds,
                new_key,
            )?;
            let Some((target_path, hit_unbound)) = cut_unbound_keypath(raw_new_key) else {
                continue;
            };
            let out_leaf = if hit_unbound || matches!(leaf, Value::UnboundKey) {
                Value::Family(BTreeMap::new())
            } else if let Some(nv_term) = new_val {
                self.eval_entry_body(
                    PureRegionKind::Reindex,
                    &key_arg,
                    &captures,
                    &binds,
                    nv_term,
                )?
            } else {
                leaf
            };
            let leaf_for_prov = if self.provenance.is_some() {
                Some(out_leaf.clone())
            } else {
                None
            };
            insert_keypath(&mut out, &target_path, out_leaf)?;
            if let Some(leaf_val) = leaf_for_prov {
                self.record_reindex_provenance(new_key, &path, &target_path, &leaf_val);
            }
        }

        if let Some(LazyFamilyNode::Reindex { materialized, .. }) = self.families.get_mut(fid) {
            *materialized = Some(out);
        }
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
}

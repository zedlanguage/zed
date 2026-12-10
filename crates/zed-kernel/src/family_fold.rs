//! Iterative multi-depth primitive `fold`, closure-fold validation,
//! `reindex` materialization, and shared fold-collection helpers.

use std::collections::BTreeMap;

use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalSession};
use crate::family::{LazyFamilyNode, cut_unbound_keypath, flatten_keypaths, insert_keypath};
use crate::fix_tx::{fix_pending_atom, value_contains_fix_pending};
use crate::keypath::KeyStep;
use crate::port::PureRegionKind;
use crate::reduce::fold_values_prim;
use crate::term::{FoldPolicy, Prim, Term, TermArena, TermId};
use crate::value::{Closure, FamilyId, Value, merge_failure_atoms};
use crate::value_ord::{canonical_sorted_entries, map_has_symbol_key};

pub(crate) struct FoldNestedFrame {
    pub(crate) entries: std::vec::IntoIter<(Value, Value)>,
    pub(crate) depth: u32,
    pub(crate) out: BTreeMap<Value, Value>,
    pub(crate) cur_key: Option<Value>,
}

/// Recognizes a pure binary addition closure `(a, b) -> a + b` or `(a, b) -> b + a`
/// so `FoldPolicy::Compensated` routes it through [`CompensatedSum`].
fn is_float_add_closure(arena: &TermArena, cl: &Closure) -> bool {
    let p0 = cl.params[0];
    let p1 = cl.params[1];
    if p0 == p1 {
        return false;
    }
    let Some(Term::Prim {
        prim: Prim::Add,
        args,
    }) = arena.get(cl.body)
    else {
        return false;
    };
    let [a0, a1] = args.as_slice() else {
        return false;
    };
    matches!(
        (arena.get(*a0), arena.get(*a1)),
        (Some(Term::Var(x)), Some(Term::Var(y)))
            if (*x == p0 && *y == p1) || (*x == p1 && *y == p0)
    )
}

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
            let raw_new_key = self.normalize_key_if_lazy(raw_new_key)?;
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
                self.record_reindex_provenance(
                    Some(source),
                    new_key,
                    &path,
                    &target_path,
                    &leaf_val,
                );
            }
        }

        self.cache_reindex_map(fid, out);
        Ok(())
    }

    /// Evaluates a primitive `Fold` at nesting depth `depth` (`1` = direct level).
    pub(crate) fn eval_fold_prim(
        &mut self,
        fold_tid: Option<TermId>,
        source: Value,
        prim: Prim,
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
            return self.fold_flat_prim(fold_tid, fid, prim, identity, policy);
        }
        let outer = self.materialize_family_id(fid)?;
        self.fold_nested_map(fold_tid, outer, prim, &identity, depth, policy)
    }

    pub(crate) fn ordered_map_entries(&self, map: BTreeMap<Value, Value>) -> Vec<(Value, Value)> {
        if let Some(interner) = self.interner
            && map_has_symbol_key(&map)
        {
            canonical_sorted_entries(&map, interner)
        } else {
            map.into_iter().collect()
        }
    }

    /// Extracts an already-materialized nested child map without cloning
    /// `Value::Family` subtrees so deep `fold_nested_map` stays `O(depth)`.
    pub(crate) fn extract_nested_child_map(
        &mut self,
        mut val: Value,
        target_depth: u32,
        current_depth: u32,
    ) -> Result<BTreeMap<Value, Value>, EvalBreak> {
        if let Value::Family(ref mut map) = val {
            return Ok(std::mem::take(map));
        }
        let Some(child_id) = self.families.ensure_family_id(val) else {
            return Err(KernelError::InvalidDepth {
                expected: target_depth,
                actual: current_depth,
            }
            .into());
        };
        self.materialize_family_id(child_id)
    }

    fn fold_nested_map(
        &mut self,
        fold_tid: Option<TermId>,
        root_map: BTreeMap<Value, Value>,
        prim: Prim,
        identity: &Option<Value>,
        target_depth: u32,
        policy: FoldPolicy,
    ) -> Result<Value, EvalBreak> {
        let mut stack = vec![FoldNestedFrame {
            entries: self.ordered_map_entries(root_map).into_iter(),
            depth: 1,
            out: BTreeMap::new(),
            cur_key: None,
        }];
        let mut pushed_steps: usize = 0;
        let res = self.drive_fold_nested(
            fold_tid,
            &mut stack,
            &mut pushed_steps,
            prim,
            identity,
            target_depth,
            policy,
        );
        self.unwind_nested_prov(pushed_steps);
        res
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "iterative nested-fold state driver sharing unwindable provenance depth counter"
    )]
    fn drive_fold_nested(
        &mut self,
        fold_tid: Option<TermId>,
        stack: &mut Vec<FoldNestedFrame>,
        pushed_steps: &mut usize,
        prim: Prim,
        identity: &Option<Value>,
        target_depth: u32,
        policy: FoldPolicy,
    ) -> Result<Value, EvalBreak> {
        loop {
            let next_pair = stack.last_mut().and_then(|f| f.entries.next());
            let Some((k, v)) = next_pair else {
                let Some(done) = stack.pop() else {
                    return Ok(Value::Family(BTreeMap::new()));
                };
                if let Some(parent) = stack.last_mut() {
                    if *pushed_steps > 0 {
                        self.pop_provenance_step();
                        *pushed_steps -= 1;
                    }
                    if let Some(pk) = parent.cur_key.take() {
                        parent.out.insert(pk, Value::Family(done.out));
                    }
                    continue;
                }
                return Ok(Value::Family(done.out));
            };
            let current_depth = stack.last().map_or(1, |f| f.depth);
            if current_depth + 1 == target_depth {
                let Some(child_id) = self.families.ensure_family_id(v) else {
                    return Err(KernelError::InvalidDepth {
                        expected: target_depth,
                        actual: current_depth,
                    }
                    .into());
                };
                if self.provenance.is_some() {
                    self.push_provenance_step(KeyStep::Key(k.clone()));
                    *pushed_steps += 1;
                }
                let folded =
                    self.fold_flat_prim(fold_tid, child_id, prim, identity.clone(), policy)?;
                if *pushed_steps > 0 {
                    self.pop_provenance_step();
                    *pushed_steps -= 1;
                }
                if let Some(top) = stack.last_mut() {
                    top.out.insert(k, folded);
                }
            } else {
                let child_map = self.extract_nested_child_map(v, target_depth, current_depth)?;
                if self.provenance.is_some() {
                    self.push_provenance_step(KeyStep::Key(k.clone()));
                    *pushed_steps += 1;
                }
                let ordered = self.ordered_map_entries(child_map);
                if let Some(top) = stack.last_mut() {
                    top.cur_key = Some(k);
                }
                stack.push(FoldNestedFrame {
                    entries: ordered.into_iter(),
                    depth: current_depth + 1,
                    out: BTreeMap::new(),
                    cur_key: None,
                });
            }
        }
    }

    pub(crate) fn collect_fold_entries(
        &mut self,
        fid: FamilyId,
    ) -> Result<(Vec<Value>, Vec<Value>), EvalBreak> {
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
        Ok((values, folded_keys))
    }

    fn fold_flat_prim(
        &mut self,
        fold_tid: Option<TermId>,
        fid: FamilyId,
        prim: Prim,
        identity: Option<Value>,
        policy: FoldPolicy,
    ) -> Result<Value, EvalBreak> {
        let (values, folded_keys) = self.collect_fold_entries(fid)?;
        if self.in_fix_discovery()
            && (values.iter().any(value_contains_fix_pending)
                || identity.as_ref().is_some_and(value_contains_fix_pending))
        {
            return Ok(fix_pending_atom());
        }
        let result =
            fold_values_prim(prim, values, identity, policy, self.atoms).map_err(EvalBreak::Err)?;
        if self.provenance.is_some() && !self.in_fix_discovery() {
            self.record_fold_provenance(fold_tid, fid, &folded_keys, &result);
        }
        Ok(result)
    }

    pub(crate) fn validate_closure_fold(
        &self,
        func: &Value,
        consumes_atoms: bool,
        values: &[Value],
        identity: Option<&Value>,
        policy: FoldPolicy,
    ) -> Result<Option<Value>, EvalBreak> {
        if func.is_atom() {
            let mut found = vec![func.clone()];
            if !consumes_atoms {
                for v in values.iter().chain(identity) {
                    if v.is_atom() {
                        found.push(v.clone());
                    }
                }
            }
            return Ok(Some(merge_failure_atoms(found, self.atoms)));
        }
        let Value::Closure(cl) = func else {
            return Err(KernelError::NotCallable.into());
        };
        if cl.params.len() != 2 {
            return Err(KernelError::ArityMismatch {
                expected: 2,
                got: cl.params.len(),
            }
            .into());
        }
        if matches!(policy, FoldPolicy::Compensated | FoldPolicy::Exact)
            && !is_float_add_closure(self.arena, cl)
        {
            return Err(KernelError::TypeMismatch { prim: Prim::Add }.into());
        }
        if !consumes_atoms {
            let found_atoms: Vec<Value> = values
                .iter()
                .chain(identity)
                .filter(|v| v.is_atom())
                .cloned()
                .collect();
            if !found_atoms.is_empty() {
                return Ok(Some(merge_failure_atoms(found_atoms, self.atoms)));
            }
        }
        Ok(None)
    }
}

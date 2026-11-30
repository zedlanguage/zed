//! Shallow and top-down `discard` filtering helpers, cached `Drop` offset
//! lookups (`S2-41`), and zero-clone entry-body evaluation (`S2-37`).

use std::cmp::Ordering;
use std::collections::BTreeMap;

use zed_intern::SymId;

use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalOutcome, EvalSession};
use crate::family::{DiscardDecision, LazyFamilyNode, is_contiguous_int_interval};
use crate::port::{PureRegionCtx, PureRegionKind};
use crate::term::{DiscardMode, TermId};
use crate::value::{FamilyId, Value};
use crate::value_ord::{map_has_lazy, value_has_lazy};

impl EvalSession<'_, '_> {
    #[expect(
        clippy::too_many_arguments,
        reason = "explicit copyable fields avoid cloning the LazyFamilyNode captures or caches"
    )]
    pub(crate) fn eval_discard_entry(
        &mut self,
        cap_fid: FamilyId,
        key: &Value,
        src_val: &Value,
        key_var: SymId,
        val_var: SymId,
        pred: TermId,
        mode: DiscardMode,
    ) -> Result<DiscardDecision, EvalBreak> {
        let res = self.eval_entry_body(
            PureRegionKind::Discard,
            cap_fid,
            key,
            &[(key_var, key.clone()), (val_var, src_val.clone())],
            pred,
        )?;
        match res {
            Value::Bool(false) => Ok(DiscardDecision::Drop),
            Value::Atom { name, .. } if name == self.atoms.boundary => {
                Ok(DiscardDecision::Boundary(key.clone()))
            }
            Value::Bool(true) => {
                if mode == DiscardMode::TopDown && src_val.is_family_like() {
                    let filtered = self.discard_top_down_subtree(
                        cap_fid,
                        vec![key.clone()],
                        src_val.clone(),
                        key_var,
                        val_var,
                        pred,
                    )?;
                    Ok(DiscardDecision::Keep(Value::Family(filtered)))
                } else {
                    Ok(DiscardDecision::Keep(src_val.clone()))
                }
            }
            Value::Atom { .. } => Ok(DiscardDecision::Keep(res)),
            _ => Err(KernelError::InvalidSelector.into()),
        }
    }

    fn discard_top_down_subtree(
        &mut self,
        cap_fid: FamilyId,
        prefix: Vec<Value>,
        subtree_val: Value,
        key_var: SymId,
        val_var: SymId,
        pred: TermId,
    ) -> Result<BTreeMap<Value, Value>, EvalBreak> {
        let Some(sub_id) = self.families.ensure_family_id(subtree_val) else {
            return Ok(BTreeMap::new());
        };
        let entries = self.materialize_family_id(sub_id)?;
        let mut out = BTreeMap::new();
        for (k, v) in entries {
            let mut full_path = prefix.clone();
            full_path.push(k.clone());
            let kp_val = Value::KeyPath(full_path.clone());
            let res = self.eval_entry_body(
                PureRegionKind::Discard,
                cap_fid,
                &kp_val,
                &[(key_var, kp_val.clone()), (val_var, v.clone())],
                pred,
            )?;
            match res {
                Value::Bool(false) => {}
                Value::Atom { name, .. } if name == self.atoms.boundary => {
                    out.insert(k.clone(), k);
                }
                Value::Bool(true) => {
                    if v.is_family_like() {
                        let child = self.discard_top_down_subtree(
                            cap_fid, full_path, v, key_var, val_var, pred,
                        )?;
                        out.insert(k, Value::Family(child));
                    } else {
                        out.insert(k, v);
                    }
                }
                Value::Atom { .. } => {
                    out.insert(k, res);
                }
                _ => return Err(KernelError::InvalidSelector.into()),
            }
        }
        Ok(out)
    }

    /// Computes and caches the first kept key after skipping `skip` entries of
    /// a `Drop` node so subsequent lookups run in `O(log n)` (`S2-41`).
    pub(crate) fn drop_first_kept_key(
        &mut self,
        fid: FamilyId,
    ) -> Result<(FamilyId, Option<Value>), EvalBreak> {
        let Some(LazyFamilyNode::Drop { source, skip }) = self.families.get(fid) else {
            return Ok((fid, None));
        };
        let (source, skip) = (*source, *skip);
        if let Some(cached) = self.families.drop_first_kept.get(&fid) {
            return Ok((source, cached.clone()));
        }
        let mut cursor = self.open_cursor(source)?;
        for _ in 0..skip {
            if self.next_cursor_item(&mut cursor)?.is_none() {
                self.cache_drop_first_kept(fid, None);
                return Ok((source, None));
            }
        }
        let first = self.next_cursor_item(&mut cursor)?.map(|(k, _)| k);
        self.cache_drop_first_kept(fid, first.clone());
        Ok((source, first))
    }

    pub(crate) fn drop_demand_lookup(
        &mut self,
        fid: FamilyId,
        key: &Value,
    ) -> Result<Value, EvalBreak> {
        let (source, Some(first_kept)) = self.drop_first_kept_key(fid)? else {
            return Ok(Value::atom(self.atoms.not_found));
        };
        if self.cmp_keys(key, &first_kept) == Ordering::Less {
            return Ok(Value::atom(self.atoms.not_found));
        }
        if !self.family_contains_key(source, key)? {
            return Ok(Value::atom(self.atoms.not_found));
        }
        self.demand_lookup(source, key)
    }

    pub(crate) fn gen_demand_lookup(
        &mut self,
        fid: FamilyId,
        key: &Value,
    ) -> Result<Value, EvalBreak> {
        let Value::Int(idx_int) = key else {
            return Ok(Value::atom(self.atoms.out_of_bounds));
        };
        let Some(idx_i64) = idx_int.to_i64() else {
            return Ok(Value::atom(self.atoms.out_of_bounds));
        };
        if idx_i64 < -1 {
            return Ok(Value::atom(self.atoms.out_of_bounds));
        }
        let target_idx = usize::try_from(idx_i64 + 1).unwrap_or(usize::MAX);
        match self.ensure_gen_frame(fid, target_idx)? {
            Some(v) => Ok(v),
            None => Ok(Value::atom(self.atoms.out_of_bounds)),
        }
    }

    /// Evaluates an entry body while borrowing `cap_fid`'s captured environment
    /// directly from `self.families` without cloning `captures` (`S2-37`).
    pub(crate) fn eval_entry_body(
        &mut self,
        kind: PureRegionKind,
        cap_fid: FamilyId,
        key: &Value,
        binds: &[(SymId, Value)],
        body: TermId,
    ) -> Result<Value, EvalBreak> {
        let mut entry_env = BTreeMap::new();
        for (sym, val) in binds {
            entry_env.insert(*sym, val.clone());
        }
        let saved_env = std::mem::replace(&mut self.env, entry_env);
        self.active_cap_fids.push(Some(cap_fid));
        self.pure_stack.push(PureRegionCtx {
            kind,
            keypath: vec![key.clone()],
        });
        let outcome = self.eval_term_internal(body);
        self.pure_stack.pop();
        self.active_cap_fids.pop();
        self.env = saved_env;
        match outcome? {
            EvalOutcome::Value(v) => Ok(v),
            EvalOutcome::UndefinedDep { fix_id, key: dep } => {
                Err(EvalBreak::UndefinedDep { fix_id, key: dep })
            }
        }
    }

    /// Materializes a finite [`FamilyId`] into a deterministic `BTreeMap`.
    ///
    /// Propagates `EvalBreak::GenAtom` and `EvalBreak::UndefinedDep` without
    /// caching a partial map in the arena.
    pub(crate) fn materialize_family_id(
        &mut self,
        fid: FamilyId,
    ) -> Result<BTreeMap<Value, Value>, EvalBreak> {
        if self.families.is_unbounded(fid) {
            return Err(KernelError::UnboundedFamily("materialize").into());
        }
        if let Some(LazyFamilyNode::Concrete { entries, .. }) = self.families.get(fid)
            && !map_has_lazy(entries)
        {
            return Ok(entries.clone());
        }
        if let Some(LazyFamilyNode::PMap { root }) = self.families.get(fid) {
            let map = self.families.pmaps.to_btree(*root);
            if !map_has_lazy(&map) {
                return Ok(map);
            }
            let mut out = BTreeMap::new();
            for (k, v) in map {
                out.insert(self.materialize_value(k)?, self.materialize_value(v)?);
            }
            return Ok(out);
        }
        let mut cursor = self.open_cursor(fid)?;
        let mut out = BTreeMap::new();
        while let Some((k, v)) = self.next_cursor_item(&mut cursor)? {
            let mv = self.materialize_value(v)?;
            out.insert(k, mv);
        }
        if self.tx_journal_depth == 0 && !self.in_fix_discovery() {
            let is_interval = is_contiguous_int_interval(&out);
            if let Some(slot) = self.families.get_mut(fid) {
                *slot = LazyFamilyNode::Concrete {
                    entries: out.clone(),
                    is_interval,
                };
            }
        }
        Ok(out)
    }

    /// Materializes finite lazy families inside `val`, leaving pure `Range`s as
    /// `Value::Range` and surfacing `Gen` guard failure atoms directly.
    pub(crate) fn materialize_value(&mut self, val: Value) -> Result<Value, EvalBreak> {
        match val {
            Value::Lazy(fid) => {
                if let Some(LazyFamilyNode::Range(r)) = self.families.get(fid) {
                    return Ok(Value::Range(r.clone()));
                }
                match self.materialize_family_id(fid) {
                    Ok(map) => Ok(Value::Family(map)),
                    Err(EvalBreak::GenAtom(atom)) => Ok(atom),
                    Err(other) => Err(other),
                }
            }
            Value::Tuple(items) => {
                let mut out = Vec::with_capacity(items.len());
                for item in items {
                    out.push(self.materialize_value(item)?);
                }
                Ok(Value::Tuple(out))
            }
            Value::Record(fields) => {
                let mut out = BTreeMap::new();
                for (k, v) in fields {
                    out.insert(k, self.materialize_value(v)?);
                }
                Ok(Value::Record(out))
            }
            Value::Atom { name, payload } => {
                let mut out = Vec::with_capacity(payload.len());
                for item in payload {
                    out.push(self.materialize_value(item)?);
                }
                Ok(Value::Atom { name, payload: out })
            }
            Value::Family(map) => {
                if !map_has_lazy(&map) {
                    return Ok(Value::Family(map));
                }
                let mut out = BTreeMap::new();
                for (k, v) in map {
                    out.insert(self.materialize_value(k)?, self.materialize_value(v)?);
                }
                Ok(Value::Family(out))
            }
            Value::KeyPath(items) => {
                if !items.iter().any(value_has_lazy) {
                    return Ok(Value::KeyPath(items));
                }
                let mut out = Vec::with_capacity(items.len());
                for item in items {
                    out.push(self.materialize_value(item)?);
                }
                Ok(Value::KeyPath(out))
            }
            other => Ok(other),
        }
    }
}

pub(crate) fn decision_to_value(dec: &DiscardDecision, not_found: SymId) -> Value {
    match dec {
        DiscardDecision::Drop => Value::atom(not_found),
        DiscardDecision::Keep(v) | DiscardDecision::Boundary(v) => v.clone(),
    }
}

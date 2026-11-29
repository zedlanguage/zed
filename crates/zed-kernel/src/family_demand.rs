//! Zero-clone demand-driven lookups and key membership over lazy families.

use std::collections::BTreeMap;

use zed_intern::SymId;

use crate::eval::{EvalBreak, EvalOutcome, EvalSession};
use crate::family::{DiscardDecision, LazyFamilyNode};
use crate::family_discard::decision_to_value;
use crate::port::{PureRegionCtx, PureRegionKind};
use crate::term::{DiscardMode, TermId};
use crate::value::{FamilyId, Value};

impl EvalSession<'_, '_> {
    /// Evaluates `key in fid` without cloning caches or materializing unbounded domains.
    pub(crate) fn family_contains_key(
        &mut self,
        fid: FamilyId,
        key: &Value,
    ) -> Result<bool, EvalBreak> {
        let Some(tag) = self.classify_contains_key(fid, key) else {
            return Ok(false);
        };
        match tag {
            ContainsTag::Known(res) => Ok(res),
            ContainsTag::Delegate(next) => self.family_contains_key(next, key),
            ContainsTag::Discard(source, kv, vv, pred, mode, caps) => {
                self.discard_contains_key(fid, key, source, kv, vv, pred, mode, &caps)
            }
            ContainsTag::Reindex => {
                self.ensure_reindex_materialized(fid)?;
                let Some(LazyFamilyNode::Reindex {
                    materialized: Some(m),
                    ..
                }) = self.families.get(fid)
                else {
                    return Ok(false);
                };
                Ok(m.contains_key(key))
            }
            ContainsTag::Materialize => {
                let map = self.materialize_family_id(fid)?;
                Ok(map.contains_key(key))
            }
            ContainsTag::Drop => self.drop_contains_key(fid, key),
            ContainsTag::Gen => self.gen_contains_key(fid, key),
        }
    }

    fn classify_contains_key(&self, fid: FamilyId, key: &Value) -> Option<ContainsTag> {
        let node = self.families.get(fid)?;
        Some(match node {
            LazyFamilyNode::Concrete { entries, .. } => {
                ContainsTag::Known(entries.contains_key(key))
            }
            LazyFamilyNode::Range(r) => {
                ContainsTag::Known(matches!(key, Value::Int(k) if r.contains_int(k)))
            }
            LazyFamilyNode::Fam { domain, .. } => ContainsTag::Delegate(*domain),
            LazyFamilyNode::Map { source, .. } => ContainsTag::Delegate(*source),
            LazyFamilyNode::DefinednessFix {
                domain, defined, ..
            } => {
                if defined.contains_key(key) {
                    ContainsTag::Known(true)
                } else if let Some(d) = domain {
                    ContainsTag::Delegate(*d)
                } else {
                    ContainsTag::Known(true)
                }
            }
            LazyFamilyNode::Discard {
                source,
                key_var,
                val_var,
                pred,
                mode,
                captures,
                decided,
            } => match decided.get(key) {
                Some(dec) => ContainsTag::Known(!matches!(dec, DiscardDecision::Drop)),
                None => ContainsTag::Discard(
                    *source,
                    *key_var,
                    *val_var,
                    *pred,
                    *mode,
                    captures.clone(),
                ),
            },
            LazyFamilyNode::Reindex {
                materialized: Some(m),
                ..
            } => ContainsTag::Known(m.contains_key(key)),
            LazyFamilyNode::Reindex {
                materialized: None, ..
            } => ContainsTag::Reindex,
            LazyFamilyNode::Take { .. } | LazyFamilyNode::Slice { .. } => ContainsTag::Materialize,
            LazyFamilyNode::Drop { .. } => ContainsTag::Drop,
            LazyFamilyNode::Gen { .. } => ContainsTag::Gen,
        })
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "explicit field copies avoid cloning the LazyFamilyNode cache"
    )]
    fn discard_contains_key(
        &mut self,
        fid: FamilyId,
        key: &Value,
        source: FamilyId,
        kv: SymId,
        vv: SymId,
        pred: TermId,
        mode: DiscardMode,
        caps: &BTreeMap<SymId, Value>,
    ) -> Result<bool, EvalBreak> {
        if !self.family_contains_key(source, key)? {
            return Ok(false);
        }
        let src_val = self.demand_lookup(source, key)?;
        let dec = self.eval_discard_entry(key, &src_val, kv, vv, pred, mode, caps)?;
        let kept = !matches!(dec, DiscardDecision::Drop);
        if let Some(LazyFamilyNode::Discard { decided, .. }) = self.families.get_mut(fid) {
            decided.insert(key.clone(), dec);
        }
        Ok(kept)
    }

    fn drop_contains_key(&mut self, fid: FamilyId, key: &Value) -> Result<bool, EvalBreak> {
        let mut cursor = self.open_cursor(fid)?;
        while let Some((k, _)) = self.next_cursor_item(&mut cursor)? {
            if &k == key {
                return Ok(true);
            }
            if &k > key {
                return Ok(false);
            }
        }
        Ok(false)
    }

    fn gen_contains_key(&mut self, fid: FamilyId, key: &Value) -> Result<bool, EvalBreak> {
        let Value::Int(idx_int) = key else {
            return Ok(false);
        };
        let Some(idx_i64) = idx_int.to_i64() else {
            return Ok(false);
        };
        if idx_i64 < -1 {
            return Ok(false);
        }
        let target_idx = usize::try_from(idx_i64 + 1).unwrap_or(usize::MAX);
        Ok(self.ensure_gen_frame(fid, target_idx)?.is_some())
    }

    /// Evaluates a demand-driven single-key lookup `fid[key]` without cloning
    /// caches or materializing unrelated entries.
    pub(crate) fn demand_lookup(&mut self, fid: FamilyId, key: &Value) -> Result<Value, EvalBreak> {
        match self.classify_lookup(fid, key) {
            LookupPlan::Ready(val) => Ok(val),
            LookupPlan::Fix => self.resolve_definedness_key(fid, key),
            LookupPlan::Defer(action) => self.finish_demand_lookup(fid, key, action),
        }
    }

    fn classify_lookup(&self, fid: FamilyId, key: &Value) -> LookupPlan {
        let Some(node) = self.families.get(fid) else {
            return LookupPlan::Ready(Value::atom(self.atoms.not_found));
        };
        match node {
            LazyFamilyNode::Concrete {
                entries,
                is_interval,
            } => {
                let miss = if *is_interval {
                    self.atoms.out_of_bounds
                } else {
                    self.atoms.not_found
                };
                LookupPlan::Ready(
                    entries
                        .get(key)
                        .cloned()
                        .unwrap_or_else(|| Value::atom(miss)),
                )
            }
            LazyFamilyNode::Range(r) => LookupPlan::Ready(match key {
                Value::Int(k) if r.contains_int(k) => Value::Int(k.clone()),
                _ => Value::atom(self.atoms.out_of_bounds),
            }),
            LazyFamilyNode::Fam {
                domain,
                key_var,
                body,
                captures,
                cache,
            } => match cache.get(key) {
                Some(cached) => LookupPlan::Ready(cached.clone()),
                None => LookupPlan::Defer(LookupAction::Fam(
                    *domain,
                    *key_var,
                    *body,
                    captures.clone(),
                )),
            },
            LazyFamilyNode::Map {
                source,
                key_var,
                val_var,
                new_val,
                captures,
                cache,
            } => match cache.get(key) {
                Some(cached) => LookupPlan::Ready(cached.clone()),
                None => LookupPlan::Defer(LookupAction::Map(
                    *source,
                    *key_var,
                    *val_var,
                    *new_val,
                    captures.clone(),
                )),
            },
            other => self.classify_derived_lookup(other, key),
        }
    }

    fn classify_derived_lookup(&self, node: &LazyFamilyNode, key: &Value) -> LookupPlan {
        match node {
            LazyFamilyNode::Reindex {
                materialized: Some(m),
                ..
            } => LookupPlan::Ready(
                m.get(key)
                    .cloned()
                    .unwrap_or_else(|| Value::atom(self.atoms.not_found)),
            ),
            LazyFamilyNode::Reindex {
                materialized: None, ..
            } => LookupPlan::Defer(LookupAction::Reindex),
            LazyFamilyNode::Discard {
                source,
                key_var,
                val_var,
                pred,
                mode,
                captures,
                decided,
            } => match decided.get(key) {
                Some(dec) => LookupPlan::Ready(decision_to_value(dec, self.atoms.not_found)),
                None => LookupPlan::Defer(LookupAction::Discard(
                    *source,
                    *key_var,
                    *val_var,
                    *pred,
                    *mode,
                    captures.clone(),
                )),
            },
            LazyFamilyNode::Take { .. } | LazyFamilyNode::Slice { .. } => {
                LookupPlan::Defer(LookupAction::Materialize)
            }
            LazyFamilyNode::Drop { .. } => LookupPlan::Defer(LookupAction::DropScan),
            LazyFamilyNode::Gen { .. } => LookupPlan::Defer(LookupAction::Gen),
            LazyFamilyNode::DefinednessFix { .. } => LookupPlan::Fix,
            _ => LookupPlan::Ready(Value::atom(self.atoms.not_found)),
        }
    }

    fn finish_demand_lookup(
        &mut self,
        fid: FamilyId,
        key: &Value,
        action: LookupAction,
    ) -> Result<Value, EvalBreak> {
        match action {
            LookupAction::Fam(domain, key_var, body, captures) => {
                if !self.family_contains_key(domain, key)? {
                    return Ok(self.miss_atom_for(domain));
                }
                let val = self.eval_entry_body(
                    PureRegionKind::Fam,
                    key,
                    &captures,
                    &[(key_var, key.clone())],
                    body,
                )?;
                if let Some(LazyFamilyNode::Fam { cache, .. }) = self.families.get_mut(fid) {
                    cache.insert(key.clone(), val.clone());
                }
                Ok(val)
            }
            LookupAction::Map(source, key_var, val_var, new_val, captures) => {
                if !self.family_contains_key(source, key)? {
                    return Ok(self.miss_atom_for(source));
                }
                let src_val = self.demand_lookup(source, key)?;
                let mut binds = vec![(key_var, key.clone())];
                if let Some(vv) = val_var {
                    binds.push((vv, src_val));
                }
                let val =
                    self.eval_entry_body(PureRegionKind::Reindex, key, &captures, &binds, new_val)?;
                if let Some(LazyFamilyNode::Map { cache, .. }) = self.families.get_mut(fid) {
                    cache.insert(key.clone(), val.clone());
                }
                Ok(val)
            }
            LookupAction::Reindex => {
                self.ensure_reindex_materialized(fid)?;
                let Some(LazyFamilyNode::Reindex {
                    materialized: Some(m),
                    ..
                }) = self.families.get(fid)
                else {
                    return Ok(Value::atom(self.atoms.not_found));
                };
                Ok(m.get(key)
                    .cloned()
                    .unwrap_or_else(|| Value::atom(self.atoms.not_found)))
            }
            LookupAction::Discard(source, kv, vv, pred, mode, caps) => {
                if !self.family_contains_key(source, key)? {
                    return Ok(Value::atom(self.atoms.not_found));
                }
                let src_val = self.demand_lookup(source, key)?;
                let dec = self.eval_discard_entry(key, &src_val, kv, vv, pred, mode, &caps)?;
                let out = decision_to_value(&dec, self.atoms.not_found);
                if let Some(LazyFamilyNode::Discard { decided, .. }) = self.families.get_mut(fid) {
                    decided.insert(key.clone(), dec);
                }
                Ok(out)
            }
            LookupAction::Materialize => {
                let map = self.materialize_family_id(fid)?;
                Ok(map
                    .get(key)
                    .cloned()
                    .unwrap_or_else(|| self.miss_atom_for(fid)))
            }
            LookupAction::DropScan => self.drop_demand_lookup(fid, key),
            LookupAction::Gen => self.gen_demand_lookup(fid, key),
        }
    }

    fn drop_demand_lookup(&mut self, fid: FamilyId, key: &Value) -> Result<Value, EvalBreak> {
        let mut cursor = self.open_cursor(fid)?;
        while let Some((k, v)) = self.next_cursor_item(&mut cursor)? {
            if &k == key {
                return Ok(v);
            }
            if &k > key {
                return Ok(Value::atom(self.atoms.not_found));
            }
        }
        Ok(Value::atom(self.atoms.not_found))
    }

    fn gen_demand_lookup(&mut self, fid: FamilyId, key: &Value) -> Result<Value, EvalBreak> {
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

    pub(crate) fn eval_entry_body(
        &mut self,
        kind: PureRegionKind,
        key: &Value,
        captures: &BTreeMap<SymId, Value>,
        binds: &[(SymId, Value)],
        body: TermId,
    ) -> Result<Value, EvalBreak> {
        let mut entry_env = if captures.is_empty() {
            BTreeMap::new()
        } else {
            captures.clone()
        };
        for (sym, val) in binds {
            entry_env.insert(*sym, val.clone());
        }
        let saved_env = std::mem::replace(&mut self.env, entry_env);
        self.pure_stack.push(PureRegionCtx {
            kind,
            keypath: vec![key.clone()],
        });
        let outcome = self.eval_term_internal(body);
        self.pure_stack.pop();
        self.env = saved_env;
        match outcome? {
            EvalOutcome::Value(v) => Ok(v),
            EvalOutcome::UndefinedDep { fix_id, key: dep } => {
                Err(EvalBreak::UndefinedDep { fix_id, key: dep })
            }
        }
    }
}

enum ContainsTag {
    Known(bool),
    Delegate(FamilyId),
    Discard(
        FamilyId,
        SymId,
        SymId,
        TermId,
        DiscardMode,
        BTreeMap<SymId, Value>,
    ),
    Reindex,
    Materialize,
    Drop,
    Gen,
}

enum LookupPlan {
    Ready(Value),
    Fix,
    Defer(LookupAction),
}

enum LookupAction {
    Fam(FamilyId, SymId, TermId, BTreeMap<SymId, Value>),
    Map(
        FamilyId,
        SymId,
        Option<SymId>,
        TermId,
        BTreeMap<SymId, Value>,
    ),
    Reindex,
    Discard(
        FamilyId,
        SymId,
        SymId,
        TermId,
        DiscardMode,
        BTreeMap<SymId, Value>,
    ),
    Materialize,
    DropScan,
    Gen,
}

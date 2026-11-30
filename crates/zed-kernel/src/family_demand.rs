//! Zero-clone demand-driven lookups and key membership over lazy families.

use std::cmp::Ordering;

use zed_intern::SymId;

use crate::eval::{EvalBreak, EvalSession};
use crate::family::{DiscardDecision, LazyFamilyNode};
use crate::family_discard::decision_to_value;
use crate::keypath::{KeyPath, OriginKind};
use crate::port::PureRegionKind;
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
            ContainsTag::Discard(source, kv, vv, pred, mode) => {
                self.discard_contains_key(fid, key, source, kv, vv, pred, mode)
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
            LazyFamilyNode::PMap { root } => {
                ContainsTag::Known(self.families.pmaps.contains_key(*root, key))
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
                decided,
                ..
            } => match decided.get(key) {
                Some(dec) => ContainsTag::Known(!matches!(dec, DiscardDecision::Drop)),
                None => ContainsTag::Discard(*source, *key_var, *val_var, *pred, *mode),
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
        reason = "passes unpacked copyable Discard fields without cloning captures or caches"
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
    ) -> Result<bool, EvalBreak> {
        if !self.family_contains_key(source, key)? {
            return Ok(false);
        }
        let src_val = self.demand_lookup(source, key)?;
        let dec = self.eval_discard_entry(fid, key, &src_val, kv, vv, pred, mode)?;
        let kept = !matches!(dec, DiscardDecision::Drop);
        self.cache_discard_entry(fid, key.clone(), dec);
        Ok(kept)
    }

    fn drop_contains_key(&mut self, fid: FamilyId, key: &Value) -> Result<bool, EvalBreak> {
        let (source, Some(first_kept)) = self.drop_first_kept_key(fid)? else {
            return Ok(false);
        };
        if self.cmp_keys(key, &first_kept) == Ordering::Less {
            return Ok(false);
        }
        self.family_contains_key(source, key)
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
    /// captures/caches or materializing unrelated entries (`S2-01`/`S2-37`).
    pub(crate) fn demand_lookup(&mut self, fid: FamilyId, key: &Value) -> Result<Value, EvalBreak> {
        match self.classify_lookup(fid, key) {
            LookupPlan::Ready(val) => Ok(val),
            LookupPlan::Fix => {
                if self.is_fix_active(fid) {
                    self.lookup_active_fix_value(fid, key)
                } else {
                    self.resolve_definedness_key(fid, key)
                }
            }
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
            LazyFamilyNode::PMap { root } => LookupPlan::Ready(
                self.families
                    .pmaps
                    .get(*root, key)
                    .cloned()
                    .unwrap_or_else(|| self.miss_atom_for(fid)),
            ),
            LazyFamilyNode::Range(r) => LookupPlan::Ready(match key {
                Value::Int(k) if r.contains_int(k) => Value::Int(k.clone()),
                _ => Value::atom(self.atoms.out_of_bounds),
            }),
            LazyFamilyNode::Fam {
                domain,
                key_var,
                body,
                cache,
                ..
            } => match cache.get(key) {
                Some(cached) => LookupPlan::Ready(cached.clone()),
                None => LookupPlan::Defer(LookupAction::Fam(*domain, *key_var, *body)),
            },
            LazyFamilyNode::Map {
                source,
                key_var,
                val_var,
                new_val,
                cache,
                ..
            } => match cache.get(key) {
                Some(cached) => LookupPlan::Ready(cached.clone()),
                None => LookupPlan::Defer(LookupAction::Map(*source, *key_var, *val_var, *new_val)),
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
                decided,
                ..
            } => match decided.get(key) {
                Some(dec) => LookupPlan::Ready(decision_to_value(dec, self.atoms.not_found)),
                None => LookupPlan::Defer(LookupAction::Discard(
                    *source, *key_var, *val_var, *pred, *mode,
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
            LookupAction::Fam(domain, key_var, body) => {
                self.finish_fam_lookup(fid, key, domain, key_var, body)
            }
            LookupAction::Map(source, key_var, val_var, new_val) => {
                self.finish_map_lookup(fid, key, source, key_var, val_var, new_val)
            }
            LookupAction::Reindex => self.finish_reindex_lookup(fid, key),
            LookupAction::Discard(source, kv, vv, pred, mode) => {
                self.finish_discard_lookup(fid, key, source, kv, vv, pred, mode)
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

    fn finish_fam_lookup(
        &mut self,
        fid: FamilyId,
        key: &Value,
        domain: FamilyId,
        key_var: SymId,
        body: TermId,
    ) -> Result<Value, EvalBreak> {
        if !self.family_contains_key(domain, key)? {
            return Ok(self.miss_atom_for(domain));
        }
        let val = self.eval_entry_body(
            PureRegionKind::Fam,
            fid,
            key,
            &[(key_var, key.clone())],
            body,
        )?;
        if self.provenance.is_some() && !self.in_fix_discovery() {
            self.record_entry_provenance(
                body,
                KeyPath::from_value(key),
                Vec::new(),
                OriginKind::FamEntry,
                &val,
            );
        }
        self.cache_fam_entry(fid, key.clone(), val.clone());
        Ok(val)
    }

    fn finish_map_lookup(
        &mut self,
        fid: FamilyId,
        key: &Value,
        source: FamilyId,
        key_var: SymId,
        val_var: Option<SymId>,
        new_val: TermId,
    ) -> Result<Value, EvalBreak> {
        if !self.family_contains_key(source, key)? {
            return Ok(self.miss_atom_for(source));
        }
        let src_val = self.demand_lookup(source, key)?;
        let mut binds = vec![(key_var, key.clone())];
        if let Some(vv) = val_var {
            binds.push((vv, src_val));
        }
        let val = self.eval_entry_body(PureRegionKind::Reindex, fid, key, &binds, new_val)?;
        if self.provenance.is_some() && !self.in_fix_discovery() {
            let kp = KeyPath::from_value(key);
            self.record_entry_provenance(new_val, kp.clone(), vec![kp], OriginKind::MapEntry, &val);
        }
        self.cache_map_entry(fid, key.clone(), val.clone());
        Ok(val)
    }

    fn finish_reindex_lookup(&mut self, fid: FamilyId, key: &Value) -> Result<Value, EvalBreak> {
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

    #[expect(
        clippy::too_many_arguments,
        reason = "passes unpacked copyable Discard fields without cloning captures or caches"
    )]
    fn finish_discard_lookup(
        &mut self,
        fid: FamilyId,
        key: &Value,
        source: FamilyId,
        kv: SymId,
        vv: SymId,
        pred: TermId,
        mode: DiscardMode,
    ) -> Result<Value, EvalBreak> {
        if !self.family_contains_key(source, key)? {
            return Ok(Value::atom(self.atoms.not_found));
        }
        let src_val = self.demand_lookup(source, key)?;
        let dec = self.eval_discard_entry(fid, key, &src_val, kv, vv, pred, mode)?;
        let out = decision_to_value(&dec, self.atoms.not_found);
        if self.provenance.is_some() && !self.in_fix_discovery() {
            self.record_discard_provenance(pred, key, &out, &dec);
        }
        self.cache_discard_entry(fid, key.clone(), dec);
        Ok(out)
    }
}

enum ContainsTag {
    Known(bool),
    Delegate(FamilyId),
    Discard(FamilyId, SymId, SymId, TermId, DiscardMode),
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
    Fam(FamilyId, SymId, TermId),
    Map(FamilyId, SymId, Option<SymId>, TermId),
    Reindex,
    Discard(FamilyId, SymId, SymId, TermId, DiscardMode),
    Materialize,
    DropScan,
    Gen,
}

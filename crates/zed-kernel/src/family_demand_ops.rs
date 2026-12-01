//! Classification, range-domain collapsing, and key-only slice membership
//! helpers for [`crate::family_demand`].

use std::cmp::Ordering;

use zed_intern::SymId;
use zed_num::Int;

use crate::eval::{EvalBreak, EvalSession};
use crate::family::{DiscardDecision, LazyFamilyNode};
use crate::family_discard::decision_to_value;
use crate::term::{DiscardMode, TermId};
use crate::value::{FamilyId, IntRange, Value};

pub(crate) enum ContainsTag {
    Known(bool),
    Delegate(FamilyId),
    Discard(FamilyId, SymId, SymId, TermId, DiscardMode),
    Reindex,
    TakeSlice(FamilyId, usize, usize),
    Drop,
    Gen,
}

pub(crate) enum LookupPlan {
    Ready(Value),
    Fix,
    Defer(LookupAction),
}

pub(crate) enum LookupAction {
    Fam(FamilyId, SymId, TermId),
    Map(FamilyId, SymId, Option<SymId>, TermId),
    Reindex,
    Discard(FamilyId, SymId, SymId, TermId, DiscardMode),
    TakeSlice(FamilyId, usize, usize),
    DropScan,
    Gen,
}

impl EvalSession<'_, '_> {
    pub(crate) fn classify_contains_key(&self, fid: FamilyId, key: &Value) -> Option<ContainsTag> {
        let node = self.families.get(fid)?;
        Some(match node {
            LazyFamilyNode::Concrete { entries, .. } => {
                ContainsTag::Known(entries.contains_key(key))
            }
            LazyFamilyNode::PMap { root } => {
                ContainsTag::Known(self.families.pmaps.contains_key(*root, key))
            }
            LazyFamilyNode::PVec { .. } | LazyFamilyNode::PBytes { .. } => {
                ContainsTag::Known(false)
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
            LazyFamilyNode::Take { source, limit } => ContainsTag::TakeSlice(*source, 0, *limit),
            LazyFamilyNode::Slice { source, start, end } => {
                ContainsTag::TakeSlice(*source, *start, *end)
            }
            LazyFamilyNode::Drop { .. } => ContainsTag::Drop,
            LazyFamilyNode::Gen { .. } => ContainsTag::Gen,
        })
    }

    pub(crate) fn domain_source_of(&self, mut fid: FamilyId) -> FamilyId {
        loop {
            match self.families.get(fid) {
                Some(LazyFamilyNode::Fam { domain, .. }) => fid = *domain,
                Some(LazyFamilyNode::Map { source, .. }) => fid = *source,
                Some(LazyFamilyNode::DefinednessFix {
                    domain: Some(d), ..
                }) => fid = *d,
                _ => return fid,
            }
        }
    }

    pub(crate) fn try_range_domain(&self, mut fid: FamilyId) -> Option<IntRange> {
        let mut ops: Vec<(usize, Option<usize>)> = Vec::new();
        let mut r = loop {
            match self.families.get(fid)? {
                LazyFamilyNode::Range(r) => break r.clone(),
                LazyFamilyNode::Fam { domain, .. } => fid = *domain,
                LazyFamilyNode::Map { source, .. } => fid = *source,
                LazyFamilyNode::DefinednessFix {
                    domain: Some(d), ..
                } => fid = *d,
                LazyFamilyNode::Drop { source, skip } => {
                    ops.push((*skip, None));
                    fid = *source;
                }
                LazyFamilyNode::Take { source, limit } => {
                    ops.push((0, Some(*limit)));
                    fid = *source;
                }
                LazyFamilyNode::Slice { source, start, end } => {
                    ops.push((*start, Some(end.saturating_sub(*start))));
                    fid = *source;
                }
                _ => return None,
            }
        };
        for (skip, take_len) in ops.into_iter().rev() {
            let skip_i = Int::from(i128::try_from(skip).unwrap_or(i128::MAX));
            r.start = r.start.add(&skip_i);
            if let Some(len) = take_len {
                let lim = r
                    .start
                    .add(&Int::from(i128::try_from(len).unwrap_or(i128::MAX)));
                let new_end = match r.end {
                    None => lim,
                    Some(old) => {
                        let old_excl = if r.inclusive {
                            old.add(&Int::one())
                        } else {
                            old
                        };
                        if lim < old_excl { lim } else { old_excl }
                    }
                };
                r.end = Some(new_end);
                r.inclusive = false;
            }
        }
        Some(r)
    }

    pub(crate) fn take_slice_contains_key(
        &mut self,
        source: FamilyId,
        start: usize,
        end: usize,
        key: &Value,
    ) -> Result<bool, EvalBreak> {
        if end <= start {
            return Ok(false);
        }
        if let Some(range) = self.try_range_domain(source) {
            let Value::Int(k) = key else {
                return Ok(false);
            };
            if !range.contains_int(k) {
                return Ok(false);
            }
            let diff = k.sub(&range.start);
            let lo = Int::from(i128::try_from(start).unwrap_or(i128::MAX));
            let hi = Int::from(i128::try_from(end).unwrap_or(i128::MAX));
            return Ok(diff >= lo && diff < hi);
        }
        let dom_id = self.domain_source_of(source);
        let mut cursor = self.open_cursor(dom_id)?;
        for _ in 0..start {
            if self.next_cursor_item(&mut cursor)?.is_none() {
                return Ok(false);
            }
        }
        for _ in start..end {
            let Some((cur_key, _)) = self.next_cursor_item(&mut cursor)? else {
                return Ok(false);
            };
            match self.cmp_keys(&cur_key, key) {
                Ordering::Equal => return Ok(true),
                Ordering::Greater => return Ok(false),
                Ordering::Less => {}
            }
        }
        Ok(false)
    }

    pub(crate) fn classify_lookup(&self, fid: FamilyId, key: &Value) -> LookupPlan {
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
            LazyFamilyNode::Take { source, limit } => {
                LookupPlan::Defer(LookupAction::TakeSlice(*source, 0, *limit))
            }
            LazyFamilyNode::Slice { source, start, end } => {
                LookupPlan::Defer(LookupAction::TakeSlice(*source, *start, *end))
            }
            LazyFamilyNode::Drop { .. } => LookupPlan::Defer(LookupAction::DropScan),
            LazyFamilyNode::Gen { .. } => LookupPlan::Defer(LookupAction::Gen),
            LazyFamilyNode::DefinednessFix { .. } => LookupPlan::Fix,
            _ => LookupPlan::Ready(Value::atom(self.atoms.not_found)),
        }
    }

    pub(crate) fn finish_reindex_lookup(
        &mut self,
        fid: FamilyId,
        key: &Value,
    ) -> Result<Value, EvalBreak> {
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
}

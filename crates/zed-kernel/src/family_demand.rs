//! Zero-clone, iterative demand-driven lookups and key membership over lazy
//! families.

use std::cmp::Ordering;

use zed_intern::SymId;

use crate::eval::{EvalBreak, EvalSession};
use crate::family::{DiscardDecision, LazyFamilyNode};
use crate::family_demand_ops::{ContainsTag, LookupAction, LookupPlan};
use crate::family_discard::decision_to_value;
use crate::keypath::{KeyPath, OriginKind};
use crate::port::PureRegionKind;
use crate::term::{DiscardMode, TermId};
use crate::value::{FamilyId, Value};

/// Translates a `Gen` key `k >= -1` into its 0-based frame index `k + 1` in
/// wide integer arithmetic so `i64::MAX` never overflows.
pub(crate) fn gen_key_to_frame_index(key: &Value) -> Option<usize> {
    let Value::Int(idx_int) = key else {
        return None;
    };
    let idx_i64 = idx_int.to_i64()?;
    if idx_i64 < -1 {
        return None;
    }
    usize::try_from(i128::from(idx_i64) + 1).ok()
}

type MapLayer = (FamilyId, FamilyId, SymId, Option<SymId>, TermId);

#[derive(Clone, Copy)]
struct DiscardSpec {
    fid: FamilyId,
    source: FamilyId,
    kv: SymId,
    vv: SymId,
    pred: TermId,
    mode: DiscardMode,
}

enum DemandResult {
    Bool(bool),
    Val(Value),
}

enum DemandFrame {
    Contains(FamilyId),
    Lookup(FamilyId),
    FinishFam {
        fid: FamilyId,
        domain: FamilyId,
        key_var: SymId,
        body: TermId,
    },
    FinishMapChain {
        layers: Vec<MapLayer>,
        base: FamilyId,
    },
    FinishMapApply(MapLayer),
    FinishDiscardContains(DiscardSpec),
    FinishDiscardContainsEval(DiscardSpec),
    FinishDiscardLookup(DiscardSpec),
    FinishDiscardLookupEval(DiscardSpec),
    FinishDropLookup {
        source: FamilyId,
    },
}

impl EvalSession<'_, '_> {
    /// Iteratively evaluates `key in fid` without cloning caches or overflowing
    /// the OS stack on deep lazy chains.
    pub(crate) fn family_contains_key(
        &mut self,
        fid: FamilyId,
        key: &Value,
    ) -> Result<bool, EvalBreak> {
        match self.run_demand(DemandFrame::Contains(fid), key)? {
            DemandResult::Bool(b) => Ok(b),
            DemandResult::Val(_) => Ok(false),
        }
    }

    /// Iteratively evaluates a demand-driven single-key lookup `fid[key]` in
    /// `O(depth)` time and `O(1)` OS stack space.
    pub(crate) fn demand_lookup(&mut self, fid: FamilyId, key: &Value) -> Result<Value, EvalBreak> {
        match self.run_demand(DemandFrame::Lookup(fid), key)? {
            DemandResult::Val(v) => Ok(v),
            DemandResult::Bool(_) => Ok(Value::atom(self.atoms.not_found)),
        }
    }

    fn run_demand(&mut self, initial: DemandFrame, key: &Value) -> Result<DemandResult, EvalBreak> {
        let mut stack = vec![initial];
        let mut res = DemandResult::Bool(false);
        while let Some(frame) = stack.pop() {
            match frame {
                DemandFrame::Contains(fid) => {
                    if let Some(b) = self.step_contains(fid, key, &mut stack)? {
                        res = DemandResult::Bool(b);
                    }
                }
                DemandFrame::Lookup(fid) => {
                    if let Some(v) = self.step_lookup(fid, key, &mut stack)? {
                        res = DemandResult::Val(v);
                    }
                }
                other => {
                    res = self
                        .step_demand_finish(other, res, key, &mut stack)?
                        .unwrap_or(DemandResult::Bool(false));
                }
            }
        }
        Ok(res)
    }

    fn step_contains(
        &mut self,
        mut fid: FamilyId,
        key: &Value,
        stack: &mut Vec<DemandFrame>,
    ) -> Result<Option<bool>, EvalBreak> {
        loop {
            let Some(tag) = self.classify_contains_key(fid, key) else {
                return Ok(Some(false));
            };
            match tag {
                ContainsTag::Known(res) => return Ok(Some(res)),
                ContainsTag::Delegate(next) => fid = next,
                ContainsTag::Discard(source, kv, vv, pred, mode) => {
                    stack.push(DemandFrame::FinishDiscardContains(DiscardSpec {
                        fid,
                        source,
                        kv,
                        vv,
                        pred,
                        mode,
                    }));
                    stack.push(DemandFrame::Contains(source));
                    return Ok(None);
                }
                ContainsTag::Reindex => {
                    self.ensure_reindex_materialized(fid)?;
                    let hit = matches!(
                        self.families.get(fid),
                        Some(LazyFamilyNode::Reindex {
                            materialized: Some(m),
                            ..
                        }) if m.contains_key(key)
                    );
                    return Ok(Some(hit));
                }
                ContainsTag::TakeSlice(source, start, end) => {
                    return self
                        .take_slice_contains_key(fid, source, start, end, key)
                        .map(Some);
                }
                ContainsTag::Drop => {
                    let (source, Some(first_kept)) = self.drop_first_kept_key(fid)? else {
                        return Ok(Some(false));
                    };
                    if self.cmp_keys(key, &first_kept) == Ordering::Less {
                        return Ok(Some(false));
                    }
                    fid = source;
                }
                ContainsTag::Gen => {
                    let Some(target_idx) = gen_key_to_frame_index(key) else {
                        return Ok(Some(false));
                    };
                    return Ok(Some(self.ensure_gen_frame(fid, target_idx)?.is_some()));
                }
            }
        }
    }

    fn step_lookup(
        &mut self,
        fid: FamilyId,
        key: &Value,
        stack: &mut Vec<DemandFrame>,
    ) -> Result<Option<Value>, EvalBreak> {
        match self.classify_lookup(fid, key) {
            LookupPlan::Ready(val) => Ok(Some(val)),
            LookupPlan::Fix => {
                let v = if self.is_fix_active(fid) {
                    self.lookup_active_fix_value(fid, key)?
                } else {
                    self.resolve_definedness_key(fid, key)?
                };
                Ok(Some(v))
            }
            LookupPlan::Defer(action) => self.step_lookup_action(fid, key, action, stack),
        }
    }

    fn step_lookup_action(
        &mut self,
        fid: FamilyId,
        key: &Value,
        action: LookupAction,
        stack: &mut Vec<DemandFrame>,
    ) -> Result<Option<Value>, EvalBreak> {
        match action {
            LookupAction::Fam(domain, key_var, body) => {
                stack.push(DemandFrame::FinishFam {
                    fid,
                    domain,
                    key_var,
                    body,
                });
                stack.push(DemandFrame::Contains(domain));
                Ok(None)
            }
            LookupAction::Map(source, key_var, val_var, new_val) => {
                self.push_map_chain_lookup(fid, source, key_var, val_var, new_val, key, stack)
            }
            LookupAction::Reindex => self.finish_reindex_lookup(fid, key).map(Some),
            LookupAction::Discard(source, kv, vv, pred, mode) => {
                stack.push(DemandFrame::FinishDiscardLookup(DiscardSpec {
                    fid,
                    source,
                    kv,
                    vv,
                    pred,
                    mode,
                }));
                stack.push(DemandFrame::Contains(source));
                Ok(None)
            }
            LookupAction::TakeSlice(source, start, end) => {
                if key.is_atom() && self.try_range_domain(source).is_some() {
                    return Ok(Some(key.clone()));
                }
                if !self.take_slice_contains_key(fid, source, start, end, key)? {
                    return Ok(Some(self.miss_atom_for(fid)));
                }
                stack.push(DemandFrame::Lookup(source));
                Ok(None)
            }
            LookupAction::DropScan => {
                let (source, Some(first_kept)) = self.drop_first_kept_key(fid)? else {
                    return Ok(Some(Value::atom(self.atoms.not_found)));
                };
                if self.cmp_keys(key, &first_kept) == Ordering::Less {
                    return Ok(Some(Value::atom(self.atoms.not_found)));
                }
                stack.push(DemandFrame::FinishDropLookup { source });
                stack.push(DemandFrame::Contains(source));
                Ok(None)
            }
            LookupAction::Gen => self.gen_demand_lookup(fid, key).map(Some),
        }
    }

    /// Unwinds a chain of consecutive uncached `Map` views in `O(depth)` so
    /// domain membership is checked ONCE at the chain base.
    #[expect(
        clippy::too_many_arguments,
        reason = "passes unpacked copyable Map fields without cloning captures or caches"
    )]
    fn push_map_chain_lookup(
        &self,
        first_fid: FamilyId,
        mut cur: FamilyId,
        first_kv: SymId,
        first_vv: Option<SymId>,
        first_nv: TermId,
        key: &Value,
        stack: &mut Vec<DemandFrame>,
    ) -> Result<Option<Value>, EvalBreak> {
        let mut layers = vec![(first_fid, cur, first_kv, first_vv, first_nv)];
        loop {
            match self.families.get(cur) {
                Some(LazyFamilyNode::Map {
                    source,
                    key_var,
                    val_var,
                    new_val,
                    cache,
                    ..
                }) => {
                    if let Some(cached) = cache.get(key) {
                        for layer in layers {
                            stack.push(DemandFrame::FinishMapApply(layer));
                        }
                        return Ok(Some(cached.clone()));
                    }
                    layers.push((cur, *source, *key_var, *val_var, *new_val));
                    cur = *source;
                }
                _ => {
                    stack.push(DemandFrame::FinishMapChain { layers, base: cur });
                    stack.push(DemandFrame::Contains(cur));
                    return Ok(None);
                }
            }
        }
    }

    fn step_demand_finish(
        &mut self,
        frame: DemandFrame,
        res: DemandResult,
        key: &Value,
        stack: &mut Vec<DemandFrame>,
    ) -> Result<Option<DemandResult>, EvalBreak> {
        match frame {
            DemandFrame::FinishFam {
                fid,
                domain,
                key_var,
                body,
            } => {
                if !matches!(res, DemandResult::Bool(true)) {
                    return Ok(Some(DemandResult::Val(self.miss_atom_for(domain))));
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
                Ok(Some(DemandResult::Val(val)))
            }
            DemandFrame::FinishMapChain { layers, base } => {
                if !matches!(res, DemandResult::Bool(true)) {
                    return Ok(Some(DemandResult::Val(self.miss_atom_for(base))));
                }
                for layer in layers {
                    stack.push(DemandFrame::FinishMapApply(layer));
                }
                stack.push(DemandFrame::Lookup(base));
                Ok(None)
            }
            DemandFrame::FinishMapApply((fid, source, key_var, val_var, new_val)) => {
                let DemandResult::Val(src_val) = res else {
                    return Ok(Some(DemandResult::Val(Value::atom(self.atoms.not_found))));
                };
                let mut binds = vec![(key_var, key.clone())];
                if let Some(vv) = val_var {
                    binds.push((vv, src_val));
                }
                let val =
                    self.eval_entry_body(PureRegionKind::Reindex, fid, key, &binds, new_val)?;
                if self.provenance.is_some() && !self.in_fix_discovery() {
                    let kp = KeyPath::from_value(key);
                    self.record_entry_provenance_from(
                        new_val,
                        Some(source),
                        kp.clone(),
                        vec![kp],
                        OriginKind::MapEntry,
                        &val,
                    );
                }
                self.cache_map_entry(fid, key.clone(), val.clone());
                Ok(Some(DemandResult::Val(val)))
            }
            other => self.step_discard_drop_finish(other, res, key, stack),
        }
    }

    fn step_discard_drop_finish(
        &mut self,
        frame: DemandFrame,
        res: DemandResult,
        key: &Value,
        stack: &mut Vec<DemandFrame>,
    ) -> Result<Option<DemandResult>, EvalBreak> {
        match frame {
            DemandFrame::FinishDiscardContains(spec) => {
                if !matches!(res, DemandResult::Bool(true)) {
                    return Ok(Some(DemandResult::Bool(false)));
                }
                stack.push(DemandFrame::FinishDiscardContainsEval(spec));
                stack.push(DemandFrame::Lookup(spec.source));
                Ok(None)
            }
            DemandFrame::FinishDiscardContainsEval(spec) => {
                let DemandResult::Val(src_val) = res else {
                    return Ok(Some(DemandResult::Bool(false)));
                };
                let dec = self.eval_discard_entry(
                    spec.fid, key, &src_val, spec.kv, spec.vv, spec.pred, spec.mode,
                )?;
                let kept = !matches!(dec, DiscardDecision::Drop);
                if self.provenance.is_some() && !self.in_fix_discovery() && kept {
                    let out = decision_to_value(&dec, self.atoms.not_found);
                    self.record_discard_provenance(Some(spec.source), spec.pred, key, &out, &dec);
                }
                self.cache_discard_entry(spec.fid, key.clone(), dec);
                Ok(Some(DemandResult::Bool(kept)))
            }
            DemandFrame::FinishDiscardLookup(spec) => {
                if !matches!(res, DemandResult::Bool(true)) {
                    return Ok(Some(DemandResult::Val(Value::atom(self.atoms.not_found))));
                }
                stack.push(DemandFrame::FinishDiscardLookupEval(spec));
                stack.push(DemandFrame::Lookup(spec.source));
                Ok(None)
            }
            DemandFrame::FinishDiscardLookupEval(spec) => {
                let DemandResult::Val(src_val) = res else {
                    return Ok(Some(DemandResult::Val(Value::atom(self.atoms.not_found))));
                };
                let dec = self.eval_discard_entry(
                    spec.fid, key, &src_val, spec.kv, spec.vv, spec.pred, spec.mode,
                )?;
                let out = decision_to_value(&dec, self.atoms.not_found);
                if self.provenance.is_some() && !self.in_fix_discovery() {
                    self.record_discard_provenance(Some(spec.source), spec.pred, key, &out, &dec);
                }
                self.cache_discard_entry(spec.fid, key.clone(), dec);
                Ok(Some(DemandResult::Val(out)))
            }
            DemandFrame::FinishDropLookup { source } => {
                if !matches!(res, DemandResult::Bool(true)) {
                    return Ok(Some(DemandResult::Val(Value::atom(self.atoms.not_found))));
                }
                stack.push(DemandFrame::Lookup(source));
                Ok(None)
            }
            _ => Ok(Some(res)),
        }
    }
}

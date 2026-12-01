//! Shallow and iterative top-down `discard` filtering, cached `Drop` offset
//! lookups, and zero-clone entry-body evaluation.

use std::collections::BTreeMap;

use zed_intern::SymId;

use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalOutcome, EvalSession};
use crate::family::{DiscardDecision, LazyFamilyNode};
use crate::family_demand::gen_key_to_frame_index;
use crate::port::PureRegionKind;
use crate::term::{DiscardMode, TermId};
use crate::value::{FamilyId, Value};

struct DiscardSubFrame {
    iter: std::collections::btree_map::IntoIter<Value, Value>,
    prefix: Vec<Value>,
    out: BTreeMap<Value, Value>,
}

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
                if mode == DiscardMode::TopDown
                    && let Some(sub_id) = self.families.ensure_family_id(src_val.clone())
                {
                    let filtered = self.discard_top_down_subtree(
                        cap_fid,
                        vec![key.clone()],
                        sub_id,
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
        sub_id: FamilyId,
        key_var: SymId,
        val_var: SymId,
        pred: TermId,
    ) -> Result<BTreeMap<Value, Value>, EvalBreak> {
        let entries = self.materialize_family_id(sub_id)?;
        let mut parents: Vec<(Value, DiscardSubFrame)> = Vec::new();
        let mut cur = DiscardSubFrame {
            iter: entries.into_iter(),
            prefix,
            out: BTreeMap::new(),
        };
        loop {
            let Some((k, v)) = cur.iter.next() else {
                let done = cur.out;
                let Some((pk, mut parent)) = parents.pop() else {
                    return Ok(done);
                };
                parent.out.insert(pk, Value::Family(done));
                cur = parent;
                continue;
            };
            let mut full_path = cur.prefix.clone();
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
                    cur.out.insert(k.clone(), k);
                }
                Value::Bool(true) => {
                    if let Some(child_id) = self.families.ensure_family_id(v.clone()) {
                        let child_entries = self.materialize_family_id(child_id)?;
                        parents.push((k, cur));
                        cur = DiscardSubFrame {
                            iter: child_entries.into_iter(),
                            prefix: full_path,
                            out: BTreeMap::new(),
                        };
                    } else {
                        cur.out.insert(k, v);
                    }
                }
                Value::Atom { .. } => {
                    cur.out.insert(k, res);
                }
                _ => return Err(KernelError::InvalidSelector.into()),
            }
        }
    }

    /// Computes and caches the first kept key after skipping `skip` entries of
    /// a `Drop` node so subsequent lookups run in `O(log n)`.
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

    pub(crate) fn gen_demand_lookup(
        &mut self,
        fid: FamilyId,
        key: &Value,
    ) -> Result<Value, EvalBreak> {
        let Some(target_idx) = gen_key_to_frame_index(key) else {
            return Ok(Value::atom(self.atoms.out_of_bounds));
        };
        match self.ensure_gen_frame(fid, target_idx)? {
            Some(v) => Ok(v),
            None => Ok(Value::atom(self.atoms.out_of_bounds)),
        }
    }

    /// Evaluates an entry body while borrowing `cap_fid`'s captured environment
    /// directly from `self.families` without cloning `captures`.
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
        let mut kp = self
            .families
            .origin_keypaths
            .get(&cap_fid)
            .cloned()
            .unwrap_or_default();
        kp.push(key.clone());
        self.active_cap_fids.push(Some(cap_fid));
        self.push_pure_ctx(kind, kp, true);
        let outcome = self.eval_term_internal(body);
        self.pop_pure_ctx();
        self.active_cap_fids.pop();
        self.env = saved_env;
        match outcome? {
            EvalOutcome::Value(v) => Ok(v),
            EvalOutcome::UndefinedDep { fix_id, key: dep } => {
                Err(EvalBreak::UndefinedDep { fix_id, key: dep })
            }
        }
    }
}

pub(crate) fn decision_to_value(dec: &DiscardDecision, not_found: SymId) -> Value {
    match dec {
        DiscardDecision::Drop => Value::atom(not_found),
        DiscardDecision::Keep(v) | DiscardDecision::Boundary(v) => v.clone(),
    }
}

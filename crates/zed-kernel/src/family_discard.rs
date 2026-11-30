//! Shallow and top-down `discard` filtering helpers.

use std::collections::BTreeMap;

use zed_intern::SymId;

use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalOutcome, EvalSession};
use crate::family::DiscardDecision;
use crate::port::{PureRegionCtx, PureRegionKind};
use crate::term::{DiscardMode, TermId};
use crate::value::{FamilyId, Value};

impl EvalSession<'_, '_> {
    #[expect(
        clippy::too_many_arguments,
        reason = "explicit field borrows avoid cloning the full LazyFamilyNode"
    )]
    pub(crate) fn eval_discard_entry(
        &mut self,
        key: &Value,
        src_val: &Value,
        key_var: SymId,
        val_var: SymId,
        pred: TermId,
        mode: DiscardMode,
        captures: &BTreeMap<SymId, Value>,
    ) -> Result<DiscardDecision, EvalBreak> {
        let res = self.eval_entry_body(
            PureRegionKind::Discard,
            key,
            captures,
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
                        vec![key.clone()],
                        src_val.clone(),
                        key_var,
                        val_var,
                        pred,
                        captures,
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
        prefix: Vec<Value>,
        subtree_val: Value,
        key_var: SymId,
        val_var: SymId,
        pred: TermId,
        captures: &BTreeMap<SymId, Value>,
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
                &kp_val,
                captures,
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
                            full_path, v, key_var, val_var, pred, captures,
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

    pub(crate) fn drop_demand_lookup(
        &mut self,
        fid: FamilyId,
        key: &Value,
    ) -> Result<Value, EvalBreak> {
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

pub(crate) fn decision_to_value(dec: &DiscardDecision, not_found: SymId) -> Value {
    match dec {
        DiscardDecision::Drop => Value::atom(not_found),
        DiscardDecision::Keep(v) | DiscardDecision::Boundary(v) => v.clone(),
    }
}

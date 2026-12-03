//! Persistent lazy function-override representation (`f.patch(delta)`) shared by
//! [`super::eval_patch_plan`] and [`crate::patch_interp::eval_lowered_patch_zir`].

use std::collections::{BTreeMap, BTreeSet};

use crate::patch::PatchEditSpec;
use crate::patch_interp::LoweredFnOverlayExec;
use crate::patch_validate::PatchPlanError;

use super::{EvalFoldSlot, PatchEvalAtoms, PatchEvalVal, fold_eval_edits};

/// Persistent override slot produced by evaluating a `FunctionOverride` `PatchPlan`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EvalFunctionSlot {
    /// Eagerly bound value or loose failure atom (never forces base function).
    Value(PatchEvalVal),
    /// Explicit tombstone (key absent without forcing base function).
    Tombstone,
    /// Deferred ranked edit chain folded lazily against base function upon lookup.
    Deferred(Vec<PatchEditSpec>),
}

/// Persistent evaluated function overlay (`f.patch(delta)`).
#[derive(Clone, Debug)]
pub struct EvalFunctionOverlay {
    /// Override map keyed by `i64`.
    pub overrides: BTreeMap<i64, EvalFunctionSlot>,
    /// Underlying base map for non-divergent keys.
    pub base: BTreeMap<i64, PatchEvalVal>,
    /// Keys whose base evaluation diverges if forced.
    pub divergent_keys: BTreeSet<i64>,
    /// Atom identifiers used for lazy fold failures.
    pub atoms: PatchEvalAtoms,
    /// Optional lowered RVSDG `Lambda` closure backing when produced by
    /// [`crate::patch_interp::eval_lowered_patch_zir`].
    pub(crate) zir_exec: Option<Box<LoweredFnOverlayExec>>,
}

impl PartialEq for EvalFunctionOverlay {
    fn eq(&self, other: &Self) -> bool {
        self.overrides == other.overrides
            && self.base == other.base
            && self.divergent_keys == other.divergent_keys
            && self.atoms == other.atoms
    }
}

impl Eq for EvalFunctionOverlay {}

impl EvalFunctionOverlay {
    /// Returns `true` when [`Self::eval_at`] executes a lowered RVSDG ZIR `Lambda` closure.
    #[must_use]
    pub const fn is_zir_backed(&self) -> bool {
        self.zir_exec.is_some()
    }

    /// Evaluates the patched function at `key`, forcing `base(key)` ONLY when
    /// `key` has no eager `Value`/`Tombstone` override.
    pub fn eval_at(&self, key: i64) -> Result<Option<PatchEvalVal>, PatchPlanError> {
        if let Some(exec) = &self.zir_exec {
            return exec.eval_at(key);
        }
        if let Some(slot) = self.overrides.get(&key) {
            return match slot {
                EvalFunctionSlot::Value(v) => Ok(Some(*v)),
                EvalFunctionSlot::Tombstone => Ok(None),
                EvalFunctionSlot::Deferred(chain) => {
                    self.ensure_not_divergent(key)?;
                    let init = EvalFoldSlot::from_opt(self.base.get(&key).copied());
                    Ok(fold_eval_edits(init, chain, self.atoms).into_opt())
                }
            };
        }
        self.ensure_not_divergent(key)?;
        Ok(self.base.get(&key).copied())
    }

    fn ensure_not_divergent(&self, key: i64) -> Result<(), PatchPlanError> {
        if self.divergent_keys.contains(&key) {
            return Err(PatchPlanError::Eval {
                reason: "forced evaluation of divergent base function key",
            });
        }
        Ok(())
    }
}

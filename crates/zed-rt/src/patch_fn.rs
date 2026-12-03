//! Persistent function-override overlay (`f.patch(delta)`) backed by a
//! [`PamTree`] storing values, tombstones, and lazy deferred ranked folds so
//! possibly-divergent base functions are never evaluated at unqueried or
//! `#set`-overwritten keys (`design/03-04 §4.5`).

use crate::pam::PamTree;
use crate::pam_monoid::SizeOnly;
use crate::pam_types::{PamBudget, StdOrd};
use crate::patch::{
    EditOp, EditRank, FoldSlot, KeyedEdit, PatchAtoms, PatchError, PatchValue, UpdateFn,
    fold_ranked_edits,
};

/// Single deferred edit stored lazily inside [`FunctionOverrideSlot::Deferred`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeferredEdit<V, U> {
    /// Edit instruction deferred until the key is queried.
    pub op: EditOp<V, U>,
}

/// Persistent override entry in a [`FunctionPatchOverlay`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FunctionOverrideSlot<V, U> {
    /// Key unconditionally bound to `val` (never calls base function `f`).
    Value(PatchValue<V>),
    /// Key explicitly deleted via tombstone (lookup yields absence without calling `f`).
    Tombstone,
    /// Deferred ranked edit chain folded lazily against `f(key)` upon lookup.
    Deferred(Vec<DeferredEdit<V, U>>),
}

/// Persistent function-override map representing `f.patch(delta)` (`design/03-04 §4.5`).
pub struct FunctionPatchOverlay<K, V, U> {
    overrides: PamTree<K, FunctionOverrideSlot<V, U>, SizeOnly>,
    atoms: PatchAtoms,
}

impl<K, V, U> std::fmt::Debug for FunctionPatchOverlay<K, V, U> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("FunctionPatchOverlay")
            .field("override_len", &self.overrides.len())
            .field("atoms", &self.atoms)
            .finish()
    }
}

impl<K: Ord + Clone, V: Clone, U: UpdateFn<V> + Clone> FunctionPatchOverlay<K, V, U> {
    /// Creates an empty identity overlay (all lookups delegate directly to `base`).
    #[must_use]
    pub const fn new(atoms: PatchAtoms) -> Self {
        Self {
            overrides: PamTree::new(),
            atoms,
        }
    }

    /// Releases the internal override tree against `budget`.
    pub fn drop_budgeted(self, budget: &mut PamBudget) {
        self.overrides.drop_budgeted(budget);
    }

    /// Returns the number of overridden keys in `O(1)`.
    #[must_use]
    pub fn override_len(&self) -> u64 {
        self.overrides.len()
    }

    /// Looks up the raw override slot for `key` in `O(log m)` with zero allocations.
    #[must_use]
    pub fn slot(&self, key: &K) -> Option<&FunctionOverrideSlot<V, U>> {
        self.overrides.lookup(key)
    }

    /// Applies an atomic wave of keyed, ranked edits onto this overlay,
    /// returning a new persistent [`FunctionPatchOverlay`].
    ///
    /// Never calls the underlying base function `f`:
    /// - If a key's edit sequence contains `#set(v)` (or builds on an existing
    ///   `Value`/`Tombstone` slot), the suffix is folded eagerly into `Value` or
    ///   `Tombstone` without touching `f(key)`.
    /// - Otherwise edits are stored lazily in `Deferred` and folded against `f(key)`
    ///   only when [`Self::eval_at`] queries that key.
    pub fn patch(&self, edits: &[KeyedEdit<K, V, U>]) -> Result<Self, PatchError> {
        self.patch_budgeted(edits, &mut None)
    }

    /// Budget-tracked [`Self::patch`].
    pub fn patch_budgeted(
        &self,
        edits: &[KeyedEdit<K, V, U>],
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, PatchError> {
        if edits.is_empty() {
            return Ok(Self {
                overrides: self.overrides.share()?,
                atoms: self.atoms,
            });
        }
        let grouped = group_fn_edits(edits)?;
        let mut next = self.overrides.share()?;
        for (key, key_ops) in grouped {
            let next_slot = merge_override_slot(next.lookup(key), &key_ops, self.atoms);
            next = next.insert_by_budgeted(&StdOrd, key.clone(), next_slot, budget)?;
        }
        Ok(Self {
            overrides: next,
            atoms: self.atoms,
        })
    }

    /// Evaluates the patched function at `key`, calling `base(key)` **only**
    /// when `key` has no eager `Value`/`Tombstone` override.
    pub fn eval_at<F>(&self, key: &K, base: F) -> Option<PatchValue<V>>
    where
        F: FnOnce(&K) -> Option<PatchValue<V>>,
    {
        match self.overrides.lookup(key) {
            None => base(key),
            Some(FunctionOverrideSlot::Value(v)) => Some(v.clone()),
            Some(FunctionOverrideSlot::Tombstone) => None,
            Some(FunctionOverrideSlot::Deferred(chain)) => {
                let refs: Vec<&EditOp<V, U>> = chain.iter().map(|d| &d.op).collect();
                fold_ranked_edits(FoldSlot::from_existing(base(key)), &refs, self.atoms)
                    .into_patch_value()
            }
        }
    }
}

type FnKeyGroup<'a, K, V, U> = (&'a K, Vec<&'a EditOp<V, U>>);

fn group_fn_edits<'a, K: Ord, V, U>(
    edits: &'a [KeyedEdit<K, V, U>],
) -> Result<Vec<FnKeyGroup<'a, K, V, U>>, PatchError> {
    let mut order: Vec<usize> = (0..edits.len()).collect();
    order.sort_by(|&a, &b| {
        edits[a]
            .key
            .cmp(&edits[b].key)
            .then_with(|| edits[a].rank.cmp(&edits[b].rank))
    });
    let mut groups: Vec<(&'a K, Vec<&'a EditOp<V, U>>)> = Vec::new();
    let mut prev_rank = EditRank(0);
    for idx in order {
        let e = &edits[idx];
        if let Some(last) = groups.last_mut()
            && last.0 == &e.key
        {
            if e.rank == prev_rank {
                return Err(PatchError::DuplicateEditRank);
            }
            last.1.push(&e.op);
            prev_rank = e.rank;
        } else {
            groups.push((&e.key, vec![&e.op]));
            prev_rank = e.rank;
        }
    }
    Ok(groups)
}

fn merge_override_slot<V: Clone, U: UpdateFn<V> + Clone>(
    existing: Option<&FunctionOverrideSlot<V, U>>,
    new_ops: &[&EditOp<V, U>],
    atoms: PatchAtoms,
) -> FunctionOverrideSlot<V, U> {
    if let Some(last_set_pos) = new_ops.iter().rposition(|op| matches!(op, EditOp::Set(_))) {
        let folded = fold_ranked_edits(FoldSlot::Absent, &new_ops[last_set_pos..], atoms);
        return match folded.into_patch_value() {
            Some(val) => FunctionOverrideSlot::Value(val),
            None => FunctionOverrideSlot::Tombstone,
        };
    }
    match existing {
        Some(FunctionOverrideSlot::Value(v)) => {
            let folded =
                fold_ranked_edits(FoldSlot::from_existing(Some(v.clone())), new_ops, atoms);
            match folded.into_patch_value() {
                Some(val) => FunctionOverrideSlot::Value(val),
                None => FunctionOverrideSlot::Tombstone,
            }
        }
        Some(FunctionOverrideSlot::Tombstone) => {
            let folded = fold_ranked_edits(FoldSlot::Absent, new_ops, atoms);
            match folded.into_patch_value() {
                Some(val) => FunctionOverrideSlot::Value(val),
                None => FunctionOverrideSlot::Tombstone,
            }
        }
        Some(FunctionOverrideSlot::Deferred(prev)) => {
            let mut chain = prev.clone();
            for &op in new_ops {
                chain.push(DeferredEdit { op: op.clone() });
            }
            FunctionOverrideSlot::Deferred(chain)
        }
        None => {
            let chain = new_ops
                .iter()
                .map(|&op| DeferredEdit { op: op.clone() })
                .collect();
            FunctionOverrideSlot::Deferred(chain)
        }
    }
}

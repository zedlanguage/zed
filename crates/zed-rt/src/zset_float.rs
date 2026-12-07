//! Incremental keyed `f64` canonical-tree accumulator (`ZFloatTree<K>`)
//! (`design/03-05 §5.3` + `design/03-03 §3.4`).
//!
//! Maintains a persistent `PamTree<K, CanonF64, ExactF64Sum>` paired with an
//! iterative power-of-two forest (`CanonForest`) over active values in ascending
//! key order so every incremental insert, in-place update, and retraction yields
//! results **bit-for-bit identical** (`.to_bits()`) to fresh batch reductions:
//! - [`FloatFoldPolicy::CanonicalTree`] (`CanonicalF64Sum` / `par_fold_f64_canonical`),
//! - [`FloatFoldPolicy::Compensated`] (Neumaier `par_fold_f64_compensated`),
//! - [`FloatFoldPolicy::Exact`] (34-limb `ExactF64Acc` / `par_fold_f64_exact`).
//!
//! All mutating operations stage every fallible `PamTree` update and range split
//! on a shared snapshot before committing atomically to `self.tree` and
//! `self.forest`, guaranteeing strong exception safety on any error (`OOM` or
//! invalid delta).

#![forbid(unsafe_code)]

use crate::pam::{PamBudget, PamTree, StdOrd};
use crate::pam_f64::{ExactF64Acc, ExactF64Sum};
use crate::par_fold::F64ReduceOp;
use crate::zset::{CanonF64, ZBatch, ZEntry, ZSetError};
use crate::zset_float_forest::CanonForest;
use crate::zset_trace::advance_key_group;

/// Floating-point aggregation policy supported by [`ZFloatTree`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FloatFoldPolicy {
    /// Right-to-left power-of-two canonical tree (`design/03-03 §3.4`, `-0.0` on empty).
    CanonicalTree,
    /// Neumaier compensated canonical tree (`par_fold_f64_compensated`, `-0.0` on empty).
    Compensated,
    /// Order-invariant exact 34-limb superaccumulator (`ExactF64Acc`, `-0.0` on empty).
    Exact,
}

enum FloatOp<K> {
    Insert(K, CanonF64),
    Update(K, CanonF64),
    Retract(K),
}

/// Keyed incremental float accumulator guaranteeing bit-identical results against
/// batch `CanonicalTree`, `Compensated`, and `Exact` reductions (`design/03-05 §5.3`).
///
/// ```
/// use zed_rt::{FloatFoldPolicy, ZFloatTree};
/// let mut inc = ZFloatTree::<i64>::new();
/// for (k, v) in [(10, 1e16), (30, -1e16), (20, 1.0), (20, 2.5)] { inc.insert_or_update(k, v)?; }
/// inc.retract(&10)?;
/// let batch = ZFloatTree::from_sorted([(20_i64, 2.5), (30_i64, -1e16)])?;
/// for p in [FloatFoldPolicy::CanonicalTree, FloatFoldPolicy::Compensated, FloatFoldPolicy::Exact] {
///     assert_eq!(inc.fold(p).to_bits(), batch.fold(p).to_bits());
/// }
/// # Ok::<(), zed_rt::ZSetError>(())
/// ```
pub struct ZFloatTree<K> {
    tree: PamTree<K, CanonF64, ExactF64Sum>,
    forest: CanonForest,
}

impl<K> Default for ZFloatTree<K> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<K> ZFloatTree<K> {
    /// Creates an empty keyed float accumulator with zero heap allocations.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self {
            tree: PamTree::new(),
            forest: CanonForest::new(),
        }
    }

    /// Returns the number of active keyed entries in `O(1)`.
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.forest.len()
    }

    /// Returns `true` iff no keys are currently active.
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.forest.len() == 0
    }

    /// Returns the exact canonical-tree IEEE-754 `f64` sum in `O(log n)` time
    /// and zero heap allocations (`-0.0` on empty).
    #[inline]
    #[must_use]
    pub fn canonical_sum(&self) -> f64 {
        self.canonical_reduce(F64ReduceOp::Add).unwrap_or(-0.0)
    }

    /// Returns the exact canonical-tree reduction for `op` (`Add`, `Mul`, `Min`, `Max`)
    /// in `O(log n)` time and zero heap allocations.
    #[inline]
    #[must_use]
    pub fn canonical_reduce(&self, op: F64ReduceOp) -> Option<f64> {
        match self.forest.query_summary() {
            Some(s) => Some(s.reduce_op(op)),
            None => op.empty_identity(),
        }
    }

    /// Returns the exact Neumaier compensated canonical-tree sum in `O(log n)`
    /// time and zero heap allocations (`-0.0` on empty).
    #[inline]
    #[must_use]
    pub fn compensated_sum(&self) -> f64 {
        match self.forest.query_summary() {
            Some(s) => s.finish_compensated(),
            None => -0.0,
        }
    }

    /// Returns the exact order-invariant 34-limb superaccumulator sum in `O(1)`
    /// time (`-0.0` on empty).
    #[inline]
    #[must_use]
    pub fn exact_sum(&self) -> f64 {
        self.tree.summary().to_f64()
    }

    /// Returns the raw exact 34-limb [`ExactF64Acc`] root summary in `O(1)` time.
    #[inline]
    #[must_use]
    pub fn exact_acc(&self) -> ExactF64Acc {
        self.tree.summary()
    }

    /// Evaluates the active reduction under `policy` (`CanonicalTree`, `Compensated`,
    /// or `Exact`), bit-identical to the corresponding batch `par_fold_f64_*` routine.
    #[inline]
    #[must_use]
    pub fn fold(&self, policy: FloatFoldPolicy) -> f64 {
        match policy {
            FloatFoldPolicy::CanonicalTree => self.canonical_sum(),
            FloatFoldPolicy::Compensated => self.compensated_sum(),
            FloatFoldPolicy::Exact => self.exact_sum(),
        }
    }

    /// Materializes the active `f64` values in canonical ascending key order.
    #[must_use]
    pub fn active_values(&self) -> Vec<f64> {
        self.tree.iter().map(|(_, v)| v.to_f64()).collect()
    }
}

impl<K: Clone + Ord> ZFloatTree<K> {
    /// Builds a [`ZFloatTree`] in `O(n)` time from strictly ascending `(key, f64)` pairs.
    pub fn from_sorted<I>(entries: I) -> Result<Self, ZSetError>
    where
        I: IntoIterator<Item = (K, f64)>,
        I::IntoIter: ExactSizeIterator,
    {
        Self::from_sorted_with_budget(entries, &mut None)
    }

    /// Budget-tracked [`Self::from_sorted`].
    pub fn from_sorted_budgeted<I>(entries: I, budget: &mut PamBudget) -> Result<Self, ZSetError>
    where
        I: IntoIterator<Item = (K, f64)>,
        I::IntoIter: ExactSizeIterator,
    {
        Self::from_sorted_with_budget(entries, &mut Some(budget))
    }

    fn from_sorted_with_budget<I>(
        entries: I,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, ZSetError>
    where
        I: IntoIterator<Item = (K, f64)>,
        I::IntoIter: ExactSizeIterator,
    {
        let canonical: Vec<(K, CanonF64)> = entries
            .into_iter()
            .map(|(k, v)| (k, CanonF64::new(v)))
            .collect();
        let tree = PamTree::from_sorted_budgeted(canonical.iter().cloned(), budget)?;
        let mut forest = CanonForest::new();
        for (_, v) in canonical {
            forest.push_tail(v);
        }
        Ok(Self { tree, forest })
    }

    /// Looks up the active canonical float value for `key` in `O(log n)` time.
    #[inline]
    #[must_use]
    pub fn get(&self, key: &K) -> Option<CanonF64> {
        self.tree.lookup(key).copied()
    }

    /// Inserts or replaces `key` with `val`, returning the previous value if any.
    ///
    /// Runs in `O(log n)` for in-place updates and tail appends (`rank == n`), and
    /// `O(log n + (n - r))` for rank-shifting inserts at rank `r < n` (preserving
    /// untouched power-of-two prefix trees strictly below `r` and rebuilding `[r..n)`).
    pub fn insert_or_update(&mut self, key: K, val: f64) -> Result<Option<CanonF64>, ZSetError> {
        self.insert_or_update_with_budget(key, val, &mut None)
    }

    /// Budget-tracked [`Self::insert_or_update`] with strong exception safety on OOM.
    pub fn insert_or_update_budgeted(
        &mut self,
        key: K,
        val: f64,
        budget: &mut PamBudget,
    ) -> Result<Option<CanonF64>, ZSetError> {
        self.insert_or_update_with_budget(key, val, &mut Some(budget))
    }

    fn insert_or_update_with_budget(
        &mut self,
        key: K,
        val: f64,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Option<CanonF64>, ZSetError> {
        let cv = CanonF64::new(val);
        let prev = self.tree.lookup(&key).copied();
        let rank = usize::try_from(self.tree.rank(&key)).unwrap_or(usize::MAX);
        let old_len = self.len();
        let next_tree = self
            .tree
            .share()?
            .insert_by_budgeted(&StdOrd, key, cv, budget)?;
        if prev.is_some() {
            self.tree = next_tree;
            self.forest.update_rank(rank, cv);
        } else if rank == old_len {
            self.tree = next_tree;
            self.forest.push_tail(cv);
        } else {
            let suffix = self.stage_suffix_values(&next_tree, rank, budget)?;
            self.tree = next_tree;
            self.commit_forest_rebuild(rank, suffix);
        }
        Ok(prev)
    }

    /// Retracts `key`, returning its removed value if present (strong exception safety).
    ///
    /// Runs in `O(log n)` for tail retractions (`rank == n - 1`) and `O(log n + (n - r))`
    /// for rank-shifting retractions at `r < n - 1`, preserving prefix trees below `r`.
    pub fn retract(&mut self, key: &K) -> Result<Option<CanonF64>, ZSetError> {
        if self.tree.lookup(key).is_none() {
            return Ok(None);
        }
        let rank = usize::try_from(self.tree.rank(key)).unwrap_or(usize::MAX);
        let (next_tree, removed) = self.tree.share()?.remove(key)?;
        if rank == usize::try_from(next_tree.len()).unwrap_or(usize::MAX) {
            self.tree = next_tree;
            self.forest.pop_tail();
        } else {
            let suffix = self.stage_suffix_values(&next_tree, rank, &mut None)?;
            self.tree = next_tree;
            self.commit_forest_rebuild(rank, suffix);
        }
        Ok(removed)
    }

    /// Applies a canonical Z-set delta `Δ` (`+1` insert, `-1` retract, or `(-1 old, +1 new)`
    /// in-place update per key) with strong exception safety on invalid deltas or OOM.
    pub fn apply_delta(&mut self, delta: &ZBatch<K, CanonF64>) -> Result<(), ZSetError> {
        self.apply_delta_with_budget(delta, &mut None)
    }

    /// Budget-tracked [`Self::apply_delta`] with strong exception safety on OOM.
    pub fn apply_delta_budgeted(
        &mut self,
        delta: &ZBatch<K, CanonF64>,
        budget: &mut PamBudget,
    ) -> Result<(), ZSetError> {
        self.apply_delta_with_budget(delta, &mut Some(budget))
    }

    fn apply_delta_with_budget(
        &mut self,
        delta: &ZBatch<K, CanonF64>,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<(), ZSetError> {
        if delta.is_empty() {
            return Ok(());
        }
        let ops = self.validate_delta_ops(delta)?;
        if self.can_apply_tail_fast_path(&ops) {
            self.apply_tail_fast_path(ops, budget)
        } else {
            self.apply_structural_ops(ops, budget)
        }
    }

    fn validate_delta_ops(
        &self,
        delta: &ZBatch<K, CanonF64>,
    ) -> Result<Vec<FloatOp<K>>, ZSetError> {
        let entries = delta.entries();
        let mut ops = Vec::new();
        let mut i = 0usize;
        while i < entries.len() {
            let end = advance_key_group(entries, i);
            ops.push(self.classify_key_group(&entries[i..end])?);
            i = end;
        }
        Ok(ops)
    }

    fn classify_key_group(&self, group: &[ZEntry<K, CanonF64>]) -> Result<FloatOp<K>, ZSetError> {
        let existing = self.tree.lookup(&group[0].key).copied();
        match group {
            [e] if e.weight == 1 => {
                if existing.is_none() {
                    Ok(FloatOp::Insert(e.key.clone(), e.val))
                } else {
                    Err(ZSetError::InvalidFloatDelta {
                        reason: "cannot insert key already present with weight +1",
                    })
                }
            }
            [e] if e.weight == -1 => {
                if existing == Some(e.val) {
                    Ok(FloatOp::Retract(e.key.clone()))
                } else {
                    Err(ZSetError::InvalidFloatDelta {
                        reason: "retraction must match active (key, value) pair",
                    })
                }
            }
            [e1, e2] => match (e1.weight, e2.weight) {
                (-1, 1) if existing == Some(e1.val) => Ok(FloatOp::Update(e1.key.clone(), e2.val)),
                (1, -1) if existing == Some(e2.val) => Ok(FloatOp::Update(e1.key.clone(), e1.val)),
                _ => Err(ZSetError::InvalidFloatDelta {
                    reason: "two-entry key delta must retract active value (-1) and insert new value (+1)",
                }),
            },
            _ => Err(ZSetError::InvalidFloatDelta {
                reason: "keyed float delta must use unit +/-1 weights per key",
            }),
        }
    }

    fn can_apply_tail_fast_path(&self, ops: &[FloatOp<K>]) -> bool {
        let mut first_retract: Option<&K> = None;
        let mut retract_count = 0usize;
        let mut first_insert: Option<&K> = None;
        for op in ops {
            match op {
                FloatOp::Retract(k) => {
                    if first_retract.is_none() {
                        first_retract = Some(k);
                    }
                    retract_count += 1;
                }
                FloatOp::Insert(k, _) if first_insert.is_none() => first_insert = Some(k),
                FloatOp::Insert(_, _) | FloatOp::Update(_, _) => {}
            }
        }
        let old_len = self.len();
        let retracts_at_tail = first_retract.is_none_or(|k| {
            usize::try_from(self.tree.rank(k))
                .unwrap_or(usize::MAX)
                .saturating_add(retract_count)
                == old_len
        });
        if !retracts_at_tail {
            return false;
        }
        let remaining_len = old_len - retract_count;
        first_insert.is_none_or(|k| {
            remaining_len == 0
                || self
                    .tree
                    .nth((remaining_len - 1) as u64)
                    .is_ok_and(|(max_k, _)| *k > *max_k)
        })
    }

    fn apply_tail_fast_path(
        &mut self,
        ops: Vec<FloatOp<K>>,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<(), ZSetError> {
        let mut next_tree = self.tree.share()?;
        let mut rank_updates = Vec::new();
        let mut retracts = Vec::new();
        let mut inserts = Vec::new();
        for op in ops {
            match op {
                FloatOp::Update(k, v) => {
                    let rank = usize::try_from(next_tree.rank(&k)).unwrap_or(usize::MAX);
                    next_tree = next_tree.insert_by_budgeted(&StdOrd, k, v, budget)?;
                    rank_updates.push((rank, v));
                }
                FloatOp::Retract(k) => retracts.push(k),
                FloatOp::Insert(k, v) => inserts.push((k, v)),
            }
        }
        let retract_count = retracts.len();
        for k in retracts.into_iter().rev() {
            let (t, _) = next_tree.remove_by_budgeted(&StdOrd, &k, budget)?;
            next_tree = t;
        }
        let mut tail_vals = Vec::with_capacity(inserts.len());
        for (k, v) in inserts {
            next_tree = next_tree.insert_by_budgeted(&StdOrd, k, v, budget)?;
            tail_vals.push(v);
        }
        self.tree = next_tree;
        for (rank, v) in rank_updates {
            self.forest.update_rank(rank, v);
        }
        for _ in 0..retract_count {
            self.forest.pop_tail();
        }
        for v in tail_vals {
            self.forest.push_tail(v);
        }
        Ok(())
    }

    fn apply_structural_ops(
        &mut self,
        ops: Vec<FloatOp<K>>,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<(), ZSetError> {
        let mut next_tree = self.tree.share()?;
        let mut min_rank = self.len();
        let mut seen_structural = false;
        let mut pre_updates = Vec::new();
        for op in ops {
            match op {
                FloatOp::Update(k, v) => {
                    if !seen_structural {
                        let rank = usize::try_from(next_tree.rank(&k)).unwrap_or(usize::MAX);
                        pre_updates.push((rank, v));
                    }
                    next_tree = next_tree.insert_by_budgeted(&StdOrd, k, v, budget)?;
                }
                FloatOp::Insert(k, v) => {
                    if !seen_structural {
                        min_rank = usize::try_from(next_tree.rank(&k)).unwrap_or(usize::MAX);
                        seen_structural = true;
                    }
                    next_tree = next_tree.insert_by_budgeted(&StdOrd, k, v, budget)?;
                }
                FloatOp::Retract(k) => {
                    if !seen_structural {
                        min_rank = usize::try_from(next_tree.rank(&k)).unwrap_or(usize::MAX);
                        seen_structural = true;
                    }
                    let (t, _) = next_tree.remove_by_budgeted(&StdOrd, &k, budget)?;
                    next_tree = t;
                }
            }
        }
        let suffix = self.stage_suffix_values(&next_tree, min_rank, budget)?;
        self.tree = next_tree;
        for (rank, v) in pre_updates {
            self.forest.update_rank(rank, v);
        }
        self.commit_forest_rebuild(min_rank, suffix);
        Ok(())
    }

    fn stage_suffix_values(
        &self,
        next_tree: &PamTree<K, CanonF64, ExactF64Sum>,
        min_rank: usize,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Vec<CanonF64>, ZSetError> {
        let kept = self.forest.kept_prefix_len(min_rank);
        if kept == 0 {
            return Ok(next_tree.iter().map(|(_, &v)| v).collect());
        }
        let total = usize::try_from(next_tree.len()).unwrap_or(usize::MAX);
        let (start_k, _) = next_tree.nth(kept as u64)?;
        let (end_k, _) = next_tree.nth((total - 1) as u64)?;
        let suffix = next_tree.range_by_budgeted(&StdOrd, start_k, end_k, budget)?;
        Ok(suffix.iter().map(|(_, &v)| v).collect())
    }

    fn commit_forest_rebuild(&mut self, min_rank: usize, suffix_vals: Vec<CanonF64>) {
        let _ = self.forest.truncate_before(min_rank);
        for v in suffix_vals {
            self.forest.push_tail(v);
        }
    }
}

//! Persistent indexed Z-set traces (`ZArrangement<K, V>`), single-arrangement
//! `diff_distinct`, and one-sided indexed stream joins (`design/03-05 §5.3`).
//!
//! Backed by `zed-rt`'s persistent `WB(3, 2)` [`PamTree`] keyed by `(K, V)` with
//! `SumI64` weight augmentation, providing:
//! - `O(1)` zero-copy persistent snapshot sharing ([`ZArrangement::share`]),
//! - `O(log n)` zero-allocation point lookup, key existence, and key-weight queries,
//! - `O(|Δ| log n)` checked trace integration and single-arrangement `diff_distinct`,
//! - `O(|Δ| log n + |out|)` one-sided indexed stream joins and semijoins.

#![forbid(unsafe_code)]

use crate::pam::{PamBudget, PamTree, StdOrd};
use crate::pam_monoid::SumI64;
use crate::zset::{ZBatch, ZEntry, ZSetError};

/// Strictly equal-output performance crossover between zero-allocation
/// `PamTree::nth` point reads and `PamTree::range` subtree extraction.
///
/// Mathematical equality proof: for any key `k` with `start = rank(Lo(k))` and
/// `end = rank(Hi(k))`, all stored entries in `[start, end)` have key `== k` in
/// strictly ascending order of `val`. Both `(start..end).map(|r| nth(r))` and
/// `range(Lo(k), Hi(k)).iter()` visit the exact same stored entries in the exact
/// same order, so outputs are bit-for-bit identical for every input.
const SMALL_MATCH_NTH_LIMIT: u64 = 4;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum TraceVal<V> {
    Lo,
    Val(V),
    Hi,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct TraceKey<K, V> {
    key: K,
    val: TraceVal<V>,
}

impl<K, V> TraceKey<K, V> {
    #[inline]
    const fn lo(key: K) -> Self {
        Self {
            key,
            val: TraceVal::Lo,
        }
    }

    #[inline]
    const fn entry(key: K, val: V) -> Self {
        Self {
            key,
            val: TraceVal::Val(val),
        }
    }

    #[inline]
    const fn hi(key: K) -> Self {
        Self {
            key,
            val: TraceVal::Hi,
        }
    }
}

/// Persistent indexed trace mapping `(K, V)` pairs to non-zero signed `i64`
/// multiplicities (`design/03-05 §5.3`).
pub struct ZArrangement<K, V> {
    tree: PamTree<TraceKey<K, V>, i64, SumI64>,
}

impl<K, V> Default for ZArrangement<K, V> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<K, V> ZArrangement<K, V> {
    /// Creates an empty persistent arrangement with zero heap allocations.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self {
            tree: PamTree::new(),
        }
    }

    /// Returns the number of distinct non-zero `(key, val)` entries in `O(1)`.
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        usize::try_from(self.tree.len()).unwrap_or(usize::MAX)
    }

    /// Returns `true` iff this arrangement contains zero entries.
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.tree.is_empty()
    }

    /// Returns the exact total signed weight across all entries in `O(1)` (`i128`).
    #[inline]
    #[must_use]
    pub fn total_weight(&self) -> i128 {
        self.tree.summary()
    }

    /// Creates an `O(1)` persistent snapshot sharing the underlying `PamTree` root
    /// with zero table copying.
    pub fn share(&self) -> Result<Self, ZSetError> {
        Ok(Self {
            tree: self.tree.share()?,
        })
    }
}

type PlannedUpdate<K, V> = (TraceKey<K, V>, i64, i64);

impl<K: Clone + Ord, V: Clone + Ord> ZArrangement<K, V> {
    /// Constructs a persistent arrangement directly from a canonical [`ZBatch`]
    /// in `O(n)` time via bottom-up `WB(3, 2)` tree construction.
    pub fn from_batch(batch: &ZBatch<K, V>) -> Result<Self, ZSetError> {
        let entries = batch
            .entries()
            .iter()
            .map(|e| (TraceKey::entry(e.key.clone(), e.val.clone()), e.weight));
        let tree = PamTree::from_sorted(entries)?;
        Ok(Self { tree })
    }

    /// Looks up the exact signed weight of `(key, val)` in `O(log n)` time
    /// (`0` if absent, zero heap allocations for `Copy` keys and values).
    #[inline]
    #[must_use]
    pub fn weight_of(&self, key: &K, val: &V) -> i64 {
        let tk = TraceKey::entry(key.clone(), val.clone());
        self.tree.lookup(&tk).copied().unwrap_or(0)
    }

    /// Returns `true` iff at least one non-zero entry with `key` exists in `O(log n)`
    /// time (zero heap allocations for `Copy` keys).
    #[inline]
    #[must_use]
    pub fn has_key(&self, key: &K) -> bool {
        let lo = TraceKey::lo(key.clone());
        let hi = TraceKey::hi(key.clone());
        self.tree.rank(&lo) < self.tree.rank(&hi)
    }

    /// Returns the exact sum of signed weights for all entries with `key` in
    /// `O(log n)` time and zero heap allocations for `Copy` keys.
    #[inline]
    #[must_use]
    pub fn key_weight_sum(&self, key: &K) -> i128 {
        let lo = TraceKey::lo(key.clone());
        let hi = TraceKey::hi(key.clone());
        self.tree.range_summary(&lo, &hi)
    }

    /// Integrates `delta` into `self` (`self <- self + delta`) in `O(|delta| log n)`
    /// time with checked `i64` arithmetic and strong exception safety on overflow or OOM.
    ///
    /// Entries whose integrated weight reaches `0` are deleted from the trace.
    pub fn integrate(&mut self, delta: &ZBatch<K, V>) -> Result<(), ZSetError> {
        let _ = self.apply_delta_internal(delta, false, &mut None)?;
        Ok(())
    }

    /// Budget-tracked [`Self::integrate`] with strong exception safety on OOM or overflow.
    pub fn integrate_budgeted(
        &mut self,
        delta: &ZBatch<K, V>,
        budget: &mut PamBudget,
    ) -> Result<(), ZSetError> {
        let _ = self.apply_delta_internal(delta, false, &mut Some(budget))?;
        Ok(())
    }

    /// Single-arrangement DBSP `diff_distinct` (`design/03-05 §5.3`).
    ///
    /// Integrates `delta` into `self` in `O(|delta| log |state|)` time and returns
    /// the exact output distinct delta `distinct(I(s))[t] - distinct(I(s))[t-1]`
    /// (`+1` on `<= 0 -> > 0`, `-1` on `> 0 -> <= 0`) without maintaining a second
    /// materialized distinct arrangement.
    pub fn diff_distinct(&mut self, delta: &ZBatch<K, V>) -> Result<ZBatch<K, V>, ZSetError> {
        self.apply_delta_internal(delta, true, &mut None)
    }

    /// Materializes this arrangement as a canonical [`ZBatch`] in `O(n)` time.
    #[must_use]
    pub fn to_batch(&self) -> ZBatch<K, V> {
        self.materialize_batch(false)
    }

    /// Materializes `distinct(self)` (`weight > 0 -> +1`) as a canonical [`ZBatch`]
    /// in `O(n)` time.
    #[must_use]
    pub fn to_distinct_batch(&self) -> ZBatch<K, V> {
        self.materialize_batch(true)
    }

    /// One-sided indexed join `left_delta ⋈ self`, emitting `(k, (v_left, v_self), w_l * w_s)`
    /// in `O(|left_delta| log |self| + |out|)` time with zero re-sorting.
    pub fn stream_join<V1: Clone + Ord>(
        &self,
        left_delta: &ZBatch<K, V1>,
    ) -> Result<ZBatch<K, (V1, V)>, ZSetError> {
        let entries = left_delta.entries();
        let mut out = Vec::new();
        let mut matches = Vec::new();
        let mut i = 0usize;
        while i < entries.len() {
            let end = advance_key_group(entries, i);
            self.collect_key_matches(&entries[i].key, &mut matches)?;
            if !matches.is_empty() {
                emit_left_delta_matches(&entries[i..end], &matches, &mut out)?;
            }
            i = end;
        }
        Ok(ZBatch::from_canonical_vec(out))
    }

    /// One-sided indexed join `self ⋈ right_delta`, emitting `(k, (v_self, v_right), w_s * w_r)`
    /// in `O(|right_delta| log |self| + |out|)` time with zero re-sorting.
    pub fn stream_join_right<V2: Clone + Ord>(
        &self,
        right_delta: &ZBatch<K, V2>,
    ) -> Result<ZBatch<K, (V, V2)>, ZSetError> {
        let entries = right_delta.entries();
        let mut out = Vec::new();
        let mut matches = Vec::new();
        let mut i = 0usize;
        while i < entries.len() {
            let end = advance_key_group(entries, i);
            self.collect_key_matches(&entries[i].key, &mut matches)?;
            if !matches.is_empty() {
                emit_right_delta_matches(&matches, &entries[i..end], &mut out)?;
            }
            i = end;
        }
        Ok(ZBatch::from_canonical_vec(out))
    }

    /// One-sided indexed semijoin retaining entries of `delta` whose key appears
    /// in `self`, in `O(|delta| log |self|)` time without allocating temporary subtrees.
    #[must_use]
    pub fn stream_semijoin<V1: Clone + Ord>(&self, delta: &ZBatch<K, V1>) -> ZBatch<K, V1> {
        let entries = delta.entries();
        let mut out = Vec::new();
        let mut i = 0usize;
        while i < entries.len() {
            let end = advance_key_group(entries, i);
            if self.has_key(&entries[i].key) {
                out.extend(entries[i..end].iter().cloned());
            }
            i = end;
        }
        ZBatch::from_canonical_vec(out)
    }

    pub(crate) fn collect_key_matches(
        &self,
        key: &K,
        buf: &mut Vec<(V, i64)>,
    ) -> Result<(), ZSetError> {
        buf.clear();
        let lo = TraceKey::lo(key.clone());
        let hi = TraceKey::hi(key.clone());
        let start = self.tree.rank(&lo);
        let end = self.tree.rank(&hi);
        if start == end {
            return Ok(());
        }
        let count = end - start;
        if count <= SMALL_MATCH_NTH_LIMIT {
            for r in start..end {
                let (tk, &w) = self.tree.nth(r)?;
                push_trace_match(tk, w, buf);
            }
        } else {
            let sub = self.tree.range(&lo, &hi)?;
            for (tk, &w) in sub.iter() {
                push_trace_match(tk, w, buf);
            }
        }
        Ok(())
    }

    fn apply_delta_internal(
        &mut self,
        delta: &ZBatch<K, V>,
        emit_distinct: bool,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<ZBatch<K, V>, ZSetError> {
        let planned = self.plan_delta_updates(delta)?;
        let mut next_tree = self.tree.share()?;
        let mut out = Vec::new();
        for (tk, old_w, new_w) in planned {
            if emit_distinct {
                let delta_distinct = i64::from(new_w > 0) - i64::from(old_w > 0);
                if delta_distinct != 0
                    && let TraceVal::Val(val) = &tk.val
                {
                    out.push(ZEntry {
                        key: tk.key.clone(),
                        val: val.clone(),
                        weight: delta_distinct,
                    });
                }
            }
            next_tree = if new_w == 0 {
                let (next, _) = next_tree.remove_by_budgeted(&StdOrd, &tk, budget)?;
                next
            } else {
                next_tree.insert_by_budgeted(&StdOrd, tk, new_w, budget)?
            };
        }
        self.tree = next_tree;
        Ok(ZBatch::from_canonical_vec(out))
    }

    fn plan_delta_updates(
        &self,
        delta: &ZBatch<K, V>,
    ) -> Result<Vec<PlannedUpdate<K, V>>, ZSetError> {
        let mut planned = Vec::with_capacity(delta.len());
        for entry in delta.entries() {
            let tk = TraceKey::entry(entry.key.clone(), entry.val.clone());
            let old_w = self.tree.lookup(&tk).copied().unwrap_or(0);
            let new_w = old_w
                .checked_add(entry.weight)
                .ok_or(ZSetError::WeightOverflow)?;
            planned.push((tk, old_w, new_w));
        }
        Ok(planned)
    }

    fn materialize_batch(&self, distinct_only: bool) -> ZBatch<K, V> {
        let mut out = Vec::new();
        for (tk, &weight) in self.tree.iter() {
            if distinct_only && weight <= 0 {
                continue;
            }
            if let TraceVal::Val(val) = &tk.val {
                out.push(ZEntry {
                    key: tk.key.clone(),
                    val: val.clone(),
                    weight: if distinct_only { 1 } else { weight },
                });
            }
        }
        ZBatch::from_canonical_vec(out)
    }
}

#[inline]
fn push_trace_match<K, V: Clone>(tk: &TraceKey<K, V>, weight: i64, buf: &mut Vec<(V, i64)>) {
    if let TraceVal::Val(v) = &tk.val {
        buf.push((v.clone(), weight));
    }
}

pub(crate) fn advance_key_group<K: Eq, V>(entries: &[ZEntry<K, V>], start: usize) -> usize {
    let key = &entries[start].key;
    let mut end = start + 1;
    while end < entries.len() && entries[end].key == *key {
        end += 1;
    }
    end
}

fn emit_left_delta_matches<K: Clone, V1: Clone, V: Clone>(
    left_group: &[ZEntry<K, V1>],
    right_matches: &[(V, i64)],
    out: &mut Vec<ZEntry<K, (V1, V)>>,
) -> Result<(), ZSetError> {
    out.reserve(left_group.len().saturating_mul(right_matches.len()));
    for ea in left_group {
        for (vb, wb) in right_matches {
            let weight = ea
                .weight
                .checked_mul(*wb)
                .ok_or(ZSetError::WeightOverflow)?;
            out.push(ZEntry {
                key: ea.key.clone(),
                val: (ea.val.clone(), vb.clone()),
                weight,
            });
        }
    }
    Ok(())
}

fn emit_right_delta_matches<K: Clone, V: Clone, V2: Clone>(
    left_matches: &[(V, i64)],
    right_group: &[ZEntry<K, V2>],
    out: &mut Vec<ZEntry<K, (V, V2)>>,
) -> Result<(), ZSetError> {
    out.reserve(left_matches.len().saturating_mul(right_group.len()));
    for (va, wa) in left_matches {
        for eb in right_group {
            let weight = wa.checked_mul(eb.weight).ok_or(ZSetError::WeightOverflow)?;
            out.push(ZEntry {
                key: eb.key.clone(),
                val: (va.clone(), eb.val.clone()),
                weight,
            });
        }
    }
    Ok(())
}

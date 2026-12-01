//! Stable-key `chunkBy` grouping contiguous equivalent-key runs iteratively in
//! `O(r log(n/r + 1)) <= O(n)` time with exact source-rank preservation and
//! Perceus `rc == 1` subtree reuse.

use crate::pam_monoid::{AugMonoid, SizeOnly};
use crate::pam_node::{OptNode, release_opt, retain_live_opt};
use crate::pam_types::PamBudget;
use crate::seq::Seq;
use crate::seq_order::{OrderTag, SeqError};
use crate::seq_slice::split_at_rank_owned_raw;

/// One contiguous equivalent-key run produced by [`Seq::chunk_by`] or
/// [`Seq::into_chunk_by`].
#[derive(Debug)]
pub struct SeqChunk<K, V, M: AugMonoid<(), V> = SizeOnly> {
    /// Representative key of this contiguous run (extracted from its first element).
    pub key: K,
    /// Exact 0-based starting rank of this run in the source sequence.
    pub start_rank: u64,
    /// Non-empty persistent subsequence of elements in this run (preserving source
    /// order and [`OrderTag`]).
    pub elements: Seq<V, M>,
}

impl<K, V, M: AugMonoid<(), V>> SeqChunk<K, V, M> {
    /// Returns the number of elements in this run (`>= 1`).
    #[inline]
    #[must_use]
    pub fn len(&self) -> u64 {
        self.elements.len()
    }

    /// Returns `true` iff this chunk contains zero elements (always `false` for
    /// chunks produced by `chunk_by`).
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.elements.is_empty()
    }

    /// Returns the exclusive end rank `start_rank + len` in the source sequence.
    #[inline]
    #[must_use]
    pub fn end_rank(&self) -> u64 {
        self.start_rank.saturating_add(self.elements.len())
    }

    /// Releases this chunk's underlying tree while accounting frees in `budget`.
    pub fn drop_budgeted(self, budget: &mut PamBudget) {
        self.elements.drop_budgeted(budget);
    }

    /// Creates an `O(1)` shared handle to this chunk (cloning `K` and sharing
    /// `elements` via RC increment).
    pub fn share(&self) -> Result<Self, SeqError>
    where
        K: Clone,
    {
        Ok(Self {
            key: self.key.clone(),
            start_rank: self.start_rank,
            elements: self.elements.share()?,
        })
    }
}

struct RunSpec<K> {
    key: K,
    start_rank: u64,
}

struct ChunkWorkItem<V, M: AugMonoid<(), V>> {
    node: OptNode<(), V, M>,
    run_lo: usize,
    run_hi: usize,
}

struct ChunkSplitGuard<'a, 'b, K, V, M: AugMonoid<(), V>> {
    pending: Vec<ChunkWorkItem<V, M>>,
    done: Vec<SeqChunk<K, V, M>>,
    budget: &'a mut Option<&'b mut PamBudget>,
}

impl<K, V, M: AugMonoid<(), V>> Drop for ChunkSplitGuard<'_, '_, K, V, M> {
    fn drop(&mut self) {
        for item in std::mem::take(&mut self.pending) {
            release_opt(item.node, self.budget);
        }
        for chunk in std::mem::take(&mut self.done) {
            let (root, _) = chunk.elements.into_raw();
            release_opt(root, self.budget);
        }
    }
}

type KeyFn<'a, V, K> = &'a mut dyn FnMut(&V) -> Result<K, SeqError>;
type EqFn<'a, K> = &'a mut dyn FnMut(&K, &K) -> Result<bool, SeqError>;

/// Scans `seq` in a single `O(n)` zero-node-allocation pass to identify exact
/// contiguous equivalent-key runs `(key, start_rank)`.
fn detect_runs<K, V, M>(
    seq: &Seq<V, M>,
    key_fn: KeyFn<'_, V, K>,
    eq_fn: EqFn<'_, K>,
) -> Result<Vec<RunSpec<K>>, SeqError>
where
    M: AugMonoid<(), V>,
{
    let mut runs: Vec<RunSpec<K>> = Vec::new();
    for (idx, val) in seq.iter().enumerate() {
        let key = key_fn(val)?;
        let same_run = match runs.last() {
            Some(prev) => eq_fn(&prev.key, &key)?,
            None => false,
        };
        if !same_run {
            runs.push(RunSpec {
                key,
                start_rank: idx as u64,
            });
        }
    }
    Ok(runs)
}

/// Executes balanced divide-and-conquer splitting across `runs` in strict
/// `O(r log(n/r + 1)) <= O(n)` time, using Perceus `rc == 1` reuse when
/// `owned` is `true` and structural sharing when `owned` is `false`.
fn split_runs_balanced<K, V, M>(
    root: OptNode<(), V, M>,
    order: OrderTag,
    runs: Vec<RunSpec<K>>,
    owned: bool,
    budget: &mut Option<&mut PamBudget>,
) -> Result<Vec<SeqChunk<K, V, M>>, SeqError>
where
    V: Clone,
    M: AugMonoid<(), V>,
{
    let run_count = runs.len();
    if run_count == 0 {
        if owned {
            release_opt(root, budget);
        }
        return Ok(Vec::new());
    }
    let slice_order = order.after_slice();
    let initial_node = if owned { root } else { retain_live_opt(root) };
    let starts: Vec<u64> = runs.iter().map(|r| r.start_rank).collect();
    let mut keys = runs.into_iter();
    let mut guard = ChunkSplitGuard {
        pending: Vec::with_capacity(64),
        done: Vec::with_capacity(run_count),
        budget,
    };
    guard.pending.push(ChunkWorkItem {
        node: initial_node,
        run_lo: 0,
        run_hi: run_count,
    });
    while let Some(item) = guard.pending.pop() {
        if item.run_hi - item.run_lo == 1 {
            if let Some(run) = keys.next() {
                guard.done.push(SeqChunk {
                    key: run.key,
                    start_rank: run.start_rank,
                    elements: Seq::from_raw(item.node, slice_order),
                });
            }
            continue;
        }
        let mid = item.run_lo + (item.run_hi - item.run_lo) / 2;
        let left_count = starts[mid] - starts[item.run_lo];
        let (left_node, right_node) = split_at_rank_owned_raw(item.node, left_count, guard.budget)?;
        // Push right first so LIFO pops left first, emitting chunks in exact
        // ascending `0..runs` order without sorting or reversing!
        guard.pending.push(ChunkWorkItem {
            node: right_node,
            run_lo: mid,
            run_hi: item.run_hi,
        });
        guard.pending.push(ChunkWorkItem {
            node: left_node,
            run_lo: item.run_lo,
            run_hi: mid,
        });
    }
    Ok(std::mem::take(&mut guard.done))
}

impl<V: Clone, M: AugMonoid<(), V>> Seq<V, M> {
    /// Groups contiguous equivalent-key runs in `O(r log(n/r + 1)) <= O(n)`
    /// time, keeping `self` intact via structural sharing.
    pub fn chunk_by<K, F>(&self, mut key_fn: F) -> Result<Vec<SeqChunk<K, V, M>>, SeqError>
    where
        K: Eq,
        F: FnMut(&V) -> K,
    {
        self.chunk_by_with_eq_budgeted(|v| Ok(key_fn(v)), |a, b| Ok(a == b), &mut None)
    }

    /// Budget-tracked [`Self::chunk_by`].
    pub fn chunk_by_budgeted<K, F>(
        &self,
        mut key_fn: F,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Vec<SeqChunk<K, V, M>>, SeqError>
    where
        K: Eq,
        F: FnMut(&V) -> K,
    {
        self.chunk_by_with_eq_budgeted(|v| Ok(key_fn(v)), |a, b| Ok(a == b), budget)
    }

    /// Groups contiguous equivalent-key runs using fallible key extraction and
    /// key equality (supporting [`RtHeap::cmp_words`](crate::RtHeap::cmp_words)).
    pub fn chunk_by_with_eq_budgeted<K, KF, EF>(
        &self,
        mut key_fn: KF,
        mut eq_fn: EF,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Vec<SeqChunk<K, V, M>>, SeqError>
    where
        KF: FnMut(&V) -> Result<K, SeqError>,
        EF: FnMut(&K, &K) -> Result<bool, SeqError>,
    {
        self.chunk_by_with_eq_dyn(&mut key_fn, &mut eq_fn, budget)
    }

    fn chunk_by_with_eq_dyn<K>(
        &self,
        key_fn: KeyFn<'_, V, K>,
        eq_fn: EqFn<'_, K>,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Vec<SeqChunk<K, V, M>>, SeqError> {
        let runs = detect_runs(self, key_fn, eq_fn)?;
        split_runs_balanced(self.tree.root, self.order, runs, false, budget)
    }

    /// Consuming `chunk_by` in `O(r log(n/r + 1)) <= O(n)` time with Perceus
    /// `rc == 1` subtree reuse (`0` node allocations on 0 or 1 run; zero
    /// `V::clone()` on unique trees).
    pub fn into_chunk_by<K, F>(self, mut key_fn: F) -> Result<Vec<SeqChunk<K, V, M>>, SeqError>
    where
        K: Eq,
        F: FnMut(&V) -> K,
    {
        self.into_chunk_by_with_eq_budgeted(|v| Ok(key_fn(v)), |a, b| Ok(a == b), &mut None)
    }

    /// Budget-tracked [`Self::into_chunk_by`].
    pub fn into_chunk_by_budgeted<K, F>(
        self,
        mut key_fn: F,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Vec<SeqChunk<K, V, M>>, SeqError>
    where
        K: Eq,
        F: FnMut(&V) -> K,
    {
        self.into_chunk_by_with_eq_budgeted(|v| Ok(key_fn(v)), |a, b| Ok(a == b), budget)
    }

    /// Consuming fallible-key `chunk_by` with Perceus `rc == 1` subtree reuse.
    pub fn into_chunk_by_with_eq_budgeted<K, KF, EF>(
        self,
        mut key_fn: KF,
        mut eq_fn: EF,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Vec<SeqChunk<K, V, M>>, SeqError>
    where
        KF: FnMut(&V) -> Result<K, SeqError>,
        EF: FnMut(&K, &K) -> Result<bool, SeqError>,
    {
        self.into_chunk_by_with_eq_dyn(&mut key_fn, &mut eq_fn, budget)
    }

    fn into_chunk_by_with_eq_dyn<K>(
        self,
        key_fn: KeyFn<'_, V, K>,
        eq_fn: EqFn<'_, K>,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Vec<SeqChunk<K, V, M>>, SeqError> {
        let runs = match detect_runs(&self, key_fn, eq_fn) {
            Ok(runs) => runs,
            Err(err) => {
                let (root, _) = self.into_raw();
                release_opt(root, budget);
                return Err(err);
            }
        };
        let (root, order) = self.into_raw();
        split_runs_balanced(root, order, runs, true, budget)
    }

    /// Groups contiguous runs via [`Self::chunk_by`] and wraps the outer run
    /// sequence in a persistent [`Seq`] (tagged [`OrderTag::Unordered`]).
    pub fn chunk_by_as_seq<K, F>(&self, key_fn: F) -> Result<Seq<SeqChunk<K, V, M>>, SeqError>
    where
        K: Eq,
        F: FnMut(&V) -> K,
    {
        self.chunk_by(key_fn).and_then(Seq::from_vec)
    }
}

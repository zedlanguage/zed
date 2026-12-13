//! Mutable-edge, payload-preserving reachability relation and transactional
//! runner for simultaneous seed + edge deltas in `nested_fix` (`ZedPL/zedc#8`).
//!
//! Reachability carries an arbitrary payload `V` along every edge
//! (`(u, p) --(u, v)--> (v, p)`), so callers can thread data-carried witness
//! identities such as `(head, witness_key)` through cyclic recursive rules and
//! retain finite, deduplicated derivation witnesses alongside answers.
//!
//! [`EdgeDeltaRelation`] implements the exact 2D bilinear product rule
//! `Δ(X ⋈ E) = ΔX ⋈ E_{t-1} + X_t ⋈ ΔE` for [`NestedFixRunner`]; [`MutableReach`]
//! pairs it with a persistent edge arrangement and splits every wave into a
//! fallible `prepare` and an infallible `O(1)` `commit`, so edges and traces roll
//! back together on fuel exhaustion, overflow, or caller abort.

#![forbid(unsafe_code)]

use std::marker::PhantomData;

use crate::dbsp::DbspError;
use crate::dbsp_fix::{FixConfig, FixOutcome, FixRelation};
use crate::dbsp_fix_runner::{FixPrepared, NestedFixRunner};
use crate::dbsp_wave::WaveStamp;
use crate::zset::{ZArrangement, ZBatch, ZEntry};
use crate::zset_trace::advance_key_group;

/// One-hop payload propagation `π(delta ⋈ E)`: `(u, p, w) × (u, v, w_e) ↦ (v, p, w · w_e)`.
///
/// Runs in `O(|delta| log |E| + |out| log |out|)` with checked `i64` weights.
pub fn propagate_payloads<K: Clone + Ord, V: Clone + Ord>(
    edges: &ZArrangement<K, K>,
    delta: &ZBatch<K, V>,
) -> Result<ZBatch<K, V>, DbspError> {
    if delta.is_empty() || edges.is_empty() {
        return Ok(ZBatch::empty());
    }
    let joined = edges.stream_join(delta)?;
    let out = joined.into_entries().into_iter().map(|e| {
        let (payload, dst) = e.val;
        ZEntry::new(dst, payload, e.weight)
    });
    Ok(ZBatch::from_unsorted(out)?)
}

/// Bilinear cross term `π(distinct(trace) ⋈ ΔE)`: every `(u, v, w_e) ∈ ΔE` maps each
/// live payload `(u, p)` (weight `> 0`) of `trace` to `(v, p, w_e)`.
///
/// Runs in `O(|ΔE| log |trace| + |out| log |out|)`.
pub fn cross_edge_delta<K: Clone + Ord, V: Clone + Ord>(
    trace: &ZArrangement<K, V>,
    edge_delta: &ZBatch<K, K>,
) -> Result<ZBatch<K, V>, DbspError> {
    let entries = edge_delta.entries();
    let mut matches = Vec::new();
    let mut out = Vec::new();
    let mut i = 0usize;
    while i < entries.len() {
        let end = advance_key_group(entries, i);
        trace.collect_key_matches(&entries[i].key, &mut matches)?;
        for (payload, weight) in &matches {
            if *weight <= 0 {
                continue;
            }
            for edge in &entries[i..end] {
                out.push(ZEntry::new(edge.val.clone(), payload.clone(), edge.weight));
            }
        }
        i = end;
    }
    Ok(ZBatch::from_unsorted(out)?)
}

/// Fact-map change decomposition `e₁*A₁ − e₀*A₀ = e₁*(A₁ − A₀) + (e₁* − e₀*)A₀`
/// for a key-relabelling fact map `e: K -> K2` (`(k, v) ↦ (k2, v)`).
///
/// Callers that retain `A₀` (`a0`) and the new map `e₁` (`e1`) obtain the exact
/// rebase delta from `ΔA` and `Δe` in `O((|ΔA| + |Δe|) log n + |out| log |out|)`
/// without discarding unrelated indexes.
pub fn fact_map_change_delta<K, K2, V>(
    a0: &ZArrangement<K, V>,
    delta_a: &ZBatch<K, V>,
    e1: &ZArrangement<K, K2>,
    delta_e: &ZBatch<K, K2>,
) -> Result<ZBatch<K2, V>, DbspError>
where
    K: Clone + Ord,
    K2: Clone + Ord,
    V: Clone + Ord,
{
    let moved = e1.stream_join(delta_a)?;
    let rebased = a0.stream_join_right(delta_e)?;
    let out = moved
        .into_entries()
        .into_iter()
        .chain(rebased.into_entries())
        .map(|e| {
            let (val, key2) = e.val;
            ZEntry::new(key2, val, e.weight)
        });
    Ok(ZBatch::from_unsorted(out)?)
}

/// [`FixRelation`] over a mutable edge arrangement `E_{t-1}` plus wave delta `ΔE`.
pub struct EdgeDeltaRelation<'a, K, V> {
    edges_old: &'a ZArrangement<K, K>,
    edge_delta: &'a ZBatch<K, K>,
    payload: PhantomData<fn() -> V>,
}

impl<'a, K, V> EdgeDeltaRelation<'a, K, V> {
    /// Binds the pre-wave edges `edges_old` and this wave's signed `edge_delta`.
    #[inline]
    #[must_use]
    pub const fn new(edges_old: &'a ZArrangement<K, K>, edge_delta: &'a ZBatch<K, K>) -> Self {
        Self {
            edges_old,
            edge_delta,
            payload: PhantomData,
        }
    }
}

impl<K: Clone + Ord, V: Clone + Ord> FixRelation<K, V> for EdgeDeltaRelation<'_, K, V> {
    fn relation_changed(&self) -> bool {
        !self.edge_delta.is_empty()
    }

    fn step_old(
        &mut self,
        _stamp: &WaveStamp,
        _trace: &ZArrangement<K, V>,
        delta: &ZBatch<K, V>,
    ) -> Result<ZBatch<K, V>, DbspError> {
        propagate_payloads(self.edges_old, delta)
    }

    fn step_cross(
        &mut self,
        _stamp: &WaveStamp,
        trace_new: &ZArrangement<K, V>,
    ) -> Result<ZBatch<K, V>, DbspError> {
        cross_edge_delta(trace_new, self.edge_delta)
    }
}

/// Staged edge arrangement for a [`ReachPrepared`] wave.
enum StagedEdges<K> {
    /// `ΔE == 0`: committed edges stay untouched.
    Unchanged,
    /// `ΔE != 0`: committed edges are replaced by this staged root.
    Replaced(ZArrangement<K, K>),
}

/// Fully evaluated, uncommitted [`MutableReach`] wave (drop = rollback).
pub struct ReachPrepared<K, V> {
    edges: StagedEdges<K>,
    fix: FixPrepared<K, V>,
}

impl<K, V> ReachPrepared<K, V> {
    /// Borrows the staged wave outcome.
    #[inline]
    #[must_use]
    pub const fn outcome(&self) -> &FixOutcome<K, V> {
        self.fix.outcome()
    }
}

/// Transactional mutable-edge reachability runner (`seeds ⊎ edges -> reachable`).
pub struct MutableReach<K, V> {
    edges: ZArrangement<K, K>,
    runner: NestedFixRunner<K, V>,
}

impl<K, V> MutableReach<K, V> {
    /// Borrows the committed edge arrangement `E_t`.
    #[inline]
    #[must_use]
    pub const fn edges(&self) -> &ZArrangement<K, K> {
        &self.edges
    }

    /// Borrows the underlying witnessed [`NestedFixRunner`].
    #[inline]
    #[must_use]
    pub const fn runner(&self) -> &NestedFixRunner<K, V> {
        &self.runner
    }

    /// Installs a prepared wave (edges and traces together) in `O(1)`, infallibly.
    pub fn commit(&mut self, prepared: ReachPrepared<K, V>) -> FixOutcome<K, V> {
        let ReachPrepared { edges, fix } = prepared;
        if let StagedEdges::Replaced(next) = edges {
            self.edges = next;
        }
        self.runner.commit_prepared(fix)
    }
}

impl<K: Clone + Ord, V: Clone + Ord> MutableReach<K, V> {
    /// Creates a runner over initial `edges` with a validated static witness `config`.
    pub fn new(edges: &ZBatch<K, K>, config: FixConfig) -> Result<Self, DbspError> {
        Ok(Self {
            edges: ZArrangement::from_batch(edges)?,
            runner: NestedFixRunner::new_verified(config)?,
        })
    }

    /// Evaluates one wave applying `seed_delta` and `edge_delta` simultaneously,
    /// without mutating committed state.
    pub fn prepare(
        &self,
        outer_stamp: WaveStamp,
        seed_delta: &ZBatch<K, V>,
        edge_delta: &ZBatch<K, K>,
    ) -> Result<ReachPrepared<K, V>, DbspError> {
        let mut relation = EdgeDeltaRelation::new(&self.edges, edge_delta);
        let fix = self
            .runner
            .prepare_wave(outer_stamp, seed_delta, &mut relation)?;
        let edges = if edge_delta.is_empty() {
            StagedEdges::Unchanged
        } else {
            let mut next = self.edges.share()?;
            next.integrate(edge_delta)?;
            StagedEdges::Replaced(next)
        };
        Ok(ReachPrepared { edges, fix })
    }

    /// Prepares and commits one simultaneous `ΔS + ΔE` wave (strong exception safety).
    pub fn step(
        &mut self,
        outer_stamp: WaveStamp,
        seed_delta: &ZBatch<K, V>,
        edge_delta: &ZBatch<K, K>,
    ) -> Result<FixOutcome<K, V>, DbspError> {
        let prepared = self.prepare(outer_stamp, seed_delta, edge_delta)?;
        Ok(self.commit(prepared))
    }

    /// Materializes the current reachable distinct set `(node, payload)`.
    #[must_use]
    pub fn distinct_snapshot(&self) -> ZBatch<K, V> {
        self.runner.distinct_snapshot()
    }
}

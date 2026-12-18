//! Bounded DBSP `z^{-k}` delay rings, wave differentiation (`D`), persistent
//! integration (`I`), and incremental circuit pipelines (`design/03-05 §5.3`).
//!
//! Every operator enforces bounded retention (`ZDelay` holds strictly `k` slots
//! with zero-allocation steady-state slot swaps) and strong exception safety on
//! `ZSetError::WeightOverflow` and `PamError::OutOfMemory`.

#![forbid(unsafe_code)]

use crate::dbsp::DbspError;
use crate::pam::PamBudget;
use crate::zset::{AltNeu, AltNeuInput, ZArrangement, ZBatch, altneu_join_k_delta};

/// Maximum supported bounded lookback depth for `z^{-k}` DBSP delay and wave-window rings.
pub const MAX_DELAY_DEPTH: usize = 65_536;

/// Bounded `z^{-k}` DBSP delay operator (`1 <= k <= MAX_DELAY_DEPTH`) backed by a fixed-size ring
/// of `k` [`ZBatch`] slots (`design/03-05 §5.3`).
///
/// Outputs `ZBatch::empty()` for the first `k` waves (`t < k`) and `s[t - k]`
/// thereafter, immediately releasing expired batches as each slot wraps around
/// with **zero heap allocation** on the ring swap itself.
#[derive(Clone, Debug)]
pub struct ZDelay<K, V> {
    ring: Vec<ZBatch<K, V>>,
    cursor: usize,
    step_count: u64,
}

impl<K, V> ZDelay<K, V> {
    /// Creates a bounded `z^{-depth}` delay ring (`1 <= depth <= MAX_DELAY_DEPTH`).
    pub fn new(depth: usize) -> Result<Self, DbspError> {
        if depth == 0 || depth > MAX_DELAY_DEPTH {
            return Err(DbspError::InvalidDelayDepth { depth });
        }
        let mut ring = Vec::new();
        ring.try_reserve_exact(depth)
            .map_err(|_| DbspError::InvalidDelayDepth { depth })?;
        ring.resize_with(depth, ZBatch::empty);
        Ok(Self {
            ring,
            cursor: 0,
            step_count: 0,
        })
    }

    /// Returns the configured fixed lookback depth `k`.
    #[inline]
    #[must_use]
    pub fn depth(&self) -> usize {
        self.ring.len()
    }

    /// Returns the number of total waves stepped through this delay ring.
    #[inline]
    #[must_use]
    pub const fn step_count(&self) -> u64 {
        self.step_count
    }

    /// Borrows the slot that will be emitted on the next [`Self::step`] (`s[t - k]`).
    #[inline]
    #[must_use]
    pub fn peek_oldest(&self) -> &ZBatch<K, V> {
        &self.ring[self.cursor]
    }

    /// Advances the delay ring by one wave in `O(1)` time and **zero heap allocations**,
    /// inserting `input` and returning the expired `s[t - k]` batch (`empty()` for `t < k`).
    #[inline]
    pub fn step(&mut self, input: ZBatch<K, V>) -> ZBatch<K, V> {
        let out = std::mem::replace(&mut self.ring[self.cursor], input);
        let next = self.cursor + 1;
        self.cursor = if next == self.ring.len() { 0 } else { next };
        self.step_count += 1;
        out
    }
}

impl<K: Clone, V: Clone> ZDelay<K, V> {
    /// Materializes the retained ring slots oldest-first (`s[t - k], ..., s[t - 1]`).
    #[must_use]
    pub fn slots_oldest_first(&self) -> Vec<ZBatch<K, V>> {
        let (newer, older) = self.ring.split_at(self.cursor);
        older.iter().chain(newer).cloned().collect()
    }
}

/// DBSP stream differentiator `D(s)[t] = s[t] - z^{-1}(s)[t]` (`design/03-05 §5.3`).
///
/// Retains only the single previous-wave snapshot (`z^{-1}`) and preserves strong
/// exception safety if `current - prev` overflows `i64`.
#[derive(Clone, Debug)]
pub struct ZDifferentiator<K, V> {
    prev: ZDelay<K, V>,
}

impl<K, V> Default for ZDifferentiator<K, V> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<K, V> ZDifferentiator<K, V> {
    /// Creates a differentiator initialized to `z^{-1} = 0`.
    #[inline]
    #[must_use]
    pub fn new() -> Self {
        Self {
            prev: ZDelay {
                ring: vec![ZBatch::empty()],
                cursor: 0,
                step_count: 0,
            },
        }
    }

    /// Borrows the most recently committed wave snapshot (`z^{-1}`).
    #[inline]
    #[must_use]
    pub fn previous(&self) -> &ZBatch<K, V> {
        self.prev.peek_oldest()
    }
}

impl<K: Clone + Ord, V: Clone + Ord> ZDifferentiator<K, V> {
    /// Computes `D(s)[t] = current - prev` with checked `i64` arithmetic; on error,
    /// `prev` remains unmodified.
    pub fn step(&mut self, current: ZBatch<K, V>) -> Result<ZBatch<K, V>, DbspError> {
        if current.is_empty() && self.prev.peek_oldest().is_empty() {
            let _ = self.prev.step(current);
            return Ok(ZBatch::empty());
        }
        let delta = current.sub(self.prev.peek_oldest())?;
        let _ = self.prev.step(current);
        Ok(delta)
    }
}

/// DBSP stream integrator `I(Δ)[t] = Σ_{i <= t} Δ[i]` backed by a persistent
/// [`ZArrangement`] with strong exception safety on overflow or OOM.
pub struct ZIntegrator<K, V> {
    state: ZArrangement<K, V>,
}

impl<K, V> Default for ZIntegrator<K, V> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<K, V> ZIntegrator<K, V> {
    /// Creates an empty integrator (`I = 0`) with zero heap allocations.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self {
            state: ZArrangement::new(),
        }
    }

    /// Borrows the persistent integrated [`ZArrangement`].
    #[inline]
    #[must_use]
    pub const fn state(&self) -> &ZArrangement<K, V> {
        &self.state
    }

    /// Returns an `O(1)` persistent snapshot sharing the current integrated root.
    pub fn snapshot(&self) -> Result<ZArrangement<K, V>, DbspError> {
        Ok(self.state.share()?)
    }
}

impl<K: Clone + Ord, V: Clone + Ord> ZIntegrator<K, V> {
    /// Integrates `delta` into `self` with strong exception safety on overflow or OOM.
    pub fn step(&mut self, delta: &ZBatch<K, V>) -> Result<(), DbspError> {
        if delta.is_empty() {
            return Ok(());
        }
        self.state.integrate(delta)?;
        Ok(())
    }

    /// Budget-tracked [`Self::step`] with strong exception safety on OOM or overflow.
    pub fn step_budgeted(
        &mut self,
        delta: &ZBatch<K, V>,
        budget: &mut PamBudget,
    ) -> Result<(), DbspError> {
        if delta.is_empty() {
            return Ok(());
        }
        self.state.integrate_budgeted(delta, budget)?;
        Ok(())
    }

    /// Materializes the current integrated Z-set as a canonical [`ZBatch`].
    #[must_use]
    pub fn to_batch(&self) -> ZBatch<K, V> {
        self.state.to_batch()
    }
}

/// End-to-end incremental distinct circuit `I(diff_distinct(D(s)))` verifying
/// single-arrangement non-linear distinct equivalence against `distinct(s[t])`.
pub struct DbspDistinctPipeline<K, V> {
    diff: ZDifferentiator<K, V>,
    distinct_trace: ZArrangement<K, V>,
    output: ZIntegrator<K, V>,
}

impl<K, V> Default for DbspDistinctPipeline<K, V> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<K, V> DbspDistinctPipeline<K, V> {
    /// Creates a fresh `D -> diff_distinct -> I` pipeline.
    #[inline]
    #[must_use]
    pub fn new() -> Self {
        Self {
            diff: ZDifferentiator::new(),
            distinct_trace: ZArrangement::new(),
            output: ZIntegrator::new(),
        }
    }

    /// Borrows the integrated distinct output arrangement.
    #[inline]
    #[must_use]
    pub const fn output_state(&self) -> &ZArrangement<K, V> {
        self.output.state()
    }
}

impl<K: Clone + Ord, V: Clone + Ord> DbspDistinctPipeline<K, V> {
    /// Steps a raw wave snapshot `s[t]` through `D -> diff_distinct -> I`, returning
    /// the output distinct delta with full strong exception safety.
    pub fn step_snapshot(&mut self, snapshot: ZBatch<K, V>) -> Result<ZBatch<K, V>, DbspError> {
        let input_delta = snapshot.sub(self.diff.previous())?;
        let out_delta = self.step_delta(&input_delta)?;
        let _ = self.diff.prev.step(snapshot);
        Ok(out_delta)
    }

    /// Steps a pre-differentiated delta `Δ[t]` through `diff_distinct -> I`,
    /// returning the output distinct delta with strong exception safety.
    pub fn step_delta(&mut self, delta: &ZBatch<K, V>) -> Result<ZBatch<K, V>, DbspError> {
        if delta.is_empty() {
            return Ok(ZBatch::empty());
        }
        let mut next_trace = self.distinct_trace.share()?;
        let out_delta = next_trace.diff_distinct(delta)?;
        self.output.step(&out_delta)?;
        self.distinct_trace = next_trace;
        Ok(out_delta)
    }
}

/// Transactional linear `k`-way incremental equijoin circuit backed by `k`
/// [`AltNeu`] dual-version arrangements (`k` linear terms, never `2^k - 1`).
pub struct DbspKWayJoinCircuit<K, V> {
    rels: Vec<AltNeu<K, V>>,
    output: ZIntegrator<K, Vec<V>>,
}

impl<K, V> DbspKWayJoinCircuit<K, V> {
    /// Creates a `k`-way incremental join circuit (`k >= 1`).
    pub fn new(arity: usize) -> Result<Self, DbspError> {
        if arity == 0 {
            return Err(DbspError::InvalidWaveOrder {
                reason: "k-way join circuit requires arity >= 1",
            });
        }
        Ok(Self {
            rels: (0..arity).map(|_| AltNeu::new()).collect(),
            output: ZIntegrator::new(),
        })
    }

    /// Returns the number of joined input relations `k`.
    #[inline]
    #[must_use]
    pub fn arity(&self) -> usize {
        self.rels.len()
    }

    /// Borrows the integrated `k`-way join output arrangement.
    #[inline]
    #[must_use]
    pub const fn output_state(&self) -> &ZArrangement<K, Vec<V>> {
        self.output.state()
    }

    fn rollback_prefix(&mut self, count: usize) {
        for rel in self.rels.iter_mut().take(count) {
            let _ = rel.rollback();
        }
    }
}

impl<K: Clone + Ord, V: Clone + Ord> DbspKWayJoinCircuit<K, V> {
    /// Atomically stages `deltas[0..k]`, evaluates the linear `k`-term `AltNeu`
    /// join delta, integrates into `output`, and commits all `k` relations in `O(1)`.
    ///
    /// On any error (arity mismatch, overflow, or OOM), all `k` relations and
    /// `output` roll back to their exact pre-wave snapshots.
    pub fn step_deltas(&mut self, deltas: &[ZBatch<K, V>]) -> Result<ZBatch<K, Vec<V>>, DbspError> {
        if deltas.len() != self.rels.len() {
            return Err(DbspError::InvalidWaveOrder {
                reason: "k-way join delta slice length does not match circuit arity",
            });
        }
        if deltas.iter().all(ZBatch::is_empty) {
            return Ok(ZBatch::empty());
        }
        for (i, delta) in deltas.iter().enumerate() {
            if let Err(err) = self.rels[i].stage_delta(delta) {
                self.rollback_prefix(i);
                return Err(err.into());
            }
        }
        let pairs: Vec<AltNeuInput<'_, K, V>> = self.rels.iter().zip(deltas.iter()).collect();
        let delta_out = match altneu_join_k_delta(&pairs) {
            Ok(out) => out,
            Err(err) => {
                self.rollback_prefix(self.rels.len());
                return Err(err.into());
            }
        };
        if let Err(err) = self.output.step(&delta_out) {
            self.rollback_prefix(self.rels.len());
            return Err(err);
        }
        for rel in &mut self.rels {
            rel.commit()?;
        }
        Ok(delta_out)
    }
}

#[cfg(test)]
mod unit_tests {
    use super::*;
    use crate::zset::ZEntry;

    #[test]
    fn delay_diff_integ_distinct_kway_fastpath_and_edges() {
        assert!(ZDelay::<i64, i64>::new(0).is_err());
        let mut del = ZDelay::<i64, i64>::new(2).unwrap();
        let b1 = ZBatch::from_unsorted([ZEntry::new(1, 2, 1)]).unwrap();
        assert_eq!(del.depth(), 2);
        assert_eq!(del.step_count(), 0);
        assert!(del.step(b1.clone()).is_empty());
        assert_eq!(del.slots_oldest_first().len(), 2);
        assert_eq!(del.step_count(), 1);
        let mut diff = ZDifferentiator::<i64, i64>::default();
        assert!(diff.step(ZBatch::empty()).unwrap().is_empty());
        let max_b = ZBatch::from_unsorted([ZEntry::new(1, 2, i64::MAX)]).unwrap();
        let neg_b = ZBatch::from_unsorted([ZEntry::new(1, 2, -1)]).unwrap();
        assert!(!diff.step(neg_b).unwrap().is_empty());
        assert!(diff.step(max_b).is_err());
        let mut integ = ZIntegrator::<i64, i64>::default();
        integ.step(&ZBatch::empty()).unwrap();
        let mut budget = PamBudget::new();
        integ.step_budgeted(&ZBatch::empty(), &mut budget).unwrap();
        integ.step_budgeted(&b1, &mut budget).unwrap();
        assert_eq!(integ.snapshot().unwrap().to_batch(), integ.to_batch());
        let mut dist = DbspDistinctPipeline::<i64, i64>::default();
        assert!(dist.step_delta(&ZBatch::empty()).unwrap().is_empty());
        assert!(!dist.step_delta(&b1).unwrap().is_empty());
        assert!(!dist.output_state().to_batch().is_empty());
        assert!(DbspKWayJoinCircuit::<i64, i64>::new(0).is_err());
        let mut kway = DbspKWayJoinCircuit::<i64, i64>::new(2).unwrap();
        assert_eq!(kway.arity(), 2);
        assert!(kway.output_state().to_batch().is_empty());
        assert!(kway.step_deltas(&[ZBatch::empty()]).is_err());
        assert!(
            kway.step_deltas(&[ZBatch::empty(), ZBatch::empty()])
                .unwrap()
                .is_empty()
        );
    }
}

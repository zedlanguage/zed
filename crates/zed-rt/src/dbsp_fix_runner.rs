//! 2D DBSP nested-stream incremental `fix` runner over `Stream(Stream(ZBatch))`
//! with hierarchical child [`WaveStamp`] scopes (`design/03-05 §5.3` Mechanism 6,
//! `ZedPL/zedc#8`).
//!
//! Retains per-inner-iteration persistent derivation traces `T[c] = P_t[c]` as
//! structurally shared [`ZArrangement`] snapshots, where the batch reference is
//!
//! ```text
//! P_t[c] = S_t + π(X_t[c - 1] ⋈ E_t),   X_t[c] = distinct(P_t[c]),   X_t[-1] = 0.
//! ```
//!
//! Each outer wave applies simultaneous seed deltas `ΔS` and relation deltas `ΔE`
//! by differentiating `P` exactly with the 2D bilinear product rule:
//!
//! ```text
//! D_c = Δ_t P[c] = A_c + B_c
//! A_0 = ΔS,   A_{c+1} = A_c + π((Δ_t X[c] - Δ_t X[c - 1]) ⋈ E_{t-1})   (semi-naive)
//! B_c = π(X_t[c - 1] ⋈ ΔE)                                           (cross term)
//! ```
//!
//! The wave stops at the first `c >= depth_{t-1} - 1` with `D_{c+1} == D_c`, which
//! (given the same invariant for the previous wave) proves `P_t[c + 1] == P_t[c]`,
//! so `X_t[c]` is the exact least fixpoint and integrating every emitted delta
//! equals batch recomputation bit-for-bit (see `verify/lean/ZedVerify.lean`,
//! `DbspBilinear`). All fallible work happens in [`NestedFixRunner::prepare_wave`];
//! [`NestedFixRunner::commit_prepared`] only moves staged roots (`O(1)`, infallible).

#![forbid(unsafe_code)]

use std::cmp::Ordering;

use crate::dbsp::DbspError;
use crate::dbsp_fix::{FixConfig, FixOutcome, FixRelation, FixTerminationWitness};
use crate::dbsp_wave::WaveStamp;
use crate::zset::{ZArrangement, ZBatch};

/// 2D DBSP nested-stream incremental fixed-point runner (`design/03-05 §5.3` Mechanism 6).
///
/// Maintains per-inner-iteration persistent derivation arrangements `traces[c] = P_t[c]`
/// so incremental outer retractions remain exact (`I(Q^Δ(D(s))) == Q(s)`) even across
/// self-supporting cycles and mutable transition relations.
pub struct NestedFixRunner<K, V> {
    config: FixConfig,
    traces: Vec<ZArrangement<K, V>>,
    empty_state: ZArrangement<K, V>,
    last_outer_stamp: Option<WaveStamp>,
}

/// Staged trace replacement produced by [`NestedFixRunner::prepare_wave`].
enum StagedTraces<K, V> {
    /// Empty wave: committed traces stay untouched.
    Unchanged,
    /// Non-empty wave: committed traces are replaced by these staged roots.
    Replaced(Vec<ZArrangement<K, V>>),
}

/// Fully evaluated, not yet committed outer wave of a [`NestedFixRunner`].
///
/// Dropping it is a zero-cost rollback: the runner's committed state is untouched
/// until [`NestedFixRunner::commit_prepared`] consumes it.
pub struct FixPrepared<K, V> {
    traces: StagedTraces<K, V>,
    outcome: FixOutcome<K, V>,
}

impl<K, V> FixPrepared<K, V> {
    /// Borrows the staged wave outcome (`delta_out`, `iterations`, stamps).
    #[inline]
    #[must_use]
    pub const fn outcome(&self) -> &FixOutcome<K, V> {
        &self.outcome
    }
}

impl<K, V> NestedFixRunner<K, V> {
    /// Creates a fresh incremental `fix` runner with empty state (`state = 0`).
    #[inline]
    #[must_use]
    pub const fn new(config: FixConfig) -> Self {
        Self {
            config,
            traces: Vec::new(),
            empty_state: ZArrangement::new(),
            last_outer_stamp: None,
        }
    }

    /// Creates a fresh incremental `fix` runner after eagerly validating `config`
    /// and its static [`FixTerminationWitness`] fail-closed.
    pub fn new_verified(config: FixConfig) -> Result<Self, DbspError> {
        let _ = config.validate_witness()?;
        Ok(Self::new(config))
    }

    /// Returns the configured [`FixConfig`].
    #[inline]
    #[must_use]
    pub const fn config(&self) -> FixConfig {
        self.config
    }

    /// Returns the statically bound [`FixTerminationWitness`].
    #[inline]
    #[must_use]
    pub const fn witness(&self) -> FixTerminationWitness {
        self.config.witness
    }

    /// Returns the number of retained per-iteration inner traces (`0` when empty).
    #[inline]
    #[must_use]
    pub fn trace_depth(&self) -> usize {
        self.traces.len()
    }

    /// Returns the number of active non-zero signed derivation entries in the converged state.
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.state().len()
    }

    /// Returns `true` iff the converged derivation arrangement has zero entries.
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.state().is_empty()
    }

    /// Borrows the converged persistent signed derivation arrangement (`P_t[last]`).
    #[inline]
    #[must_use]
    pub fn state(&self) -> &ZArrangement<K, V> {
        self.traces.last().unwrap_or(&self.empty_state)
    }

    /// Borrows the last committed outer [`WaveStamp`], if any wave has run.
    #[inline]
    #[must_use]
    pub const fn last_outer_stamp(&self) -> Option<&WaveStamp> {
        self.last_outer_stamp.as_ref()
    }

    /// Clears all per-iteration derivation traces and last outer stamp while retaining `config`.
    pub fn reset(&mut self) {
        self.traces.clear();
        self.last_outer_stamp = None;
    }

    /// Validates that `outer_stamp` strictly advances past the last committed outer stamp.
    pub fn check_outer_stamp(&self, outer_stamp: &WaveStamp) -> Result<(), DbspError> {
        if let Some(prev) = &self.last_outer_stamp
            && outer_stamp.cmp_lex(prev) != Ordering::Greater
        {
            return Err(DbspError::InvalidWaveOrder {
                reason: "nested fix outer wave stamp must be strictly increasing under <=lex",
            });
        }
        Ok(())
    }

    /// Installs a [`FixPrepared`] wave in `O(1)` (pure root moves, infallible).
    ///
    /// `prepared` must come from [`Self::prepare_wave`] on this runner with no
    /// intervening commit; it then carries the complete next state.
    pub fn commit_prepared(&mut self, prepared: FixPrepared<K, V>) -> FixOutcome<K, V> {
        let FixPrepared { traces, outcome } = prepared;
        if let StagedTraces::Replaced(mut next) = traces {
            if next.iter().all(ZArrangement::is_empty) {
                next.clear();
            }
            self.traces = next;
        }
        self.last_outer_stamp = Some(outcome.outer_stamp.clone());
        outcome
    }
}

type FixStepFn<'a, K, V> = &'a mut dyn FnMut(
    &WaveStamp,
    &ZArrangement<K, V>,
    &ZBatch<K, V>,
) -> Result<ZBatch<K, V>, DbspError>;

/// Linear (time-invariant) relation adapter wrapping a legacy `step_fn` closure.
struct LinearRelation<'a, K, V> {
    step_fn: FixStepFn<'a, K, V>,
}

impl<K, V> FixRelation<K, V> for LinearRelation<'_, K, V> {
    fn relation_changed(&self) -> bool {
        false
    }

    fn step_old(
        &mut self,
        stamp: &WaveStamp,
        trace: &ZArrangement<K, V>,
        delta: &ZBatch<K, V>,
    ) -> Result<ZBatch<K, V>, DbspError> {
        (self.step_fn)(stamp, trace, delta)
    }

    fn step_cross(
        &mut self,
        _stamp: &WaveStamp,
        _trace_new: &ZArrangement<K, V>,
    ) -> Result<ZBatch<K, V>, DbspError> {
        Ok(ZBatch::empty())
    }
}

/// Per-wave semi-naive iteration scratch (`A_c`, `D_c`, `Δ_t X[c - 1]`).
///
/// For time-invariant relations `B_c == 0`, so `D_c == A_c` and `input` stays unused
/// (no per-iteration clone).
struct WaveScratch<K, V> {
    acc_old: ZBatch<K, V>,
    input: ZBatch<K, V>,
    prev_distinct: ZBatch<K, V>,
}

impl<K, V> WaveScratch<K, V> {
    /// Borrows the current pre-distinct input delta `D_c`.
    #[inline]
    const fn input(&self, changed: bool) -> &ZBatch<K, V> {
        if changed { &self.input } else { &self.acc_old }
    }
}

impl<K: Clone + Ord, V: Clone + Ord> NestedFixRunner<K, V> {
    /// Runs one outer wave at `outer_stamp` with outer seed delta `seed_delta` over a
    /// time-invariant relation, iterating `step_fn(inner_stamp, trace_c, delta_inner_c)`
    /// over hierarchical child scopes `(outer..., c)` until 2D DBSP fixpoint convergence.
    ///
    /// Guarantees **strong exception safety**: if `outer_stamp` is non-increasing,
    /// `step_fn` errors, `WeightOverflow`/`OutOfMemory` occurs, or `max_steps` is
    /// exceeded (`FixFuelExhausted`), all committed state remains 100% unmodified.
    pub fn step_wave<F>(
        &mut self,
        outer_stamp: WaveStamp,
        seed_delta: &ZBatch<K, V>,
        mut step_fn: F,
    ) -> Result<FixOutcome<K, V>, DbspError>
    where
        F: FnMut(&WaveStamp, &ZArrangement<K, V>, &ZBatch<K, V>) -> Result<ZBatch<K, V>, DbspError>,
    {
        let mut relation = LinearRelation {
            step_fn: &mut step_fn,
        };
        self.step_wave_bilinear(outer_stamp, seed_delta, &mut relation)
    }

    /// Runs one outer wave applying `seed_delta` and the relation delta carried by
    /// `relation` simultaneously (2D bilinear differentiation), committing on success.
    ///
    /// Strong exception safety: on any error the committed state is unmodified.
    pub fn step_wave_bilinear(
        &mut self,
        outer_stamp: WaveStamp,
        seed_delta: &ZBatch<K, V>,
        relation: &mut dyn FixRelation<K, V>,
    ) -> Result<FixOutcome<K, V>, DbspError> {
        let prepared = self.prepare_wave(outer_stamp, seed_delta, relation)?;
        Ok(self.commit_prepared(prepared))
    }

    /// Evaluates one outer wave against staged `O(1)` snapshots without mutating `self`.
    ///
    /// Takes the empty-wave shortcut only when **both** `seed_delta` and the relation
    /// delta are empty. Per inner iteration the cost is
    /// `O((|D_c| + |δ2_c| + |ΔE|) · log n)`; committed traces are never cloned.
    pub fn prepare_wave(
        &self,
        outer_stamp: WaveStamp,
        seed_delta: &ZBatch<K, V>,
        relation: &mut dyn FixRelation<K, V>,
    ) -> Result<FixPrepared<K, V>, DbspError> {
        let limit = self.config.validate_witness()?;
        self.check_outer_stamp(&outer_stamp)?;
        let changed = relation.relation_changed();
        if seed_delta.is_empty() && !changed {
            return Ok(FixPrepared {
                traces: StagedTraces::Unchanged,
                outcome: FixOutcome {
                    final_stamp: outer_stamp.clone(),
                    outer_stamp,
                    iterations: 0,
                    delta_out: ZBatch::empty(),
                },
            });
        }
        let mut working = Vec::with_capacity(self.traces.len() + 1);
        for trace in &self.traces {
            working.push(trace.share()?);
        }
        let scratch = WaveScratch {
            acc_old: seed_delta.clone(),
            input: if changed {
                seed_delta.clone()
            } else {
                ZBatch::empty()
            },
            prev_distinct: ZBatch::empty(),
        };
        self.iterate_wave(outer_stamp, limit, changed, working, scratch, relation)
    }

    fn iterate_wave(
        &self,
        outer_stamp: WaveStamp,
        limit: usize,
        changed: bool,
        mut working: Vec<ZArrangement<K, V>>,
        mut s: WaveScratch<K, V>,
        relation: &mut dyn FixRelation<K, V>,
    ) -> Result<FixPrepared<K, V>, DbspError> {
        let prev_depth = self.traces.len();
        let mut c = 0usize;
        loop {
            if c >= limit {
                return Err(DbspError::FixFuelExhausted { max_steps: limit });
            }
            let stamp_c = outer_stamp.enter_scope(c as u64);
            if c >= working.len() {
                working.push(match self.traces.last() {
                    Some(last) => last.share()?,
                    None => ZArrangement::new(),
                });
            }
            let distinct = working[c].diff_distinct(s.input(changed))?;
            let delta2 = distinct.sub(&s.prev_distinct)?;
            let mut acc_moved = false;
            if !delta2.is_empty() {
                let stepped = relation.step_old(&stamp_c, &working[c], &delta2)?;
                if !stepped.is_empty() {
                    s.acc_old = s.acc_old.add(&stepped)?;
                    acc_moved = true;
                }
            }
            let stable = if changed {
                let next = s
                    .acc_old
                    .add(&relation.step_cross(&stamp_c, &working[c])?)?;
                let same = next == s.input;
                s.input = next;
                same
            } else {
                !acc_moved
            };
            if c + 1 >= prev_depth && stable {
                return Ok(FixPrepared {
                    traces: StagedTraces::Replaced(working),
                    outcome: FixOutcome {
                        outer_stamp,
                        final_stamp: stamp_c,
                        iterations: c + 1,
                        delta_out: distinct,
                    },
                });
            }
            s.prev_distinct = distinct;
            c += 1;
        }
    }

    /// Materializes the current converged distinct set (`distinct(self.state())`).
    #[must_use]
    pub fn distinct_snapshot(&self) -> ZBatch<K, V> {
        self.state().to_distinct_batch()
    }
}

#[cfg(test)]
mod unit_tests {
    use super::*;
    use crate::zset::ZEntry;

    #[test]
    fn linear_relation_and_runner_accessors_cover_edges() {
        let cfg = FixConfig::with_witness(4, FixTerminationWitness::ExplicitFuel { fuel: 4 }).ok();
        assert!(cfg.is_some());
        let Some(cfg) = cfg else { return };
        let mut runner = NestedFixRunner::<i64, i64>::new(cfg);
        assert_eq!(runner.config(), cfg);
        assert_eq!(
            runner.witness(),
            FixTerminationWitness::ExplicitFuel { fuel: 4 }
        );
        assert!(runner.is_empty());
        assert_eq!(runner.len(), 0);
        assert!(runner.last_outer_stamp().is_none());

        let mut step = |_s: &WaveStamp, _t: &ZArrangement<i64, i64>, _d: &ZBatch<i64, i64>| {
            Ok(ZBatch::empty())
        };
        let mut rel = LinearRelation { step_fn: &mut step };
        assert!(!rel.relation_changed());
        let cross = rel.step_cross(&WaveStamp::root(0), &ZArrangement::new());
        assert!(cross.is_ok_and(|b| b.is_empty()));

        // Empty wave shortcut + stamp monotonicity + full retraction clearing traces + reset.
        let empty = ZBatch::empty();
        let o0 = runner.step_wave(WaveStamp::root(1), &empty, &mut step);
        assert!(o0.as_ref().is_ok_and(|o| o.is_empty() && o.iterations == 0));
        assert!(runner.check_outer_stamp(&WaveStamp::root(1)).is_err());

        let s1 = ZBatch::from_unsorted([ZEntry::new(1, 0, 1)]).ok();
        let s1_neg = ZBatch::from_unsorted([ZEntry::new(1, 0, -1)]).ok();
        if let (Some(a), Some(b)) = (s1, s1_neg) {
            assert!(runner.step_wave(WaveStamp::root(2), &a, &mut step).is_ok());
            assert_eq!(runner.len(), 1);
            assert!(runner.step_wave(WaveStamp::root(3), &b, &mut step).is_ok());
            assert_eq!(runner.trace_depth(), 0);
            runner.reset();
            assert!(runner.last_outer_stamp().is_none());
        }
    }
}

//! 2D DBSP nested-stream incremental `fix` over `Stream(Stream(ZBatch))`
//! with hierarchical child [`WaveStamp`] scopes (`design/03-05 §5.3` Mechanism 6).
//!
//! Retains per-inner-iteration persistent derivation traces `I_inner[t, c]` as
//! structurally shared [`ZArrangement`] snapshots so:
//! - cyclic derivations converge cleanly once inner deltas stabilize,
//! - outer-wave retractions propagate exact 2D deltas `Δ_c Δ_t distinct(I_inner[t, c])`
//!   across every inner iteration `c`, eliminating self-supporting cycle ghost tuples,
//! - explicit iteration fuel limits (`FixConfig`) and `O(1)` `share()?` staging guarantee
//!   strong exception safety on `FixFuelExhausted`, `WeightOverflow`, and `OutOfMemory`.

#![forbid(unsafe_code)]

use std::cmp::Ordering;

use crate::dbsp::DbspError;
use crate::dbsp_wave::WaveStamp;
use crate::zset::{ZArrangement, ZBatch};

/// Static compile-time termination and monotonicity witness descriptor bound to a
/// [`NestedFixRunner`] (`design/03-04 §4.6`, `design/03-05 §5.3`).
///
/// Verified fail-closed before every wave execution so runtime iteration limits
/// backstop — rather than replace — compile-time monotonicity and convergence proofs.
/// [`FixConfig::with_witness`] is the sole validated constructor; no convenience
/// constructor silently fabricates an [`Self::ExplicitFuel`] witness.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FixTerminationWitness {
    /// Missing compile-time witness: always rejected fail-closed before execution.
    Unverified,
    /// Monotone inflationary operator on a finite-height ascending-chain-condition
    /// (ACC) lattice whose convergence depth is bounded by `max_height >= 1`.
    FiniteLattice {
        /// Proven finite convergence iteration bound (`>= 1`).
        max_height: usize,
        /// `true` iff every update expression and branch guard was statically proved
        /// monotone and total on the lattice carrier.
        monotone_proved: bool,
        /// Non-zero BLAKE3 digest binding this witness to its verified ZIR certificate.
        cert_digest: [u8; 32],
    },
    /// Well-founded ranking measure decreasing strictly by at least `min_decrease`
    /// per productive step from at most `max_rank` down to `0`.
    WellFoundedRank {
        /// Proven initial rank upper bound (`>= 1`).
        max_rank: usize,
        /// Proven minimum strict decrease per productive iteration (`>= 1`).
        min_decrease: usize,
        /// `true` iff step monotonicity/totality was statically proved.
        monotone_proved: bool,
        /// Non-zero BLAKE3 digest binding this witness to its verified ZIR certificate.
        cert_digest: [u8; 32],
    },
    /// Strict contraction witness on a finite discrete diameter space converging
    /// in at most `ceil(initial_diameter / min_step)` inner iterations.
    StrictContraction {
        /// Proven positive initial diameter (`>= 1`).
        initial_diameter: usize,
        /// Proven positive contraction per iteration (`>= 1`).
        min_step: usize,
        /// Non-zero BLAKE3 digest binding this witness to its verified ZIR certificate.
        cert_digest: [u8; 32],
    },
    /// Explicit user-declared `@fuel(n)` finite unfolding bound (`n >= 1`).
    ExplicitFuel {
        /// Compile-time positive fuel limit (`>= 1`).
        fuel: usize,
    },
}

impl FixTerminationWitness {
    /// Returns the statically certified iteration upper bound, or `None` if invalid.
    #[must_use]
    pub const fn step_bound(self) -> Option<usize> {
        match self {
            Self::Unverified => None,
            Self::FiniteLattice {
                max_height,
                monotone_proved,
                cert_digest,
            } => {
                if max_height == 0 || !monotone_proved || is_zero_digest(&cert_digest) {
                    None
                } else {
                    Some(max_height)
                }
            }
            Self::WellFoundedRank {
                max_rank,
                min_decrease,
                monotone_proved,
                cert_digest,
            } => {
                if max_rank == 0
                    || min_decrease == 0
                    || !monotone_proved
                    || is_zero_digest(&cert_digest)
                {
                    None
                } else {
                    Some(max_rank.div_ceil(min_decrease))
                }
            }
            Self::StrictContraction {
                initial_diameter,
                min_step,
                cert_digest,
            } => {
                if initial_diameter == 0 || min_step == 0 || is_zero_digest(&cert_digest) {
                    None
                } else {
                    Some(initial_diameter.div_ceil(min_step))
                }
            }
            Self::ExplicitFuel { fuel } => {
                if fuel == 0 {
                    None
                } else {
                    Some(fuel)
                }
            }
        }
    }

    /// Validates this witness against runtime cap `max_steps` fail-closed, returning
    /// the effective enforced iteration bound `min(max_steps, witness_bound)`.
    pub fn validate(self, max_steps: usize) -> Result<usize, DbspError> {
        if max_steps == 0 {
            return Err(DbspError::InvalidWaveOrder {
                reason: "nested fix max_steps must be >= 1",
            });
        }
        let Some(bound) = self.step_bound() else {
            return Err(DbspError::InvalidWaveOrder {
                reason: "nested fix requires a valid verified static termination witness",
            });
        };
        Ok(if max_steps < bound { max_steps } else { bound })
    }
}

const fn is_zero_digest(digest: &[u8; 32]) -> bool {
    let mut i = 0usize;
    while i < 32 {
        if digest[i] != 0 {
            return false;
        }
        i += 1;
    }
    true
}

/// Configuration controlling statically witnessed convergence of [`NestedFixRunner`].
///
/// Callers must pass an explicit [`FixTerminationWitness`] to [`Self::with_witness`];
/// there is no witness-free `new(max_steps)` constructor:
///
/// ```compile_fail
/// use zed_rt::FixConfig;
/// let _ = FixConfig::new(8);
/// ```
///
/// Unverified witnesses fail closed while explicit `@fuel(n)` witnesses are validated:
///
/// ```
/// use zed_rt::FixConfig;
/// use zed_rt::dbsp::FixTerminationWitness;
///
/// assert!(FixConfig::with_witness(8, FixTerminationWitness::Unverified).is_err());
/// let cfg = FixConfig::with_witness(8, FixTerminationWitness::ExplicitFuel { fuel: 8 })?;
/// assert_eq!(cfg.validate_witness()?, 8);
/// # Ok::<(), zed_rt::DbspError>(())
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FixConfig {
    /// Maximum number of inner fixpoint iterations permitted per outer wave (`>= 1`).
    pub max_steps: usize,
    /// Static compile-time termination/monotonicity witness verified before execution.
    pub witness: FixTerminationWitness,
}

impl FixConfig {
    /// Creates a validated [`FixConfig`] binding `max_steps` to an explicit static
    /// [`FixTerminationWitness`], failing closed on any invalid or unverified witness.
    pub fn with_witness(
        max_steps: usize,
        witness: FixTerminationWitness,
    ) -> Result<Self, DbspError> {
        let _ = witness.validate(max_steps)?;
        Ok(Self { max_steps, witness })
    }

    /// Re-validates `self.witness` against `self.max_steps`, returning the effective
    /// enforced step cap (`min(max_steps, witness_bound)`).
    pub fn validate_witness(self) -> Result<usize, DbspError> {
        self.witness.validate(self.max_steps)
    }
}

/// Converged result of one outer wave executed by [`NestedFixRunner`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FixOutcome<K, V> {
    /// Outer wave stamp that initiated this fixpoint evaluation.
    pub outer_stamp: WaveStamp,
    /// Final hierarchical stamp reached (`outer_stamp.enter_scope(iterations - 1)`
    /// when `iterations > 0`, or `outer_stamp` on an empty wave).
    pub final_stamp: WaveStamp,
    /// Number of inner iterations executed before reaching fixpoint convergence.
    pub iterations: usize,
    /// Net outer distinct delta `distinct(LFP[t]) - distinct(LFP[t - 1])`.
    pub delta_out: ZBatch<K, V>,
}

impl<K, V> FixOutcome<K, V> {
    /// Returns `true` iff this outer wave produced no net distinct output change.
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.delta_out.is_empty()
    }
}

/// 2D DBSP nested-stream incremental fixed-point runner (`design/03-05 §5.3` Mechanism 6).
///
/// Maintains per-inner-iteration persistent derivation arrangements `traces[c] = I_inner[t, c]`
/// so incremental outer retractions remain exact (`I(Q^Δ(D(s))) == Q(s)`) even across
/// self-supporting cycles.
pub struct NestedFixRunner<K, V> {
    config: FixConfig,
    traces: Vec<ZArrangement<K, V>>,
    empty_state: ZArrangement<K, V>,
    last_outer_stamp: Option<WaveStamp>,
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

    /// Borrows the converged persistent signed derivation arrangement (`I_inner[t, last]`).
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
}

type FixStepFn<'a, K, V> = &'a mut dyn FnMut(
    &WaveStamp,
    &ZArrangement<K, V>,
    &ZBatch<K, V>,
) -> Result<ZBatch<K, V>, DbspError>;

impl<K: Clone + Ord, V: Clone + Ord> NestedFixRunner<K, V> {
    /// Runs one outer wave at `outer_stamp` with outer seed delta `seed_delta`,
    /// iterating `step_fn(inner_stamp, trace_c, delta_inner_c)` over hierarchical
    /// child scopes `(outer..., c)` until 2D DBSP fixpoint convergence.
    ///
    /// Guarantees **strong exception safety**: if `outer_stamp` is non-increasing,
    /// `step_fn` errors, `WeightOverflow`/`OutOfMemory` occurs, or `max_steps` is
    /// exceeded (`FixFuelExhausted`), `self.traces` and `self.last_outer_stamp`
    /// remain 100% unmodified.
    pub fn step_wave<F>(
        &mut self,
        outer_stamp: WaveStamp,
        seed_delta: &ZBatch<K, V>,
        mut step_fn: F,
    ) -> Result<FixOutcome<K, V>, DbspError>
    where
        F: FnMut(&WaveStamp, &ZArrangement<K, V>, &ZBatch<K, V>) -> Result<ZBatch<K, V>, DbspError>,
    {
        self.step_wave_dyn(outer_stamp, seed_delta, &mut step_fn)
    }

    fn finish_empty_wave(&mut self, outer_stamp: WaveStamp) -> FixOutcome<K, V> {
        self.last_outer_stamp = Some(outer_stamp.clone());
        FixOutcome {
            outer_stamp: outer_stamp.clone(),
            final_stamp: outer_stamp,
            iterations: 0,
            delta_out: ZBatch::empty(),
        }
    }

    fn commit_wave(
        &mut self,
        outer_stamp: WaveStamp,
        mut working_traces: Vec<ZArrangement<K, V>>,
        final_stamp: WaveStamp,
        iterations: usize,
        delta_out: ZBatch<K, V>,
    ) -> FixOutcome<K, V> {
        if working_traces.iter().all(ZArrangement::is_empty) {
            working_traces.clear();
        }
        self.traces = working_traces;
        self.last_outer_stamp = Some(outer_stamp.clone());
        FixOutcome {
            outer_stamp,
            final_stamp,
            iterations,
            delta_out,
        }
    }

    fn step_wave_dyn(
        &mut self,
        outer_stamp: WaveStamp,
        seed_delta: &ZBatch<K, V>,
        step_fn: FixStepFn<'_, K, V>,
    ) -> Result<FixOutcome<K, V>, DbspError> {
        let effective_limit = self.config.validate_witness()?;
        self.check_outer_stamp(&outer_stamp)?;
        if seed_delta.is_empty() {
            return Ok(self.finish_empty_wave(outer_stamp));
        }

        let prev_depth = self.traces.len();
        let mut working_traces = Vec::with_capacity(prev_depth);
        for trace in &self.traces {
            working_traces.push(trace.share()?);
        }
        let prev_final = self.traces.last();
        let mut cur_step_delta = ZBatch::empty();
        let mut cum_delta = ZBatch::empty();
        let mut prev_distinct_delta = ZBatch::empty();
        let mut cur_distinct_delta;
        let mut iterations = 0usize;
        let mut final_stamp;

        loop {
            if iterations >= effective_limit {
                return Err(DbspError::FixFuelExhausted {
                    max_steps: effective_limit,
                });
            }
            final_stamp = outer_stamp.enter_scope(iterations as u64);
            let incoming = if iterations == 0 {
                seed_delta
            } else {
                &cur_step_delta
            };
            cum_delta = cum_delta.add(incoming)?;
            if iterations >= working_traces.len() {
                let base = match prev_final {
                    Some(last) => last.share()?,
                    None => ZArrangement::new(),
                };
                working_traces.push(base);
            }
            cur_distinct_delta = working_traces[iterations].diff_distinct(&cum_delta)?;
            let delta_inner = cur_distinct_delta.sub(&prev_distinct_delta)?;
            iterations += 1;

            let early_noop = cum_delta.is_empty() && delta_inner.is_empty();
            if early_noop || (iterations >= prev_depth && delta_inner.is_empty()) {
                break;
            }
            cur_step_delta = if delta_inner.is_empty() {
                ZBatch::empty()
            } else {
                step_fn(&final_stamp, &working_traces[iterations - 1], &delta_inner)?
            };
            if iterations >= prev_depth && cur_step_delta.is_empty() {
                break;
            }
            prev_distinct_delta = cur_distinct_delta;
        }

        Ok(self.commit_wave(
            outer_stamp,
            working_traces,
            final_stamp,
            iterations,
            cur_distinct_delta,
        ))
    }

    /// Materializes the current converged distinct set (`distinct(self.state())`).
    #[must_use]
    pub fn distinct_snapshot(&self) -> ZBatch<K, V> {
        self.state().to_distinct_batch()
    }
}

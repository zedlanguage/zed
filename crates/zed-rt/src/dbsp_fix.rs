//! Static termination witnesses, configuration, outcomes, and the bilinear
//! transition-relation contract ([`FixRelation`]) for the 2D DBSP nested-stream
//! incremental `fix` runner (`design/03-05 §5.3` Mechanism 6).
//!
//! The runner itself lives in `dbsp_fix_runner`; this module holds the pure
//! data types shared by the runner, the mutable-edge reachability relation
//! (`dbsp_fix_reach`), the multi-output plan handle, and the C-ABI.

#![forbid(unsafe_code)]

use crate::dbsp::DbspError;
use crate::dbsp_wave::WaveStamp;
use crate::zset::{ZArrangement, ZBatch};

/// Static compile-time termination and monotonicity witness descriptor bound to a
/// `NestedFixRunner` (`design/03-04 §4.6`, `design/03-05 §5.3`).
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

/// Configuration controlling statically witnessed convergence of `NestedFixRunner`.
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

/// Converged result of one outer wave executed by `NestedFixRunner`.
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

/// Bilinear transition relation `step_t(X) = π(X ⋈ E_t)` driving one outer wave of
/// [`crate::dbsp::NestedFixRunner`] (`ZedPL/zedc#8`).
///
/// The runner differentiates `P_t[c] = S_t + π(X_t[c - 1] ⋈ E_t)` exactly with the
/// 2D product rule `Δ_t(X ⋈ E) = ΔX ⋈ E_{t-1} + X_t ⋈ ΔE` (equivalently
/// `ΔX ⋈ E_{t-1} + X_{t-1} ⋈ ΔE + ΔX ⋈ ΔE`), so a wave may carry simultaneous seed
/// deltas `ΔS` and relation deltas `ΔE` with arbitrary signed weights.
///
/// - [`Self::step_old`] must be linear in `delta` and evaluate against the pre-wave
///   relation `E_{t-1}` only.
/// - [`Self::step_cross`] must return `π(distinct(trace_new) ⋈ ΔE)`; it is invoked only
///   when [`Self::relation_changed`] is `true`.
pub trait FixRelation<K, V> {
    /// Returns `true` iff the transition relation changed in this wave (`ΔE != 0`).
    fn relation_changed(&self) -> bool;

    /// Linear step against the pre-wave relation: `π(delta ⋈ E_{t-1})`.
    fn step_old(
        &mut self,
        stamp: &WaveStamp,
        trace: &ZArrangement<K, V>,
        delta: &ZBatch<K, V>,
    ) -> Result<ZBatch<K, V>, DbspError>;

    /// Bilinear cross term `π(distinct(trace_new) ⋈ ΔE)` over the staged trace `X_t[c - 1]`.
    fn step_cross(
        &mut self,
        stamp: &WaveStamp,
        trace_new: &ZArrangement<K, V>,
    ) -> Result<ZBatch<K, V>, DbspError>;
}

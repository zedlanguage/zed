//! Idempotency-checked `retry(n, backoff:)` and `hedge(timeout:)` port policies
//! (`design/03-06 §6.1`, `design/05-05 §6.2`, `R5-01a/resilience`).

#![forbid(unsafe_code)]

use crate::port_policy::{Deadline, PolicyClock, PolicyError, WriteIdempotencyPolicy, splitmix64};
use crate::port_types::CommitStrength;

/// Deterministic bounded retry backoff schedule (`design/05-05 §6.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BackoffSchedule {
    /// Fixed nanosecond pause between retries.
    Constant {
        /// Delay in nanoseconds.
        delay_ns: u64,
    },
    /// Linearly increasing pause `min(max_ns, base_ns + retry_index * step_ns)`.
    Linear {
        /// Initial retry delay in nanoseconds.
        base_ns: u64,
        /// Per-retry increment in nanoseconds.
        step_ns: u64,
        /// Upper cap in nanoseconds.
        max_ns: u64,
    },
    /// Exponential pause `min(max_ns, base_ns << min(retry_index, 63))`.
    Exponential {
        /// Initial retry delay in nanoseconds.
        base_ns: u64,
        /// Upper cap in nanoseconds.
        max_ns: u64,
    },
    /// Deterministic seeded jitter bounded in `[cap/2, cap]`.
    DeterministicJitter {
        /// Base exponential delay in nanoseconds.
        base_ns: u64,
        /// Upper cap in nanoseconds.
        max_ns: u64,
        /// Explicit replayable PRNG seed.
        seed: u64,
    },
}

impl BackoffSchedule {
    /// Computes the deterministic backoff delay in nanoseconds for 0-based `retry_index`.
    #[must_use]
    pub const fn delay_for_attempt(self, retry_index: u32) -> u64 {
        match self {
            Self::Constant { delay_ns } => delay_ns,
            Self::Linear {
                base_ns,
                step_ns,
                max_ns,
            } => {
                let inc = step_ns.saturating_mul(retry_index as u64);
                let raw = base_ns.saturating_add(inc);
                if raw > max_ns { max_ns } else { raw }
            }
            Self::Exponential { base_ns, max_ns } => exp_cap(base_ns, retry_index, max_ns),
            Self::DeterministicJitter {
                base_ns,
                max_ns,
                seed,
            } => {
                let cap = exp_cap(base_ns, retry_index, max_ns);
                if cap <= 1 {
                    return cap;
                }
                let half = cap / 2;
                let span = cap - half + 1;
                let mixed =
                    splitmix64(seed ^ ((retry_index as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)));
                half + (mixed % span)
            }
        }
    }
}

const fn exp_cap(base_ns: u64, retry_index: u32, max_ns: u64) -> u64 {
    let shift = if retry_index > 63 { 63 } else { retry_index };
    let raw = base_ns.saturating_mul(1u64 << shift);
    if raw > max_ns { max_ns } else { raw }
}

/// Successful execution telemetry returned by [`RetryPolicy::execute`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RetryOutcome<T> {
    /// Result produced by the successful attempt.
    pub value: T,
    /// Total attempts executed (`1` means succeeded on initial try).
    pub attempts: u32,
    /// Total deterministic backoff nanoseconds advanced across retries.
    pub total_backoff_ns: u64,
}

/// Port `retry(n, backoff:)` combinator (`design/05-05 §6.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RetryPolicy {
    max_retries: u32,
    backoff: BackoffSchedule,
}

impl RetryPolicy {
    /// Creates a retry policy allowing up to `max_retries` retries after the initial attempt.
    #[must_use]
    pub const fn new(max_retries: u32, backoff: BackoffSchedule) -> Self {
        Self {
            max_retries,
            backoff,
        }
    }

    /// Maximum number of retries permitted after the initial attempt.
    #[must_use]
    pub const fn max_retries(self) -> u32 {
        self.max_retries
    }

    /// Configured deterministic backoff schedule.
    #[must_use]
    pub const fn backoff(self) -> BackoffSchedule {
        self.backoff
    }

    /// Verifies that `commit` permits retries (`#transactional` or `#idempotent` only).
    ///
    /// Strictly refuses [`CommitStrength::Raw`] with [`PolicyError::ContractMismatch`].
    pub fn validate_for(self, commit: CommitStrength) -> Result<(), PolicyError> {
        if !commit.allows_retry_or_hedge() {
            return Err(PolicyError::ContractMismatch {
                detail: format!(
                    "retry policy is forbidden on #{} ports; requires #transactional or #idempotent",
                    commit.atom_name()
                ),
            });
        }
        Ok(())
    }

    /// Verifies that `policy` satisfies `design/05-09 §4.1` (`!writes_external`,
    /// `idempotent_write == true`, or explicit idempotency-key witness).
    pub fn validate_idempotency(self, policy: WriteIdempotencyPolicy) -> Result<(), PolicyError> {
        policy.check_policy("retry")
    }

    /// Executes `op` with deterministic retry after enforcing [`WriteIdempotencyPolicy`].
    ///
    /// Fails closed with [`PolicyError::NonIdempotentRetry`] before attempt 0
    /// whenever `writes_external && !idempotent_write && !has_idempotency_key`.
    pub fn execute_checked<T, C: PolicyClock>(
        self,
        policy: WriteIdempotencyPolicy,
        clock: &mut C,
        deadline: Option<Deadline>,
        op: impl FnMut(u32, &mut C) -> Result<T, PolicyError>,
    ) -> Result<RetryOutcome<T>, PolicyError> {
        self.validate_idempotency(policy)?;
        self.execute(CommitStrength::Idempotent, clock, deadline, op)
    }

    /// Executes `op` with deterministic retry and backoff over `clock`.
    ///
    /// Refuses `#raw` ports before attempt 0, retries only retryable [`PolicyError`]s
    /// (`#timeout` and retryable [`crate::IoReason`]s), and stops before overshooting `deadline`.
    pub fn execute<T, C: PolicyClock>(
        self,
        commit: CommitStrength,
        clock: &mut C,
        deadline: Option<Deadline>,
        mut op: impl FnMut(u32, &mut C) -> Result<T, PolicyError>,
    ) -> Result<RetryOutcome<T>, PolicyError> {
        self.validate_for(commit)?;
        let mut total_backoff_ns = 0u64;
        let mut attempt = 0u32;
        loop {
            if let Some(dl) = deadline {
                dl.check(clock.now_monotonic_ns())?;
            }
            match op(attempt, clock) {
                Ok(value) => {
                    if let Some(dl) = deadline {
                        dl.check(clock.now_monotonic_ns())?;
                    }
                    return Ok(RetryOutcome {
                        value,
                        attempts: attempt.saturating_add(1),
                        total_backoff_ns,
                    });
                }
                Err(err) => {
                    let delay = self.next_backoff_or_stop(
                        attempt,
                        err,
                        clock.now_monotonic_ns(),
                        deadline,
                    )?;
                    clock.advance_ns(delay);
                    total_backoff_ns = total_backoff_ns.saturating_add(delay);
                    attempt += 1;
                }
            }
        }
    }

    fn next_backoff_or_stop(
        self,
        attempt: u32,
        err: PolicyError,
        now_ns: u64,
        deadline: Option<Deadline>,
    ) -> Result<u64, PolicyError> {
        if !err.is_retryable() || attempt >= self.max_retries {
            return Err(err);
        }
        let delay = self.backoff.delay_for_attempt(attempt);
        if let Some(dl) = deadline {
            let next_ns = now_ns.saturating_add(delay);
            if next_ns >= dl.deadline_ns() {
                return Err(PolicyError::Timeout {
                    deadline_ns: dl.deadline_ns(),
                    observed_ns: next_ns,
                });
            }
        }
        Ok(delay)
    }
}

/// Which hedged leg won the race in [`HedgePolicy::execute_raced`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HedgeWinner {
    /// The primary call completed first with a valid answer.
    Primary,
    /// The secondary hedged call completed first with a valid answer.
    Secondary,
}

/// Deterministic completion record for a raced hedge leg.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HedgeLegResult<T> {
    /// Simulated or measured duration of this leg in nanoseconds.
    pub duration_ns: u64,
    /// Outcome of this leg.
    pub outcome: Result<T, PolicyError>,
}

/// Result and cancellation telemetry returned by [`HedgePolicy::execute_raced`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HedgeOutcome<T> {
    /// Winning result value.
    pub value: T,
    /// Which leg produced the winning result.
    pub winner: HedgeWinner,
    /// Whether the secondary hedged leg was launched.
    pub secondary_launched: bool,
    /// Whether the slower losing leg was cancelled.
    pub cancelled_loser: bool,
    /// Total elapsed nanoseconds advanced on the clock.
    pub elapsed_ns: u64,
}

/// Port `hedge(timeout:)` tail-latency hedging policy (`design/05-05 §6.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HedgePolicy {
    hedge_after_ns: u64,
}

impl HedgePolicy {
    /// Creates a hedge policy launching a duplicate call after `hedge_after_ns >= 1`.
    pub const fn new(hedge_after_ns: u64) -> Result<Self, PolicyError> {
        if hedge_after_ns == 0 {
            return Err(PolicyError::InvalidConfig {
                detail: "hedge timeout threshold must be strictly positive",
            });
        }
        Ok(Self { hedge_after_ns })
    }

    /// Tail-latency delay in nanoseconds before launching the secondary request.
    #[must_use]
    pub const fn hedge_after_ns(self) -> u64 {
        self.hedge_after_ns
    }

    /// Verifies that `commit` permits hedging (`#transactional` or `#idempotent` only).
    pub fn validate_for(self, commit: CommitStrength) -> Result<(), PolicyError> {
        if !commit.allows_retry_or_hedge() {
            return Err(PolicyError::ContractMismatch {
                detail: format!(
                    "hedge policy is forbidden on #{} ports; requires #transactional or #idempotent",
                    commit.atom_name()
                ),
            });
        }
        Ok(())
    }

    /// Verifies that `policy` satisfies `design/05-09 §4.1` for tail-latency hedging.
    pub fn validate_idempotency(self, policy: WriteIdempotencyPolicy) -> Result<(), PolicyError> {
        policy.check_policy("hedge")
    }

    /// Races primary and optional secondary hedged calls after enforcing
    /// [`WriteIdempotencyPolicy`], failing closed with [`PolicyError::NonIdempotentRetry`]
    /// on non-idempotent external writes lacking a key witness.
    pub fn execute_raced_checked<T, C: PolicyClock>(
        self,
        policy: WriteIdempotencyPolicy,
        clock: &mut C,
        deadline: Option<Deadline>,
        primary: impl FnOnce() -> HedgeLegResult<T>,
        secondary: impl FnOnce() -> HedgeLegResult<T>,
    ) -> Result<HedgeOutcome<T>, PolicyError> {
        self.validate_idempotency(policy)?;
        self.execute_raced(
            CommitStrength::Idempotent,
            clock,
            deadline,
            primary,
            secondary,
        )
    }

    /// Races primary and optional secondary hedged calls deterministically over `clock`.
    ///
    /// Launches `secondary` iff primary exceeds `hedge_after_ns` or fails with a
    /// retryable error prior to `hedge_after_ns`. Returns the earliest `Ok` result
    /// (primary wins ties) and cancels the loser.
    pub fn execute_raced<T, C: PolicyClock>(
        self,
        commit: CommitStrength,
        clock: &mut C,
        deadline: Option<Deadline>,
        primary: impl FnOnce() -> HedgeLegResult<T>,
        secondary: impl FnOnce() -> HedgeLegResult<T>,
    ) -> Result<HedgeOutcome<T>, PolicyError> {
        self.validate_for(commit)?;
        let start_ns = clock.now_monotonic_ns();
        if let Some(dl) = deadline {
            dl.check(start_ns)?;
        }
        let p = primary();
        let fast_primary = p.duration_ns <= self.hedge_after_ns;
        if fast_primary {
            match p.outcome {
                Ok(val) => {
                    let elapsed_ns =
                        advance_with_deadline(clock, start_ns, p.duration_ns, deadline)?;
                    return Ok(HedgeOutcome {
                        value: val,
                        winner: HedgeWinner::Primary,
                        secondary_launched: false,
                        cancelled_loser: false,
                        elapsed_ns,
                    });
                }
                Err(err) if !err.is_retryable() => {
                    advance_with_deadline(clock, start_ns, p.duration_ns, deadline)?;
                    return Err(err);
                }
                Err(_) => {}
            }
        }
        let sec_offset = if fast_primary {
            p.duration_ns
        } else {
            self.hedge_after_ns
        };
        check_launch_deadline(clock, start_ns, sec_offset, deadline)?;
        let s = secondary();
        let sec_finish = sec_offset.saturating_add(s.duration_ns);
        resolve_two_legs(clock, start_ns, deadline, p, s, sec_finish)
    }
}

fn resolve_two_legs<T>(
    clock: &mut dyn PolicyClock,
    start_ns: u64,
    deadline: Option<Deadline>,
    p: HedgeLegResult<T>,
    s: HedgeLegResult<T>,
    sec_finish: u64,
) -> Result<HedgeOutcome<T>, PolicyError> {
    match (p.outcome, s.outcome) {
        (Ok(pv), Ok(sv)) => {
            let (value, winner, elapsed_ns) = if p.duration_ns <= sec_finish {
                (pv, HedgeWinner::Primary, p.duration_ns)
            } else {
                (sv, HedgeWinner::Secondary, sec_finish)
            };
            let elapsed_ns = advance_with_deadline(clock, start_ns, elapsed_ns, deadline)?;
            Ok(HedgeOutcome {
                value,
                winner,
                secondary_launched: true,
                cancelled_loser: true,
                elapsed_ns,
            })
        }
        (Ok(pv), Err(_)) => {
            let elapsed_ns = advance_with_deadline(clock, start_ns, p.duration_ns, deadline)?;
            Ok(HedgeOutcome {
                value: pv,
                winner: HedgeWinner::Primary,
                secondary_launched: true,
                cancelled_loser: sec_finish > p.duration_ns,
                elapsed_ns,
            })
        }
        (Err(_), Ok(sv)) => {
            let elapsed_ns = advance_with_deadline(clock, start_ns, sec_finish, deadline)?;
            Ok(HedgeOutcome {
                value: sv,
                winner: HedgeWinner::Secondary,
                secondary_launched: true,
                cancelled_loser: p.duration_ns > sec_finish,
                elapsed_ns,
            })
        }
        (Err(pe), Err(se)) => {
            let elapsed_ns = p.duration_ns.max(sec_finish);
            advance_with_deadline(clock, start_ns, elapsed_ns, deadline)?;
            if p.duration_ns >= sec_finish {
                Err(pe)
            } else {
                Err(se)
            }
        }
    }
}

fn check_launch_deadline(
    clock: &mut dyn PolicyClock,
    start_ns: u64,
    sec_offset: u64,
    deadline: Option<Deadline>,
) -> Result<(), PolicyError> {
    if let Some(dl) = deadline {
        let launch_ns = start_ns.saturating_add(sec_offset);
        if launch_ns >= dl.deadline_ns() {
            clock.advance_ns(dl.remaining_ns(start_ns));
            return Err(PolicyError::Timeout {
                deadline_ns: dl.deadline_ns(),
                observed_ns: launch_ns,
            });
        }
    }
    Ok(())
}

fn advance_with_deadline(
    clock: &mut dyn PolicyClock,
    start_ns: u64,
    elapsed_ns: u64,
    deadline: Option<Deadline>,
) -> Result<u64, PolicyError> {
    if let Some(dl) = deadline {
        let end_ns = start_ns.saturating_add(elapsed_ns);
        if end_ns >= dl.deadline_ns() {
            clock.advance_ns(dl.remaining_ns(start_ns));
            return Err(PolicyError::Timeout {
                deadline_ns: dl.deadline_ns(),
                observed_ns: end_ns,
            });
        }
    }
    clock.advance_ns(elapsed_ns);
    Ok(elapsed_ns)
}

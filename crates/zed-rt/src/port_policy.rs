//! Deterministic resilience combinators for capability ports (`R5-01a/resilience`).
//!
//! Implements `@timeout(d)`, `retry(n, backoff:)`, `hedge(timeout:)`,
//! `breaker(failures:, open:)`, `rate(n, per:)`, `bound(n)` with bounded ring
//! [`crate::port_types::OverflowPolicy`] queues, in-flight request coalescing,
//! and deterministic `peers(list, assign:)` routing (`design/03-06 §6.9`,
//! `design/05-05 §6`).
//!
//! Every time-dependent transition consumes an explicit injected [`PolicyClock`]
//! (never ambient OS wall-clock calls), ensuring bit-exact reproducibility
//! across in-memory test doubles and `ReplayHost`.

#![forbid(unsafe_code)]

use thiserror::Error;

pub use crate::port_policy_retry::{
    BackoffSchedule, HedgeLegResult, HedgeOutcome, HedgePolicy, HedgeWinner, RetryOutcome,
    RetryPolicy,
};
pub use crate::port_policy_ring::{
    BoundedPortQueue, ConcurrencyBound, ConcurrencyOutcome, QueuePushOutcome, RateLimiter,
};
pub use crate::port_policy_route::{CoalesceJoin, InFlightCoalescer, PeerAssignMode, PeerRouter};
use crate::port_types::{IoReason, PortAck};
use crate::ports::ClockReading;
use crate::word::{Word, builtin_atom};

/// Deterministic monotonic clock source injected into resilience policies.
pub trait PolicyClock {
    /// Returns current monotonic timestamp in nanoseconds.
    fn now_monotonic_ns(&self) -> u64;

    /// Advances the virtual clock by `delta_ns` nanoseconds (saturating on overflow).
    fn advance_ns(&mut self, delta_ns: u64);
}

impl PolicyClock for ClockReading {
    fn now_monotonic_ns(&self) -> u64 {
        self.monotonic_ns
    }

    fn advance_ns(&mut self, delta_ns: u64) {
        self.monotonic_ns = self.monotonic_ns.saturating_add(delta_ns);
        self.wall_ns = self.wall_ns.saturating_add(delta_ns);
    }
}

/// Deterministic manual clock for virtual time stepping and replay testing.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ManualClock {
    wall_ns: u64,
    monotonic_ns: u64,
}

impl ManualClock {
    /// Creates a manual clock starting at `start_monotonic_ns`.
    #[must_use]
    pub const fn new(start_monotonic_ns: u64) -> Self {
        Self {
            wall_ns: start_monotonic_ns,
            monotonic_ns: start_monotonic_ns,
        }
    }

    /// Creates a manual clock anchored to an existing [`ClockReading`].
    #[must_use]
    pub const fn from_reading(reading: ClockReading) -> Self {
        Self {
            wall_ns: reading.wall_ns,
            monotonic_ns: reading.monotonic_ns,
        }
    }

    /// Returns the current [`ClockReading`].
    #[must_use]
    pub const fn reading(self) -> ClockReading {
        ClockReading {
            wall_ns: self.wall_ns,
            monotonic_ns: self.monotonic_ns,
        }
    }

    /// Sets the monotonic timestamp directly if `new_ns > self.monotonic_ns`.
    pub const fn set_monotonic_ns(&mut self, new_ns: u64) {
        if new_ns > self.monotonic_ns {
            let delta = new_ns - self.monotonic_ns;
            self.monotonic_ns = new_ns;
            self.wall_ns = self.wall_ns.saturating_add(delta);
        }
    }
}

impl PolicyClock for ManualClock {
    fn now_monotonic_ns(&self) -> u64 {
        self.monotonic_ns
    }

    fn advance_ns(&mut self, delta_ns: u64) {
        self.monotonic_ns = self.monotonic_ns.saturating_add(delta_ns);
        self.wall_ns = self.wall_ns.saturating_add(delta_ns);
    }
}

/// Typed failure returned by port resilience combinators.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum PolicyError {
    /// Policy attachment violated the port's contract (e.g. `retry`/`hedge` on `#raw`).
    #[error("port contract mismatch: {detail}")]
    ContractMismatch {
        /// Human-readable reason for the contract violation.
        detail: String,
    },
    /// Circuit breaker is open and fast-failed the operation (`#breakerOpen`).
    #[error("circuit breaker is open; retry after {retry_after_ns} ns")]
    BreakerOpen {
        /// Remaining nanoseconds until the breaker enters half-open probing.
        retry_after_ns: u64,
    },
    /// Operation exceeded its `@timeout(d)` deadline (`#timeout`).
    #[error("port operation timed out at {observed_ns} ns (deadline {deadline_ns} ns)")]
    Timeout {
        /// Configured monotonic deadline in nanoseconds.
        deadline_ns: u64,
        /// Observed monotonic timestamp in nanoseconds.
        observed_ns: u64,
    },
    /// Bounded buffer or concurrency slot rejected the operation (`#full`).
    #[error("bounded port capacity ({capacity}) exhausted")]
    Full {
        /// Configured buffer or concurrency bound.
        capacity: usize,
    },
    /// Token-bucket rate limiter rejected the call with backpressure hint.
    #[error("rate limit exceeded; retry after {retry_after_ns} ns")]
    RateLimited {
        /// Exact nanoseconds until one token becomes available.
        retry_after_ns: u64,
    },
    /// Underlying port I/O failure carrying a closed 17-variant [`IoReason`].
    #[error("port I/O error: {0}")]
    Io(IoReason),
    /// Invalid static or runtime resilience configuration (`#invalidLimit`).
    #[error("invalid resilience policy configuration: {detail}")]
    InvalidConfig {
        /// Static diagnostic explanation.
        detail: &'static str,
    },
    /// Peer router received an empty peer list.
    #[error("peer list must contain at least one endpoint")]
    NoPeers,
    /// `retry` or `hedge` was attempted on a non-idempotent external write
    /// without an explicit idempotency-key witness (`design/05-09 §4.1`).
    #[error("non-idempotent `{policy_kind}` refused: {detail}")]
    NonIdempotentRetry {
        /// Policy name (`"retry"` or `"hedge"`).
        policy_kind: &'static str,
        /// Human-readable reason for rejecting the non-idempotent write.
        detail: String,
    },
}

impl PolicyError {
    /// Converts a [`PortAck`] into `Ok(())` or the matching [`PolicyError`].
    pub const fn from_ack(ack: PortAck) -> Result<(), Self> {
        match ack {
            PortAck::Ok => Ok(()),
            PortAck::IoError(reason) => Err(Self::Io(reason)),
            PortAck::Timeout => Err(Self::Timeout {
                deadline_ns: 0,
                observed_ns: 0,
            }),
            PortAck::Full => Err(Self::Full { capacity: 0 }),
        }
    }

    /// Returns `true` iff `retry` / `hedge` may retry this failure.
    ///
    /// Strictly admits `#timeout` and the closed retryable [`IoReason`] subset
    /// `{#busy, #limit, #refused, #unreachable, #lost}` (`design/03-06 §6.2`).
    #[must_use]
    pub const fn is_retryable(&self) -> bool {
        match self {
            Self::Timeout { .. } => true,
            Self::Io(reason) => reason.is_retryable(),
            Self::ContractMismatch { .. }
            | Self::BreakerOpen { .. }
            | Self::Full { .. }
            | Self::RateLimited { .. }
            | Self::InvalidConfig { .. }
            | Self::NoPeers
            | Self::NonIdempotentRetry { .. } => false,
        }
    }

    /// Maps this error to its canonical inline built-in failure atom [`Word`].
    #[must_use]
    pub const fn to_atom_word(&self) -> Word {
        match self {
            Self::ContractMismatch { .. } | Self::NonIdempotentRetry { .. } => {
                Word::atom(builtin_atom::CONTRACT_MISMATCH)
            }
            Self::BreakerOpen { .. } => Word::atom(builtin_atom::BREAKER_OPEN),
            Self::Timeout { .. } => Word::atom(builtin_atom::TIMEOUT),
            Self::Full { .. } | Self::RateLimited { .. } => Word::atom(builtin_atom::FULL),
            Self::Io(reason) => reason.to_atom_word(),
            Self::InvalidConfig { .. } => Word::atom(builtin_atom::INVALID_LIMIT),
            Self::NoPeers => Word::atom(builtin_atom::IO_UNREACHABLE),
        }
    }
}

/// Active monotonic deadline produced by [`TimeoutPolicy::start_deadline`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Deadline {
    deadline_ns: u64,
}

impl Deadline {
    /// Constructs a deadline at an explicit monotonic nanosecond instant.
    #[must_use]
    pub const fn at_ns(deadline_ns: u64) -> Self {
        Self { deadline_ns }
    }

    /// Returns the monotonic deadline timestamp in nanoseconds.
    #[must_use]
    pub const fn deadline_ns(self) -> u64 {
        self.deadline_ns
    }

    /// Returns remaining nanoseconds before expiration (`0` once expired).
    #[must_use]
    pub const fn remaining_ns(self, now_ns: u64) -> u64 {
        self.deadline_ns.saturating_sub(now_ns)
    }

    /// Checks whether `now_ns` has reached or exceeded the deadline.
    pub const fn check(self, now_ns: u64) -> Result<(), PolicyError> {
        if now_ns >= self.deadline_ns {
            Err(PolicyError::Timeout {
                deadline_ns: self.deadline_ns,
                observed_ns: now_ns,
            })
        } else {
            Ok(())
        }
    }
}

/// Port-edge `@timeout(d)` policy over an injected [`PolicyClock`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TimeoutPolicy {
    duration_ns: u64,
}

impl TimeoutPolicy {
    /// Creates a `@timeout(d)` policy requiring `duration_ns >= 1`.
    pub const fn new(duration_ns: u64) -> Result<Self, PolicyError> {
        if duration_ns == 0 {
            return Err(PolicyError::InvalidConfig {
                detail: "timeout duration must be strictly positive",
            });
        }
        Ok(Self { duration_ns })
    }

    /// Configured timeout duration in nanoseconds.
    #[must_use]
    pub const fn duration_ns(self) -> u64 {
        self.duration_ns
    }

    /// Anchors a concrete [`Deadline`] from `now_ns`.
    #[must_use]
    pub const fn start_deadline(self, now_ns: u64) -> Deadline {
        Deadline::at_ns(now_ns.saturating_add(self.duration_ns))
    }

    /// Runs `op` under this timeout policy, enforcing the deadline before and after `op`.
    pub fn execute<T, C: PolicyClock>(
        self,
        clock: &mut C,
        op: impl FnOnce(&mut C, Deadline) -> Result<T, PolicyError>,
    ) -> Result<T, PolicyError> {
        let deadline = self.start_deadline(clock.now_monotonic_ns());
        let val = op(clock, deadline)?;
        deadline.check(clock.now_monotonic_ns())?;
        Ok(val)
    }
}

/// Deterministic state of a [`CircuitBreaker`] (`design/05-05 §6.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BreakerState {
    /// Normal operation counting consecutive failures.
    Closed {
        /// Number of consecutive failures observed since the last success.
        consecutive_failures: u32,
    },
    /// Fast-failing all calls until `open_duration_ns` elapses from `opened_at_ns`.
    Open {
        /// Monotonic nanosecond timestamp when the breaker tripped open.
        opened_at_ns: u64,
    },
    /// Cooldown elapsed; one probe call is in flight to decide close vs re-open.
    HalfOpen,
}

/// Zero-allocation `O(1)` circuit breaker (`breaker(failures:, open:)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CircuitBreaker {
    failure_threshold: u32,
    open_duration_ns: u64,
    state: BreakerState,
}

impl CircuitBreaker {
    /// Creates a closed circuit breaker tripping after `failure_threshold >= 1`
    /// consecutive failures and staying open for `open_duration_ns >= 1`.
    pub const fn new(failure_threshold: u32, open_duration_ns: u64) -> Result<Self, PolicyError> {
        if failure_threshold == 0 || open_duration_ns == 0 {
            return Err(PolicyError::InvalidConfig {
                detail: "circuit breaker threshold and open duration must be positive",
            });
        }
        Ok(Self {
            failure_threshold,
            open_duration_ns,
            state: BreakerState::Closed {
                consecutive_failures: 0,
            },
        })
    }

    /// Current breaker state.
    #[must_use]
    pub const fn state(&self) -> BreakerState {
        self.state
    }

    /// Configured consecutive-failure trip threshold.
    #[must_use]
    pub const fn failure_threshold(&self) -> u32 {
        self.failure_threshold
    }

    /// Configured open cooldown duration in nanoseconds.
    #[must_use]
    pub const fn open_duration_ns(&self) -> u64 {
        self.open_duration_ns
    }

    /// Checks whether a request is permitted at monotonic timestamp `now_ns`.
    ///
    /// Transitions `Open -> HalfOpen` once `open_duration_ns` has elapsed,
    /// admitting a single probe while rejecting concurrent callers with `#breakerOpen`.
    pub const fn allow_request(&mut self, now_ns: u64) -> Result<(), PolicyError> {
        match self.state {
            BreakerState::Closed { .. } => Ok(()),
            BreakerState::Open { opened_at_ns } => {
                let elapsed = now_ns.saturating_sub(opened_at_ns);
                if elapsed >= self.open_duration_ns {
                    self.state = BreakerState::HalfOpen;
                    Ok(())
                } else {
                    Err(PolicyError::BreakerOpen {
                        retry_after_ns: self.open_duration_ns - elapsed,
                    })
                }
            }
            BreakerState::HalfOpen => Err(PolicyError::BreakerOpen { retry_after_ns: 0 }),
        }
    }

    /// Records a successful call, closing the breaker and resetting the failure streak.
    pub const fn record_success(&mut self) {
        self.state = BreakerState::Closed {
            consecutive_failures: 0,
        };
    }

    /// Records a failed call at `now_ns`, tripping or re-opening the breaker as needed.
    pub const fn record_failure(&mut self, now_ns: u64) {
        match self.state {
            BreakerState::Closed {
                consecutive_failures,
            } => {
                let next = consecutive_failures.saturating_add(1);
                if next >= self.failure_threshold {
                    self.state = BreakerState::Open {
                        opened_at_ns: now_ns,
                    };
                } else {
                    self.state = BreakerState::Closed {
                        consecutive_failures: next,
                    };
                }
            }
            BreakerState::HalfOpen | BreakerState::Open { .. } => {
                self.state = BreakerState::Open {
                    opened_at_ns: now_ns,
                };
            }
        }
    }
}

/// Runtime `idempotentWrite` policy descriptor enforced by `retry` and `hedge`
/// combinators (`design/05-09 §§2, 4.1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct WriteIdempotencyPolicy {
    /// `true` iff the wrapped operation mutates external state (`writesExternal`).
    pub writes_external: bool,
    /// `true` iff repeated execution with identical inputs satisfies `1 == 2`.
    pub idempotent_write: bool,
    /// `true` iff the caller supplied an explicit deduplicating idempotency-key witness.
    pub has_idempotency_key: bool,
}

impl WriteIdempotencyPolicy {
    /// Pure or read-only operation (`writesExternal == false`, vacuously retry-safe).
    pub const PURE: Self = Self {
        writes_external: false,
        idempotent_write: true,
        has_idempotency_key: false,
    };

    /// Idempotent external write (`writesExternal == true, idempotentWrite == true`).
    pub const IDEMPOTENT_WRITE: Self = Self {
        writes_external: true,
        idempotent_write: true,
        has_idempotency_key: false,
    };

    /// Non-idempotent external write (`writesExternal == true, idempotentWrite == false`).
    pub const NON_IDEMPOTENT_WRITE: Self = Self {
        writes_external: true,
        idempotent_write: false,
        has_idempotency_key: false,
    };

    /// Attaches an explicit deduplicating idempotency-key witness to this policy.
    #[must_use]
    pub const fn with_idempotency_key(mut self) -> Self {
        self.has_idempotency_key = true;
        self
    }

    /// Returns `true` in `O(1)` (zero allocation) iff `retry` / `hedge` is permitted.
    #[must_use]
    pub const fn allows_retry_or_hedge(self) -> bool {
        !self.writes_external || self.idempotent_write || self.has_idempotency_key
    }

    /// Validates `retry` or `hedge` legality, failing closed with
    /// [`PolicyError::NonIdempotentRetry`] on non-idempotent writes lacking a key witness.
    pub fn check_policy(self, policy_kind: &'static str) -> Result<(), PolicyError> {
        if self.allows_retry_or_hedge() {
            Ok(())
        } else {
            Err(PolicyError::NonIdempotentRetry {
                policy_kind,
                detail: format!(
                    "`{policy_kind}` requires `idempotentWrite == true` or an explicit \
                     idempotency-key witness on `writesExternal` operations"
                ),
            })
        }
    }
}

pub(crate) const fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

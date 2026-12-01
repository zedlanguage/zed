//! Heartbeat promotion modes, deterministic mock/manual clock handle, validated
//! scheduler configuration, and atomic observability counters.
//!
//! Zero process globals: every [`HeartbeatClockHandle`] and [`HeartbeatConfig`]
//! belongs strictly to its [`HeartbeatScheduler`](crate::HeartbeatScheduler)
//! instance.

use std::cell::Cell;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use thiserror::Error;

use crate::heartbeat_deque::{DequeError, MIN_DEQUE_CAPACITY};

/// Hard upper bound on worker threads per [`HeartbeatScheduler`](crate::HeartbeatScheduler).
pub const MAX_HEARTBEAT_WORKERS: usize = 256;

/// Default wall-clock heartbeat promotion interval (`100 µs`, `design/05-05 §2`).
pub const DEFAULT_HEARTBEAT_INTERVAL: Duration = Duration::from_micros(100);

/// Default local join-tick stride between wall-clock polls in [`HeartbeatMode::Timed`].
pub const DEFAULT_TIMED_CHECK_STRIDE: u64 = 64;

/// Default bounded unfolding depth `k` capping speculative parallel fanout.
pub const DEFAULT_MAX_UNFOLDING_DEPTH: usize = 64;

/// Default initial per-worker Chase–Lev deque capacity.
pub const DEFAULT_INITIAL_DEQUE_CAP: usize = 64;

/// Default maximum per-worker Chase–Lev deque capacity.
pub const DEFAULT_MAX_DEQUE_CAP: usize = 65_536;

/// Heartbeat promotion policy controlling when sequential tasks are promoted
/// into stealable Chase–Lev deque entries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HeartbeatMode {
    /// Real wall-clock promotion polling `Instant::now()` amortized every
    /// `check_stride` local join ticks and promoting once per `interval`.
    Timed {
        /// Minimum wall-clock duration between promotions on a worker.
        interval: Duration,
        /// Local join-tick stride between clock reads (`>= 1`).
        check_stride: u64,
    },
    /// 100% deterministic tick-counter mode: zero wall-clock syscalls,
    /// promoting strictly once every `ticks_per_pulse` local join ticks.
    DeterministicTicks {
        /// Number of join ticks per promotion pulse (`>= 1`).
        ticks_per_pulse: u64,
    },
    /// Explicit manual / mock-clock mode: promotes strictly when driven via
    /// [`HeartbeatClockHandle::pulse`] or [`HeartbeatClockHandle::advance_by`].
    Manual {
        /// Mock-clock interval used by [`HeartbeatClockHandle::advance_by`].
        interval: Duration,
    },
}

impl Default for HeartbeatMode {
    fn default() -> Self {
        Self::Timed {
            interval: DEFAULT_HEARTBEAT_INTERVAL,
            check_stride: DEFAULT_TIMED_CHECK_STRIDE,
        }
    }
}

/// Validated configuration for [`HeartbeatScheduler`](crate::HeartbeatScheduler).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HeartbeatConfig {
    /// Total execution concurrency (`1` = cooperative single-thread with zero
    /// spawned background threads; `P >= 2` spawns `P - 1` background workers).
    pub worker_count: usize,
    /// Promotion timing mode (timed, deterministic ticks, or manual mock clock).
    pub mode: HeartbeatMode,
    /// Initial per-worker Chase–Lev deque ring capacity (power of two `>= 4`).
    pub initial_deque_capacity: usize,
    /// Maximum per-worker Chase–Lev deque ring capacity (power of two).
    pub max_deque_capacity: usize,
    /// Bounded unfolding depth `k` capping active promoted nesting per worker.
    pub max_unfolding_depth: usize,
}

impl Default for HeartbeatConfig {
    fn default() -> Self {
        Self {
            worker_count: 1,
            mode: HeartbeatMode::default(),
            initial_deque_capacity: DEFAULT_INITIAL_DEQUE_CAP,
            max_deque_capacity: DEFAULT_MAX_DEQUE_CAP,
            max_unfolding_depth: DEFAULT_MAX_UNFOLDING_DEPTH,
        }
    }
}

impl HeartbeatConfig {
    /// Creates a configuration with `worker_count` total concurrency and default
    /// `100 µs` timed heartbeat promotion.
    #[must_use]
    pub fn with_workers(worker_count: usize) -> Self {
        Self {
            worker_count,
            ..Self::default()
        }
    }

    /// Creates a deterministic tick-driven configuration with zero wall-clock syscalls.
    #[must_use]
    pub fn deterministic(worker_count: usize, ticks_per_pulse: u64) -> Self {
        Self {
            worker_count,
            mode: HeartbeatMode::DeterministicTicks { ticks_per_pulse },
            ..Self::default()
        }
    }

    /// Creates a manual mock-clock configuration for exact deterministic unit tests.
    #[must_use]
    pub fn manual(worker_count: usize, interval: Duration) -> Self {
        Self {
            worker_count,
            mode: HeartbeatMode::Manual { interval },
            ..Self::default()
        }
    }

    /// Validates all configuration invariants before spawning any worker threads.
    pub fn validate(&self) -> Result<(), HeartbeatError> {
        if self.worker_count == 0 || self.worker_count > MAX_HEARTBEAT_WORKERS {
            return Err(HeartbeatError::InvalidConfig {
                reason: "worker_count must be in 1..=256",
            });
        }
        if self.initial_deque_capacity < MIN_DEQUE_CAPACITY
            || !self.initial_deque_capacity.is_power_of_two()
            || !self.max_deque_capacity.is_power_of_two()
            || self.initial_deque_capacity > self.max_deque_capacity
        {
            return Err(HeartbeatError::Deque(DequeError::InvalidCapacity {
                initial: self.initial_deque_capacity,
                max: self.max_deque_capacity,
            }));
        }
        if self.max_unfolding_depth == 0 {
            return Err(HeartbeatError::InvalidConfig {
                reason: "max_unfolding_depth must be >= 1",
            });
        }
        match self.mode {
            HeartbeatMode::Timed {
                interval,
                check_stride,
            } => {
                if interval.is_zero() || check_stride == 0 {
                    return Err(HeartbeatError::InvalidConfig {
                        reason: "Timed mode requires non-zero interval and check_stride >= 1",
                    });
                }
            }
            HeartbeatMode::DeterministicTicks { ticks_per_pulse } => {
                if ticks_per_pulse == 0 {
                    return Err(HeartbeatError::InvalidConfig {
                        reason: "DeterministicTicks mode requires ticks_per_pulse >= 1",
                    });
                }
            }
            HeartbeatMode::Manual { interval } => {
                if interval.is_zero() {
                    return Err(HeartbeatError::InvalidConfig {
                        reason: "Manual mode requires non-zero interval",
                    });
                }
            }
        }
        Ok(())
    }
}

/// Error returned by checked heartbeat scheduler creation or deque operations.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum HeartbeatError {
    /// One or more [`HeartbeatConfig`] parameters violated scheduler invariants.
    #[error("invalid heartbeat scheduler config: {reason}")]
    InvalidConfig {
        /// Explanation of the rejected parameter.
        reason: &'static str,
    },
    /// Underlying Chase–Lev deque validation or bounded-capacity failure.
    #[error(transparent)]
    Deque(#[from] DequeError),
    /// OS rejected background worker thread creation; already-spawned workers were joined cleanly.
    #[error("failed to spawn heartbeat worker thread: {message}")]
    ThreadSpawn {
        /// Underlying OS error message.
        message: String,
    },
}

/// Immutable snapshot of scheduler execution and heartbeat promotion counters.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct HeartbeatStats {
    /// Total fork-join sites executed (`inline_joins + promoted_tasks`).
    pub total_joins: u64,
    /// Fork-join sites executed purely sequentially inline (zero deque traffic).
    pub inline_joins: u64,
    /// Fork-join right branches promoted onto a stealable deque or injector.
    pub promoted_tasks: u64,
    /// Promoted tasks stolen and executed by another worker thread.
    pub stolen_tasks: u64,
    /// Promoted tasks reclaimed locally without being stolen.
    pub local_popped_tasks: u64,
    /// Total heartbeat promotion pulses observed.
    pub heartbeats_fired: u64,
    /// Panics caught inside promoted worker tasks and propagated to callers.
    pub panics_caught: u64,
}

/// Shared atomic statistics owned by one scheduler instance.
pub(crate) struct AtomicHeartbeatStats {
    pub(crate) total_joins: AtomicU64,
    pub(crate) inline_joins: AtomicU64,
    pub(crate) promoted_tasks: AtomicU64,
    pub(crate) stolen_tasks: AtomicU64,
    pub(crate) local_popped_tasks: AtomicU64,
    pub(crate) heartbeats_fired: AtomicU64,
    pub(crate) panics_caught: AtomicU64,
}

impl AtomicHeartbeatStats {
    pub(crate) const fn new() -> Self {
        Self {
            total_joins: AtomicU64::new(0),
            inline_joins: AtomicU64::new(0),
            promoted_tasks: AtomicU64::new(0),
            stolen_tasks: AtomicU64::new(0),
            local_popped_tasks: AtomicU64::new(0),
            heartbeats_fired: AtomicU64::new(0),
            panics_caught: AtomicU64::new(0),
        }
    }

    pub(crate) fn snapshot(&self) -> HeartbeatStats {
        HeartbeatStats {
            total_joins: self.total_joins.load(Ordering::Relaxed),
            inline_joins: self.inline_joins.load(Ordering::Relaxed),
            promoted_tasks: self.promoted_tasks.load(Ordering::Relaxed),
            stolen_tasks: self.stolen_tasks.load(Ordering::Relaxed),
            local_popped_tasks: self.local_popped_tasks.load(Ordering::Relaxed),
            heartbeats_fired: self.heartbeats_fired.load(Ordering::Relaxed),
            panics_caught: self.panics_caught.load(Ordering::Relaxed),
        }
    }
}

/// Shared instance-scoped manual/mock heartbeat clock state (zero process globals).
pub(crate) struct SharedClock {
    /// Remaining promotion credits granted by manual pulses or mock time advance.
    credits: AtomicU64,
    /// Total manual/mock pulses emitted so far.
    pulses_emitted: AtomicU64,
    /// Mock clock elapsed nanoseconds (for `advance_by`).
    mock_elapsed_ns: AtomicU64,
    /// Mock clock remainder nanoseconds below one `interval`.
    mock_rem_ns: AtomicU64,
    /// Interval in nanoseconds for [`HeartbeatMode::Manual`].
    manual_interval_ns: u64,
    /// Shared tick counter used by external `Scheduler::join` calls.
    external_ticks: AtomicU64,
    /// Reference epoch for external `Scheduler::join` calls in `Timed` mode.
    start: Instant,
    /// Last external timed promotion timestamp (nanoseconds since `start`).
    external_last_pulse_ns: AtomicU64,
}

impl SharedClock {
    pub(crate) fn new(mode: HeartbeatMode) -> Self {
        let manual_interval_ns = match mode {
            HeartbeatMode::Manual { interval } | HeartbeatMode::Timed { interval, .. } => {
                u64::try_from(interval.as_nanos())
                    .unwrap_or(u64::MAX)
                    .max(1)
            }
            HeartbeatMode::DeterministicTicks { .. } => 1,
        };
        Self {
            credits: AtomicU64::new(0),
            pulses_emitted: AtomicU64::new(0),
            mock_elapsed_ns: AtomicU64::new(0),
            mock_rem_ns: AtomicU64::new(0),
            manual_interval_ns,
            external_ticks: AtomicU64::new(0),
            start: Instant::now(),
            external_last_pulse_ns: AtomicU64::new(0),
        }
    }

    /// Attempts to consume one pending manual/mock promotion credit.
    pub(crate) fn try_consume_credit(&self) -> bool {
        let mut cur = self.credits.load(Ordering::Acquire);
        while cur > 0 {
            match self.credits.compare_exchange_weak(
                cur,
                cur - 1,
                Ordering::AcqRel,
                Ordering::Relaxed,
            ) {
                Ok(_) => return true,
                Err(actual) => cur = actual,
            }
        }
        false
    }

    pub(crate) fn next_external_tick(&self) -> u64 {
        self.external_ticks.fetch_add(1, Ordering::Relaxed) + 1
    }

    pub(crate) fn try_advance_external_timed(&self, interval: Duration) -> bool {
        let now_ns = u64::try_from(self.start.elapsed().as_nanos()).unwrap_or(u64::MAX);
        let interval_ns = u64::try_from(interval.as_nanos())
            .unwrap_or(u64::MAX)
            .max(1);
        let prev = self.external_last_pulse_ns.load(Ordering::Relaxed);
        if now_ns.saturating_sub(prev) < interval_ns {
            return false;
        }
        self.external_last_pulse_ns
            .compare_exchange(prev, now_ns, Ordering::AcqRel, Ordering::Relaxed)
            .is_ok()
    }
}

/// Explicit handle driving a [`HeartbeatMode::Manual`] mock clock deterministically.
#[derive(Clone)]
pub struct HeartbeatClockHandle {
    shared: Arc<SharedClock>,
}

impl HeartbeatClockHandle {
    pub(crate) fn new(shared: Arc<SharedClock>) -> Self {
        Self { shared }
    }

    /// Emits a single heartbeat promotion pulse immediately.
    pub fn pulse(&self) {
        self.pulse_n(1);
    }

    /// Emits `count` heartbeat promotion pulses immediately.
    pub fn pulse_n(&self, count: u64) {
        if count == 0 {
            return;
        }
        self.shared.credits.fetch_add(count, Ordering::Release);
        self.shared
            .pulses_emitted
            .fetch_add(count, Ordering::Relaxed);
    }

    /// Advances the deterministic mock clock by `delta`, emitting one pulse for
    /// each complete configured `interval` crossed.
    ///
    /// Returns the number of new pulses emitted by this advance.
    pub fn advance_by(&self, delta: Duration) -> u64 {
        let add_ns = u64::try_from(delta.as_nanos()).unwrap_or(u64::MAX);
        self.shared
            .mock_elapsed_ns
            .fetch_add(add_ns, Ordering::Relaxed);
        let interval = self.shared.manual_interval_ns;
        let mut cur_rem = self.shared.mock_rem_ns.load(Ordering::Relaxed);
        loop {
            let total = cur_rem.saturating_add(add_ns);
            let pulses = total / interval;
            let next_rem = total % interval;
            match self.shared.mock_rem_ns.compare_exchange_weak(
                cur_rem,
                next_rem,
                Ordering::AcqRel,
                Ordering::Relaxed,
            ) {
                Ok(_) => {
                    self.pulse_n(pulses);
                    return pulses;
                }
                Err(actual) => cur_rem = actual,
            }
        }
    }

    /// Returns total pulses emitted via [`Self::pulse`], [`Self::pulse_n`], or
    /// [`Self::advance_by`].
    #[must_use]
    pub fn pulse_count(&self) -> u64 {
        self.shared.pulses_emitted.load(Ordering::Relaxed)
    }

    /// Returns pending unconsumed promotion credits.
    #[must_use]
    pub fn pending_credits(&self) -> u64 {
        self.shared.credits.load(Ordering::Acquire)
    }

    /// Returns cumulative mock time advanced via [`Self::advance_by`].
    #[must_use]
    pub fn mock_elapsed(&self) -> Duration {
        Duration::from_nanos(self.shared.mock_elapsed_ns.load(Ordering::Relaxed))
    }
}

/// Per-worker non-atomic local heartbeat state (`!Sync`, zero contention on fast path).
pub(crate) struct LocalHeartbeat {
    ticks: Cell<u64>,
    last_pulse: Cell<Instant>,
    unfolding_depth: Cell<usize>,
}

impl LocalHeartbeat {
    pub(crate) fn new() -> Self {
        Self {
            ticks: Cell::new(0),
            last_pulse: Cell::new(Instant::now()),
            unfolding_depth: Cell::new(0),
        }
    }

    #[inline]
    pub(crate) fn depth(&self) -> usize {
        self.unfolding_depth.get()
    }

    #[inline]
    pub(crate) fn inc_depth(&self) {
        self.unfolding_depth.set(self.unfolding_depth.get() + 1);
    }

    #[inline]
    pub(crate) fn dec_depth(&self) {
        self.unfolding_depth
            .set(self.unfolding_depth.get().saturating_sub(1));
    }

    /// Advances the local tick counter and returns `true` iff a heartbeat
    /// promotion pulse should fire at this fork-join site.
    pub(crate) fn poll_promote(
        &self,
        mode: HeartbeatMode,
        clock: &SharedClock,
        use_external_tick: bool,
    ) -> bool {
        let tick = if use_external_tick {
            clock.next_external_tick()
        } else {
            let next = self.ticks.get().wrapping_add(1);
            self.ticks.set(next);
            next
        };
        match mode {
            HeartbeatMode::Timed {
                interval,
                check_stride,
            } => {
                if !tick.is_multiple_of(check_stride) {
                    return false;
                }
                if use_external_tick {
                    return clock.try_advance_external_timed(interval);
                }
                let now = Instant::now();
                if now.duration_since(self.last_pulse.get()) >= interval {
                    self.last_pulse.set(now);
                    true
                } else {
                    false
                }
            }
            HeartbeatMode::DeterministicTicks { ticks_per_pulse } => {
                tick.is_multiple_of(ticks_per_pulse)
            }
            HeartbeatMode::Manual { .. } => clock.try_consume_credit(),
        }
    }
}

//! Deterministic virtual [`TestClockRt`] and composable [`TestAspectRunner`]
//! runtime helpers for `R9-02c/eop-workflows` and `zedc test` integration.
//!
//! - Strictly deterministic `(fire_at_ms, timer_id)` min-heap firing (`O(log T)`).
//! - Cooperative cancellation integration with [`CancelToken`] (cancelled timers
//!   never fire and wake immediately as [`TimerPoll::Cancelled`]).
//! - Fail-closed `#clockHang` detection when polls advance with no virtual time
//!   progress while pending timers remain active.
//! - Composable `timeout`, `repeat`, and deterministic SplitMix64 `seeded` test aspects.

#![forbid(unsafe_code)]

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use thiserror::Error;

use super::CancelToken;
pub use super::test_aspect_rt::{
    TestAspect, TestAspectCtx, TestAspectError, TestAspectReport, TestAspectRunner,
};

/// Canonical runtime failure atom string emitted when virtual time hangs.
pub const EOP_ATOM_CLOCK_HANG: &str = "#clockHang";

/// Default maximum consecutive no-progress polls before firing `#clockHang`.
pub const DEFAULT_HANG_POLL_THRESHOLD: u32 = 1_000;

/// Monotonic identifier assigned to a scheduled timer on [`TestClockRt`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TimerId(pub u64);

/// Record of one timer fired by [`TestClockRt::adjust_ms`] or [`TestClockRt::adjust_to_next`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FiredTimer {
    /// Fired timer identifier.
    pub id: TimerId,
    /// Exact virtual timestamp in milliseconds at which the timer fired.
    pub fire_at_ms: u64,
}

/// Immediate observation returned by [`TestClockRt::poll_timer`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TimerPoll {
    /// Timer has not yet reached `fire_at_ms`.
    Pending {
        /// Remaining virtual milliseconds until firing.
        remaining_ms: u64,
    },
    /// Timer fired at `fired_at_ms`.
    Fired {
        /// Exact virtual firing timestamp in milliseconds.
        fired_at_ms: u64,
    },
    /// Timer was cancelled directly or via its attached [`CancelToken`].
    Cancelled,
}

/// Typed failure emitted by [`TestClockRt`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum TestClockError {
    /// Virtual clock stalled without `adjust_ms` progress while timers waited (`#clockHang`).
    #[error(
        "{EOP_ATOM_CLOCK_HANG}: virtual clock stuck at {now_ms}ms after {polls} idle polls \
         (next timer at {next_fire_at_ms}ms)"
    )]
    ClockHang {
        /// Current virtual clock timestamp in milliseconds.
        now_ms: u64,
        /// Earliest pending uncancelled timer deadline in milliseconds.
        next_fire_at_ms: u64,
        /// Number of consecutive idle polls observed.
        polls: u32,
    },
    /// Requested timer identifier does not belong to this clock.
    #[error("unknown virtual timer id {0:?}")]
    UnknownTimer(TimerId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct ScheduledTimer {
    fire_at_ms: u64,
    id: TimerId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TimerStatus {
    Pending { fire_at_ms: u64 },
    Fired { fired_at_ms: u64 },
    Cancelled,
}

struct TimerSlot {
    status: TimerStatus,
    token: Option<CancelToken>,
}

/// Deterministic virtual test clock with `(fire_at_ms, timer_id)` heap ordering
/// and `#clockHang` detection.
pub struct TestClockRt {
    now_ms: u64,
    heap: BinaryHeap<Reverse<ScheduledTimer>>,
    slots: Vec<TimerSlot>,
    active_pending: usize,
    hang_poll_threshold: u32,
    idle_polls: u32,
}

impl Default for TestClockRt {
    fn default() -> Self {
        Self::new()
    }
}

impl TestClockRt {
    /// Creates a fresh virtual clock starting at `0ms`.
    #[must_use]
    pub fn new() -> Self {
        Self::with_start_ms(0)
    }

    /// Creates a fresh virtual clock starting at `start_ms`.
    #[must_use]
    pub fn with_start_ms(start_ms: u64) -> Self {
        Self {
            now_ms: start_ms,
            heap: BinaryHeap::new(),
            slots: Vec::new(),
            active_pending: 0,
            hang_poll_threshold: DEFAULT_HANG_POLL_THRESHOLD,
            idle_polls: 0,
        }
    }

    /// Configures the consecutive no-progress poll limit before `#clockHang` triggers.
    ///
    /// Clamps `0` to `1` so hang detection always stays fail-closed.
    #[must_use]
    pub const fn with_hang_threshold(mut self, threshold: u32) -> Self {
        self.hang_poll_threshold = if threshold == 0 { 1 } else { threshold };
        self
    }

    /// Returns the current virtual clock timestamp in milliseconds (`O(1)`).
    #[inline]
    #[must_use]
    pub const fn now_ms(&self) -> u64 {
        self.now_ms
    }

    /// Returns the number of scheduled timers not yet fired or cancelled (`O(1)`).
    #[inline]
    #[must_use]
    pub const fn pending_count(&self) -> usize {
        self.active_pending
    }

    /// Schedules a timer firing at `now_ms + delay_ms`, optionally linked to `token`.
    ///
    /// If `token` is already cancelled, the timer starts in [`TimerPoll::Cancelled`]
    /// and is never inserted into the timer heap.
    pub fn schedule_after(&mut self, delay_ms: u64, token: Option<CancelToken>) -> TimerId {
        let id = TimerId((self.slots.len() as u64).saturating_add(1));
        if token.as_ref().is_some_and(CancelToken::is_cancelled) {
            self.slots.push(TimerSlot {
                status: TimerStatus::Cancelled,
                token,
            });
            return id;
        }
        let fire_at_ms = self.now_ms.saturating_add(delay_ms);
        self.slots.push(TimerSlot {
            status: TimerStatus::Pending { fire_at_ms },
            token,
        });
        self.heap.push(Reverse(ScheduledTimer { fire_at_ms, id }));
        self.active_pending = self.active_pending.saturating_add(1);
        self.idle_polls = 0;
        id
    }

    /// Explicitly cancels timer `id`, returning `true` iff it transitioned from pending.
    pub fn cancel_timer(&mut self, id: TimerId) -> bool {
        let Some(slot) = self.slot_mut(id) else {
            return false;
        };
        if matches!(slot.status, TimerStatus::Pending { .. }) {
            slot.status = TimerStatus::Cancelled;
            self.active_pending = self.active_pending.saturating_sub(1);
            true
        } else {
            false
        }
    }

    /// Advances virtual time by `delta_ms` and fires all due uncancelled timers
    /// in strictly ascending `(fire_at_ms, timer_id)` order.
    pub fn adjust_ms(&mut self, delta_ms: u64) -> Vec<FiredTimer> {
        self.now_ms = self.now_ms.saturating_add(delta_ms);
        self.idle_polls = 0;
        let mut fired = Vec::new();
        while let Some(&Reverse(top)) = self.heap.peek() {
            if top.fire_at_ms > self.now_ms {
                break;
            }
            let _ = self.heap.pop();
            if self.try_fire_slot(top.id, top.fire_at_ms) {
                fired.push(FiredTimer {
                    id: top.id,
                    fire_at_ms: top.fire_at_ms,
                });
            }
        }
        fired
    }

    /// Jumps virtual time directly to the earliest live pending timer and fires it.
    pub fn adjust_to_next(&mut self) -> Option<FiredTimer> {
        while let Some(Reverse(top)) = self.heap.pop() {
            let Some(idx) = self.live_pending_index(top.id) else {
                continue;
            };
            if top.fire_at_ms > self.now_ms {
                self.now_ms = top.fire_at_ms;
            }
            self.idle_polls = 0;
            self.slots[idx].status = TimerStatus::Fired {
                fired_at_ms: top.fire_at_ms,
            };
            self.active_pending = self.active_pending.saturating_sub(1);
            return Some(FiredTimer {
                id: top.id,
                fire_at_ms: top.fire_at_ms,
            });
        }
        None
    }

    /// Returns the earliest live uncancelled pending timer deadline, pruning stale heap roots.
    pub fn next_pending_fire_ms(&mut self) -> Option<u64> {
        while let Some(&Reverse(top)) = self.heap.peek() {
            if self.live_pending_index(top.id).is_some() {
                return Some(top.fire_at_ms);
            }
            let _ = self.heap.pop();
        }
        None
    }

    /// Polls timer `id`, immediately reporting cancellation or firing if due,
    /// and checking for `#clockHang` when stuck without virtual time progress.
    pub fn poll_timer(&mut self, id: TimerId) -> Result<TimerPoll, TestClockError> {
        let Some(idx) = id.0.checked_sub(1).map(|v| v as usize) else {
            return Err(TestClockError::UnknownTimer(id));
        };
        if idx >= self.slots.len() {
            return Err(TestClockError::UnknownTimer(id));
        }
        self.sync_slot_token(idx);
        match self.slots[idx].status {
            TimerStatus::Cancelled => Ok(TimerPoll::Cancelled),
            TimerStatus::Fired { fired_at_ms } => Ok(TimerPoll::Fired { fired_at_ms }),
            TimerStatus::Pending { fire_at_ms } => {
                if self.now_ms >= fire_at_ms {
                    self.slots[idx].status = TimerStatus::Fired {
                        fired_at_ms: fire_at_ms,
                    };
                    self.active_pending = self.active_pending.saturating_sub(1);
                    Ok(TimerPoll::Fired {
                        fired_at_ms: fire_at_ms,
                    })
                } else {
                    self.record_idle_poll(fire_at_ms)?;
                    Ok(TimerPoll::Pending {
                        remaining_ms: fire_at_ms - self.now_ms,
                    })
                }
            }
        }
    }

    /// Records one cooperative poll step and returns [`TestClockError::ClockHang`]
    /// if the threshold is reached while uncancelled timers remain pending.
    pub fn check_hang(&mut self) -> Result<(), TestClockError> {
        let Some(next_fire_at_ms) = self.next_pending_fire_ms() else {
            self.idle_polls = 0;
            return Ok(());
        };
        self.record_idle_poll(next_fire_at_ms)
    }

    fn record_idle_poll(&mut self, next_fire_at_ms: u64) -> Result<(), TestClockError> {
        self.idle_polls = self.idle_polls.saturating_add(1);
        if self.idle_polls >= self.hang_poll_threshold {
            return Err(TestClockError::ClockHang {
                now_ms: self.now_ms,
                next_fire_at_ms,
                polls: self.idle_polls,
            });
        }
        Ok(())
    }

    fn slot_mut(&mut self, id: TimerId) -> Option<&mut TimerSlot> {
        let idx = id.0.checked_sub(1)? as usize;
        self.slots.get_mut(idx)
    }

    fn sync_slot_token(&mut self, idx: usize) {
        let cancelled = matches!(self.slots[idx].status, TimerStatus::Pending { .. })
            && self.slots[idx]
                .token
                .as_ref()
                .is_some_and(CancelToken::is_cancelled);
        if cancelled {
            self.slots[idx].status = TimerStatus::Cancelled;
            self.active_pending = self.active_pending.saturating_sub(1);
        }
    }

    fn live_pending_index(&mut self, id: TimerId) -> Option<usize> {
        let idx = id.0.checked_sub(1)? as usize;
        self.sync_slot_token(idx);
        matches!(self.slots[idx].status, TimerStatus::Pending { .. }).then_some(idx)
    }

    fn try_fire_slot(&mut self, id: TimerId, fire_at_ms: u64) -> bool {
        let Some(idx) = self.live_pending_index(id) else {
            return false;
        };
        self.slots[idx].status = TimerStatus::Fired {
            fired_at_ms: fire_at_ms,
        };
        self.active_pending = self.active_pending.saturating_sub(1);
        true
    }
}

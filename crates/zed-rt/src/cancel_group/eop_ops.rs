//! Structured EOP cancellation hooks (`on_interrupt`) and cancellable delays
//! (`delay_virtual`, `delay_monotonic`) over [`CancelGroup`] and [`CancelToken`]
//! (`R9-02c/eop-workflows`, `design/05-05 §3.4(3)`).
//!
//! Re-exports N-way structured `race` combinators (`race_serial`, `race_virtual`,
//! `race_parallel`, `race_owned_words`).

#![forbid(unsafe_code)]

use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, Mutex, PoisonError};
use std::time::{Duration, Instant};

use thiserror::Error;

pub use super::eop_race::{
    RaceBranchResult, RaceOutcome, race_owned_words, race_parallel, race_serial,
    race_serial_with_cleanup, race_virtual,
};
use super::test_clock_rt::{TestClockError, TestClockRt, TimerPoll};
use super::{CancelGroup, CancelToken, lock_unpoison};

/// Canonical runtime failure atom string emitted when an operation is cancelled.
pub const EOP_ATOM_CANCELLED: &str = "#cancelled";

/// Typed failure returned by cancellable EOP delay helpers.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum EopCancelError {
    /// Enclosing [`CancelGroup`] or [`CancelToken`] was cancelled (`#cancelled`).
    #[error("{EOP_ATOM_CANCELLED}: operation interrupted by cancellation")]
    Cancelled,
    /// Virtual test clock error (such as `#clockHang`).
    #[error(transparent)]
    Clock(#[from] TestClockError),
}

type InterruptHook = Box<dyn FnOnce() + Send + 'static>;

struct InterruptInner {
    fired: bool,
    next_id: u64,
    hooks: Vec<(u64, InterruptHook)>,
}

/// Lazily allocated interrupt-hook and condition-variable state attached to a
/// [`CancelToken`] only when `on_interrupt` or `delay_monotonic` is used.
pub(super) struct InterruptState {
    mu: Mutex<InterruptInner>,
    cvar: Condvar,
}

impl std::fmt::Debug for InterruptState {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("InterruptState").finish_non_exhaustive()
    }
}

impl InterruptState {
    pub(super) fn new() -> Self {
        Self {
            mu: Mutex::new(InterruptInner {
                fired: false,
                next_id: 1,
                hooks: Vec::new(),
            }),
            cvar: Condvar::new(),
        }
    }

    /// Transitions to fired state, notifies all waiting delays, and executes all
    /// registered hooks strictly once outside the mutex.
    pub(super) fn trigger(&self) {
        let pending = {
            let mut g = lock_unpoison(&self.mu);
            g.fired = true;
            self.cvar.notify_all();
            std::mem::take(&mut g.hooks)
        };
        for (_, hook) in pending {
            hook();
        }
    }

    fn register(
        state: &Arc<Self>,
        cancelled: &AtomicBool,
        hook: InterruptHook,
    ) -> InterruptRegistration {
        let invoked = Arc::new(AtomicBool::new(false));
        let invoked_flag = Arc::clone(&invoked);
        let wrapped: InterruptHook = Box::new(move || {
            invoked_flag.store(true, Ordering::Release);
            hook();
        });
        let hook_id = {
            let mut g = lock_unpoison(&state.mu);
            if g.fired || cancelled.load(Ordering::SeqCst) {
                g.fired = true;
                drop(g);
                wrapped();
                return InterruptRegistration {
                    state: None,
                    hook_id: 0,
                    invoked,
                };
            }
            let id = g.next_id;
            g.next_id = g.next_id.saturating_add(1);
            g.hooks.push((id, wrapped));
            id
        };
        if cancelled.load(Ordering::SeqCst) {
            state.trigger();
        }
        InterruptRegistration {
            state: Some(Arc::clone(state)),
            hook_id,
            invoked,
        }
    }

    fn disarm(&self, hook_id: u64) -> bool {
        let mut g = lock_unpoison(&self.mu);
        if g.fired {
            return false;
        }
        if let Some(pos) = g.hooks.iter().position(|(id, _)| *id == hook_id) {
            let _ = g.hooks.swap_remove(pos);
            true
        } else {
            false
        }
    }

    fn wait_timeout(&self, cancelled: &AtomicBool, duration: Duration) -> DelayOutcome {
        let start = Instant::now();
        let mut guard = lock_unpoison(&self.mu);
        loop {
            if guard.fired || cancelled.load(Ordering::SeqCst) {
                return DelayOutcome::Cancelled {
                    elapsed_ms: start.elapsed().as_millis() as u64,
                };
            }
            let elapsed = start.elapsed();
            let Some(remaining) = duration.checked_sub(elapsed) else {
                let ms = elapsed.as_millis() as u64;
                return DelayOutcome::Completed {
                    elapsed_ms: ms,
                    completed_at_ms: ms,
                };
            };
            let (next_guard, _) = self
                .cvar
                .wait_timeout(guard, remaining)
                .unwrap_or_else(PoisonError::into_inner);
            guard = next_guard;
        }
    }
}

/// Handle for a registered `on_interrupt` finalizer hook.
pub struct InterruptRegistration {
    state: Option<Arc<InterruptState>>,
    hook_id: u64,
    invoked: Arc<AtomicBool>,
}

impl InterruptRegistration {
    /// Returns `true` iff the registered cleanup hook has executed.
    #[inline]
    #[must_use]
    pub fn was_invoked(&self) -> bool {
        self.invoked.load(Ordering::Acquire)
    }

    /// Disarms the hook before cancellation occurs, dropping captured state cleanly.
    ///
    /// Returns `true` iff the hook was removed before firing.
    pub fn disarm(&mut self) -> bool {
        let Some(state) = self.state.take() else {
            return false;
        };
        state.disarm(self.hook_id)
    }
}

/// Outcome of a cancellable virtual or monotonic [`delay_virtual`] / [`delay_monotonic`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DelayOutcome {
    /// Delay elapsed cleanly without cancellation.
    Completed {
        /// Elapsed milliseconds during the delay.
        elapsed_ms: u64,
        /// Final clock timestamp in milliseconds.
        completed_at_ms: u64,
    },
    /// Delay was interrupted by cancellation (`#cancelled`).
    Cancelled {
        /// Elapsed milliseconds before interruption.
        elapsed_ms: u64,
    },
}

impl DelayOutcome {
    /// Returns `true` iff the delay completed without interruption.
    #[inline]
    #[must_use]
    pub const fn is_completed(self) -> bool {
        matches!(self, Self::Completed { .. })
    }

    /// Returns `true` iff the delay woke due to cancellation (`#cancelled`).
    #[inline]
    #[must_use]
    pub const fn is_cancelled(self) -> bool {
        matches!(self, Self::Cancelled { .. })
    }

    /// Returns canonical status atom tag (`"#ok"` or `"#cancelled"`).
    #[inline]
    #[must_use]
    pub const fn atom_tag(self) -> &'static str {
        match self {
            Self::Completed { .. } => "#ok",
            Self::Cancelled { .. } => EOP_ATOM_CANCELLED,
        }
    }
}

impl CancelToken {
    /// Registers a guaranteed strictly-once `on_interrupt` cleanup hook.
    ///
    /// If this token is already cancelled, `hook` executes immediately once.
    pub fn on_interrupt<F>(&self, hook: F) -> InterruptRegistration
    where
        F: FnOnce() + Send + 'static,
    {
        let st = self.interrupt_state();
        InterruptState::register(&st, self.atomic_flag(), Box::new(hook))
    }

    /// Waits up to `duration` on the monotonic clock, waking immediately with
    /// [`DelayOutcome::Cancelled`] (`#cancelled`) when this token cancels.
    #[must_use]
    pub fn delay_monotonic(&self, duration: Duration) -> DelayOutcome {
        delay_monotonic(self, duration)
    }

    /// Executes a deterministic virtual delay against `clock` checked against `self`.
    pub fn delay_virtual(
        &self,
        clock: &mut TestClockRt,
        duration_ms: u64,
    ) -> Result<DelayOutcome, EopCancelError> {
        delay_virtual(self, clock, duration_ms)
    }
}

impl CancelGroup {
    /// Registers a strictly-once `on_interrupt` hook on the group root token.
    pub fn on_interrupt<F>(&self, hook: F) -> InterruptRegistration
    where
        F: FnOnce() + Send + 'static,
    {
        self.root.on_interrupt(hook)
    }

    /// Registers a strictly-once `on_interrupt` hook on a specific `lane`, if in bounds.
    pub fn on_lane_interrupt<F>(&self, lane: usize, hook: F) -> Option<InterruptRegistration>
    where
        F: FnOnce() + Send + 'static,
    {
        self.lanes.get(lane).map(|tok| tok.on_interrupt(hook))
    }

    /// Cancellable monotonic delay bound to this group's root token.
    #[must_use]
    pub fn delay_monotonic(&self, duration: Duration) -> DelayOutcome {
        delay_monotonic(&self.root, duration)
    }

    /// Cancellable virtual delay against `clock` bound to this group's root token.
    pub fn delay_virtual(
        &self,
        clock: &mut TestClockRt,
        duration_ms: u64,
    ) -> Result<DelayOutcome, EopCancelError> {
        delay_virtual(&self.root, clock, duration_ms)
    }
}

/// Runs `body(group)` with a guaranteed strictly-once `on_interrupt` finalizer.
///
/// If `group` is cancelled before or during `body`, `cleanup` executes strictly
/// once; if `body` completes without cancellation, `cleanup` is disarmed cleanly.
/// Always preserves `body`'s exact `Result<T, E>` outcome.
pub fn on_interrupt_scope<T, E, B, C>(group: &CancelGroup, body: B, cleanup: C) -> Result<T, E>
where
    B: FnOnce(&CancelGroup) -> Result<T, E>,
    C: FnOnce() + Send + 'static,
{
    let mut reg = group.on_interrupt(cleanup);
    let outcome = body(group);
    if !group.is_cancelled() {
        let _ = reg.disarm();
    }
    outcome
}

/// Cancellable monotonic delay waking immediately with `#cancelled` on interruption.
#[must_use]
pub fn delay_monotonic(token: &CancelToken, duration: Duration) -> DelayOutcome {
    if token.is_cancelled() {
        return DelayOutcome::Cancelled { elapsed_ms: 0 };
    }
    if duration.is_zero() {
        return DelayOutcome::Completed {
            elapsed_ms: 0,
            completed_at_ms: 0,
        };
    }
    let st = token.interrupt_state();
    st.wait_timeout(token.atomic_flag(), duration)
}

/// Deterministic cancellable virtual delay checked against `token` and [`TestClockRt`].
///
/// Returns `Err(EopCancelError::Cancelled)` (`#cancelled`) immediately if `token`
/// is already cancelled or cancels before the scheduled timer fires.
pub fn delay_virtual(
    token: &CancelToken,
    clock: &mut TestClockRt,
    duration_ms: u64,
) -> Result<DelayOutcome, EopCancelError> {
    if token.is_cancelled() {
        return Err(EopCancelError::Cancelled);
    }
    let start = clock.now_ms();
    if duration_ms == 0 {
        return Ok(DelayOutcome::Completed {
            elapsed_ms: 0,
            completed_at_ms: start,
        });
    }
    let tid = clock.schedule_after(duration_ms, Some(token.clone()));
    let _ = clock.adjust_ms(duration_ms);
    match clock.poll_timer(tid)? {
        TimerPoll::Fired { fired_at_ms } => Ok(DelayOutcome::Completed {
            elapsed_ms: fired_at_ms.saturating_sub(start),
            completed_at_ms: fired_at_ms,
        }),
        TimerPoll::Cancelled | TimerPoll::Pending { .. } => Err(EopCancelError::Cancelled),
    }
}

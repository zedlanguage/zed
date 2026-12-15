//! Multi-threaded heartbeat work-stealing thread pool, Dekker sleep/wake
//! coordination, and explicitly owned [`HeartbeatScheduler`] lifecycle.
//!
//! Zero process globals: all pool state lives inside an explicitly owned
//! [`HeartbeatScheduler`] handle whose `Drop` guarantees every worker thread is
//! woken and joined cleanly (zero orphaned threads).

use std::collections::VecDeque;
use std::ptr::NonNull;
use std::sync::atomic::{AtomicBool, AtomicIsize, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::thread::{self, JoinHandle};

use crate::cancel_group::TaskPriority;
use crate::heartbeat_clock::{
    AtomicHeartbeatStats, HeartbeatClockHandle, HeartbeatConfig, HeartbeatError, HeartbeatMode,
    HeartbeatStats, SharedClock,
};
use crate::heartbeat_ctx::WorkerCtx;
use crate::heartbeat_deque::{RawWorkStealer, RawWorkWorker, Steal, raw_work_deque};
use crate::heartbeat_job::JobHeader;

/// Default native OS stack size (`8 MiB`) allocated for background heartbeat
/// worker threads, matching standard main-thread stack budgets so deep parallel
/// recursion hits [`crate::StackGuard`] cleanly instead of a 2 MiB OS guard page.
pub const DEFAULT_WORKER_STACK_BYTES: usize = 8 * 1024 * 1024;

#[inline]
pub(crate) fn lock_unpoison<T>(mu: &Mutex<T>) -> MutexGuard<'_, T> {
    mu.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Send wrapper for raw stack-pinned job pointers placed in the external injector.
#[derive(Clone, Copy, PartialEq, Eq)]
struct QueuedJob(NonNull<JobHeader>);

#[expect(
    unsafe_code,
    reason = "QueuedJob carries a stack-pinned JobHeader pointer with Send closure payloads"
)]
// SAFETY: Every `QueuedJob` points to a `JobSlot<FB, B>` with `FB: Send, B: Send`,
// kept pinned on the caller's stack until reclaimed or marked `JOB_COMPLETED`.
unsafe impl Send for QueuedJob {}

/// Shared runtime state owned by one [`HeartbeatScheduler`] and its worker threads.
pub(crate) struct PoolState {
    pub(crate) config: HeartbeatConfig,
    pub(crate) clock: Arc<SharedClock>,
    pub(crate) stats: AtomicHeartbeatStats,
    stealers: Vec<RawWorkStealer>,
    external_deque: Mutex<Option<RawWorkWorker>>,
    injector: Mutex<VecDeque<QueuedJob>>,
    injector_len: AtomicUsize,
    speculative_injector: Mutex<VecDeque<QueuedJob>>,
    speculative_len: AtomicUsize,
    pending_tasks: AtomicIsize,
    busy_workers: AtomicUsize,
    sleeping_workers: AtomicUsize,
    sleep_mu: Mutex<()>,
    wake_cv: Condvar,
    pub(crate) completion_mu: Mutex<()>,
    pub(crate) completion_cv: Condvar,
    ready_workers: AtomicUsize,
    shutdown: AtomicBool,
}

impl PoolState {
    fn new(
        config: HeartbeatConfig,
        stealers: Vec<RawWorkStealer>,
        external_deque: Option<RawWorkWorker>,
    ) -> Arc<Self> {
        let injector_cap = config
            .max_unfolding_depth
            .saturating_mul(config.worker_count)
            .clamp(64, 4096);
        Arc::new(Self {
            clock: Arc::new(SharedClock::new(config.mode)),
            config,
            stats: AtomicHeartbeatStats::new(),
            stealers,
            external_deque: Mutex::new(external_deque),
            injector: Mutex::new(VecDeque::with_capacity(injector_cap)),
            injector_len: AtomicUsize::new(0),
            speculative_injector: Mutex::new(VecDeque::with_capacity(injector_cap)),
            speculative_len: AtomicUsize::new(0),
            pending_tasks: AtomicIsize::new(0),
            busy_workers: AtomicUsize::new(0),
            sleeping_workers: AtomicUsize::new(0),
            sleep_mu: Mutex::new(()),
            wake_cv: Condvar::new(),
            completion_mu: Mutex::new(()),
            completion_cv: Condvar::new(),
            ready_workers: AtomicUsize::new(0),
            shutdown: AtomicBool::new(false),
        })
    }

    /// Flushes a thread-local batch of inline fork-join sites into shared stats.
    #[inline]
    pub(crate) fn record_inline_joins(&self, count: u64) {
        self.stats.total_joins.fetch_add(count, Ordering::Relaxed);
        self.stats.inline_joins.fetch_add(count, Ordering::Relaxed);
    }

    /// Checks out the dedicated lock-free external caller Chase–Lev deque if available.
    pub(crate) fn checkout_external_deque(&self) -> Option<(usize, RawWorkWorker)> {
        if self.config.worker_count <= 1 {
            return None;
        }
        let deque = lock_unpoison(&self.external_deque).take()?;
        Some((self.config.worker_count - 1, deque))
    }

    /// Returns the checked-out external caller deque on scope exit.
    pub(crate) fn return_external_deque(&self, deque: RawWorkWorker) {
        *lock_unpoison(&self.external_deque) = Some(deque);
    }

    /// Reserves one pending-task token before publishing onto a deque or injector.
    #[inline]
    pub(crate) fn reserve_pending_work(&self) {
        self.pending_tasks.fetch_add(1, Ordering::SeqCst);
    }

    /// Wakes one sleeping worker (if any) after publishing work (Dekker protocol).
    #[inline]
    pub(crate) fn wake_one_if_sleeping(&self) {
        if self.sleeping_workers.load(Ordering::SeqCst) > 0 {
            let _guard = lock_unpoison(&self.sleep_mu);
            self.wake_cv.notify_one();
        }
    }

    /// Releases one pending-task token after popping, stealing, or failing push.
    #[inline]
    pub(crate) fn record_work_taken(&self) {
        self.pending_tasks.fetch_sub(1, Ordering::SeqCst);
    }

    #[inline]
    pub(crate) fn notify_completion(&self) {
        let _guard = lock_unpoison(&self.completion_mu);
        self.completion_cv.notify_all();
    }

    /// Returns an `O(1)` lock-free count of spare idle background workers
    /// (`0` on single-worker pools, saturated pools, or after shutdown).
    #[inline]
    pub(crate) fn idle_workers(&self) -> usize {
        let bg = self.config.worker_count.saturating_sub(1);
        if bg == 0 || self.shutdown.load(Ordering::Acquire) {
            return 0;
        }
        let busy = self.busy_workers.load(Ordering::Acquire);
        let pending = usize::try_from(self.pending_tasks.load(Ordering::Acquire)).unwrap_or(0);
        bg.saturating_sub(busy.saturating_add(pending))
    }

    pub(crate) fn push_injector(&self, ptr: NonNull<JobHeader>) {
        self.push_injector_priority(ptr, TaskPriority::Mandatory);
    }

    pub(crate) fn push_injector_priority(&self, ptr: NonNull<JobHeader>, priority: TaskPriority) {
        self.reserve_pending_work();
        match priority {
            TaskPriority::Mandatory => {
                let mut q = lock_unpoison(&self.injector);
                q.push_back(QueuedJob(ptr));
                self.injector_len.fetch_add(1, Ordering::SeqCst);
            }
            TaskPriority::Speculative => {
                let mut q = lock_unpoison(&self.speculative_injector);
                q.push_back(QueuedJob(ptr));
                self.speculative_len.fetch_add(1, Ordering::SeqCst);
            }
        }
        self.wake_one_if_sleeping();
    }

    /// Removes `ptr` from either injector queue if no worker has popped it yet.
    pub(crate) fn try_reclaim_injector(&self, ptr: NonNull<JobHeader>) -> bool {
        let target = QueuedJob(ptr);
        if self.injector_len.load(Ordering::Acquire) > 0 {
            let mut q = lock_unpoison(&self.injector);
            if let Some(pos) = q.iter().rposition(|&item| item == target) {
                let _ = q.remove(pos);
                self.injector_len.fetch_sub(1, Ordering::SeqCst);
                drop(q);
                self.record_work_taken();
                return true;
            }
        }
        if self.speculative_len.load(Ordering::Acquire) > 0 {
            let mut sq = lock_unpoison(&self.speculative_injector);
            if let Some(pos) = sq.iter().rposition(|&item| item == target) {
                let _ = sq.remove(pos);
                self.speculative_len.fetch_sub(1, Ordering::SeqCst);
                drop(sq);
                self.record_work_taken();
                return true;
            }
        }
        false
    }

    fn pop_injector(&self) -> Option<NonNull<JobHeader>> {
        if self.injector_len.load(Ordering::Acquire) == 0 {
            return None;
        }
        let mut q = lock_unpoison(&self.injector);
        let job = q.pop_front()?;
        self.injector_len.fetch_sub(1, Ordering::SeqCst);
        drop(q);
        self.record_work_taken();
        Some(job.0)
    }

    fn pop_speculative_injector(&self) -> Option<NonNull<JobHeader>> {
        if self.speculative_len.load(Ordering::Acquire) == 0 {
            return None;
        }
        let mut q = lock_unpoison(&self.speculative_injector);
        let job = q.pop_front()?;
        self.speculative_len.fetch_sub(1, Ordering::SeqCst);
        drop(q);
        self.record_work_taken();
        Some(job.0)
    }

    /// Attempts to steal one task, strictly prioritizing mandatory injector and
    /// worker Chase–Lev deques ahead of speculative tasks.
    pub(crate) fn steal_any(
        &self,
        skip_worker: Option<usize>,
        start_idx: usize,
    ) -> Option<NonNull<JobHeader>> {
        if let Some(job) = self.pop_injector() {
            return Some(job);
        }
        let n = self.stealers.len();
        for offset in 0..n {
            let idx = (start_idx + offset) % n;
            if skip_worker == Some(idx) {
                continue;
            }
            loop {
                match self.stealers[idx].steal() {
                    Steal::Success(raw) => {
                        self.record_work_taken();
                        return Some(raw.cast::<JobHeader>());
                    }
                    Steal::Empty => break,
                    Steal::Retry => std::hint::spin_loop(),
                }
            }
        }
        self.pop_speculative_injector()
    }

    fn signal_shutdown(&self) {
        self.shutdown.store(true, Ordering::SeqCst);
        let _guard = lock_unpoison(&self.sleep_mu);
        self.wake_cv.notify_all();
    }
}

fn worker_main(worker_id: usize, deque: RawWorkWorker, pool: Arc<PoolState>) {
    let ctx = WorkerCtx::for_worker(&pool, worker_id, &deque);
    // Signal readiness after OS/TLS thread startup completes so cold-start
    // callers observe all workers live with zero delayed thread-init allocations.
    {
        let _guard = lock_unpoison(&pool.completion_mu);
        pool.ready_workers.fetch_add(1, Ordering::Release);
        pool.completion_cv.notify_all();
    }
    let mut cursor = worker_id.wrapping_add(1);
    while !pool.shutdown.load(Ordering::Acquire) {
        if let Some(stolen) = pool.steal_any(Some(worker_id), cursor) {
            pool.busy_workers.fetch_add(1, Ordering::AcqRel);
            pool.stats.stolen_tasks.fetch_add(1, Ordering::Relaxed);
            JobHeader::execute(stolen, &ctx);
            pool.busy_workers.fetch_sub(1, Ordering::AcqRel);
            cursor = cursor.wrapping_add(1);
            continue;
        }
        // Dekker sleep protocol: zero missed wakeups.
        let guard = lock_unpoison(&pool.sleep_mu);
        pool.sleeping_workers.fetch_add(1, Ordering::SeqCst);
        if pool.shutdown.load(Ordering::Acquire) || pool.pending_tasks.load(Ordering::SeqCst) > 0 {
            pool.sleeping_workers.fetch_sub(1, Ordering::SeqCst);
            drop(guard);
            continue;
        }
        let _guard = pool
            .wake_cv
            .wait(guard)
            .unwrap_or_else(PoisonError::into_inner);
        pool.sleeping_workers.fetch_sub(1, Ordering::SeqCst);
    }
}

/// Explicitly owned heartbeat work-stealing scheduler and worker pool.
///
/// Zero process globals: dropping this handle wakes and joins every spawned
/// background worker cleanly before returning.
pub struct HeartbeatScheduler {
    state: Arc<PoolState>,
    handles: Vec<JoinHandle<()>>,
}

impl HeartbeatScheduler {
    /// Creates a new heartbeat work-stealing scheduler from a validated [`HeartbeatConfig`].
    pub fn new(config: HeartbeatConfig) -> Result<Self, HeartbeatError> {
        let (sched, _) = Self::new_with_clock(config)?;
        Ok(sched)
    }

    /// Creates a scheduler together with its explicit [`HeartbeatClockHandle`]
    /// (for [`HeartbeatMode::Manual`] deterministic driving or inspection).
    pub fn new_with_clock(
        config: HeartbeatConfig,
    ) -> Result<(Self, HeartbeatClockHandle), HeartbeatError> {
        config.validate()?;
        let bg_count = config.worker_count.saturating_sub(1);
        let mut workers = Vec::with_capacity(bg_count);
        let mut stealers = Vec::with_capacity(bg_count + usize::from(bg_count > 0));
        for _ in 0..bg_count {
            let (w, s) = raw_work_deque(config.initial_deque_capacity, config.max_deque_capacity)?;
            workers.push(w);
            stealers.push(s);
        }
        let external_deque = if bg_count > 0 {
            let (ew, es) =
                raw_work_deque(config.initial_deque_capacity, config.max_deque_capacity)?;
            stealers.push(es);
            Some(ew)
        } else {
            None
        };
        let state = PoolState::new(config, stealers, external_deque);
        let clock_handle = HeartbeatClockHandle::new(Arc::clone(&state.clock));
        let mut handles = Vec::with_capacity(bg_count);
        for (idx, deque) in workers.into_iter().enumerate() {
            let pool_ref = Arc::clone(&state);
            let builder = thread::Builder::new()
                .name(format!("zed-hb-{idx}"))
                .stack_size(DEFAULT_WORKER_STACK_BYTES);
            match builder.spawn(move || worker_main(idx, deque, pool_ref)) {
                Ok(h) => handles.push(h),
                Err(io_err) => {
                    // Join all already-spawned threads cleanly: zero orphaned threads.
                    state.signal_shutdown();
                    for h in handles {
                        let _ = h.join();
                    }
                    return Err(HeartbeatError::ThreadSpawn {
                        message: io_err.to_string(),
                    });
                }
            }
        }
        if bg_count > 0 {
            let mut guard = lock_unpoison(&state.completion_mu);
            while state.ready_workers.load(Ordering::Acquire) < bg_count {
                guard = state
                    .completion_cv
                    .wait(guard)
                    .unwrap_or_else(PoisonError::into_inner);
            }
        }
        Ok((Self { state, handles }, clock_handle))
    }

    /// Returns the scheduler's immutable configuration.
    #[inline]
    #[must_use]
    pub fn config(&self) -> HeartbeatConfig {
        self.state.config
    }

    /// Returns total configured concurrency (`>= 1`).
    #[inline]
    #[must_use]
    pub fn worker_count(&self) -> usize {
        self.state.config.worker_count
    }

    /// Returns the number of spawned background worker threads (`worker_count - 1`).
    #[inline]
    #[must_use]
    pub fn background_thread_count(&self) -> usize {
        self.handles.len()
    }

    /// Returns an `O(1)` atomic count of spare idle background workers
    /// (`0` on single-worker pools, saturated pools, or after shutdown).
    #[inline]
    #[must_use]
    pub fn idle_workers(&self) -> usize {
        self.state.idle_workers()
    }

    /// Returns a point-in-time snapshot of scheduler and heartbeat counters.
    #[must_use]
    pub fn stats(&self) -> HeartbeatStats {
        self.state.stats.snapshot()
    }

    /// Returns an explicit [`HeartbeatClockHandle`] bound to this scheduler.
    #[must_use]
    pub fn clock_handle(&self) -> HeartbeatClockHandle {
        HeartbeatClockHandle::new(Arc::clone(&self.state.clock))
    }

    #[inline]
    pub(crate) fn state(&self) -> &PoolState {
        &self.state
    }

    /// Shuts down all background worker threads explicitly and joins them.
    pub fn shutdown(mut self) {
        self.shutdown_inner();
    }

    fn shutdown_inner(&mut self) {
        self.state.signal_shutdown();
        for handle in self.handles.drain(..) {
            let _ = handle.join();
        }
    }
}

impl Drop for HeartbeatScheduler {
    fn drop(&mut self) {
        self.shutdown_inner();
    }
}

/// Returns `true` when `mode` is fully deterministic (zero wall-clock syscalls).
#[inline]
#[must_use]
pub const fn is_deterministic_mode(mode: HeartbeatMode) -> bool {
    !matches!(mode, HeartbeatMode::Timed { .. })
}

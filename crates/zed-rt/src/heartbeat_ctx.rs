//! Per-execution [`WorkerCtx`] handle driving heartbeat-throttled fork-join,
//! cooperative helping while awaiting stolen siblings, and strict panic
//! propagation without process globals.

use std::cell::Cell;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::ptr::NonNull;
use std::sync::atomic::Ordering;
use std::time::Duration;

use crate::cancel_group::TaskPriority;
use crate::heartbeat_clock::LocalHeartbeat;
use crate::heartbeat_deque::RawWorkWorker;
use crate::heartbeat_job::{JobHeader, JobSlot};
use crate::heartbeat_pool::{PoolState, lock_unpoison};

/// Spin iterations before waiting on the completion condvar for a stolen sibling.
const WAIT_SPIN_LIMIT: usize = 32;

/// Per-execution worker handle passed explicitly into scoped fork-join and
/// parallel divide-and-conquer closures (`!Sync`, zero process globals).
pub struct WorkerCtx<'a> {
    pool: &'a PoolState,
    worker_slot: Option<(usize, &'a RawWorkWorker)>,
    heartbeat: LocalHeartbeat,
    steal_cursor: Cell<usize>,
    use_external_tick: bool,
}

impl<'a> WorkerCtx<'a> {
    pub(crate) fn for_worker(
        pool: &'a PoolState,
        worker_id: usize,
        deque: &'a RawWorkWorker,
    ) -> Self {
        Self {
            pool,
            worker_slot: Some((worker_id, deque)),
            heartbeat: LocalHeartbeat::new(),
            steal_cursor: Cell::new(worker_id.wrapping_add(1)),
            use_external_tick: false,
        }
    }

    pub(crate) fn external(pool: &'a PoolState, use_external_tick: bool) -> Self {
        Self {
            pool,
            worker_slot: None,
            heartbeat: LocalHeartbeat::new(),
            steal_cursor: Cell::new(0),
            use_external_tick,
        }
    }

    #[inline]
    pub(crate) fn pool(&self) -> &'a PoolState {
        self.pool
    }

    /// Returns the worker slot index (`Some(id)` on a pool worker, `None` on
    /// an external scoped caller thread).
    #[inline]
    #[must_use]
    pub fn worker_id(&self) -> Option<usize> {
        self.worker_slot.map(|(id, _)| id)
    }

    /// Returns the total concurrency configured on the parent scheduler.
    #[inline]
    #[must_use]
    pub fn worker_count(&self) -> usize {
        self.pool.config.worker_count
    }

    /// Returns an `O(1)` atomic count of spare idle background workers
    /// (`0` when single-threaded or saturated).
    #[inline]
    #[must_use]
    pub fn idle_workers(&self) -> usize {
        self.pool.idle_workers()
    }

    /// Returns current active heartbeat unfolding depth on this thread.
    #[inline]
    #[must_use]
    pub fn unfolding_depth(&self) -> usize {
        self.heartbeat.depth()
    }

    /// Checks whether the next fork-join site should promote its sibling task.
    pub(crate) fn should_promote(&self) -> bool {
        if self.pool.config.worker_count <= 1
            || self.heartbeat.depth() >= self.pool.config.max_unfolding_depth
        {
            return false;
        }
        let fired = self.heartbeat.poll_promote(
            self.pool.config.mode,
            &self.pool.clock,
            self.use_external_tick,
        );
        if fired {
            self.pool
                .stats
                .heartbeats_fired
                .fetch_add(1, Ordering::Relaxed);
        }
        fired
    }

    /// Attempts to execute one stolen task from another worker or the injector
    /// while waiting on a promoted sibling (prevents work-stealing deadlocks).
    fn help_one(&self) -> bool {
        let cur = self.steal_cursor.get();
        self.steal_cursor.set(cur.wrapping_add(1));
        let skip = self.worker_slot.map(|(id, _)| id);
        if let Some(job_ptr) = self.pool.steal_any(skip, cur) {
            self.pool.stats.stolen_tasks.fetch_add(1, Ordering::Relaxed);
            JobHeader::execute(job_ptr, self);
            true
        } else {
            false
        }
    }

    /// Non-generic helper publishing `job_ptr` onto the local Chase–Lev deque
    /// (`Ok(Some(deque))`), external injector (`Ok(None)`), or reporting a full
    /// bounded local deque (`Err(())`) without monomorphization bloat.
    fn publish_job(&self, job_ptr: NonNull<JobHeader>) -> Result<Option<&'a RawWorkWorker>, ()> {
        self.pool.stats.total_joins.fetch_add(1, Ordering::Relaxed);
        match self.worker_slot {
            Some((_, deque)) => {
                self.pool.reserve_pending_work();
                if deque.push(job_ptr.cast::<u8>()).is_ok() {
                    self.pool.wake_one_if_sleeping();
                    self.pool
                        .stats
                        .promoted_tasks
                        .fetch_add(1, Ordering::Relaxed);
                    Ok(Some(deque))
                } else {
                    self.pool.record_work_taken();
                    self.pool.stats.inline_joins.fetch_add(1, Ordering::Relaxed);
                    Err(())
                }
            }
            None => {
                self.pool.push_injector(job_ptr);
                self.pool
                    .stats
                    .promoted_tasks
                    .fetch_add(1, Ordering::Relaxed);
                Ok(None)
            }
        }
    }

    /// Non-generic helper reclaiming an un-stolen promoted job if still queued.
    fn try_reclaim_job(
        &self,
        pushed: Option<&'a RawWorkWorker>,
        job_ptr: NonNull<JobHeader>,
    ) -> bool {
        let reclaimed = match pushed {
            Some(deque) => match deque.pop() {
                Some(popped) => {
                    let popped_job = popped.cast::<JobHeader>();
                    if popped_job == job_ptr {
                        self.pool.record_work_taken();
                        true
                    } else {
                        let _ = deque.push(popped);
                        debug_assert_eq!(popped_job, job_ptr);
                        false
                    }
                }
                None => false,
            },
            None => self.pool.try_reclaim_injector(job_ptr),
        };
        if reclaimed {
            self.pool
                .stats
                .local_popped_tasks
                .fetch_add(1, Ordering::Relaxed);
        }
        reclaimed
    }

    /// Non-generic cooperative wait until `job_ptr` reaches `JOB_COMPLETED`,
    /// polling strictly via raw pointer (never reborrowing `&JobSlot` while a
    /// thief may be writing `JobSlot::result`).
    fn wait_for_completion(&self, job_ptr: NonNull<JobHeader>) {
        let mut spins = 0usize;
        while !JobHeader::is_completed_raw(job_ptr) {
            if self.help_one() {
                spins = 0;
                continue;
            }
            spins += 1;
            if spins < WAIT_SPIN_LIMIT {
                std::hint::spin_loop();
            } else {
                let guard = lock_unpoison(&self.pool.completion_mu);
                if !JobHeader::is_completed_raw(job_ptr) {
                    let _ = self
                        .pool
                        .completion_cv
                        .wait_timeout(guard, Duration::from_micros(50));
                }
                spins = 0;
            }
        }
    }

    /// Non-generic completion helper: decrements unfolding depth, attempts
    /// reclaim, and cooperatively awaits `JOB_COMPLETED` if stolen.
    fn finish_promoted(
        &self,
        pushed: Option<&'a RawWorkWorker>,
        job_ptr: NonNull<JobHeader>,
    ) -> bool {
        self.heartbeat.dec_depth();
        let reclaimed = self.try_reclaim_job(pushed, job_ptr);
        if !reclaimed {
            self.wait_for_completion(job_ptr);
        }
        reclaimed
    }

    /// Core heartbeat-throttled scoped fork-join primitive.
    pub(crate) fn join_scoped<A, B, FA, FB>(&self, fa: FA, fb: FB) -> (A, B)
    where
        FA: FnOnce(&WorkerCtx<'_>) -> A,
        FB: FnOnce(&WorkerCtx<'_>) -> B + Send,
        A: Send,
        B: Send,
    {
        if !self.should_promote() {
            self.pool.record_inline_join();
            let a = fa(self);
            let b = fb(self);
            return (a, b);
        }
        self.join_forced_promote(fa, fb)
    }

    /// Thin generic wrapper promoting `fb` onto the local deque (or external
    /// injector) while running `fa` inline, strictly propagating any panic.
    pub(crate) fn join_forced_promote<A, B, FA, FB>(&self, fa: FA, fb: FB) -> (A, B)
    where
        FA: FnOnce(&WorkerCtx<'_>) -> A,
        FB: FnOnce(&WorkerCtx<'_>) -> B + Send,
        A: Send,
        B: Send,
    {
        let slot = JobSlot::new(fb);
        let job_ptr = slot.header_ptr();
        let Ok(pushed) = self.publish_job(job_ptr) else {
            let a = fa(self);
            let b = slot.take_unrun()(self);
            return (a, b);
        };
        self.heartbeat.inc_depth();
        let res_a = catch_unwind(AssertUnwindSafe(|| fa(self)));
        let reclaimed = self.finish_promoted(pushed, job_ptr);
        let a = match res_a {
            Ok(val) => val,
            Err(pa) => {
                // `slot` drops in `JOB_QUEUED` (reclaimed) or `JOB_COMPLETED`
                // (stolen) state, dropping `FB` or `ThreadResult<B>` cleanly.
                drop(slot);
                resume_unwind(pa);
            }
        };
        let b = if reclaimed {
            slot.take_unrun()(self)
        } else {
            match slot.take_result() {
                Ok(val) => val,
                Err(pb) => resume_unwind(pb),
            }
        };
        (a, b)
    }

    /// Scoped fallible fork-join: when `left_failed(&a)` is `true`, returns
    /// `(a, None)` without running `fb` (if inline/reclaimed) and without
    /// unwinding any speculative panic from a stolen `fb` (strictly preserving
    /// 1-worker left-to-right `Err`-before-`panic!` determinism).
    pub(crate) fn join_fallible_scoped<A, B, FA, FB>(
        &self,
        fa: FA,
        fb: FB,
        left_failed: impl FnOnce(&A) -> bool,
    ) -> (A, Option<B>)
    where
        FA: FnOnce(&WorkerCtx<'_>) -> A,
        FB: FnOnce(&WorkerCtx<'_>) -> B + Send,
        A: Send,
        B: Send,
    {
        if !self.should_promote() {
            self.pool.record_inline_join();
            let a = fa(self);
            if left_failed(&a) {
                return (a, None);
            }
            return (a, Some(fb(self)));
        }
        self.join_forced_promote_fallible(fa, fb, left_failed)
    }

    /// Forced-promote fallible fork-join matching [`Self::join_fallible_scoped`].
    pub(crate) fn join_forced_promote_fallible<A, B, FA, FB>(
        &self,
        fa: FA,
        fb: FB,
        left_failed: impl FnOnce(&A) -> bool,
    ) -> (A, Option<B>)
    where
        FA: FnOnce(&WorkerCtx<'_>) -> A,
        FB: FnOnce(&WorkerCtx<'_>) -> B + Send,
        A: Send,
        B: Send,
    {
        let slot = JobSlot::new(fb);
        let job_ptr = slot.header_ptr();
        let Ok(pushed) = self.publish_job(job_ptr) else {
            let a = fa(self);
            if left_failed(&a) {
                return (a, None);
            }
            return (a, Some(slot.take_unrun()(self)));
        };
        self.heartbeat.inc_depth();
        let res_a = catch_unwind(AssertUnwindSafe(|| fa(self)));
        let reclaimed = self.finish_promoted(pushed, job_ptr);
        let a = match res_a {
            Ok(val) => val,
            Err(pa) => {
                drop(slot);
                resume_unwind(pa);
            }
        };
        if left_failed(&a) {
            // Left branch already returned an error: drop `slot` cleanly so any
            // speculative right-branch panic never unwinds past `a`.
            drop(slot);
            return (a, None);
        }
        let b = if reclaimed {
            slot.take_unrun()(self)
        } else {
            match slot.take_result() {
                Ok(val) => val,
                Err(pb) => resume_unwind(pb),
            }
        };
        (a, Some(b))
    }

    /// Publishes `fb` with explicit [`TaskPriority`] onto the pool injector
    /// while executing `fa` inline, guaranteeing structured join teardown.
    pub fn join_with_priority<A, B, FA, FB>(&self, priority: TaskPriority, fa: FA, fb: FB) -> (A, B)
    where
        FA: FnOnce(&WorkerCtx<'_>) -> A,
        FB: FnOnce(&WorkerCtx<'_>) -> B + Send,
        A: Send,
        B: Send,
    {
        if self.pool.config.worker_count <= 1 {
            self.pool.record_inline_join();
            return (fa(self), fb(self));
        }
        let slot = JobSlot::new(fb);
        let job_ptr = slot.header_ptr();
        self.pool.stats.total_joins.fetch_add(1, Ordering::Relaxed);
        self.pool.push_injector_priority(job_ptr, priority);
        self.pool
            .stats
            .promoted_tasks
            .fetch_add(1, Ordering::Relaxed);
        self.heartbeat.inc_depth();
        let res_a = catch_unwind(AssertUnwindSafe(|| fa(self)));
        let reclaimed = self.finish_promoted(None, job_ptr);
        let a = match res_a {
            Ok(val) => val,
            Err(pa) => {
                drop(slot);
                resume_unwind(pa);
            }
        };
        let b = if reclaimed {
            slot.take_unrun()(self)
        } else {
            match slot.take_result() {
                Ok(val) => val,
                Err(pb) => resume_unwind(pb),
            }
        };
        (a, b)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::heartbeat::{HeartbeatConfig, HeartbeatScheduler};
    use crate::heartbeat_deque::raw_work_deque;

    #[test]
    fn try_reclaim_job_preserves_mismatched_job_on_deque() {
        let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(1, 1)).unwrap();
        let (deque, _stealer) = raw_work_deque(4, 16).unwrap();
        let ctx = WorkerCtx::for_worker(sched.state(), 0, &deque);
        let slot_a = JobSlot::new(|_: &WorkerCtx<'_>| 1usize);
        let slot_b = JobSlot::new(|_: &WorkerCtx<'_>| 2usize);
        let ptr_a = slot_a.header_ptr();
        let ptr_b = slot_b.header_ptr();
        deque.push(ptr_a.cast::<u8>()).unwrap();
        let res = catch_unwind(AssertUnwindSafe(|| {
            ctx.try_reclaim_job(Some(&deque), ptr_b)
        }));
        #[cfg(debug_assertions)]
        assert!(res.is_err());
        #[cfg(not(debug_assertions))]
        assert_eq!(res.unwrap(), false);
        // Critical invariant: `ptr_a` was re-pushed onto `deque` and NOT silently dropped!
        assert_eq!(deque.pop(), Some(ptr_a.cast::<u8>()));

        // Exercise full bounded deque fallback in `join_forced_promote_fallible` (left Ok & left Err).
        let (full_dq, _st) = raw_work_deque(4, 4).unwrap();
        let full_ctx = WorkerCtx::for_worker(sched.state(), 0, &full_dq);
        let dummies: Vec<_> = (0..4)
            .map(|_| JobSlot::new(|_: &WorkerCtx<'_>| 0usize))
            .collect();
        for d in &dummies {
            full_dq.push(d.header_ptr().cast::<u8>()).unwrap();
        }
        fn ok_two(_: &WorkerCtx<'_>) -> Result<usize, u8> {
            Ok(2)
        }
        assert_eq!(
            full_ctx.join_forced_promote_fallible(|_| Ok::<usize, u8>(1), ok_two, Result::is_err),
            (Ok(1), Some(Ok(2)))
        );
        assert_eq!(
            full_ctx.join_forced_promote_fallible(|_| Err::<usize, u8>(9), ok_two, Result::is_err),
            (Err(9), None)
        );
        while full_dq.pop().is_some() {}

        // Exercise left-panic and stolen-right-panic propagation in `join_forced_promote_fallible`.
        let sched2 = HeartbeatScheduler::new(HeartbeatConfig::deterministic(2, 1)).unwrap();
        let ext_ctx = WorkerCtx::external(sched2.state(), true);
        let left_panic = catch_unwind(AssertUnwindSafe(|| {
            ext_ctx.join_forced_promote_fallible(
                |_| -> Result<usize, u8> { resume_unwind(Box::new("left boom")) },
                ok_two,
                Result::is_err,
            )
        }));
        assert!(left_panic.is_err());

        let right_started = std::sync::atomic::AtomicBool::new(false);
        let right_panic = catch_unwind(AssertUnwindSafe(|| {
            ext_ctx.join_forced_promote_fallible(
                |_| -> Result<usize, u8> {
                    while !right_started.load(Ordering::Acquire) {
                        std::thread::yield_now();
                    }
                    Ok(1)
                },
                |_| -> Result<usize, u8> {
                    right_started.store(true, Ordering::Release);
                    resume_unwind(Box::new("stolen right boom"))
                },
                Result::is_err,
            )
        }));
        assert!(right_panic.is_err());
    }
}

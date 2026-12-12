//! Per-execution [`WorkerCtx`] handle driving heartbeat-throttled fork-join,
//! cooperative helping while awaiting stolen siblings, and strict panic
//! propagation without process globals.

use std::cell::Cell;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::ptr::NonNull;
use std::sync::atomic::Ordering;
use std::time::Duration;

use crate::cancel_group::TaskPriority;
use crate::heartbeat_clock::{HeartbeatMode, LocalHeartbeat};
use crate::heartbeat_deque::RawWorkWorker;
use crate::heartbeat_job::{JobHeader, JobSlot};
use crate::heartbeat_pool::{PoolState, lock_unpoison};

/// Spin iterations before waiting on the completion condvar for a stolen sibling.
const WAIT_SPIN_LIMIT: usize = 32;

enum WorkerDeque<'a> {
    Pool(usize, &'a RawWorkWorker),
    External(usize, RawWorkWorker),
    Injector,
}

/// Per-execution worker handle passed explicitly into scoped fork-join and
/// parallel divide-and-conquer closures (`!Sync`, zero process globals).
pub struct WorkerCtx<'a> {
    pool: &'a PoolState,
    deque: WorkerDeque<'a>,
    heartbeat: LocalHeartbeat,
    steal_cursor: Cell<usize>,
    inline_joins_local: Cell<u64>,
    use_external_tick: bool,
}

impl Drop for WorkerCtx<'_> {
    fn drop(&mut self) {
        self.flush_local_stats();
        if let WorkerDeque::External(_, deque) =
            std::mem::replace(&mut self.deque, WorkerDeque::Injector)
        {
            self.pool.return_external_deque(deque);
        }
    }
}

impl<'a> WorkerCtx<'a> {
    fn init(
        pool: &'a PoolState,
        deque: WorkerDeque<'a>,
        steal_cursor: usize,
        use_external_tick: bool,
    ) -> Self {
        Self {
            pool,
            deque,
            heartbeat: LocalHeartbeat::new(),
            steal_cursor: Cell::new(steal_cursor),
            inline_joins_local: Cell::new(0),
            use_external_tick,
        }
    }

    pub(crate) fn for_worker(
        pool: &'a PoolState,
        worker_id: usize,
        deque: &'a RawWorkWorker,
    ) -> Self {
        Self::init(
            pool,
            WorkerDeque::Pool(worker_id, deque),
            worker_id.wrapping_add(1),
            false,
        )
    }

    pub(crate) fn external(pool: &'a PoolState, use_external_tick: bool) -> Self {
        let deque = match pool.checkout_external_deque() {
            Some((id, dq)) => WorkerDeque::External(id, dq),
            None => WorkerDeque::Injector,
        };
        Self::init(pool, deque, 0, use_external_tick)
    }

    #[inline]
    pub(crate) fn record_inline_join(&self) {
        self.inline_joins_local
            .set(self.inline_joins_local.get() + 1);
    }

    #[inline]
    pub(crate) fn flush_local_stats(&self) {
        let n = self.inline_joins_local.replace(0);
        if n != 0 {
            self.pool.record_inline_joins(n);
        }
    }

    #[inline]
    fn local_deque(&self) -> Option<&RawWorkWorker> {
        match &self.deque {
            WorkerDeque::Pool(_, d) => Some(*d),
            WorkerDeque::External(_, d) => Some(d),
            WorkerDeque::Injector => None,
        }
    }

    #[inline]
    pub(crate) fn pool(&self) -> &'a PoolState {
        self.pool
    }

    /// Returns the worker slot index (`Some(id)` on pool workers, `None` externally).
    #[inline]
    #[must_use]
    pub fn worker_id(&self) -> Option<usize> {
        match self.deque {
            WorkerDeque::Pool(id, _) => Some(id),
            WorkerDeque::External(..) | WorkerDeque::Injector => None,
        }
    }

    /// Returns the total concurrency configured on the parent scheduler.
    #[inline]
    #[must_use]
    pub fn worker_count(&self) -> usize {
        self.pool.config.worker_count
    }

    /// Returns an `O(1)` atomic count of spare idle background workers.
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
        if matches!(self.pool.config.mode, HeartbeatMode::Timed { .. })
            && self.pool.idle_workers() == 0
        {
            return false;
        }
        let fired = self.heartbeat.poll_promote(
            self.pool.config.mode,
            &self.pool.clock,
            self.use_external_tick,
        );
        let st = &self.pool.stats;
        if fired {
            st.heartbeats_fired.fetch_add(1, Ordering::Relaxed);
        }
        fired
    }

    fn help_one(&self) -> bool {
        let cur = self.steal_cursor.get();
        self.steal_cursor.set(cur.wrapping_add(1));
        let skip = match self.deque {
            WorkerDeque::Pool(id, _) | WorkerDeque::External(id, _) => Some(id),
            WorkerDeque::Injector => None,
        };
        if let Some(job_ptr) = self.pool.steal_any(skip, cur) {
            self.pool.stats.stolen_tasks.fetch_add(1, Ordering::Relaxed);
            JobHeader::execute(job_ptr, self);
            true
        } else {
            false
        }
    }

    /// Publishes `job_ptr` onto the local Chase–Lev deque (`Ok(true)`), external
    /// injector (`Ok(false)`), or reports a full bounded local deque (`Err(())`).
    fn publish_job(&self, job_ptr: NonNull<JobHeader>) -> Result<bool, ()> {
        let st = &self.pool.stats;
        st.total_joins.fetch_add(1, Ordering::Relaxed);
        let on_local = if let Some(deque) = self.local_deque() {
            self.pool.reserve_pending_work();
            if deque.push(job_ptr.cast::<u8>()).is_ok() {
                self.pool.wake_one_if_sleeping();
                true
            } else {
                self.pool.record_work_taken();
                st.inline_joins.fetch_add(1, Ordering::Relaxed);
                return Err(());
            }
        } else {
            self.pool.push_injector(job_ptr);
            false
        };
        st.promoted_tasks.fetch_add(1, Ordering::Relaxed);
        Ok(on_local)
    }

    fn try_reclaim_job(&self, on_local: bool, job_ptr: NonNull<JobHeader>) -> bool {
        let reclaimed = if on_local {
            match self.local_deque().and_then(RawWorkWorker::pop) {
                Some(popped) => {
                    let popped_job = popped.cast::<JobHeader>();
                    if popped_job == job_ptr {
                        self.pool.record_work_taken();
                        true
                    } else {
                        if let Some(deque) = self.local_deque() {
                            let _ = deque.push(popped);
                        }
                        debug_assert_eq!(popped_job, job_ptr);
                        false
                    }
                }
                None => false,
            }
        } else {
            self.pool.try_reclaim_injector(job_ptr)
        };
        if reclaimed {
            let st = &self.pool.stats;
            st.local_popped_tasks.fetch_add(1, Ordering::Relaxed);
        }
        reclaimed
    }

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

    fn finish_promoted(&self, on_local: bool, job_ptr: NonNull<JobHeader>) -> bool {
        self.heartbeat.dec_depth();
        let reclaimed = self.try_reclaim_job(on_local, job_ptr);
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
            self.record_inline_join();
            let a = fa(self);
            let b = fb(self);
            return (a, b);
        }
        self.join_forced_promote(fa, fb)
    }

    fn resolve_left<A, FB, B>(res_a: std::thread::Result<A>, slot: &JobSlot<FB, B>) -> A {
        match res_a {
            Ok(val) => val,
            Err(pa) => {
                // `slot` drops in caller after `JOB_QUEUED`/`JOB_COMPLETED` sync.
                let _ = slot;
                resume_unwind(pa);
            }
        }
    }

    fn resolve_right<FB, B>(&self, reclaimed: bool, slot: JobSlot<FB, B>) -> B
    where
        FB: FnOnce(&WorkerCtx<'_>) -> B + Send,
        B: Send,
    {
        if reclaimed {
            slot.take_unrun()(self)
        } else {
            match slot.take_result() {
                Ok(val) => val,
                Err(pb) => resume_unwind(pb),
            }
        }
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
            return (a, slot.take_unrun()(self));
        };
        self.heartbeat.inc_depth();
        let res_a = catch_unwind(AssertUnwindSafe(|| fa(self)));
        let reclaimed = self.finish_promoted(pushed, job_ptr);
        let a = Self::resolve_left(res_a, &slot);
        let b = self.resolve_right(reclaimed, slot);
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
            self.record_inline_join();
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
        let a = Self::resolve_left(res_a, &slot);
        if left_failed(&a) {
            drop(slot);
            return (a, None);
        }
        (a, Some(self.resolve_right(reclaimed, slot)))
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
            self.record_inline_join();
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
        let reclaimed = self.finish_promoted(false, job_ptr);
        let a = Self::resolve_left(res_a, &slot);
        (a, self.resolve_right(reclaimed, slot))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::heartbeat::{HeartbeatConfig, HeartbeatScheduler};
    use crate::heartbeat_deque::raw_work_deque;

    fn ok_two(_: &WorkerCtx<'_>) -> Result<usize, u8> {
        Ok(2)
    }

    #[test]
    fn try_reclaim_job_and_fallible_edge_cases() {
        let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(1, 1)).unwrap();
        let (deque, _stealer) = raw_work_deque(4, 16).unwrap();
        let ctx = WorkerCtx::for_worker(sched.state(), 0, &deque);
        let (slot_a, slot_b) = (JobSlot::new(|_| 1usize), JobSlot::new(|_| 2usize));
        let (ptr_a, ptr_b) = (slot_a.header_ptr(), slot_b.header_ptr());
        deque.push(ptr_a.cast::<u8>()).unwrap();
        let res = catch_unwind(AssertUnwindSafe(|| ctx.try_reclaim_job(true, ptr_b)));
        #[cfg(debug_assertions)]
        assert!(res.is_err());
        #[cfg(not(debug_assertions))]
        assert_eq!(res.unwrap(), false);
        assert_eq!(deque.pop(), Some(ptr_a.cast::<u8>()));

        // Full bounded deque fallback in `join_forced_promote_fallible` (left Ok & left Err).
        let (full_dq, _st) = raw_work_deque(4, 4).unwrap();
        let full_ctx = WorkerCtx::for_worker(sched.state(), 0, &full_dq);
        let dummies: Vec<_> = (0..4).map(|_| JobSlot::new(|_| 0usize)).collect();
        for d in &dummies {
            full_dq.push(d.header_ptr().cast::<u8>()).unwrap();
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

        // Left-panic, stolen-right-panic, and concurrent Injector fallback.
        let sched2 = HeartbeatScheduler::new(HeartbeatConfig::deterministic(2, 1)).unwrap();
        let (ext_ctx, inj_ctx) = (
            WorkerCtx::external(sched2.state(), true),
            WorkerCtx::external(sched2.state(), true),
        );
        assert_eq!(inj_ctx.join_scoped(|_| 3usize, |_| 4usize), (3, 4));
        assert!(
            catch_unwind(AssertUnwindSafe(|| ext_ctx.join_forced_promote_fallible(
                |_| -> Result<usize, u8> { resume_unwind(Box::new("left boom")) },
                ok_two,
                Result::is_err,
            )))
            .is_err()
        );
        let started = std::sync::atomic::AtomicBool::new(false);
        assert!(
            catch_unwind(AssertUnwindSafe(|| ext_ctx.join_forced_promote_fallible(
                |_| -> Result<usize, u8> {
                    while !started.load(Ordering::Acquire) {
                        std::thread::yield_now();
                    }
                    Ok(1)
                },
                |_| -> Result<usize, u8> {
                    started.store(true, Ordering::Release);
                    resume_unwind(Box::new("stolen right boom"))
                },
                Result::is_err,
            )))
            .is_err()
        );
    }
}

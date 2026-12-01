//! Per-execution [`WorkerCtx`] handle driving heartbeat-throttled fork-join,
//! cooperative helping while awaiting stolen siblings, and strict panic
//! propagation without process globals.

use std::cell::Cell;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::ptr::NonNull;
use std::sync::atomic::Ordering;
use std::time::Duration;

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
                    self.pool.record_work_taken();
                    popped.cast::<JobHeader>() == job_ptr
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
}

//! Parallel readiness-counter partial-order DAG executor with panic-safe unwind
//! recovery and deterministic HEFT-order error selection (`design/05-05 §3.5(4)`).

#![forbid(unsafe_code)]

use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicUsize, Ordering};

use crate::cancel_group::{CancelToken, TaskPriority, lock_unpoison};
use crate::heartbeat::HeartbeatScheduler;

use super::schedule::{DagChunkOutcome, DagExecFailure, DagExecPlan, heap_pop, heap_push};

fn compute_serial_order(plan: &DagExecPlan) -> (Vec<usize>, Vec<usize>) {
    let n = plan.chunk_count;
    let mut rem_preds = plan.init_in_degree.clone();
    let mut heap = Vec::with_capacity(n);
    for &r in &plan.initial_ready {
        heap_push(&mut heap, r, &plan.heft_ranks);
    }
    let mut order = Vec::with_capacity(n);
    let mut pos = vec![0usize; n];
    while let Some(u) = heap_pop(&mut heap, &plan.heft_ranks) {
        pos[u] = order.len();
        order.push(u);
        for &v in plan.successors(u) {
            rem_preds[v] -= 1;
            if rem_preds[v] == 0 {
                heap_push(&mut heap, v, &plan.heft_ranks);
            }
        }
    }
    (order, pos)
}

struct ParDagShared<'a, E> {
    plan: &'a DagExecPlan,
    serial_order: Vec<usize>,
    serial_pos: Vec<usize>,
    remaining_preds: Vec<AtomicU32>,
    remaining_consumers: Vec<AtomicU32>,
    ready_q: Mutex<Vec<usize>>,
    completed: AtomicUsize,
    in_flight: AtomicUsize,
    earliest_err_pos: AtomicUsize,
    panic_aborted: AtomicBool,
    cancelled: AtomicBool,
    first_err: Mutex<Option<(usize, E)>>,
    tok: CancelToken,
    chunk_toks: Vec<CancelToken>,
}

struct WorkerInFlightGuard<'a, E>(&'a ParDagShared<'a, E>);

impl<E> Drop for WorkerInFlightGuard<'_, E> {
    fn drop(&mut self) {
        if std::thread::panicking() {
            self.0.panic_aborted.store(true, Ordering::Release);
            self.0.tok.cancel();
        }
        self.0.in_flight.fetch_sub(1, Ordering::AcqRel);
    }
}

impl<'a, E> ParDagShared<'a, E> {
    fn new(plan: &'a DagExecPlan, parent_tok: Option<&CancelToken>) -> Self {
        let (serial_order, serial_pos) = compute_serial_order(plan);
        let mut init_heap = Vec::with_capacity(plan.chunk_count);
        for &r in &plan.initial_ready {
            heap_push(&mut init_heap, r, &plan.heft_ranks);
        }
        let tok = parent_tok.map_or_else(CancelToken::new, CancelToken::child);
        let chunk_toks = (0..plan.chunk_count).map(|_| tok.child()).collect();
        Self {
            plan,
            serial_order,
            serial_pos,
            remaining_preds: plan
                .init_in_degree
                .iter()
                .map(|&d| AtomicU32::new(d))
                .collect(),
            remaining_consumers: plan
                .init_consumers
                .iter()
                .map(|&c| AtomicU32::new(c))
                .collect(),
            ready_q: Mutex::new(init_heap),
            completed: AtomicUsize::new(0),
            in_flight: AtomicUsize::new(0),
            earliest_err_pos: AtomicUsize::new(plan.chunk_count),
            panic_aborted: AtomicBool::new(false),
            cancelled: AtomicBool::new(false),
            first_err: Mutex::new(None),
            tok,
            chunk_toks,
        }
    }

    fn pop_next_or_done(&self) -> Option<usize> {
        let mut q = lock_unpoison(&self.ready_q);
        loop {
            let u = heap_pop(&mut q, &self.plan.heft_ranks)?;
            if self.serial_pos[u] < self.earliest_err_pos.load(Ordering::Acquire) {
                self.in_flight.fetch_add(1, Ordering::AcqRel);
                return Some(u);
            }
        }
    }

    fn should_stop(&self, n: usize) -> bool {
        self.tok.is_cancelled()
            || self.panic_aborted.load(Ordering::Acquire)
            || self.completed.load(Ordering::Acquire) >= n
            || (self.earliest_err_pos.load(Ordering::Acquire) < n
                && self.in_flight.load(Ordering::Acquire) == 0)
    }

    fn on_chunk_ok(&self, u: usize, on_reclaim: &(impl Fn(usize) + Sync)) {
        for &p in self.plan.predecessors(u) {
            if self.remaining_consumers[p].fetch_sub(1, Ordering::AcqRel) == 1 {
                on_reclaim(p);
            }
        }
        if self.plan.init_consumers[u] == 0 {
            on_reclaim(u);
        }
        let err_pos = self.earliest_err_pos.load(Ordering::Acquire);
        let mut newly_ready = Vec::new();
        for &v in self.plan.successors(u) {
            if self.remaining_preds[v].fetch_sub(1, Ordering::AcqRel) == 1
                && self.serial_pos[v] < err_pos
            {
                newly_ready.push(v);
            }
        }
        if !newly_ready.is_empty() {
            let mut q = lock_unpoison(&self.ready_q);
            for v in newly_ready {
                heap_push(&mut q, v, &self.plan.heft_ranks);
            }
        }
        self.completed.fetch_add(1, Ordering::Release);
    }

    fn on_chunk_err(&self, u: usize, err: E) {
        let pos = self.serial_pos[u];
        let prev = self.earliest_err_pos.fetch_min(pos, Ordering::AcqRel);
        let limit = prev.min(self.serial_order.len());
        for &v in &self.serial_order[(pos + 1).min(limit)..limit] {
            self.chunk_toks[v].cancel();
        }
        let mut slot = lock_unpoison(&self.first_err);
        if slot.as_ref().is_none_or(|(prev_pos, _)| pos < *prev_pos) {
            *slot = Some((pos, err));
        }
        self.completed.fetch_add(1, Ordering::Release);
    }

    fn on_chunk_cancelled(&self, u: usize) {
        if self.earliest_err_pos.load(Ordering::Acquire) > self.serial_pos[u] {
            self.cancelled.store(true, Ordering::Release);
            self.tok.cancel();
        }
        self.completed.fetch_add(1, Ordering::Release);
    }
}

/// Parallel readiness-counter partial-order DAG executor over [`HeartbeatScheduler`].
pub fn execute_dag_parallel<E, F, R>(
    plan: &DagExecPlan,
    sched: &HeartbeatScheduler,
    parent_tok: Option<&CancelToken>,
    run_chunk: F,
    on_reclaim: R,
) -> Result<(), DagExecFailure<E>>
where
    E: Send,
    F: Fn(usize, &CancelToken) -> DagChunkOutcome<E> + Sync,
    R: Fn(usize) + Sync,
{
    let n = plan.chunk_count;
    let shared = ParDagShared::new(plan, parent_tok);
    let workers = sched.worker_count().min(n).max(1);

    sched.scope(|ctx| {
        ctx.run_driver_swarm(workers, TaskPriority::Mandatory, &|_wctx| loop {
            if shared.tok.is_cancelled() || shared.panic_aborted.load(Ordering::Acquire) {
                break;
            }
            let Some(u) = shared.pop_next_or_done() else {
                if shared.should_stop(n) {
                    break;
                }
                std::thread::yield_now();
                continue;
            };
            let _guard = WorkerInFlightGuard(&shared);
            match run_chunk(u, &shared.chunk_toks[u]) {
                DagChunkOutcome::Ok => shared.on_chunk_ok(u, &on_reclaim),
                DagChunkOutcome::Err(e) => shared.on_chunk_err(u, e),
                DagChunkOutcome::Cancelled => shared.on_chunk_cancelled(u),
            }
        });
    });

    if let Some((_, err)) = lock_unpoison(&shared.first_err).take() {
        Err(DagExecFailure::Chunk(err))
    } else if shared.cancelled.load(Ordering::Acquire)
        || shared.tok.is_cancelled()
        || shared.completed.load(Ordering::Acquire) < n
    {
        Err(DagExecFailure::Cancelled)
    } else {
        Ok(())
    }
}

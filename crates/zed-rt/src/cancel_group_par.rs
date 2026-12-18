//! Priority lane dispatch and `ParBool` execution engines over [`CancelGroup`],
//! [`HeartbeatScheduler`], and [`SerialScheduler`].

#![forbid(unsafe_code)]

use std::collections::VecDeque;
use std::sync::atomic::{AtomicU8, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use crate::SerialScheduler;
use crate::cancel_group::{
    CancelGroup, CancelToken, ParBoolLaneResult, ParBoolOutcome, RtParBoolOp, TaskPriority,
    lock_unpoison,
};
use crate::heartbeat::{HeartbeatScheduler, WorkerCtx};

const LANE_QUEUED: u8 = 0;
const LANE_CLAIMED: u8 = 1;
const LANE_DONE: u8 = 2;

/// Active priority queue shared by workers executing a [`CancelGroup`].
pub(crate) struct LaneDispatchState {
    lane_states: Vec<AtomicU8>,
    mandatory: Mutex<VecDeque<usize>>,
    speculative: Mutex<VecDeque<usize>>,
}

impl LaneDispatchState {
    pub(crate) fn new(lanes: &[CancelToken]) -> Self {
        let mut mandatory = VecDeque::new();
        let mut speculative = VecDeque::new();
        let mut lane_states = Vec::with_capacity(lanes.len());
        for (idx, tok) in lanes.iter().enumerate() {
            lane_states.push(AtomicU8::new(LANE_QUEUED));
            match tok.priority() {
                TaskPriority::Mandatory => mandatory.push_back(idx),
                TaskPriority::Speculative => speculative.push_back(idx),
            }
        }
        Self {
            lane_states,
            mandatory: Mutex::new(mandatory),
            speculative: Mutex::new(speculative),
        }
    }

    fn claim_lane(&self, idx: usize) -> bool {
        self.lane_states[idx]
            .compare_exchange(
                LANE_QUEUED,
                LANE_CLAIMED,
                Ordering::AcqRel,
                Ordering::Acquire,
            )
            .is_ok()
    }

    pub(crate) fn finish_lane(&self, idx: usize) {
        self.lane_states[idx].store(LANE_DONE, Ordering::Release);
    }

    /// Pops the next unclaimed lane, strictly draining every [`TaskPriority::Mandatory`]
    /// lane before touching any [`TaskPriority::Speculative`] lane.
    pub(crate) fn pop_next_lane(&self) -> Option<usize> {
        loop {
            let cand = {
                let mut mq = lock_unpoison(&self.mandatory);
                mq.pop_front()
            };
            if let Some(idx) = cand {
                if self.claim_lane(idx) {
                    return Some(idx);
                }
                continue;
            }
            let spec_cand = {
                let mut sq = lock_unpoison(&self.speculative);
                sq.pop_front()
            };
            let idx = spec_cand?;
            if self.claim_lane(idx) {
                return Some(idx);
            }
        }
    }

    pub(crate) fn enqueue_promoted(&self, lane: usize) {
        if self.lane_states[lane].load(Ordering::Acquire) == LANE_QUEUED {
            let mut mq = lock_unpoison(&self.mandatory);
            mq.push_front(lane);
        }
    }
}

impl CancelGroup {
    /// Executes all uncancelled lanes cooperatively across `sched` respecting
    /// [`TaskPriority`] and structured join teardown (zero dangling tasks).
    ///
    /// Returns one `Option<T>` per lane (`None` when a lane was cancelled before
    /// starting).
    pub fn run_parallel<T, F>(&self, sched: &HeartbeatScheduler, lane_fn: F) -> Vec<Option<T>>
    where
        T: Send,
        F: Fn(usize, &CancelToken, &WorkerCtx<'_>) -> T + Sync,
    {
        self.run_parallel_dyn(sched, &lane_fn)
    }

    fn run_parallel_dyn<T: Send>(
        &self,
        sched: &HeartbeatScheduler,
        lane_fn: &(dyn Fn(usize, &CancelToken, &WorkerCtx<'_>) -> T + Sync),
    ) -> Vec<Option<T>> {
        let n = self.lanes.len();
        if n == 0 {
            return Vec::new();
        }

        let dispatch = Arc::new(LaneDispatchState::new(&self.lanes));
        *lock_unpoison(&self.active_dispatch) = Some(Arc::clone(&dispatch));
        let results: Vec<Mutex<Option<T>>> = (0..n).map(|_| Mutex::new(None)).collect();
        let driver_prio = if self
            .lanes
            .iter()
            .any(|t| t.priority() == TaskPriority::Mandatory)
        {
            TaskPriority::Mandatory
        } else {
            TaskPriority::Speculative
        };
        let worker_budget = n.min(sched.worker_count());
        sched.scope(|ctx| {
            ctx.run_driver_swarm(worker_budget, driver_prio, &|wctx| {
                while let Some(idx) = dispatch.pop_next_lane() {
                    let tok = &self.lanes[idx];
                    if !tok.is_cancelled() {
                        let val = lane_fn(idx, tok, wctx);
                        *lock_unpoison(&results[idx]) = Some(val);
                    }
                    dispatch.finish_lane(idx);
                }
            });
        });
        *lock_unpoison(&self.active_dispatch) = None;
        results
            .into_iter()
            .map(|slot| lock_unpoison(&slot).take())
            .collect()
    }

    /// Executes all uncancelled lanes cooperatively on a single thread under
    /// [`SerialScheduler`], strictly draining [`TaskPriority::Mandatory`] lanes
    /// before [`TaskPriority::Speculative`] lanes and skipping cancelled lanes.
    pub fn run_serial<T, F>(&self, sched: &SerialScheduler, mut lane_fn: F) -> Vec<Option<T>>
    where
        F: FnMut(usize, &CancelToken) -> T,
    {
        self.run_serial_dyn(sched, &mut lane_fn)
    }

    fn run_serial_dyn<T>(
        &self,
        _sched: &SerialScheduler,
        lane_fn: &mut dyn FnMut(usize, &CancelToken) -> T,
    ) -> Vec<Option<T>> {
        let n = self.lanes.len();
        if n == 0 {
            return Vec::new();
        }
        let dispatch = Arc::new(LaneDispatchState::new(&self.lanes));
        *lock_unpoison(&self.active_dispatch) = Some(Arc::clone(&dispatch));
        let mut results: Vec<Option<T>> = (0..n).map(|_| None).collect();
        while let Some(idx) = dispatch.pop_next_lane() {
            let tok = &self.lanes[idx];
            if !tok.is_cancelled() {
                results[idx] = Some(lane_fn(idx, tok));
            }
            dispatch.finish_lane(idx);
        }
        *lock_unpoison(&self.active_dispatch) = None;
        results
    }
}

/// Evaluates an N-ary `ParBool` expression across `sched` using a caller-owned
/// [`CancelGroup`] (supporting nested parent tokens and custom priorities).
pub fn eval_par_bool_with_group<E, F>(
    op: RtParBoolOp,
    full_scan: bool,
    sched: &HeartbeatScheduler,
    group: &CancelGroup,
    lane_fn: F,
) -> ParBoolOutcome<E>
where
    E: Send,
    F: Fn(usize, &CancelToken, &WorkerCtx<'_>) -> ParBoolLaneResult<E> + Sync,
{
    if group.lane_count() == 0 {
        return ParBoolOutcome::Bool(op.identity());
    }
    let n = group.lane_count();
    let earliest_term = AtomicUsize::new(n);
    let raw = group.run_parallel(sched, |idx, tok, ctx| {
        let res = lane_fn(idx, tok, ctx);
        maybe_claim_or_cancel_tail(op, full_scan, group, &earliest_term, idx, &res);
        res
    });
    reduce_par_bool_results(op, full_scan, group, raw)
}

/// Evaluates an N-ary `ParBool` expression across `sched` using a fresh [`CancelGroup`].
pub fn eval_par_bool_parallel<E, F>(
    op: RtParBoolOp,
    full_scan: bool,
    sched: &HeartbeatScheduler,
    lane_count: usize,
    lane_fn: F,
) -> ParBoolOutcome<E>
where
    E: Send,
    F: Fn(usize, &CancelToken, &WorkerCtx<'_>) -> ParBoolLaneResult<E> + Sync,
{
    if lane_count == 0 {
        return ParBoolOutcome::Bool(op.identity());
    }
    let group = CancelGroup::new(lane_count);
    eval_par_bool_with_group(op, full_scan, sched, &group, lane_fn)
}

/// Evaluates an N-ary `ParBool` expression cooperatively on [`SerialScheduler`].
pub fn eval_par_bool_serial<E, F>(
    op: RtParBoolOp,
    full_scan: bool,
    sched: &SerialScheduler,
    lane_count: usize,
    mut lane_fn: F,
) -> ParBoolOutcome<E>
where
    F: FnMut(usize, &CancelToken) -> ParBoolLaneResult<E>,
{
    eval_par_bool_serial_dyn(op, full_scan, sched, lane_count, &mut lane_fn)
}

fn eval_par_bool_serial_dyn<E>(
    op: RtParBoolOp,
    full_scan: bool,
    sched: &SerialScheduler,
    lane_count: usize,
    lane_fn: &mut dyn FnMut(usize, &CancelToken) -> ParBoolLaneResult<E>,
) -> ParBoolOutcome<E> {
    if lane_count == 0 {
        return ParBoolOutcome::Bool(op.identity());
    }
    if !full_scan {
        let tok = CancelToken::new();
        let absorbing = op.absorbing();
        for idx in 0..lane_count {
            match lane_fn(idx, &tok) {
                ParBoolLaneResult::Bool(b) if b == absorbing => {
                    return ParBoolOutcome::Bool(absorbing);
                }
                ParBoolLaneResult::Bool(_) | ParBoolLaneResult::Cancelled => {}
                ParBoolLaneResult::Failure(e) => return ParBoolOutcome::Failure(e),
            }
        }
        return ParBoolOutcome::Bool(op.identity());
    }
    let group = CancelGroup::new(lane_count);
    let raw = group.run_serial_dyn(sched, lane_fn);
    reduce_par_bool_results(op, true, &group, raw)
}

fn maybe_claim_or_cancel_tail<E>(
    op: RtParBoolOp,
    full_scan: bool,
    group: &CancelGroup,
    earliest_err: &AtomicUsize,
    idx: usize,
    res: &ParBoolLaneResult<E>,
) {
    if full_scan {
        return;
    }
    match res {
        ParBoolLaneResult::Bool(b) if *b == op.absorbing() => {
            // Absorbing boolean short-circuit cancels all sibling lanes immediately.
            let _ = group.claim_winner(idx);
        }
        ParBoolLaneResult::Failure(_) => {
            // Failure only cancels higher-index lanes so earlier lanes can still report
            // deterministic leftmost errors (matching serial left-to-right order).
            let prev = earliest_err.fetch_min(idx, Ordering::AcqRel);
            if idx < prev {
                let stop = prev.min(group.lane_count());
                for j in (idx + 1)..stop {
                    group.cancel_lane(j);
                }
            }
        }
        ParBoolLaneResult::Bool(_) | ParBoolLaneResult::Cancelled => {}
    }
}

fn reduce_par_bool_results<E>(
    op: RtParBoolOp,
    full_scan: bool,
    group: &CancelGroup,
    raw: Vec<Option<ParBoolLaneResult<E>>>,
) -> ParBoolOutcome<E> {
    let mut acc = op.identity();
    let mut first_err: Option<E> = None;
    let mut saw_cancelled = false;
    let mut saw_none = false;
    for slot in raw {
        match slot {
            Some(ParBoolLaneResult::Bool(b)) => {
                if !full_scan && b == op.absorbing() {
                    return ParBoolOutcome::Bool(b);
                }
                acc = match op {
                    RtParBoolOp::And => acc && b,
                    RtParBoolOp::Or => acc || b,
                };
            }
            Some(ParBoolLaneResult::Failure(e)) => {
                if !full_scan {
                    return ParBoolOutcome::Failure(e);
                }
                if first_err.is_none() {
                    first_err = Some(e);
                }
            }
            Some(ParBoolLaneResult::Cancelled) => {
                saw_cancelled = true;
            }
            None => {
                saw_none = true;
            }
        }
    }
    if let Some(err) = first_err {
        return ParBoolOutcome::Failure(err);
    }
    if saw_cancelled || (saw_none && (group.is_cancelled() || group.winner().is_none())) {
        return ParBoolOutcome::Cancelled;
    }
    ParBoolOutcome::Bool(acc)
}

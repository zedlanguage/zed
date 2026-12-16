//! Structured N-way `race` combinators over [`CancelGroup`] (`R9-02c/eop-workflows`).
//!
//! Guarantees first-winner structured cancellation, deterministic tie-breaking by
//! lowest `(completed_at_ms, branch_idx)`, fail-closed behavior on empty/cancelled/all-failed
//! races, and zero leaked Perceus / [`RtHeap`] handles.

#![forbid(unsafe_code)]

use super::test_clock_rt::TestClockRt;
use std::sync::atomic::{AtomicUsize, Ordering};

use super::{CancelGroup, CancelToken};
use crate::heap::RtHeap;
use crate::heartbeat::{HeartbeatScheduler, WorkerCtx};
use crate::owned::OwnedWord;

/// Result produced by one branch participating in a structured [`CancelGroup`] race.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RaceBranchResult<T, E> {
    /// Branch succeeded with `value` at virtual/logical timestamp `completed_at_ms`.
    Ok {
        /// Winning candidate payload.
        value: T,
        /// Completion timestamp in milliseconds (`0` for immediate wall-clock races).
        completed_at_ms: u64,
    },
    /// Branch failed with typed error `E`.
    Err(E),
    /// Branch observed cancellation before completing.
    Cancelled,
}

impl<T, E> RaceBranchResult<T, E> {
    /// Constructs a successful branch result with timestamp `0`.
    #[must_use]
    pub const fn ok(value: T) -> Self {
        Self::Ok {
            value,
            completed_at_ms: 0,
        }
    }

    /// Constructs a successful branch result with an explicit virtual timestamp.
    #[must_use]
    pub const fn ok_at(value: T, completed_at_ms: u64) -> Self {
        Self::Ok {
            value,
            completed_at_ms,
        }
    }

    /// Constructs a failed branch result.
    #[must_use]
    pub const fn err(error: E) -> Self {
        Self::Err(error)
    }

    /// Constructs a cancelled branch result.
    #[must_use]
    pub const fn cancelled() -> Self {
        Self::Cancelled
    }
}

/// Final structured outcome of an N-way [`CancelGroup`] race.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RaceOutcome<T, E> {
    /// One branch won; all losing branches have been cancelled cleanly.
    Won {
        /// Winning zero-based branch index (tie-broken by lowest index).
        branch: usize,
        /// Winning branch value.
        value: T,
        /// Completion timestamp in milliseconds.
        completed_at_ms: u64,
    },
    /// Every branch failed (errors preserved in ascending branch-index order).
    AllFailed(Vec<E>),
    /// Enclosing group was already cancelled or externally cancelled before winning.
    Cancelled,
    /// Race had zero candidate branches (`lane_count == 0`).
    Empty,
}

/// Executes an N-way structured serial race with explicit `discard` cleanup for
/// every non-winning `Ok` payload (preventing resource/heap handle leaks).
pub fn race_serial_with_cleanup<T, E, F, D>(
    group: &CancelGroup,
    mut branch_fn: F,
    mut discard: D,
) -> RaceOutcome<T, E>
where
    F: FnMut(usize, &CancelToken) -> RaceBranchResult<T, E>,
    D: FnMut(T),
{
    race_serial_dyn(group, &mut branch_fn, &mut discard)
}

fn race_serial_dyn<T, E>(
    group: &CancelGroup,
    branch_fn: &mut dyn FnMut(usize, &CancelToken) -> RaceBranchResult<T, E>,
    discard: &mut dyn FnMut(T),
) -> RaceOutcome<T, E> {
    let n = group.lane_count();
    if n == 0 {
        return RaceOutcome::Empty;
    }
    if group.is_cancelled() {
        return RaceOutcome::Cancelled;
    }
    let mut best: Option<(u64, usize, T)> = None;
    let mut errors: Vec<E> = Vec::new();
    for (idx, tok) in group.lanes.iter().enumerate() {
        if group.is_cancelled() {
            break;
        }
        if tok.is_cancelled() {
            continue;
        }
        match branch_fn(idx, tok) {
            RaceBranchResult::Ok {
                value,
                completed_at_ms,
            } => {
                let candidate = (completed_at_ms, idx);
                let replace = best
                    .as_ref()
                    .is_none_or(|(b_ms, b_idx, _)| candidate < (*b_ms, *b_idx));
                if replace {
                    if let Some((_, _, old)) = best.replace((completed_at_ms, idx, value)) {
                        discard(old);
                    }
                    if completed_at_ms == 0 {
                        let _ = group.claim_winner(idx);
                    }
                } else {
                    discard(value);
                }
            }
            RaceBranchResult::Err(e) => errors.push(e),
            RaceBranchResult::Cancelled => {}
        }
    }
    finalize_race_outcome(group, best, errors, discard)
}

/// Executes an N-way structured serial race dropping non-winning values cleanly.
pub fn race_serial<T, E, F>(group: &CancelGroup, mut branch_fn: F) -> RaceOutcome<T, E>
where
    F: FnMut(usize, &CancelToken) -> RaceBranchResult<T, E>,
{
    race_serial_dyn(group, &mut branch_fn, &mut drop)
}

/// Executes an N-way virtual-clock race against `clock`, advancing `clock` to
/// the winning branch's completion timestamp and tie-breaking strictly by lowest index.
pub fn race_virtual<T, E, F>(
    group: &CancelGroup,
    clock: &mut TestClockRt,
    mut branch_fn: F,
) -> RaceOutcome<T, E>
where
    F: FnMut(usize, &CancelToken, u64) -> RaceBranchResult<T, E>,
{
    let base_ms = clock.now_ms();
    let outcome = race_serial_dyn(
        group,
        &mut |idx, tok| branch_fn(idx, tok, base_ms),
        &mut drop,
    );
    if let RaceOutcome::Won {
        completed_at_ms, ..
    } = &outcome
        && *completed_at_ms > clock.now_ms()
    {
        let _ = clock.adjust_ms(*completed_at_ms - clock.now_ms());
    }
    outcome
}

/// Executes an N-way parallel race over [`HeartbeatScheduler`] with structured
/// cancellation, zero dangling tasks, and deterministic `(completed_at_ms, branch)`
/// tie-breaking.
pub fn race_parallel<T, E, F>(
    sched: &HeartbeatScheduler,
    group: &CancelGroup,
    branch_fn: F,
) -> RaceOutcome<T, E>
where
    T: Send,
    E: Send,
    F: Fn(usize, &CancelToken, &WorkerCtx<'_>) -> RaceBranchResult<T, E> + Sync,
{
    race_parallel_dyn(sched, group, &branch_fn)
}

fn race_parallel_dyn<T: Send, E: Send>(
    sched: &HeartbeatScheduler,
    group: &CancelGroup,
    branch_fn: &(dyn Fn(usize, &CancelToken, &WorkerCtx<'_>) -> RaceBranchResult<T, E> + Sync),
) -> RaceOutcome<T, E> {
    if group.lane_count() == 0 {
        return RaceOutcome::Empty;
    }
    if group.is_cancelled() {
        return RaceOutcome::Cancelled;
    }
    let n = group.lane_count();
    let earliest_zero = AtomicUsize::new(n);
    let raw = group.run_parallel(sched, |idx, tok, wctx| {
        let res = branch_fn(idx, tok, wctx);
        if matches!(
            res,
            RaceBranchResult::Ok {
                completed_at_ms: 0,
                ..
            }
        ) {
            let prev = earliest_zero.fetch_min(idx, Ordering::AcqRel);
            let limit = prev.min(n);
            for j in (idx + 1).min(limit)..limit {
                let _ = group.cancel_lane(j);
            }
        }
        res
    });
    let mut best: Option<(u64, usize, T)> = None;
    let mut errors: Vec<E> = Vec::new();
    for (idx, slot) in raw.into_iter().enumerate() {
        match slot {
            Some(RaceBranchResult::Ok {
                value,
                completed_at_ms,
            }) => {
                let replace = best
                    .as_ref()
                    .is_none_or(|(b_ms, b_idx, _)| (completed_at_ms, idx) < (*b_ms, *b_idx));
                if replace {
                    best = Some((completed_at_ms, idx, value));
                }
            }
            Some(RaceBranchResult::Err(e)) => errors.push(e),
            Some(RaceBranchResult::Cancelled) | None => {}
        }
    }
    finalize_race_outcome(group, best, errors, &mut drop)
}

/// Executes an N-way race whose branches allocate [`OwnedWord`] objects on `heap`,
/// guaranteeing every losing branch's [`OwnedWord`] is released (`live_objects() == 0`
/// once the winning handle is released or on failure/cancellation).
pub fn race_owned_words<E, F>(
    heap: &mut RtHeap,
    group: &CancelGroup,
    mut branch_fn: F,
) -> RaceOutcome<OwnedWord, E>
where
    F: FnMut(&mut RtHeap, usize, &CancelToken) -> RaceBranchResult<OwnedWord, E>,
{
    race_owned_words_dyn(heap, group, &mut branch_fn)
}

fn race_owned_words_dyn<E>(
    heap: &mut RtHeap,
    group: &CancelGroup,
    branch_fn: &mut dyn FnMut(&mut RtHeap, usize, &CancelToken) -> RaceBranchResult<OwnedWord, E>,
) -> RaceOutcome<OwnedWord, E> {
    let n = group.lane_count();
    if n == 0 {
        return RaceOutcome::Empty;
    }
    if group.is_cancelled() {
        return RaceOutcome::Cancelled;
    }
    let mut best: Option<(u64, usize, OwnedWord)> = None;
    let mut errors: Vec<E> = Vec::new();
    for (idx, tok) in group.lanes.iter().enumerate() {
        if group.is_cancelled() {
            break;
        }
        if tok.is_cancelled() {
            continue;
        }
        match branch_fn(heap, idx, tok) {
            RaceBranchResult::Ok {
                value,
                completed_at_ms,
            } => {
                let replace = best
                    .as_ref()
                    .is_none_or(|(b_ms, b_idx, _)| (completed_at_ms, idx) < (*b_ms, *b_idx));
                if replace {
                    if let Some((_, _, old)) = best.replace((completed_at_ms, idx, value)) {
                        let _ = heap.release(old);
                    }
                    if completed_at_ms == 0 {
                        let _ = group.claim_winner(idx);
                    }
                } else {
                    let _ = heap.release(value);
                }
            }
            RaceBranchResult::Err(e) => errors.push(e),
            RaceBranchResult::Cancelled => {}
        }
    }
    finalize_race_outcome(group, best, errors, &mut |w| {
        let _ = heap.release(w);
    })
}

fn finalize_race_outcome<T, E>(
    group: &CancelGroup,
    best: Option<(u64, usize, T)>,
    errors: Vec<E>,
    discard: &mut dyn FnMut(T),
) -> RaceOutcome<T, E> {
    if group.is_cancelled() {
        if let Some((_, _, val)) = best {
            discard(val);
        }
        return RaceOutcome::Cancelled;
    }
    if let Some((completed_at_ms, branch, value)) = best {
        let _ = group.claim_winner(branch);
        RaceOutcome::Won {
            branch,
            value,
            completed_at_ms,
        }
    } else if !errors.is_empty() {
        RaceOutcome::AllFailed(errors)
    } else {
        RaceOutcome::Cancelled
    }
}

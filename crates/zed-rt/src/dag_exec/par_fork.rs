//! Runtime `ParFork` execution (`All`, `CancelOnFalse`, `CancelOnTrue`,
//! `SpeculativeSelect`) over [`HeartbeatScheduler`] and [`CancelGroup`]
//! (`R7-02b/par-fork-plan`, `design/05-05 §3.4–§3.5`).

#![forbid(unsafe_code)]

use std::sync::atomic::{AtomicUsize, Ordering};

use crate::SerialScheduler;
use crate::cancel_group::{
    CancelGroup, CancelToken, ParBoolLaneResult, ParBoolOutcome, RtParBoolOp, TaskPriority,
    eval_par_bool_parallel, eval_par_bool_serial,
};
use crate::heartbeat::{HeartbeatScheduler, WorkerCtx};

use super::{ParForkOutcome, SpecBranchResult, SpecExecStats, SpecPolicyRuntime, SpecPortTx};

const CHOSEN_PENDING: usize = usize::MAX;
const CHOSEN_FAILED: usize = usize::MAX - 1;

enum SpecLaneOut<T, E, W> {
    Cond(SpecBranchResult<usize, E>),
    Arm(usize, SpecBranchResult<T, E>, SpecPortTx<W>),
}

type AllBranchFn<'a, T, E> =
    dyn Fn(usize, &CancelToken, &WorkerCtx<'_>) -> SpecBranchResult<T, E> + Sync + 'a;
type CancelBranchFn<'a, E> = dyn Fn(usize, &CancelToken) -> ParBoolLaneResult<E> + Sync + 'a;
type SpecCondFn<'a, E> = dyn Fn(&CancelToken) -> SpecBranchResult<usize, E> + Sync + 'a;
type SpecArmFn<'a, T, E, W> =
    dyn Fn(usize, &CancelToken, &mut SpecPortTx<W>) -> SpecBranchResult<T, E> + Sync + 'a;

/// Executes `branch_count` independent `JoinMode::All` branches concurrently
/// across `sched`, cancelling only later siblings (`j > idx`) on failure so
/// earlier lanes always complete and the lowest-index failure is deterministic.
pub fn eval_par_fork_all<T, E, F>(
    branch_count: usize,
    sched: &HeartbeatScheduler,
    parent_tok: Option<&CancelToken>,
    branch_fn: F,
) -> ParForkOutcome<T, E>
where
    T: Send,
    E: Send,
    F: Fn(usize, &CancelToken, &WorkerCtx<'_>) -> SpecBranchResult<T, E> + Sync,
{
    eval_par_fork_all_dyn(branch_count, sched, parent_tok, &branch_fn)
}

fn eval_par_fork_all_dyn<T: Send, E: Send>(
    branch_count: usize,
    sched: &HeartbeatScheduler,
    parent_tok: Option<&CancelToken>,
    branch_fn: &AllBranchFn<'_, T, E>,
) -> ParForkOutcome<T, E> {
    if branch_count == 0 {
        return ParForkOutcome::Values(Vec::new());
    }
    let prios = vec![TaskPriority::Mandatory; branch_count];
    let group = match parent_tok {
        Some(p) => CancelGroup::with_parent(p, &prios),
        None => CancelGroup::with_priorities(&prios),
    };
    let earliest_fail = AtomicUsize::new(branch_count);
    let raw = group.run_parallel(sched, |idx, tok, wctx| {
        let res = branch_fn(idx, tok, wctx);
        if matches!(res, SpecBranchResult::Err(_)) {
            let prev = earliest_fail.fetch_min(idx, Ordering::AcqRel);
            if idx < prev {
                for later in (idx + 1)..prev.min(branch_count) {
                    let _ = group.cancel_lane(later);
                }
            }
        }
        res
    });
    reduce_all_outcomes(raw, parent_tok.is_some_and(CancelToken::is_cancelled))
}

/// Single-threaded deterministic baseline for `JoinMode::All` (`1-thread == N-thread`).
pub fn eval_par_fork_all_serial<T, E, F>(
    branch_count: usize,
    mut branch_fn: F,
) -> ParForkOutcome<T, E>
where
    F: FnMut(usize) -> SpecBranchResult<T, E>,
{
    eval_par_fork_all_serial_dyn(branch_count, &mut branch_fn)
}

fn eval_par_fork_all_serial_dyn<T, E>(
    branch_count: usize,
    branch_fn: &mut dyn FnMut(usize) -> SpecBranchResult<T, E>,
) -> ParForkOutcome<T, E> {
    let mut vals = Vec::with_capacity(branch_count);
    for idx in 0..branch_count {
        match branch_fn(idx) {
            SpecBranchResult::Ok(v) => vals.push(v),
            SpecBranchResult::Err(e) => return ParForkOutcome::Failure(e),
            SpecBranchResult::Cancelled => return ParForkOutcome::Cancelled,
        }
    }
    ParForkOutcome::Values(vals)
}

/// Thin delegation for `CancelOnFalse` / `CancelOnTrue` onto `cancel_group`.
pub fn eval_par_fork_cancel<E, F>(
    op: RtParBoolOp,
    branch_count: usize,
    sched: Option<&HeartbeatScheduler>,
    branch_fn: F,
) -> ParBoolOutcome<E>
where
    E: Send,
    F: Fn(usize, &CancelToken) -> ParBoolLaneResult<E> + Sync,
{
    eval_par_fork_cancel_dyn(op, branch_count, sched, &branch_fn)
}

fn eval_par_fork_cancel_dyn<E: Send>(
    op: RtParBoolOp,
    branch_count: usize,
    sched: Option<&HeartbeatScheduler>,
    branch_fn: &CancelBranchFn<'_, E>,
) -> ParBoolOutcome<E> {
    match sched {
        Some(hb) => {
            eval_par_bool_parallel(op, false, hb, branch_count, |i, tok, _| branch_fn(i, tok))
        }
        None => eval_par_bool_serial(op, false, &SerialScheduler, branch_count, |i, tok| {
            branch_fn(i, tok)
        }),
    }
}

/// Single-threaded deterministic baseline for `JoinMode::SpeculativeSelect`.
///
/// Evaluates `cond_fn` first; never evaluates non-taken arms, commits ONLY the
/// selected arm's [`SpecPortTx`], and returns bit-identical output to
/// [`eval_speculative_select`].
pub fn eval_speculative_select_serial<T, E, W, FC, FA>(
    arm_count: usize,
    cond_fn: FC,
    arm_fn: FA,
    port_sink: &mut Vec<W>,
) -> ParForkOutcome<T, E>
where
    FC: FnOnce(&CancelToken) -> SpecBranchResult<usize, E>,
    FA: FnOnce(usize, &CancelToken, &mut SpecPortTx<W>) -> SpecBranchResult<T, E>,
{
    eval_speculative_select_serial_with_tok(arm_count, None, cond_fn, arm_fn, port_sink)
}

fn eval_speculative_select_serial_with_tok<T, E, W, FC, FA>(
    arm_count: usize,
    parent_tok: Option<&CancelToken>,
    cond_fn: FC,
    arm_fn: FA,
    port_sink: &mut Vec<W>,
) -> ParForkOutcome<T, E>
where
    FC: FnOnce(&CancelToken) -> SpecBranchResult<usize, E>,
    FA: FnOnce(usize, &CancelToken, &mut SpecPortTx<W>) -> SpecBranchResult<T, E>,
{
    let tok = parent_tok.map_or_else(CancelToken::new, CancelToken::child);
    if tok.is_cancelled() {
        return ParForkOutcome::Cancelled;
    }
    let arm_idx = match cond_fn(&tok) {
        SpecBranchResult::Ok(idx) if idx < arm_count => idx,
        SpecBranchResult::Ok(_) | SpecBranchResult::Cancelled => return ParForkOutcome::Cancelled,
        SpecBranchResult::Err(e) => return ParForkOutcome::Failure(e),
    };
    if tok.is_cancelled() {
        return ParForkOutcome::Cancelled;
    }
    let mut tx = SpecPortTx::new();
    match arm_fn(arm_idx, &tok, &mut tx) {
        SpecBranchResult::Ok(value) => {
            tx.commit(port_sink);
            ParForkOutcome::Selected { arm_idx, value }
        }
        SpecBranchResult::Err(e) => {
            tx.rollback();
            ParForkOutcome::Failure(e)
        }
        SpecBranchResult::Cancelled => {
            tx.rollback();
            ParForkOutcome::Cancelled
        }
    }
}

/// Executes `JoinMode::SpeculativeSelect` over `sched` and `CancelGroup`
/// (`design/05-05 §3.5(3)`).
pub fn eval_speculative_select<T, E, W, FC, FA>(
    arm_count: usize,
    policy: SpecPolicyRuntime,
    sched: &HeartbeatScheduler,
    parent_tok: Option<&CancelToken>,
    cond_fn: FC,
    arm_fn: FA,
    port_sink: &mut Vec<W>,
) -> (ParForkOutcome<T, E>, SpecExecStats)
where
    T: Send,
    E: Send,
    W: Send,
    FC: Fn(&CancelToken) -> SpecBranchResult<usize, E> + Sync,
    FA: Fn(usize, &CancelToken, &mut SpecPortTx<W>) -> SpecBranchResult<T, E> + Sync,
{
    eval_speculative_select_dyn(
        arm_count, policy, sched, parent_tok, &cond_fn, &arm_fn, port_sink,
    )
}

fn eval_speculative_select_dyn<T: Send, E: Send, W: Send>(
    arm_count: usize,
    policy: SpecPolicyRuntime,
    sched: &HeartbeatScheduler,
    parent_tok: Option<&CancelToken>,
    cond_fn: &SpecCondFn<'_, E>,
    arm_fn: &SpecArmFn<'_, T, E, W>,
    port_sink: &mut Vec<W>,
) -> (ParForkOutcome<T, E>, SpecExecStats) {
    if arm_count == 0 || !policy.allows_speculation(sched.idle_workers()) {
        let out = eval_speculative_select_serial_with_tok(
            arm_count, parent_tok, cond_fn, arm_fn, port_sink,
        );
        return (out, SpecExecStats::default());
    }
    let masked_arms: Vec<usize> = (0..arm_count.min(32))
        .filter(|&i| (policy.spec_arm_mask & (1u32 << i)) != 0)
        .collect();
    if masked_arms.is_empty() {
        let out = eval_speculative_select_serial_with_tok(
            arm_count, parent_tok, cond_fn, arm_fn, port_sink,
        );
        return (out, SpecExecStats::default());
    }
    if parent_tok.is_some_and(CancelToken::is_cancelled) {
        return (ParForkOutcome::Cancelled, SpecExecStats::default());
    }

    let mut prios = Vec::with_capacity(1 + masked_arms.len());
    prios.push(TaskPriority::Mandatory);
    prios.resize(1 + masked_arms.len(), TaskPriority::Speculative);
    let group = match parent_tok {
        Some(p) => CancelGroup::with_parent(p, &prios),
        None => CancelGroup::with_priorities(&prios),
    };
    let chosen_arm = AtomicUsize::new(CHOSEN_PENDING);
    let promoted = AtomicUsize::new(0);

    let raw = group.run_parallel(sched, |lane, tok, _wctx| {
        if lane == 0 {
            let cres = cond_fn(tok);
            dispatch_spec_cond_result(
                &cres,
                arm_count,
                &masked_arms,
                &group,
                &chosen_arm,
                &promoted,
            );
            SpecLaneOut::Cond(cres)
        } else {
            let arm_idx = masked_arms[lane - 1];
            let mut tx = SpecPortTx::new();
            let ares = arm_fn(arm_idx, tok, &mut tx);
            SpecLaneOut::Arm(arm_idx, ares, tx)
        }
    });

    finalize_spec_select(
        raw,
        arm_count,
        promoted.load(Ordering::Relaxed) != 0,
        parent_tok,
        arm_fn,
        port_sink,
    )
}

fn dispatch_spec_cond_result<E>(
    cres: &SpecBranchResult<usize, E>,
    arm_count: usize,
    masked_arms: &[usize],
    group: &CancelGroup,
    chosen_arm: &AtomicUsize,
    promoted: &AtomicUsize,
) {
    match cres {
        SpecBranchResult::Ok(idx) if *idx < arm_count => {
            chosen_arm.store(*idx, Ordering::Release);
            if let Some(pos) = masked_arms.iter().position(|&a| a == *idx) {
                let win_lane = 1 + pos;
                if group.promote_to_mandatory(win_lane) {
                    promoted.store(1, Ordering::Relaxed);
                }
                let _ = group.cancel_all_except(win_lane);
            } else {
                group.cancel_all();
            }
        }
        _ => {
            chosen_arm.store(CHOSEN_FAILED, Ordering::Release);
            group.cancel_all();
        }
    }
}

fn finalize_spec_select<T, E, W>(
    raw: Vec<Option<SpecLaneOut<T, E, W>>>,
    arm_count: usize,
    promoted_winner: bool,
    parent_tok: Option<&CancelToken>,
    arm_fn: &SpecArmFn<'_, T, E, W>,
    port_sink: &mut Vec<W>,
) -> (ParForkOutcome<T, E>, SpecExecStats) {
    let mut stats = SpecExecStats {
        speculated: true,
        promoted_winner,
        suppressed_failures: 0,
        rolled_back_txs: 0,
    };
    let mut iter = raw.into_iter();
    let cond_out = match iter.next().flatten() {
        Some(SpecLaneOut::Cond(c)) => c,
        _ => SpecBranchResult::Cancelled,
    };
    let win_idx = match cond_out {
        SpecBranchResult::Ok(idx) if idx < arm_count => idx,
        SpecBranchResult::Err(e) => {
            discard_non_taken(iter, &mut stats);
            return (ParForkOutcome::Failure(e), stats);
        }
        _ => {
            discard_non_taken(iter, &mut stats);
            return (ParForkOutcome::Cancelled, stats);
        }
    };
    let mut winner_res: Option<(SpecBranchResult<T, E>, SpecPortTx<W>)> = None;
    for slot in iter {
        if let Some(SpecLaneOut::Arm(a_idx, a_res, mut tx)) = slot {
            if a_idx == win_idx {
                winner_res = Some((a_res, tx));
            } else {
                record_discarded_arm(&a_res, &mut tx, &mut stats);
            }
        }
    }
    let (res, mut tx) = match winner_res {
        Some((SpecBranchResult::Cancelled, mut t)) => {
            t.rollback();
            run_arm_direct(win_idx, parent_tok, arm_fn)
        }
        Some(pair) => pair,
        None => run_arm_direct(win_idx, parent_tok, arm_fn),
    };
    let outcome = match res {
        SpecBranchResult::Ok(value) => {
            tx.commit(port_sink);
            ParForkOutcome::Selected {
                arm_idx: win_idx,
                value,
            }
        }
        SpecBranchResult::Err(e) => {
            tx.rollback();
            ParForkOutcome::Failure(e)
        }
        SpecBranchResult::Cancelled => {
            tx.rollback();
            ParForkOutcome::Cancelled
        }
    };
    (outcome, stats)
}

fn run_arm_direct<T, E, W>(
    win_idx: usize,
    parent_tok: Option<&CancelToken>,
    arm_fn: &SpecArmFn<'_, T, E, W>,
) -> (SpecBranchResult<T, E>, SpecPortTx<W>) {
    let mut fresh = SpecPortTx::new();
    let tok = parent_tok.map_or_else(CancelToken::new, CancelToken::child);
    if tok.is_cancelled() {
        return (SpecBranchResult::Cancelled, fresh);
    }
    (arm_fn(win_idx, &tok, &mut fresh), fresh)
}

fn discard_non_taken<T, E, W>(
    iter: impl Iterator<Item = Option<SpecLaneOut<T, E, W>>>,
    stats: &mut SpecExecStats,
) {
    for slot in iter {
        if let Some(SpecLaneOut::Arm(_, a_res, mut tx)) = slot {
            record_discarded_arm(&a_res, &mut tx, stats);
        }
    }
}

fn record_discarded_arm<T, E, W>(
    res: &SpecBranchResult<T, E>,
    tx: &mut SpecPortTx<W>,
    stats: &mut SpecExecStats,
) {
    if matches!(res, SpecBranchResult::Err(_)) {
        stats.suppressed_failures += 1;
    }
    if !tx.is_empty() {
        stats.rolled_back_txs += 1;
    }
    tx.rollback();
}

fn reduce_all_outcomes<T, E>(
    raw: Vec<Option<SpecBranchResult<T, E>>>,
    parent_cancelled: bool,
) -> ParForkOutcome<T, E> {
    let mut first_err: Option<E> = None;
    let mut vals = Vec::with_capacity(raw.len());
    let mut any_cancelled = false;
    for slot in raw {
        match slot {
            Some(SpecBranchResult::Ok(v)) => {
                if first_err.is_none() {
                    vals.push(v);
                }
            }
            Some(SpecBranchResult::Err(e)) => {
                if first_err.is_none() {
                    first_err = Some(e);
                }
            }
            Some(SpecBranchResult::Cancelled) | None => {
                any_cancelled = true;
            }
        }
    }
    if let Some(e) = first_err {
        ParForkOutcome::Failure(e)
    } else if parent_cancelled || any_cancelled {
        ParForkOutcome::Cancelled
    } else {
        ParForkOutcome::Values(vals)
    }
}

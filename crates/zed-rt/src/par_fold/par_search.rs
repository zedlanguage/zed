//! Parallel witness search (`find`, `findLast`, `findAny`, `only`, `full_scan`) over `CancelGroup`.

#![forbid(unsafe_code)]

use std::sync::atomic::{AtomicUsize, Ordering};

use crate::cancel_group::CancelGroup;
use crate::heartbeat::HeartbeatScheduler;

/// Default chunk count upper bound when splitting work across workers.
pub const DEFAULT_PAR_SEARCH_CHUNKS: usize = 8;

/// Minimum chunk size per worker lane to avoid tiny-task overhead.
pub const MIN_PAR_SEARCH_CHUNK: usize = 64;

/// Batched cancellation poll stride inside parallel search lanes (`< 1%` atomic overhead).
const PAR_SEARCH_CANCEL_STRIDE: usize = 64;

/// Witness search cancellation mode (`design/03-03 §3.4.1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParSearchMode {
    /// Earliest matching key/index (`m.find`); cancels chunks strictly beyond `k*`.
    First,
    /// Latest matching key/index (`m.findLast`); cancels chunks strictly before `k*`.
    Last,
    /// Any matching witness (`m.findAny`); cancels all sibling chunks immediately.
    Any,
    /// Unique witness (`m.only(p)`); cancels all chunks immediately on 2nd match.
    Only,
}

/// Outcome of a witness search across `0..len`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ParSearchOutcome<T> {
    /// Winning witness index and payload.
    Found {
        /// Zero-based canonical index of the winning element.
        index: usize,
        /// Extracted witness payload.
        value: T,
    },
    /// No element matched the predicate.
    None,
    /// More than one element matched under [`ParSearchMode::Only`].
    Multiple,
}

/// Witness search over `0..len`: inline below `tau_fork`, `CancelGroup` parallel above.
pub fn par_search_chunks<T, F>(
    len: usize,
    tau_fork: usize,
    full_scan: bool,
    mode: ParSearchMode,
    eval: F,
) -> ParSearchOutcome<T>
where
    T: Send + 'static,
    F: Fn(usize) -> Option<T> + Send + Sync,
{
    par_search_chunks_dyn(len, tau_fork, full_scan, mode, &eval)
}

fn par_search_chunks_dyn<T: Send + 'static>(
    len: usize,
    tau_fork: usize,
    full_scan: bool,
    mode: ParSearchMode,
    eval: &(dyn Fn(usize) -> Option<T> + Sync),
) -> ParSearchOutcome<T> {
    if len == 0 {
        return ParSearchOutcome::None;
    }
    if full_scan {
        return run_full_scan(len, mode, eval);
    }
    if len <= tau_fork {
        return run_inline_short_circuit(len, mode, eval);
    }
    run_parallel_chunks(len, mode, eval)
}

fn run_full_scan<T>(
    len: usize,
    mode: ParSearchMode,
    eval: &(dyn Fn(usize) -> Option<T> + Sync),
) -> ParSearchOutcome<T> {
    let mut best: Option<(usize, T)> = None;
    let mut match_count: usize = 0;
    for idx in 0..len {
        if let Some(val) = eval(idx) {
            match_count += 1;
            match mode {
                ParSearchMode::First | ParSearchMode::Any | ParSearchMode::Only => {
                    if best.is_none() {
                        best = Some((idx, val));
                    }
                }
                ParSearchMode::Last => {
                    best = Some((idx, val));
                }
            }
        }
    }
    if mode == ParSearchMode::Only && match_count > 1 {
        return ParSearchOutcome::Multiple;
    }
    match best {
        Some((index, value)) => ParSearchOutcome::Found { index, value },
        None => ParSearchOutcome::None,
    }
}

fn run_inline_short_circuit<T>(
    len: usize,
    mode: ParSearchMode,
    eval: &(dyn Fn(usize) -> Option<T> + Sync),
) -> ParSearchOutcome<T> {
    match mode {
        ParSearchMode::First | ParSearchMode::Any => {
            for idx in 0..len {
                if let Some(value) = eval(idx) {
                    return ParSearchOutcome::Found { index: idx, value };
                }
            }
            ParSearchOutcome::None
        }
        ParSearchMode::Last => {
            let mut idx = len;
            while idx > 0 {
                idx -= 1;
                if let Some(value) = eval(idx) {
                    return ParSearchOutcome::Found { index: idx, value };
                }
            }
            ParSearchOutcome::None
        }
        ParSearchMode::Only => {
            let mut found: Option<(usize, T)> = None;
            for idx in 0..len {
                if let Some(value) = eval(idx) {
                    if found.is_some() {
                        return ParSearchOutcome::Multiple;
                    }
                    found = Some((idx, value));
                }
            }
            match found {
                Some((index, value)) => ParSearchOutcome::Found { index, value },
                None => ParSearchOutcome::None,
            }
        }
    }
}

fn chunk_bounds(len: usize, num_chunks: usize, chunk_idx: usize) -> (usize, usize) {
    let base = len / num_chunks;
    let rem = len % num_chunks;
    let start = chunk_idx * base + chunk_idx.min(rem);
    let extra = usize::from(chunk_idx < rem);
    (start, start + base + extra)
}

fn run_parallel_chunks<T: Send + 'static>(
    len: usize,
    mode: ParSearchMode,
    eval: &(dyn Fn(usize) -> Option<T> + Sync),
) -> ParSearchOutcome<T> {
    let max_by_min = (len / MIN_PAR_SEARCH_CHUNK).max(1);
    let num_chunks = DEFAULT_PAR_SEARCH_CHUNKS.min(max_by_min);
    if num_chunks <= 1 {
        return run_inline_short_circuit(len, mode, eval);
    }
    let workers = num_chunks.min(4);
    let run_with = |sched: &HeartbeatScheduler| {
        let group = CancelGroup::new(num_chunks);
        let tokens: Vec<_> = (0..num_chunks)
            .filter_map(|i| group.lane_token(i).cloned())
            .collect();
        let best_rank = AtomicUsize::new(usize::MAX);
        let match_count = AtomicUsize::new(0);
        let raw = group.run_parallel(sched, |lane, tok, _| {
            let (start, end) = chunk_bounds(len, num_chunks, lane);
            eval_parallel_lane(
                lane,
                num_chunks,
                start,
                end,
                mode,
                tok,
                &tokens,
                &best_rank,
                &match_count,
                eval,
            )
        });
        merge_parallel_results(mode, raw)
    };
    crate::shared_pool::with_shared_pool(workers, |opt| {
        opt.map_or_else(|| run_inline_short_circuit(len, mode, eval), run_with)
    })
    .unwrap_or_else(|_| run_inline_short_circuit(len, mode, eval))
}

#[expect(
    clippy::too_many_arguments,
    reason = "parallel lane helper coordinates chunk bounds, cancellation tokens, and atomic rank"
)]
fn eval_parallel_lane<T>(
    lane: usize,
    num_chunks: usize,
    start: usize,
    end: usize,
    mode: ParSearchMode,
    tok: &crate::cancel_group::CancelToken,
    tokens: &[crate::cancel_group::CancelToken],
    best_rank: &AtomicUsize,
    match_count: &AtomicUsize,
    eval: &(dyn Fn(usize) -> Option<T> + Sync),
) -> ParSearchOutcome<T> {
    match mode {
        ParSearchMode::First => {
            for (step, idx) in (start..end).enumerate() {
                if (step & (PAR_SEARCH_CANCEL_STRIDE - 1)) == 0
                    && (tok.is_cancelled() || best_rank.load(Ordering::Acquire) < lane)
                {
                    return ParSearchOutcome::None;
                }
                if let Some(value) = eval(idx) {
                    best_rank.fetch_min(lane, Ordering::AcqRel);
                    tokens
                        .iter()
                        .skip(lane + 1)
                        .for_each(crate::cancel_group::CancelToken::cancel);
                    return ParSearchOutcome::Found { index: idx, value };
                }
            }
            ParSearchOutcome::None
        }
        ParSearchMode::Last => {
            let rev_rank = num_chunks - 1 - lane;
            for (step, idx) in (start..end).rev().enumerate() {
                if (step & (PAR_SEARCH_CANCEL_STRIDE - 1)) == 0
                    && (tok.is_cancelled() || best_rank.load(Ordering::Acquire) < rev_rank)
                {
                    return ParSearchOutcome::None;
                }
                if let Some(value) = eval(idx) {
                    best_rank.fetch_min(rev_rank, Ordering::AcqRel);
                    tokens
                        .iter()
                        .take(lane)
                        .for_each(crate::cancel_group::CancelToken::cancel);
                    return ParSearchOutcome::Found { index: idx, value };
                }
            }
            ParSearchOutcome::None
        }
        ParSearchMode::Any => {
            for (step, idx) in (start..end).enumerate() {
                if (step & (PAR_SEARCH_CANCEL_STRIDE - 1)) == 0 && tok.is_cancelled() {
                    return ParSearchOutcome::None;
                }
                if let Some(value) = eval(idx) {
                    tokens
                        .iter()
                        .for_each(crate::cancel_group::CancelToken::cancel);
                    return ParSearchOutcome::Found { index: idx, value };
                }
            }
            ParSearchOutcome::None
        }
        ParSearchMode::Only => eval_parallel_lane_only(start, end, tok, tokens, match_count, eval),
    }
}

fn eval_parallel_lane_only<T>(
    start: usize,
    end: usize,
    tok: &crate::cancel_group::CancelToken,
    tokens: &[crate::cancel_group::CancelToken],
    match_count: &AtomicUsize,
    eval: &(dyn Fn(usize) -> Option<T> + Sync),
) -> ParSearchOutcome<T> {
    let mut local: Option<(usize, T)> = None;
    for (step, idx) in (start..end).enumerate() {
        if (step & (PAR_SEARCH_CANCEL_STRIDE - 1)) == 0 && tok.is_cancelled() {
            return ParSearchOutcome::None;
        }
        if let Some(value) = eval(idx) {
            if match_count.fetch_add(1, Ordering::AcqRel) >= 1 || local.is_some() {
                tokens
                    .iter()
                    .for_each(crate::cancel_group::CancelToken::cancel);
                return ParSearchOutcome::Multiple;
            }
            local = Some((idx, value));
        }
    }
    local.map_or(ParSearchOutcome::None, |(index, value)| {
        ParSearchOutcome::Found { index, value }
    })
}

fn merge_parallel_results<T>(
    mode: ParSearchMode,
    raw: Vec<Option<ParSearchOutcome<T>>>,
) -> ParSearchOutcome<T> {
    match mode {
        ParSearchMode::First => raw
            .into_iter()
            .flatten()
            .find(|r| matches!(r, ParSearchOutcome::Found { .. }))
            .unwrap_or(ParSearchOutcome::None),
        ParSearchMode::Last => raw
            .into_iter()
            .rev()
            .flatten()
            .find(|r| matches!(r, ParSearchOutcome::Found { .. }))
            .unwrap_or(ParSearchOutcome::None),
        ParSearchMode::Any => raw
            .into_iter()
            .flatten()
            .find(|r| matches!(r, ParSearchOutcome::Found { .. }))
            .unwrap_or(ParSearchOutcome::None),
        ParSearchMode::Only => {
            let mut winner: Option<(usize, T)> = None;
            for outcome in raw.into_iter().flatten() {
                match outcome {
                    ParSearchOutcome::Multiple => return ParSearchOutcome::Multiple,
                    ParSearchOutcome::Found { index, value } => {
                        if winner.is_some() {
                            return ParSearchOutcome::Multiple;
                        }
                        winner = Some((index, value));
                    }
                    ParSearchOutcome::None => {}
                }
            }
            match winner {
                Some((index, value)) => ParSearchOutcome::Found { index, value },
                None => ParSearchOutcome::None,
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{ParSearchMode, ParSearchOutcome, par_search_chunks};
    use std::sync::atomic::{AtomicUsize, Ordering};
    #[test]
    fn ordered_prefix_suffix_any_only_and_full_scan_cover_all_modes() {
        assert_eq!(
            par_search_chunks(0, 64, false, ParSearchMode::First, |i| Some(i as i64)),
            ParSearchOutcome::None
        );
        // Inline below tau_fork
        let data = [10_i64, 20, 30, 20, 50];
        assert_eq!(
            par_search_chunks(data.len(), 64, false, ParSearchMode::First, |i| {
                (data[i] == 20).then_some(data[i])
            }),
            ParSearchOutcome::Found {
                index: 1,
                value: 20
            }
        );
        assert_eq!(
            par_search_chunks(data.len(), 64, false, ParSearchMode::Last, |i| {
                (data[i] == 20).then_some(data[i])
            }),
            ParSearchOutcome::Found {
                index: 3,
                value: 20
            }
        );
        assert_eq!(
            par_search_chunks(data.len(), 64, false, ParSearchMode::Only, |i| {
                (data[i] == 20).then_some(data[i])
            }),
            ParSearchOutcome::Multiple
        );
        assert_eq!(
            par_search_chunks(data.len(), 64, false, ParSearchMode::Only, |i| {
                (data[i] == 30).then_some(data[i])
            }),
            ParSearchOutcome::Found {
                index: 2,
                value: 30
            }
        );
        for m in [
            ParSearchMode::First,
            ParSearchMode::Last,
            ParSearchMode::Only,
        ] {
            assert_eq!(
                par_search_chunks(data.len(), 64, false, m, |_| None::<i64>),
                ParSearchOutcome::None
            );
        }
        // @cryptosafe full_scan visits every element without early exit
        let visits = AtomicUsize::new(0);
        let res = par_search_chunks(data.len(), 2, true, ParSearchMode::First, |i| {
            visits.fetch_add(1, Ordering::Relaxed);
            (data[i] == 20).then_some(data[i])
        });
        assert_eq!(
            res,
            ParSearchOutcome::Found {
                index: 1,
                value: 20
            }
        );
        assert_eq!(visits.load(Ordering::Relaxed), data.len());
        assert_eq!(
            par_search_chunks(data.len(), 2, true, ParSearchMode::Last, |i| {
                (data[i] == 20).then_some(data[i])
            }),
            ParSearchOutcome::Found {
                index: 3,
                value: 20
            }
        );
        assert_eq!(
            par_search_chunks(data.len(), 2, true, ParSearchMode::Only, |i| {
                (data[i] == 20).then_some(data[i])
            }),
            ParSearchOutcome::Multiple
        );
        assert_eq!(
            par_search_chunks(
                data.len(),
                2,
                true,
                ParSearchMode::First,
                |_| -> Option<i64> { None }
            ),
            ParSearchOutcome::None
        );
        // Parallel above tau_fork: deterministic earliest / latest / any / only + none
        let n = 1024;
        let p = |m, f: fn(usize) -> Option<i64>| par_search_chunks(n, 64, false, m, f);
        let pair = |i: usize| (i == 100 || i == 700).then_some(i as i64);
        assert_eq!(
            p(ParSearchMode::First, pair),
            ParSearchOutcome::Found {
                index: 100,
                value: 100
            }
        );
        assert_eq!(
            p(ParSearchMode::Last, pair),
            ParSearchOutcome::Found {
                index: 700,
                value: 700
            }
        );
        assert!(matches!(
            p(ParSearchMode::Any, pair),
            ParSearchOutcome::Found { index: 100, .. } | ParSearchOutcome::Found { index: 700, .. }
        ));
        assert_eq!(
            p(ParSearchMode::Only, |i| (i == 512).then_some(i as i64)),
            ParSearchOutcome::Found {
                index: 512,
                value: 512
            }
        );
        assert_eq!(
            p(ParSearchMode::Only, |i| (i == 10 || i == 900)
                .then_some(i as i64)),
            ParSearchOutcome::Multiple
        );
        assert_eq!(
            p(ParSearchMode::Only, |i| (i == 10 || i == 11)
                .then_some(i as i64)),
            ParSearchOutcome::Multiple
        );
        for m in [
            ParSearchMode::First,
            ParSearchMode::Last,
            ParSearchMode::Any,
            ParSearchMode::Only,
        ] {
            assert_eq!(p(m, |_| None), ParSearchOutcome::None);
        }
        assert_eq!(
            par_search_chunks(80, 32, false, ParSearchMode::First, |i| (i == 42)
                .then_some(i as i64)),
            ParSearchOutcome::Found {
                index: 42,
                value: 42
            }
        );
    }
}

//! Parallel temporal short-circuit boolean reductions (`>< (&&&)` / `>< (|||)`)
//! and collection quantifier execution over [`HeartbeatScheduler`] + [`CancelGroup`]
//! (`design/03-03 §3.4.1`).
//!
//! - Below `tau_fork` ([`PAR_QUANT_FORK_ELEMS`]) or with 1 worker: zero-allocation
//!   sequential loop exiting immediately on the absorbing Boolean.
//! - Above `tau_fork` with `workers > 1`: chunked divide-and-conquer on
//!   [`HeartbeatScheduler`] sharing a [`CancelGroup`] so the first chunk observing
//!   an absorbing Boolean cancels all sibling chunks cooperatively.
//! - Constant-time (`full_scan: true`): evaluates every element with branchless
//!   combination and zero early exit (`@cryptosafe`).
//! - Unbounded lazy ranges `(0..)`: bounded expanding frontier chunks (`O(k)`).

#![forbid(unsafe_code)]

use crate::cancel_group::CancelGroup;
use crate::heartbeat::{HeartbeatScheduler, SplitResult};
use crate::par_fold_rt::{
    ParFoldCfg, empty_result_word, par_fold_op, par_fold_policy, resolve_par_fold_workers,
};
use crate::par_fold_rt_ops::FoldOut;
use crate::stack::{ParFoldSchedSlot, RtContext};
use crate::word::Word;

/// Calibrated fork quantum (`tau_fork`) for parallel short-circuit boolean scans.
pub const PAR_QUANT_FORK_ELEMS: usize = 4096;

/// Leaf chunk size for work-stealing `CancelGroup` quantifier scans.
pub const PAR_QUANT_CHUNK_ELEMS: usize = 1024;

/// Initial frontier chunk size for unbounded lazy range quantifiers (`(0..).any(p)`).
pub const UNBOUNDED_FRONTIER_INIT_CHUNK: usize = 64;

/// Maximum frontier chunk growth cap for unbounded lazy range quantifiers.
pub const UNBOUNDED_FRONTIER_MAX_CHUNK: usize = 4096;

/// Periodic cancellation check stride inside a parallel leaf chunk.
const CANCEL_POLL_STRIDE: usize = 64;

#[derive(Clone, Copy, PartialEq, Eq)]
enum ParBoolWordChunkOut {
    Identity,
    Absorbing,
    TypeErr,
}

/// Executes `PAR_AND` (`&&&`) or `PAR_OR` (`|||`) over a borrowed `&[Word]` slice.
/// Returns `None` if `cfg.op` is not a parallel short-circuit boolean op.
pub(crate) fn try_run_par_bool_words(
    slot: &mut ParFoldSchedSlot,
    ctx_workers: Option<u32>,
    items: &[Word],
    cfg: ParFoldCfg,
) -> Option<FoldOut> {
    let is_and = match cfg.op {
        par_fold_op::PAR_AND => true,
        par_fold_op::PAR_OR => false,
        _ => return None,
    };
    if cfg.policy != par_fold_policy::CANONICAL_TREE {
        return Some(FoldOut::Word(Word::atom(cfg.type_err_atom)));
    }
    if items.is_empty() {
        return Some(FoldOut::Word(empty_result_word(cfg)));
    }
    let absorbing = !is_and;
    let workers = resolve_par_fold_workers(ctx_workers, cfg.req_workers, items.len());
    let outcome = if workers <= 1 || items.len() < PAR_QUANT_FORK_ELEMS {
        scan_words_serial(items, absorbing)
    } else if let Ok(sched) = RtContext::ensure_par_fold_scheduler(slot, workers) {
        scan_words_parallel(sched, items, absorbing)
    } else {
        scan_words_serial(items, absorbing)
    };
    let word = match outcome {
        ParBoolWordChunkOut::Identity => Word::bool(is_and),
        ParBoolWordChunkOut::Absorbing => Word::bool(absorbing),
        ParBoolWordChunkOut::TypeErr => Word::atom(cfg.type_err_atom),
    };
    Some(FoldOut::Word(word))
}

fn scan_words_serial(items: &[Word], absorbing: bool) -> ParBoolWordChunkOut {
    for &w in items {
        let Some(b) = w.as_bool() else {
            return ParBoolWordChunkOut::TypeErr;
        };
        if b == absorbing {
            return ParBoolWordChunkOut::Absorbing;
        }
    }
    ParBoolWordChunkOut::Identity
}

fn scan_words_parallel(
    sched: &HeartbeatScheduler,
    items: &[Word],
    absorbing: bool,
) -> ParBoolWordChunkOut {
    let chunks = items.len().div_ceil(PAR_QUANT_CHUNK_ELEMS).max(1);
    let group = CancelGroup::new(chunks);
    sched.scope(|ctx| {
        ctx.divide_and_conquer(
            items,
            &|slice: &[Word]| {
                if slice.len() <= PAR_QUANT_CHUNK_ELEMS || group.is_cancelled() {
                    return SplitResult::Leaf(slice);
                }
                let (l, r) = slice.split_at(slice.len() / 2);
                SplitResult::Split(l, r)
            },
            &|slice: &[Word]| {
                if group.is_cancelled() {
                    return ParBoolWordChunkOut::Identity;
                }
                for (idx, &w) in slice.iter().enumerate() {
                    if (idx & (CANCEL_POLL_STRIDE - 1)) == 0 && group.is_cancelled() {
                        return ParBoolWordChunkOut::Identity;
                    }
                    let Some(b) = w.as_bool() else {
                        group.cancel_all();
                        return ParBoolWordChunkOut::TypeErr;
                    };
                    if b == absorbing {
                        group.cancel_all();
                        return ParBoolWordChunkOut::Absorbing;
                    }
                }
                ParBoolWordChunkOut::Identity
            },
            &|l, r| match (l, r) {
                (ParBoolWordChunkOut::TypeErr, _) | (_, ParBoolWordChunkOut::TypeErr) => {
                    ParBoolWordChunkOut::TypeErr
                }
                (ParBoolWordChunkOut::Absorbing, _) | (_, ParBoolWordChunkOut::Absorbing) => {
                    ParBoolWordChunkOut::Absorbing
                }
                _ => ParBoolWordChunkOut::Identity,
            },
        )
    })
}

/// Executes a collection quantifier (`any` when `!is_all`, `all` when `is_all`)
/// over `items` with optional `HeartbeatScheduler` parallelism and `CancelGroup`
/// cooperative cancellation.
///
/// When `full_scan` is `true` (`@cryptosafe`), evaluates every element without
/// early exit using branchless boolean accumulation.
pub fn par_quant_slice<T, F>(
    sched: Option<&HeartbeatScheduler>,
    items: &[T],
    is_all: bool,
    full_scan: bool,
    pred: F,
) -> bool
where
    T: Sync,
    F: Fn(&T) -> bool + Sync,
{
    if full_scan {
        let mut acc = is_all;
        for item in items {
            let b = pred(item);
            acc = if is_all { acc & b } else { acc | b };
        }
        return acc;
    }
    let absorbing = !is_all;
    if items.len() < PAR_QUANT_FORK_ELEMS {
        for item in items {
            if pred(item) == absorbing {
                return absorbing;
            }
        }
        return is_all;
    }
    let Some(s) = sched else {
        for item in items {
            if pred(item) == absorbing {
                return absorbing;
            }
        }
        return is_all;
    };
    let chunks = items.len().div_ceil(PAR_QUANT_CHUNK_ELEMS).max(1);
    let group = CancelGroup::new(chunks);
    let hit = s.scope(|ctx| {
        ctx.divide_and_conquer(
            items,
            &|slice: &[T]| {
                if slice.len() <= PAR_QUANT_CHUNK_ELEMS || group.is_cancelled() {
                    return SplitResult::Leaf(slice);
                }
                let (l, r) = slice.split_at(slice.len() / 2);
                SplitResult::Split(l, r)
            },
            &|slice: &[T]| {
                if group.is_cancelled() {
                    return false;
                }
                for (idx, item) in slice.iter().enumerate() {
                    if (idx & (CANCEL_POLL_STRIDE - 1)) == 0 && group.is_cancelled() {
                        return false;
                    }
                    if pred(item) == absorbing {
                        group.cancel_all();
                        return true;
                    }
                }
                false
            },
            &|l, r| l || r,
        )
    });
    if hit { absorbing } else { is_all }
}

/// Evaluates a quantifier over an unbounded lazy integer range `(start..)` in
/// bounded expanding frontier chunks (`64, 128, 256, ..., 4096`), guaranteeing
/// `O(k)` termination when the first witness occurs at offset `k`.
///
/// Returns `Some(absorbing)` on finding a witness within `max_steps` elements,
/// or `None` if `max_steps` is exhausted without observing the absorbing value.
pub fn unbounded_frontier_quant<F>(
    start: i64,
    is_all: bool,
    max_steps: usize,
    mut pred: F,
) -> Option<bool>
where
    F: FnMut(i64) -> bool,
{
    let absorbing = !is_all;
    let mut offset: usize = 0;
    let mut chunk: usize = UNBOUNDED_FRONTIER_INIT_CHUNK;
    while offset < max_steps {
        let end = offset.saturating_add(chunk).min(max_steps);
        for i in offset..end {
            let val = start.wrapping_add(i as i64);
            if pred(val) == absorbing {
                return Some(absorbing);
            }
        }
        offset = end;
        chunk = (chunk * 2).min(UNBOUNDED_FRONTIER_MAX_CHUNK);
    }
    None
}

/// Runs short-circuiting parallel boolean reduction (`&&&` when `is_and`, `|||` otherwise)
/// over a borrowed `&[Word]` slice, returning `None` if any element is not a boolean `Word`.
pub fn par_bool_words(
    sched: Option<&HeartbeatScheduler>,
    is_and: bool,
    items: &[Word],
) -> Option<bool> {
    if items.is_empty() {
        return Some(is_and);
    }
    let absorbing = !is_and;
    let out = match sched {
        Some(s) if items.len() >= PAR_QUANT_FORK_ELEMS => scan_words_parallel(s, items, absorbing),
        _ => scan_words_serial(items, absorbing),
    };
    match out {
        ParBoolWordChunkOut::Identity => Some(is_and),
        ParBoolWordChunkOut::Absorbing => Some(absorbing),
        ParBoolWordChunkOut::TypeErr => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_cfg(op: u8, policy: u8, req_workers: u32) -> ParFoldCfg {
        ParFoldCfg {
            op,
            carrier: 0,
            policy,
            empty_returns_atom: false,
            empty_atom: 0,
            type_err_atom: 77,
            req_workers,
        }
    }

    #[test]
    fn try_run_par_bool_words_covers_all_paths() {
        let mut slot = ParFoldSchedSlot::default();
        let small = [Word::bool(true), Word::bool(false)];
        assert!(try_run_par_bool_words(&mut slot, None, &small, mk_cfg(0, 0, 1)).is_none());

        let bad_pol =
            try_run_par_bool_words(&mut slot, None, &small, mk_cfg(par_fold_op::PAR_AND, 9, 1));
        assert!(matches!(bad_pol, Some(FoldOut::Word(w)) if w == Word::atom(77)));

        let empty_and = try_run_par_bool_words(
            &mut slot,
            None,
            &[],
            mk_cfg(par_fold_op::PAR_AND, par_fold_policy::CANONICAL_TREE, 1),
        );
        assert!(matches!(empty_and, Some(FoldOut::Word(w)) if w == Word::bool(true)));

        let empty_or = try_run_par_bool_words(
            &mut slot,
            None,
            &[],
            mk_cfg(par_fold_op::PAR_OR, par_fold_policy::CANONICAL_TREE, 1),
        );
        assert!(matches!(empty_or, Some(FoldOut::Word(w)) if w == Word::bool(false)));

        let serial_and = try_run_par_bool_words(
            &mut slot,
            Some(1),
            &small,
            mk_cfg(par_fold_op::PAR_AND, par_fold_policy::CANONICAL_TREE, 1),
        );
        assert!(matches!(serial_and, Some(FoldOut::Word(w)) if w == Word::bool(false)));

        let all_true = [Word::bool(true); 4];
        let serial_id = try_run_par_bool_words(
            &mut slot,
            Some(1),
            &all_true,
            mk_cfg(par_fold_op::PAR_AND, par_fold_policy::CANONICAL_TREE, 1),
        );
        assert!(matches!(serial_id, Some(FoldOut::Word(w)) if w == Word::bool(true)));

        let bad_elem = [Word::bool(true), Word::int(3)];
        let err_out = try_run_par_bool_words(
            &mut slot,
            Some(1),
            &bad_elem,
            mk_cfg(par_fold_op::PAR_AND, par_fold_policy::CANONICAL_TREE, 1),
        );
        assert!(matches!(err_out, Some(FoldOut::Word(w)) if w == Word::atom(77)));

        let large = vec![Word::bool(false); PAR_QUANT_FORK_ELEMS * 2];
        let par_or = try_run_par_bool_words(
            &mut slot,
            Some(2),
            &large,
            mk_cfg(par_fold_op::PAR_OR, par_fold_policy::CANONICAL_TREE, 2),
        );
        assert!(matches!(par_or, Some(FoldOut::Word(w)) if w == Word::bool(false)));

        let mut large_hit = vec![Word::bool(false); PAR_QUANT_FORK_ELEMS * 4];
        large_hit[10] = Word::bool(true);
        let par_hit = try_run_par_bool_words(
            &mut slot,
            Some(2),
            &large_hit,
            mk_cfg(par_fold_op::PAR_OR, par_fold_policy::CANONICAL_TREE, 2),
        );
        assert!(matches!(par_hit, Some(FoldOut::Word(w)) if w == Word::bool(true)));

        assert_eq!(par_bool_words(None, true, &[]), Some(true));
        assert_eq!(par_bool_words(None, false, &small), Some(true));
        assert_eq!(par_bool_words(None, true, &bad_elem), None);
        fn eq_two(x: &i64) -> bool {
            *x == 2
        }
        let sched = HeartbeatScheduler::new(crate::heartbeat::HeartbeatConfig::default())
            .expect("scheduler");
        let mut big_ints = vec![0i64; PAR_QUANT_FORK_ELEMS * 2];
        big_ints[17] = 2;
        assert!(par_quant_slice(None, &[1, 2, 3], false, false, eq_two));
        assert!(par_quant_slice(None, &[1, 2, 3], false, true, eq_two));
        assert!(!par_quant_slice(None, &[] as &[i64], false, false, eq_two));
        assert!(par_quant_slice(
            Some(&sched),
            &big_ints,
            false,
            false,
            eq_two
        ));
        assert!(!par_quant_slice(
            Some(&sched),
            &vec![0i64; PAR_QUANT_FORK_ELEMS * 2],
            false,
            false,
            eq_two
        ));
        let mut large_bad = vec![Word::bool(true); PAR_QUANT_FORK_ELEMS * 2];
        large_bad[5] = Word::int(9);
        let par_err = try_run_par_bool_words(
            &mut slot,
            Some(2),
            &large_bad,
            mk_cfg(par_fold_op::PAR_AND, par_fold_policy::CANONICAL_TREE, 2),
        );
        assert!(matches!(par_err, Some(FoldOut::Word(w)) if w == Word::atom(77)));
        assert_eq!(
            unbounded_frontier_quant(0, false, 100, |v| v == 12),
            Some(true)
        );
        assert_eq!(unbounded_frontier_quant(0, false, 10, |_| false), None);
    }
}

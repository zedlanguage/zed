//! Work-efficient parallel Blelloch up-sweep / down-sweep prefix scan
//! (`Inclusive` and `Exclusive`) over [`HeartbeatScheduler`] with zero
//! `unsafe`, exact canonical binary-tree decomposition (`split = max 2^k < n`),
//! strictly `O(n)` combines (`2n - 2 - ceil(log2 n) < 2n`), `O(log n)` span,
//! and strict leftmost error and panic precedence.
//!
//! Up-sweep computes every left-subtree canonical total in `n - 1` combines;
//! down-sweep propagates exclusive prefixes in `n - 1 - ceil(log2 n)` combines
//! with a fixed worker-count-independent evaluation tree. Thus:
//! - For every associative monoid, `Inclusive[i]` and `Exclusive[i]` match
//!   exact sequential left-to-right and canonical-tree prefix scans.
//! - Even for non-associative operations (e.g., raw IEEE-754 `f64` `+`),
//!   every output index is bit-identical across all worker counts (`1..=256`),
//!   `Exclusive[i] == Inclusive[i - 1]` for all `i > 0`, and
//!   `Inclusive[n - 1] == grand_total == par_fold_canonical_tree(slice)`.

#![forbid(unsafe_code)]

use std::any::Any;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};

use crate::heartbeat::{HeartbeatScheduler, WorkerCtx, canonical_tree_split};

/// Prefix-scan inclusion mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ScanKind {
    /// Output at index `i` includes element `i` (`x[0] ⊕ ... ⊕ x[i]`).
    Inclusive,
    /// Output at index `i` excludes element `i` (`identity` at `0`,
    /// `x[0] ⊕ ... ⊕ x[i - 1]` for `i > 0`).
    Exclusive,
}

/// Computes a work-efficient `O(n)` Blelloch parallel prefix scan over `slice`.
///
/// Returns a `Vec<R>` of the same length as `slice` (`Vec::new()` when empty).
/// Outputs are bit-identical across any worker count and heartbeat schedule.
pub fn par_scan_canonical<T, R, I, M, C>(
    sched: &HeartbeatScheduler,
    slice: &[T],
    kind: ScanKind,
    identity: &I,
    map: &M,
    combine: &C,
) -> Vec<R>
where
    T: Sync,
    R: Clone + Send + Sync,
    I: Fn() -> R + Sync,
    M: Fn(&T) -> R + Sync,
    C: Fn(R, R) -> R + Sync,
{
    par_scan_canonical_with_total(sched, slice, kind, identity, map, combine).0
}

/// Computes a work-efficient `O(n)` Blelloch parallel prefix scan over `slice`,
/// returning `(prefixes, total_reduction)`.
///
/// Guarantees `prefixes[n - 1] == total_reduction` bit-for-bit in `Inclusive`
/// mode and bit-identical outputs across all worker counts (`1..=256`).
pub fn par_scan_canonical_with_total<T, R, I, M, C>(
    sched: &HeartbeatScheduler,
    slice: &[T],
    kind: ScanKind,
    identity: &I,
    map: &M,
    combine: &C,
) -> (Vec<R>, R)
where
    T: Sync,
    R: Clone + Send + Sync,
    I: Fn() -> R + Sync,
    M: Fn(&T) -> R + Sync,
    C: Fn(R, R) -> R + Sync,
{
    if slice.is_empty() {
        return (Vec::new(), identity());
    }
    let n = slice.len();
    let mut left_totals: Vec<R> = (0..n.saturating_sub(1)).map(|_| identity()).collect();
    let mut out: Vec<R> = (0..n).map(|_| identity()).collect();
    let total = sched.scope(|ctx| {
        let tot = blelloch_upsweep(ctx, slice, &mut left_totals, map, combine);
        blelloch_downsweep(ctx, &left_totals, &mut out, None, identity, combine);
        tot
    });
    if kind == ScanKind::Inclusive {
        out.rotate_left(1);
        out[n - 1] = total.clone();
    }
    (out, total)
}

/// Fallible `O(n)` Blelloch parallel prefix scan returning
/// `Ok((prefixes, total_reduction))` or the **strictly left-most error**
/// across all worker counts and schedules (suppressing speculative right panics
/// whenever a left branch returns `Err`).
pub fn try_par_scan_canonical<T, R, E, I, M, C>(
    sched: &HeartbeatScheduler,
    slice: &[T],
    kind: ScanKind,
    identity: &I,
    map: &M,
    combine: &C,
) -> Result<(Vec<R>, R), E>
where
    T: Sync,
    R: Clone + Send + Sync,
    E: Send,
    I: Fn() -> R + Sync,
    M: Fn(&T) -> Result<R, E> + Sync,
    C: Fn(R, R) -> Result<R, E> + Sync,
{
    if slice.is_empty() {
        return Ok((Vec::new(), identity()));
    }
    let n = slice.len();
    let mut left_totals: Vec<R> = (0..n.saturating_sub(1)).map(|_| identity()).collect();
    let mut out: Vec<R> = (0..n).map(|_| identity()).collect();
    let outcome = sched.scope(|ctx| {
        let up = try_blelloch_upsweep(ctx, slice, &mut left_totals, map, combine);
        let valid_len = match &up {
            UpRes::Ok(_) => n,
            UpRes::Err { idx, .. } | UpRes::Panic { idx, .. } => idx.saturating_add(1).min(n),
        };
        if let Some((_, earlier)) = try_blelloch_downsweep(
            ctx,
            &left_totals,
            &mut out,
            None,
            valid_len,
            identity,
            combine,
        ) {
            return ScanOutcome::Err(earlier);
        }
        match up {
            UpRes::Ok(tot) => ScanOutcome::Ok(tot),
            UpRes::Err { err, .. } => ScanOutcome::Err(err),
            UpRes::Panic { payload, .. } => ScanOutcome::Panic(payload),
        }
    });
    let total = match outcome {
        ScanOutcome::Ok(tot) => tot,
        ScanOutcome::Err(err) => return Err(err),
        ScanOutcome::Panic(payload) => resume_unwind(payload),
    };
    if kind == ScanKind::Inclusive {
        out.rotate_left(1);
        out[n - 1] = total.clone();
    }
    Ok((out, total))
}

enum ScanOutcome<R, E> {
    Ok(R),
    Err(E),
    Panic(Box<dyn Any + Send>),
}

enum UpRes<R, E> {
    Ok(R),
    Err {
        idx: usize,
        err: E,
    },
    Panic {
        idx: usize,
        payload: Box<dyn Any + Send>,
    },
}

/// Up-sweep phase (`n - 1` combines): computes canonical subtree totals and
/// stores each internal node's left-subtree total in `left_totals[p - 1]`.
fn blelloch_upsweep<T, R, M, C>(
    ctx: &WorkerCtx<'_>,
    slice: &[T],
    left_totals: &mut [R],
    map: &M,
    combine: &C,
) -> R
where
    T: Sync,
    R: Clone + Send + Sync,
    M: Fn(&T) -> R + Sync,
    C: Fn(R, R) -> R + Sync,
{
    if slice.len() <= 1 {
        return map(&slice[0]);
    }
    let p = canonical_tree_split(slice.len());
    let (sl, sr) = slice.split_at(p);
    let (nl, rest) = left_totals.split_at_mut(p - 1);
    let (root_slot, nr) = rest.split_at_mut(1);
    let (lt, rt) = ctx.join(
        |c| blelloch_upsweep(c, sl, nl, map, combine),
        |c| blelloch_upsweep(c, sr, nr, map, combine),
    );
    let total = combine(lt.clone(), rt);
    root_slot[0] = lt;
    total
}

/// Down-sweep phase (`n - 1 - ceil(log2 n)` combines): computes exclusive
/// prefixes into `out`, running `combine(prefix, left_total)` inside the right
/// `ctx.join` branch so leftmost panics strictly win across all worker counts.
fn blelloch_downsweep<R, I, C>(
    ctx: &WorkerCtx<'_>,
    left_totals: &[R],
    out: &mut [R],
    prefix: Option<R>,
    identity: &I,
    combine: &C,
) where
    R: Clone + Send + Sync,
    I: Fn() -> R + Sync,
    C: Fn(R, R) -> R + Sync,
{
    if out.len() <= 1 {
        out[0] = prefix.unwrap_or_else(identity);
        return;
    }
    let p = canonical_tree_split(out.len());
    let (ol, or) = out.split_at_mut(p);
    let (nl, rest) = left_totals.split_at(p - 1);
    let lt = &rest[0];
    let nr = &rest[1..];
    let pfx_right = prefix.clone();
    ctx.join(
        |c| blelloch_downsweep(c, nl, ol, prefix, identity, combine),
        |c| {
            let next_pfx = match pfx_right {
                Some(acc) => combine(acc, lt.clone()),
                None => lt.clone(),
            };
            blelloch_downsweep(c, nr, or, Some(next_pfx), identity, combine);
        },
    );
}

/// Fallible up-sweep returning the subtree total or the strictly leftmost
/// map/combine failure index while guaranteeing every ancestor `left_totals`
/// slot strictly left of `idx` is populated for bounded down-sweep checking.
fn try_blelloch_upsweep<T, R, E, M, C>(
    ctx: &WorkerCtx<'_>,
    slice: &[T],
    left_totals: &mut [R],
    map: &M,
    combine: &C,
) -> UpRes<R, E>
where
    T: Sync,
    R: Clone + Send + Sync,
    E: Send,
    M: Fn(&T) -> Result<R, E> + Sync,
    C: Fn(R, R) -> Result<R, E> + Sync,
{
    if slice.len() <= 1 {
        return match catch_unwind(AssertUnwindSafe(|| map(&slice[0]))) {
            Ok(Ok(v)) => UpRes::Ok(v),
            Ok(Err(err)) => UpRes::Err { idx: 0, err },
            Err(payload) => UpRes::Panic { idx: 0, payload },
        };
    }
    let p = canonical_tree_split(slice.len());
    let (sl, sr) = slice.split_at(p);
    let (nl, rest) = left_totals.split_at_mut(p - 1);
    let (root_slot, nr) = rest.split_at_mut(1);
    let (l_res, r_res_opt) = ctx.join_fallible_scoped(
        |c| try_blelloch_upsweep(c, sl, nl, map, combine),
        |c| try_blelloch_upsweep(c, sr, nr, map, combine),
        |r| !matches!(r, UpRes::Ok(_)),
    );
    let lt = match l_res {
        UpRes::Ok(v) => v,
        UpRes::Err { idx, err } => return UpRes::Err { idx, err },
        UpRes::Panic { idx, payload } => return UpRes::Panic { idx, payload },
    };
    root_slot[0] = lt.clone();
    match r_res_opt {
        Some(UpRes::Ok(rt)) => match catch_unwind(AssertUnwindSafe(|| combine(lt, rt))) {
            Ok(Ok(total)) => UpRes::Ok(total),
            Ok(Err(err)) => UpRes::Err {
                idx: slice.len() - 1,
                err,
            },
            Err(payload) => UpRes::Panic {
                idx: slice.len() - 1,
                payload,
            },
        },
        Some(UpRes::Err { idx, err }) => UpRes::Err { idx: p + idx, err },
        Some(UpRes::Panic { idx, payload }) => UpRes::Panic {
            idx: p + idx,
            payload,
        },
        None => UpRes::Ok(lt),
    }
}

/// Fallible down-sweep restricted to the valid prefix `[0..valid_len)`,
/// returning the strictly leftmost down-sweep combine error and suppressing
/// speculative right panics when the left subtree fails.
fn try_blelloch_downsweep<R, E, I, C>(
    ctx: &WorkerCtx<'_>,
    left_totals: &[R],
    out: &mut [R],
    prefix: Option<R>,
    valid_len: usize,
    identity: &I,
    combine: &C,
) -> Option<(usize, E)>
where
    R: Clone + Send + Sync,
    E: Send,
    I: Fn() -> R + Sync,
    C: Fn(R, R) -> Result<R, E> + Sync,
{
    if out.len() <= 1 {
        out[0] = prefix.unwrap_or_else(identity);
        return None;
    }
    let p = canonical_tree_split(out.len());
    let (ol, or) = out.split_at_mut(p);
    let (nl, rest) = left_totals.split_at(p - 1);
    if valid_len <= p {
        return try_blelloch_downsweep(ctx, nl, ol, prefix, valid_len, identity, combine);
    }
    let lt = &rest[0];
    let nr = &rest[1..];
    let r_valid = valid_len - p;
    let pfx_right = prefix.clone();
    let (le, re_opt) = ctx.join_fallible_scoped(
        |c| try_blelloch_downsweep(c, nl, ol, prefix, p, identity, combine),
        |c| {
            let next_pfx = match pfx_right {
                Some(acc) => match combine(acc, lt.clone()) {
                    Ok(v) => v,
                    Err(err) => return Some((0, err)),
                },
                None => lt.clone(),
            };
            try_blelloch_downsweep(c, nr, or, Some(next_pfx), r_valid, identity, combine)
        },
        Option::is_some,
    );
    le.or_else(|| re_opt.flatten().map(|(j, err)| (p + j, err)))
}

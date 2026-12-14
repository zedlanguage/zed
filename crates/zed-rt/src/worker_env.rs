//! Unified `ZED_THREADS` / `ZED_RT_WORKERS` runtime worker concurrency control.
//!
//! Resolution order across all parallel runtime executors (`par_fold`, `wavefront`,
//! `par_fork`, `dag_schedule`, `par_bool`):
//! 1. Explicit per-call `requested` worker count (`> 0`).
//! 2. Explicit `RtContext` override (`Some(w)` with `w > 0`).
//! 3. `ZED_THREADS` environment variable (when a valid positive integer).
//! 4. `ZED_RT_WORKERS` environment variable (legacy fallback when `ZED_THREADS` is unset/invalid).
//! 5. Host [`std::thread::available_parallelism`] clamped to `default_min..=default_max`
//!    (or `1` when `work_items < min_quantum` and no explicit/env override is active).

#![forbid(unsafe_code)]

use std::num::NonZeroUsize;

use crate::heartbeat_clock::MAX_HEARTBEAT_WORKERS;

/// Primary environment variable controlling worker concurrency across all parallel
/// runtime executors (`par_fold`, `wavefront`, `par_fork`, `dag_schedule`, `par_bool`).
pub const ZED_THREADS_ENV: &str = "ZED_THREADS";

/// Secondary fallback environment variable controlling runtime worker concurrency
/// when [`ZED_THREADS_ENV`] is unset or invalid.
pub const ZED_RT_WORKERS_ENV: &str = "ZED_RT_WORKERS";

/// Parses a positive worker-count string, clamping valid counts to `1..=MAX_HEARTBEAT_WORKERS`
/// and returning `None` for empty, `"0"`, or malformed inputs.
#[must_use]
pub fn parse_worker_count_str(raw: &str) -> Option<usize> {
    let s = raw.trim();
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let mut acc = 0usize;
    for b in s.bytes() {
        acc = acc.saturating_mul(10).saturating_add(usize::from(b - b'0'));
        if acc > MAX_HEARTBEAT_WORKERS {
            acc = MAX_HEARTBEAT_WORKERS + 1;
        }
    }
    (acc > 0).then(|| acc.clamp(1, MAX_HEARTBEAT_WORKERS))
}

/// Resolves worker concurrency from `(zed_threads, zed_rt_workers)` raw values:
/// `ZED_THREADS` takes strict precedence over `ZED_RT_WORKERS` when valid (`>= 1`).
#[must_use]
pub fn resolve_env_workers_from(
    zed_threads: Option<&str>,
    zed_rt_workers: Option<&str>,
) -> Option<usize> {
    zed_threads
        .and_then(parse_worker_count_str)
        .or_else(|| zed_rt_workers.and_then(parse_worker_count_str))
}

/// Reads [`ZED_THREADS_ENV`] first, falling back to [`ZED_RT_WORKERS_ENV`].
#[must_use]
pub fn resolve_env_workers() -> Option<usize> {
    let zt = std::env::var(ZED_THREADS_ENV).ok();
    let zw = std::env::var(ZED_RT_WORKERS_ENV).ok();
    resolve_env_workers_from(zt.as_deref(), zw.as_deref())
}

/// Pure deterministic runtime worker resolution shared across parallel executors.
///
/// Precedence: `requested (> 0)`, then `ctx_override (Some(> 0))`, then `ZED_THREADS`,
/// then `ZED_RT_WORKERS`, then host `avail_parallelism` clamped to `default_min..=default_max`
/// (returning `1` when `work_items < min_quantum` and no explicit/env override is active).
#[must_use]
#[expect(
    clippy::too_many_arguments,
    reason = "pure deterministic worker resolver threads explicit request, context/env overrides, host parallelism, and work quantum"
)]
pub fn resolve_executor_workers_from(
    requested: usize,
    ctx_override: Option<u32>,
    zed_threads: Option<&str>,
    zed_rt_workers: Option<&str>,
    avail_parallelism: usize,
    work_items: usize,
    min_quantum: usize,
    default_min: usize,
    default_max: usize,
) -> usize {
    if work_items <= 1 {
        return 1;
    }
    let explicit = if requested > 0 {
        Some(requested)
    } else if let Some(w) = ctx_override.filter(|&w| w > 0) {
        Some(w as usize)
    } else {
        resolve_env_workers_from(zed_threads, zed_rt_workers)
    };
    if let Some(w) = explicit {
        return w.clamp(1, MAX_HEARTBEAT_WORKERS);
    }
    if work_items < min_quantum {
        return 1;
    }
    let lo = default_min.clamp(1, MAX_HEARTBEAT_WORKERS);
    let hi = default_max.clamp(lo, MAX_HEARTBEAT_WORKERS);
    avail_parallelism.clamp(lo, hi)
}

/// Resolves runtime worker count using host [`ZED_THREADS_ENV`], [`ZED_RT_WORKERS_ENV`],
/// and [`std::thread::available_parallelism`].
#[must_use]
pub fn resolve_executor_workers(
    requested: usize,
    ctx_override: Option<u32>,
    work_items: usize,
    min_quantum: usize,
    default_min: usize,
    default_max: usize,
) -> usize {
    if work_items <= 1 {
        return 1;
    }
    if requested > 0 {
        return requested.clamp(1, MAX_HEARTBEAT_WORKERS);
    }
    if let Some(w) = ctx_override.filter(|&w| w > 0) {
        return (w as usize).clamp(1, MAX_HEARTBEAT_WORKERS);
    }
    let zt = std::env::var(ZED_THREADS_ENV).ok();
    let zw = std::env::var(ZED_RT_WORKERS_ENV).ok();
    if let Some(w) = resolve_env_workers_from(zt.as_deref(), zw.as_deref()) {
        return w.clamp(1, MAX_HEARTBEAT_WORKERS);
    }
    if work_items < min_quantum {
        return 1;
    }
    let avail = std::thread::available_parallelism()
        .map_or(default_min, NonZeroUsize::get)
        .max(1);
    resolve_executor_workers_from(
        0,
        None,
        None,
        None,
        avail,
        work_items,
        min_quantum,
        default_min,
        default_max,
    )
}

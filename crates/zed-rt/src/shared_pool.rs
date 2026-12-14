//! Lazy process-wide shared [`HeartbeatScheduler`] work-stealing pool.
//!
//! Avoids spawning and tearing down OS worker threads on every parallel C-ABI
//! invocation (`ParBool`, `ParFork`, `DagSchedule`, wavefront sweeps, and tiled
//! edit distance) while falling back cleanly to inline serial execution on
//! nested/recursive parallel calls so arbitrary nesting can never deadlock.

#![forbid(unsafe_code)]

use std::cell::Cell;
use std::sync::OnceLock;

use crate::heartbeat::{
    HeartbeatConfig, HeartbeatError, HeartbeatScheduler, MAX_HEARTBEAT_WORKERS,
};

static SHARED_POOL: OnceLock<Result<HeartbeatScheduler, HeartbeatError>> = OnceLock::new();

thread_local! {
    static SHARED_POOL_DEPTH: Cell<usize> = const { Cell::new(0) };
}

pub(crate) struct DepthGuard;

/// RAII guard tracking caller-thread shared-pool nesting depth.
pub(crate) fn enter_depth_guard() -> DepthGuard {
    DepthGuard::enter()
}

impl DepthGuard {
    fn enter() -> Self {
        SHARED_POOL_DEPTH.with(|d| d.set(d.get() + 1));
        Self
    }
}

impl Drop for DepthGuard {
    fn drop(&mut self) {
        SHARED_POOL_DEPTH.with(|d| d.set(d.get().saturating_sub(1)));
    }
}

/// Returns `true` when the current thread is already inside a shared-pool
/// parallel invocation (either as the submitting thread or as a `zed-hb-*`
/// worker thread), so nested parallel calls fall back to inline serial
/// execution without deadlocking.
#[must_use]
pub fn is_nested_parallel_context() -> bool {
    SHARED_POOL_DEPTH.with(|d| d.get() > 0)
        || std::thread::current()
            .name()
            .is_some_and(|n| n.starts_with("zed-hb-"))
}

fn resolve_shared_workers(env_val: Option<&str>, hw_parallelism: usize) -> usize {
    if let Some(raw) = env_val
        && let Ok(n) = raw.trim().parse::<usize>()
        && n > 0
    {
        return n.clamp(2, MAX_HEARTBEAT_WORKERS);
    }
    hw_parallelism.clamp(2, MAX_HEARTBEAT_WORKERS)
}

fn default_shared_workers() -> usize {
    let env_val = std::env::var("ZED_THREADS").ok();
    let hw = std::thread::available_parallelism().map_or(2, usize::from);
    resolve_shared_workers(env_val.as_deref(), hw)
}

/// Returns a reference to the lazy process-wide [`HeartbeatScheduler`].
pub fn shared_pool() -> Result<&'static HeartbeatScheduler, HeartbeatError> {
    SHARED_POOL
        .get_or_init(|| {
            HeartbeatScheduler::new(HeartbeatConfig::deterministic(default_shared_workers(), 1))
        })
        .as_ref()
        .map_err(Clone::clone)
}

/// Runs `f` with `Some(shared_pool)` for top-level parallel work
/// (`requested_workers > 1` outside a nested parallel context), or `None` for
/// inline serial execution when `requested_workers <= 1` or already nested.
pub fn with_shared_pool<R>(
    requested_workers: usize,
    f: impl FnOnce(Option<&HeartbeatScheduler>) -> R,
) -> Result<R, HeartbeatError> {
    if requested_workers <= 1 || is_nested_parallel_context() {
        return Ok(f(None));
    }
    let sched = shared_pool()?;
    let _guard = DepthGuard::enter();
    Ok(f(Some(sched)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shared_pool_reuses_same_instance_and_falls_back_on_nesting() {
        assert!(!is_nested_parallel_context());
        let serial = with_shared_pool(1, |s| s.is_none()).expect("serial");
        assert!(serial);

        let p1 = shared_pool().expect("pool1") as *const HeartbeatScheduler;
        let p2 = shared_pool().expect("pool2") as *const HeartbeatScheduler;
        assert_eq!(p1, p2);

        let mut flags = vec![false; 16];
        with_shared_pool(4, |outer| {
            let sched = outer.expect("top-level call must get shared pool");
            assert!(is_nested_parallel_context());
            let inner_on_caller = with_shared_pool(4, |inner| inner.is_none()).expect("inner");
            assert!(inner_on_caller);

            sched.scope(|s| {
                s.par_for_each_mut(&mut flags, &|slot| {
                    assert!(is_nested_parallel_context());
                    *slot = with_shared_pool(4, |inner| inner.is_none()).expect("worker inner");
                });
            });
        })
        .expect("outer");

        assert_eq!(flags, vec![true; 16]);
        assert!(!is_nested_parallel_context());
        assert_eq!(resolve_shared_workers(Some("4"), 16), 4);
        assert_eq!(resolve_shared_workers(Some("1"), 16), 2);
        assert_eq!(resolve_shared_workers(Some("0"), 8), 8);
        assert_eq!(resolve_shared_workers(Some("bad"), 8), 8);
        assert_eq!(resolve_shared_workers(None, 1), 2);
        assert_eq!(
            resolve_shared_workers(Some("9999"), 8),
            MAX_HEARTBEAT_WORKERS
        );
    }
}

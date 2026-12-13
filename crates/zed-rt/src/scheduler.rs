//! Execution scheduler interface and deterministic single-threaded baseline.
#![forbid(unsafe_code)]

/// Execution scheduler interface (serial baseline or heartbeat work-stealing).
pub trait Scheduler {
    /// Runs two independent computations and returns both results.
    fn join<A: Send, B: Send, FA: FnOnce() -> A + Send, FB: FnOnce() -> B + Send>(
        &self,
        fa: FA,
        fb: FB,
    ) -> (A, B);

    /// Returns an `O(1)` atomic count of spare idle background workers (`0` when serial/saturated).
    fn idle_workers(&self) -> usize {
        0
    }
}

/// Deterministic single-threaded baseline scheduler.
#[derive(Clone, Copy, Debug, Default)]
pub struct SerialScheduler;

impl Scheduler for SerialScheduler {
    fn join<A: Send, B: Send, FA: FnOnce() -> A + Send, FB: FnOnce() -> B + Send>(
        &self,
        fa: FA,
        fb: FB,
    ) -> (A, B) {
        (fa(), fb())
    }
}

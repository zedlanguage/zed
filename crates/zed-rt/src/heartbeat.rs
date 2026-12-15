//! Heartbeat work-stealing scheduler (`design/05-05 §2`, Acar et al. PLDI 2018).
//!
//! Provides:
//! - Lock-free growable Chase–Lev work-stealing deques ([`WorkWorker`],
//!   [`WorkStealer`], [`work_deque`]) backed by atomic pointer slots,
//! - Amortized heartbeat task promotion ([`HeartbeatMode::Timed`],
//!   [`HeartbeatMode::DeterministicTicks`], and [`HeartbeatMode::Manual`] with
//!   explicit [`HeartbeatClockHandle`]) keeping fine-grained sequential work
//!   zero-overhead while promoting stealable continuations at heartbeat pulses,
//! - Explicitly owned scoped fork-join & parallel divide-and-conquer execution
//!   ([`HeartbeatScheduler`], [`WorkerCtx`], [`crate::Scheduler`]) with strict
//!   panic propagation, bounded thread count, and zero process globals,
//! - Canonical binary-decomposition parallel tree reduction
//!   ([`WorkerCtx::par_reduce_canonical_tree`]) matching `design/03-03 §3.4`
//!   bit-identically across `1..=256` worker threads.

use crate::Scheduler;
pub use crate::cancel_group::{
    CancelGroup, CancelToken, ParBoolLaneResult, ParBoolOutcome, RtParBoolOp, TaskPriority,
    eval_par_bool_parallel, eval_par_bool_serial, eval_par_bool_with_group,
};
pub use crate::heartbeat_clock::{
    DEFAULT_HEARTBEAT_INTERVAL, DEFAULT_INITIAL_DEQUE_CAP, DEFAULT_MAX_DEQUE_CAP,
    DEFAULT_MAX_UNFOLDING_DEPTH, DEFAULT_MIN_GRAIN, DEFAULT_TIMED_CHECK_STRIDE,
    HeartbeatClockHandle, HeartbeatConfig, HeartbeatError, HeartbeatMode, HeartbeatStats,
    MAX_HEARTBEAT_WORKERS,
};
pub use crate::heartbeat_ctx::WorkerCtx;
pub use crate::heartbeat_deque::{
    DequeError, MIN_DEQUE_CAPACITY, Steal, WorkStealer, WorkWorker, work_deque,
};
pub use crate::heartbeat_pool::{
    DEFAULT_WORKER_STACK_BYTES, HeartbeatScheduler, is_deterministic_mode,
};
pub use crate::worker_env::{
    ZED_RT_WORKERS_ENV, ZED_THREADS_ENV, parse_worker_count_str, resolve_env_workers,
    resolve_env_workers_from, resolve_executor_workers, resolve_executor_workers_from,
};

/// Outcome of one split step in [`WorkerCtx::divide_and_conquer`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SplitResult<I> {
    /// Base-case input evaluated directly without further splitting.
    Leaf(I),
    /// Subproblem partitioned into two independent subproblems `(left, right)`.
    Split(I, I),
}

impl HeartbeatScheduler {
    /// Executes `f` inside a scoped parallel context bound to this scheduler.
    ///
    /// All promoted tasks created inside `f` are guaranteed to finish (and any
    /// panics propagated strictly) before `scope` returns or unwinds.
    pub fn scope<F, R>(&self, f: F) -> R
    where
        F: FnOnce(&WorkerCtx<'_>) -> R,
    {
        let ctx = WorkerCtx::external(self.state(), false);
        f(&ctx)
    }
}

impl Scheduler for HeartbeatScheduler {
    fn join<A, B, FA, FB>(&self, fa: FA, fb: FB) -> (A, B)
    where
        FA: FnOnce() -> A + Send,
        FB: FnOnce() -> B + Send,
        A: Send,
        B: Send,
    {
        let ctx = WorkerCtx::external(self.state(), true);
        ctx.join_scoped(|_| fa(), |_| fb())
    }

    fn idle_workers(&self) -> usize {
        self.idle_workers()
    }
}

/// Largest power of two strictly less than `n` (`n >= 2`), defining Zed's
/// canonical binary-decomposition reduction tree (`design/03-03 §3.4`).
#[inline]
#[must_use]
pub const fn canonical_tree_split(n: usize) -> usize {
    if n <= 1 {
        0
    } else {
        1usize << (usize::BITS - 1 - (n - 1).leading_zeros())
    }
}

impl WorkerCtx<'_> {
    /// Returns the minimum leaf work quantum configured on the parent scheduler (`>= 1`).
    #[inline]
    #[must_use]
    pub fn min_grain(&self) -> usize {
        self.pool().config.min_grain
    }

    /// Checks whether a coarse data-parallel split with `right_len` elements on
    /// the right branch should promote onto a stealable deque.
    ///
    /// - Never promotes runt tails (`right_len < min_grain`).
    /// - In [`HeartbeatMode::Timed`] with coarse grain (`min_grain >= 64`),
    ///   promotes immediately iff at least one background worker is idle
    ///   (`idle_workers() > 0`), yielding `O(P)` balanced top-of-tree promotions
    ///   without clock syscalls or promotion storms.
    /// - In deterministic/manual modes (or tiny timed grain `< 64`), strictly
    ///   honors exact heartbeat tick/pulse promotion.
    #[inline]
    pub(crate) fn should_promote_coarse(&self, right_len: usize) -> bool {
        let cfg = self.pool().config;
        if right_len < cfg.min_grain
            || cfg.worker_count <= 1
            || self.unfolding_depth() >= cfg.max_unfolding_depth
        {
            return false;
        }
        if matches!(cfg.mode, HeartbeatMode::Timed { .. }) && cfg.min_grain >= 64 {
            if self.pool().idle_workers() == 0 {
                return false;
            }
            self.pool()
                .stats
                .heartbeats_fired
                .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            return true;
        }
        self.should_promote()
    }

    /// Runs `fa` and `fb` with heartbeat-throttled work-stealing parallelism.
    ///
    /// Executes sequentially inline with zero deque traffic unless a heartbeat
    /// pulse fires and `self.unfolding_depth() < max_unfolding_depth`. Closures
    /// may freely borrow non-`'static` stack data. Panics from either branch
    /// propagate deterministically after awaiting any stolen sibling.
    pub fn join<A, B, FA, FB>(&self, fa: FA, fb: FB) -> (A, B)
    where
        FA: FnOnce(&WorkerCtx<'_>) -> A,
        FB: FnOnce(&WorkerCtx<'_>) -> B + Send,
        A: Send,
        B: Send,
    {
        self.join_scoped(fa, fb)
    }

    /// Launches `workers` cooperative driver invocations across the pool using
    /// `O(log workers)` stack-pinned bisection (`<= 8` frames for `256` workers).
    pub(crate) fn run_driver_swarm(
        &self,
        workers: usize,
        priority: TaskPriority,
        f: &(dyn Fn(&WorkerCtx<'_>) + Sync),
    ) {
        let active = workers.min(self.worker_count()).max(1);
        self.run_driver_split(active, priority, f);
    }

    fn run_driver_split(
        &self,
        count: usize,
        priority: TaskPriority,
        f: &(dyn Fn(&WorkerCtx<'_>) + Sync),
    ) {
        if count <= 1 {
            f(self);
            return;
        }
        let mid = count / 2;
        let _ = self.join_with_priority(
            priority,
            |ctx| ctx.run_driver_split(mid, priority, f),
            |ctx| ctx.run_driver_split(count - mid, priority, f),
        );
    }

    /// Executes a generic divide-and-conquer computation with heartbeat promotion.
    ///
    /// Sequential subtrees run via an explicit iterative worklist (zero native
    /// stack overflow even on deeply skewed inputs), promoting independent
    /// splits across worker threads strictly when heartbeat pulses fire.
    pub fn divide_and_conquer<I, O, S, B, C>(&self, root: I, split: &S, base: &B, combine: &C) -> O
    where
        I: Send,
        O: Send,
        S: Fn(I) -> SplitResult<I> + Sync,
        B: Fn(I) -> O + Sync,
        C: Fn(O, O) -> O + Sync,
    {
        enum DcFrame<I, O> {
            RightPending(I),
            LeftReady(O),
        }
        let mut frames: Vec<DcFrame<I, O>> = Vec::new();
        let mut cur_input = root;
        loop {
            let mut cur_val = loop {
                match split(cur_input) {
                    SplitResult::Leaf(leaf) => break base(leaf),
                    SplitResult::Split(left, right) => {
                        if self.should_promote() {
                            let (lo, ro) = self.join_promoted_dc(left, right, split, base, combine);
                            break combine(lo, ro);
                        }
                        self.record_inline_join();
                        frames.push(DcFrame::RightPending(right));
                        cur_input = left;
                    }
                }
            };
            loop {
                match frames.pop() {
                    None => return cur_val,
                    Some(DcFrame::LeftReady(left_val)) => {
                        cur_val = combine(left_val, cur_val);
                    }
                    Some(DcFrame::RightPending(right_input)) => {
                        frames.push(DcFrame::LeftReady(cur_val));
                        cur_input = right_input;
                        break;
                    }
                }
            }
        }
    }

    fn join_promoted_dc<I, O, S, B, C>(
        &self,
        left: I,
        right: I,
        split: &S,
        base: &B,
        combine: &C,
    ) -> (O, O)
    where
        I: Send,
        O: Send,
        S: Fn(I) -> SplitResult<I> + Sync,
        B: Fn(I) -> O + Sync,
        C: Fn(O, O) -> O + Sync,
    {
        self.join_forced_promote(
            |ctx| ctx.divide_and_conquer(left, split, base, combine),
            |ctx| ctx.divide_and_conquer(right, split, base, combine),
        )
    }

    /// Executes `f` over every element of `slice` in parallel using heartbeat
    /// work-stealing bisection (`split_at_mut`, zero clones, zero `'static`,
    /// zero heap allocations per promotion).
    pub fn par_for_each_mut<T, F>(&self, slice: &mut [T], f: &F)
    where
        T: Send,
        F: Fn(&mut T) + Sync,
    {
        if slice.is_empty() {
            return;
        }
        let grain = self.min_grain();
        let mut stack: [Option<&mut [T]>; 64] = std::array::from_fn(|_| None);
        let mut top = 0usize;
        let mut cur = slice;
        loop {
            if cur.len() <= grain {
                for item in &mut *cur {
                    f(item);
                }
                if top == 0 {
                    return;
                }
                top -= 1;
                if let Some(next) = stack[top].take() {
                    cur = next;
                }
            } else {
                let mid = cur.len() / 2;
                let (left, right) = std::mem::take(&mut cur).split_at_mut(mid);
                if self.should_promote_coarse(right.len()) {
                    let _ = self.join_forced_promote(
                        |ctx| ctx.par_for_each_mut(left, f),
                        |ctx| ctx.par_for_each_mut(right, f),
                    );
                    if top == 0 {
                        return;
                    }
                    top -= 1;
                    if let Some(next) = stack[top].take() {
                        cur = next;
                    }
                } else {
                    self.record_inline_join();
                    stack[top] = Some(right);
                    top += 1;
                    cur = left;
                }
            }
        }
    }

    /// Computes a parallel reduction over `slice` using Zed's exact canonical
    /// binary-decomposition split (`p = max 2^k < n`, `design/03-03 §3.4`),
    /// guaranteeing **bit-identical** outputs (including non-associative `f64`)
    /// across any worker count and heartbeat schedule.
    pub fn par_reduce_canonical_tree<T, R, M, C>(
        &self,
        slice: &[T],
        identity: R,
        map: &M,
        combine: &C,
    ) -> R
    where
        T: Sync,
        R: Send,
        M: Fn(&T) -> R + Sync,
        C: Fn(R, R) -> R + Sync,
    {
        if slice.is_empty() {
            return identity;
        }
        if self.min_grain() > 1 {
            return crate::par_fold::par_fold_map_ctx(self, slice, identity, map, combine);
        }
        self.divide_and_conquer(
            slice,
            &|s: &[T]| {
                if s.len() <= 1 {
                    SplitResult::Leaf(s)
                } else {
                    let p = canonical_tree_split(s.len());
                    let (l, r) = s.split_at(p);
                    SplitResult::Split(l, r)
                }
            },
            &|leaf: &[T]| map(&leaf[0]),
            combine,
        )
    }
}

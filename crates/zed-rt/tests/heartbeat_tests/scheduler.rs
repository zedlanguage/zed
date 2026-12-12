//! Deterministic clock, configuration validation, heartbeat promotion,
//! `Scheduler` trait, bounded unfolding, and skewed-tree tests.

use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Barrier};
use std::thread;
use std::time::{Duration, Instant};

use zed_rt::{
    DEFAULT_HEARTBEAT_INTERVAL, DEFAULT_INITIAL_DEQUE_CAP, DEFAULT_MAX_DEQUE_CAP,
    DEFAULT_MAX_UNFOLDING_DEPTH, DEFAULT_MIN_GRAIN, DEFAULT_TIMED_CHECK_STRIDE, DequeError,
    HeartbeatConfig, HeartbeatError, HeartbeatMode, HeartbeatScheduler, MAX_HEARTBEAT_WORKERS,
    Scheduler, SerialScheduler, SplitResult, WorkerCtx, is_deterministic_mode,
};

#[test]
fn config_validation_all_error_branches_and_defaults() {
    let def = HeartbeatConfig::default();
    assert_eq!(def.worker_count, 1);
    assert_eq!(def.initial_deque_capacity, DEFAULT_INITIAL_DEQUE_CAP);
    assert_eq!(def.max_deque_capacity, DEFAULT_MAX_DEQUE_CAP);
    assert_eq!(def.max_unfolding_depth, DEFAULT_MAX_UNFOLDING_DEPTH);
    assert_eq!(def.min_grain, DEFAULT_MIN_GRAIN);
    assert_eq!(HeartbeatConfig::deterministic(2, 4).min_grain, 1);
    assert_eq!(
        HeartbeatConfig::manual(2, Duration::from_micros(10)).min_grain,
        1
    );
    assert_eq!(def.with_min_grain(512).min_grain, 512);
    assert_eq!(
        def.mode,
        HeartbeatMode::Timed {
            interval: DEFAULT_HEARTBEAT_INTERVAL,
            check_stride: DEFAULT_TIMED_CHECK_STRIDE,
        }
    );
    assert!(!is_deterministic_mode(def.mode));
    assert!(is_deterministic_mode(HeartbeatMode::DeterministicTicks {
        ticks_per_pulse: 16
    }));
    assert!(is_deterministic_mode(HeartbeatMode::Manual {
        interval: Duration::from_micros(100)
    }));

    let bad_configs = [
        HeartbeatConfig::with_workers(0),
        HeartbeatConfig::with_workers(MAX_HEARTBEAT_WORKERS + 1),
        HeartbeatConfig {
            max_unfolding_depth: 0,
            ..def
        },
        def.with_min_grain(0),
        HeartbeatConfig {
            mode: HeartbeatMode::Timed {
                interval: Duration::ZERO,
                check_stride: 1,
            },
            ..def
        },
        HeartbeatConfig {
            mode: HeartbeatMode::Timed {
                interval: Duration::from_micros(10),
                check_stride: 0,
            },
            ..def
        },
        HeartbeatConfig::deterministic(2, 0),
        HeartbeatConfig::manual(2, Duration::ZERO),
    ];
    for cfg in bad_configs {
        let err = HeartbeatScheduler::new(cfg).err().unwrap();
        assert!(matches!(err, HeartbeatError::InvalidConfig { .. }));
        assert!(
            err.to_string()
                .contains("invalid heartbeat scheduler config")
        );
    }

    let bad_deque_cfg = HeartbeatConfig {
        initial_deque_capacity: 64,
        max_deque_capacity: 16,
        ..def
    };
    let derr = HeartbeatScheduler::new(bad_deque_cfg).err().unwrap();
    assert_eq!(
        derr,
        HeartbeatError::Deque(DequeError::InvalidCapacity {
            initial: 64,
            max: 16
        })
    );
    assert!(
        derr.to_string()
            .contains("invalid work-stealing deque capacity")
    );
}

#[test]
fn single_worker_zero_background_threads_inline_fast_path() {
    let sched = HeartbeatScheduler::new(HeartbeatConfig::with_workers(1)).unwrap();
    assert_eq!(sched.worker_count(), 1);
    assert_eq!(sched.background_thread_count(), 0);
    assert_eq!(sched.config().worker_count, 1);

    let sum = sched.scope(|ctx| {
        assert_eq!(ctx.worker_id(), None);
        assert_eq!(ctx.worker_count(), 1);
        assert_eq!(ctx.unfolding_depth(), 0);
        let (a, b) = ctx.join(|_| 10u64, |_| 32u64);
        let mut arr = [1u64, 2, 3, 4];
        ctx.par_for_each_mut(&mut arr, &|x| *x *= 2);
        let reduced = ctx.par_reduce_canonical_tree(&arr, 0u64, &|x| *x, &|l, r| l + r);
        a + b + reduced
    });
    assert_eq!(sum, 42 + 20);

    let (x, y) = sched.join(|| 7, || 9);
    assert_eq!((x, y), (7, 9));

    let stats = sched.stats();
    assert_eq!(stats.promoted_tasks, 0);
    assert_eq!(stats.heartbeats_fired, 0);
    assert_eq!(stats.total_joins, stats.inline_joins);
    assert_eq!(stats.total_joins, 2);
    sched.shutdown();

    // Fine-grained min_grain = 1 splits small slices inline too.
    let fine = HeartbeatScheduler::new(HeartbeatConfig::with_workers(1).with_min_grain(1)).unwrap();
    let fine_sum = fine.scope(|ctx| {
        let mut arr = [1u64, 2, 3, 4];
        ctx.par_for_each_mut(&mut arr, &|x| *x *= 2);
        ctx.par_reduce_canonical_tree(&arr, 0u64, &|x| *x, &|l, r| l + r)
    });
    assert_eq!(fine_sum, 20);
    assert!(fine.stats().total_joins >= 5);
    fine.shutdown();
}

#[test]
fn manual_mock_clock_zero_pulses_vs_exact_pulses_and_advance_by() {
    let cfg = HeartbeatConfig::manual(4, Duration::from_micros(100));
    let (sched, clock) = HeartbeatScheduler::new_with_clock(cfg).unwrap();
    assert_eq!(sched.worker_count(), 4);
    assert_eq!(sched.background_thread_count(), 3);
    assert_eq!(clock.pulse_count(), 0);
    assert_eq!(clock.pending_credits(), 0);
    assert_eq!(clock.mock_elapsed(), Duration::ZERO);

    // Zero pulse_n is a clean no-op.
    clock.pulse_n(0);
    assert_eq!(clock.pulse_count(), 0);

    // Phase 1: 0 pulses -> 100% sequential inline joins, zero promotions.
    let inline_sum = sched.scope(|ctx| {
        let mut total = 0u64;
        for i in 0..200u64 {
            let (l, r) = ctx.join(|_| i, |_| i + 1);
            total += l + r;
        }
        total
    });
    assert_eq!(inline_sum, (0..200u64).map(|i| 2 * i + 1).sum::<u64>());
    let s1 = sched.stats();
    assert_eq!(s1.total_joins, 200);
    assert_eq!(s1.inline_joins, 200);
    assert_eq!(s1.promoted_tasks, 0);
    assert_eq!(s1.heartbeats_fired, 0);

    // Phase 2: mock-clock advance + explicit pulse emits exact credits.
    let clock2 = sched.clock_handle();
    assert_eq!(clock2.advance_by(Duration::from_micros(50)), 0);
    assert_eq!(clock.mock_elapsed(), Duration::from_micros(50));
    assert_eq!(clock.pending_credits(), 0);

    assert_eq!(clock2.advance_by(Duration::from_micros(250)), 3);
    assert_eq!(clock.mock_elapsed(), Duration::from_micros(300));
    assert_eq!(clock.pulse_count(), 3);
    assert_eq!(clock.pending_credits(), 3);

    clock.pulse();
    assert_eq!(clock.pulse_count(), 4);
    assert_eq!(clock.pending_credits(), 4);

    let vals: Vec<u64> = (1..=64).collect();
    let got = sched.scope(|ctx| ctx.par_reduce_canonical_tree(&vals, 0, &|&x| x, &|a, b| a + b));
    assert_eq!(got, 64 * 65 / 2);
    assert_eq!(clock.pending_credits(), 0);

    let s2 = sched.stats();
    assert_eq!(s2.promoted_tasks, 4);
    assert_eq!(s2.heartbeats_fired, 4);
    assert_eq!(s2.total_joins, s2.inline_joins + s2.promoted_tasks);
}

fn nested_depth_probe(ctx: &WorkerCtx<'_>, remaining: usize, max_seen: &AtomicUsize) -> usize {
    max_seen.fetch_max(ctx.unfolding_depth(), Ordering::Relaxed);
    if remaining == 0 {
        return 1;
    }
    let (a, b) = ctx.join(
        |c| nested_depth_probe(c, remaining - 1, max_seen),
        |c| nested_depth_probe(c, remaining - 1, max_seen),
    );
    a + b
}

#[test]
fn bounded_unfolding_depth_and_full_deque_fallback() {
    // Subtest A: unfolding depth is strictly capped at `max_unfolding_depth`.
    let cfg = HeartbeatConfig {
        max_unfolding_depth: 2,
        ..HeartbeatConfig::deterministic(4, 1)
    };
    let sched = HeartbeatScheduler::new(cfg).unwrap();
    let max_seen = AtomicUsize::new(0);
    let leaves = sched.scope(|ctx| nested_depth_probe(ctx, 8, &max_seen));
    assert_eq!(leaves, 256);
    assert!(max_seen.load(Ordering::Relaxed) <= 2);

    // Subtest B: bounded local deque full (`max_deque_capacity == 4`) on a pool
    // worker falls back cleanly inline with zero lost work.
    let tiny_cfg = HeartbeatConfig {
        initial_deque_capacity: 4,
        max_deque_capacity: 4,
        max_unfolding_depth: 12,
        ..HeartbeatConfig::deterministic(2, 1)
    };
    let tiny_sched = HeartbeatScheduler::new(tiny_cfg).unwrap();
    let ran_on_pool_worker = Arc::new(AtomicBool::new(false));
    let gate = Arc::new(Barrier::new(2));

    fn push_chain(ctx: &WorkerCtx<'_>, depth: usize) -> usize {
        if depth == 0 {
            return 1;
        }
        let (a, b) = ctx.join(|c| push_chain(c, depth - 1), |_| 1);
        a + b
    }

    let total = tiny_sched.scope(|ctx| {
        let g1 = Arc::clone(&gate);
        let g2 = Arc::clone(&gate);
        let flag = Arc::clone(&ran_on_pool_worker);
        ctx.join(
            move |_| {
                // Keep external thread waiting at barrier while the single
                // background worker fills its 4-slot local deque to depth 7.
                g1.wait();
                100usize
            },
            move |wctx| {
                if wctx.worker_id().is_some() {
                    flag.store(true, Ordering::Relaxed);
                }
                // No other background worker exists to steal from `wctx` while
                // external thread is parked on `g1.wait()`, so depth 7 overflows
                // `max_deque_capacity == 4` and triggers inline fallback!
                let res = push_chain(wctx, 7);
                g2.wait();
                res
            },
        )
    });
    assert_eq!(total, (100, 8));
    assert!(ran_on_pool_worker.load(Ordering::Relaxed));
    let stats = tiny_sched.stats();
    assert!(stats.inline_joins > 0);
    assert_eq!(stats.total_joins, stats.inline_joins + stats.promoted_tasks);
}

#[test]
fn deterministic_ticks_parallel_stealing_and_amortization() {
    let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 64)).unwrap();
    let data: Vec<u64> = (1..=4_096).collect();
    let sum = sched.scope(|ctx| {
        // First prove deterministic worker stealing without any startup race:
        // advance 63 inline joins so the 64th join promotes deterministically
        // and rendezvous with a stealing background worker via `Barrier(2)`.
        for _ in 0..63 {
            let _ = ctx.join(|_| 1u64, |_| 2u64);
        }
        let sync = Arc::new(Barrier::new(2));
        let s1 = Arc::clone(&sync);
        let s2 = Arc::clone(&sync);
        let pair = ctx.join(
            move |_| {
                s1.wait();
                11u64
            },
            move |_| {
                s2.wait();
                31u64
            },
        );
        assert_eq!(pair, (11, 31));

        ctx.par_reduce_canonical_tree(
            &data,
            0u64,
            &|&x| {
                let mut acc = x;
                for _ in 0..8 {
                    acc = acc.wrapping_mul(6364136223846793005).wrapping_add(1);
                }
                let _ = std::hint::black_box(acc);
                x
            },
            &|l, r| l + r,
        )
    });
    assert_eq!(sum, 4_096 * 4_097 / 2);
    let stats = sched.stats();
    assert_eq!(stats.total_joins, stats.inline_joins + stats.promoted_tasks);
    assert_eq!(
        stats.promoted_tasks,
        stats.stolen_tasks + stats.local_popped_tasks
    );
    assert!(stats.promoted_tasks > 0);
    assert!(stats.inline_joins > stats.promoted_tasks * 10);
    assert!(stats.stolen_tasks > 0);
}

fn generic_scheduler_sum<S: Scheduler + Sync>(sched: &S, slice: &[u64]) -> u64 {
    if slice.len() <= 1 {
        return slice.first().copied().unwrap_or(0);
    }
    let mid = slice.len() / 2;
    let (l, r) = slice.split_at(mid);
    let (sl, sr) = sched.join(
        || generic_scheduler_sum(sched, l),
        || generic_scheduler_sum(sched, r),
    );
    sl + sr
}

#[test]
fn timed_mode_scope_and_external_scheduler_trait_joins() {
    let data: Vec<u64> = (1..=512).collect();
    let expected = 512 * 513 / 2;
    assert_eq!(generic_scheduler_sum(&SerialScheduler, &data), expected);

    let cfg = HeartbeatConfig {
        worker_count: 4,
        mode: HeartbeatMode::Timed {
            interval: Duration::from_micros(50),
            check_stride: 2,
        },
        ..HeartbeatConfig::default()
    };
    let sched = Arc::new(HeartbeatScheduler::new(cfg).unwrap());

    // Scope timed mode: first exercise fast-path (elapsed < interval) and stride skip,
    // then spin briefly per join until at least one wall-clock pulse fires.
    let deadline = Instant::now() + Duration::from_millis(50);
    let mut scope_sum = 0u64;
    sched.scope(|ctx| {
        for _ in 0..4 {
            let (a, b) = ctx.join(|_| 1u64, |_| 2u64);
            scope_sum += a + b;
        }
        while Instant::now() < deadline && sched.stats().heartbeats_fired < 2 {
            let (a, b) = ctx.join(
                |_| {
                    thread::sleep(Duration::from_micros(80));
                    1u64
                },
                |_| 2u64,
            );
            scope_sum += a + b;
        }
    });
    assert!(scope_sum > 0);
    assert!(sched.stats().heartbeats_fired >= 1);

    // Concurrent external `Scheduler::join` calls exercising `try_advance_external_timed`.
    let mut threads = Vec::new();
    for _ in 0..3 {
        let s = Arc::clone(&sched);
        let d = data.clone();
        threads.push(thread::spawn(move || {
            thread::sleep(Duration::from_micros(100));
            let got = generic_scheduler_sum(s.as_ref(), &d);
            assert_eq!(got, expected);
        }));
    }
    for h in threads {
        h.join().unwrap();
    }
    assert!(sched.stats().total_joins >= 511 * 3);
}

#[test]
fn divide_and_conquer_deeply_skewed_no_stack_overflow() {
    const DEPTH: usize = 20_000;

    // Right-skewed chain (`Split(1, n - 1)`) under Manual (0 pulses): purely iterative, zero stack growth.
    let manual_sched =
        HeartbeatScheduler::new(HeartbeatConfig::manual(2, Duration::from_micros(100))).unwrap();
    let right_sum = manual_sched.scope(|ctx| {
        ctx.divide_and_conquer(
            (0usize, DEPTH),
            &|(lo, hi)| {
                if hi - lo <= 1 {
                    SplitResult::Leaf((lo, hi))
                } else {
                    SplitResult::Split((lo, lo + 1), (lo + 1, hi))
                }
            },
            &|(lo, _)| lo as u64,
            &|l, r| l + r,
        )
    });
    assert_eq!(right_sum, (DEPTH as u64 - 1) * (DEPTH as u64) / 2);

    // Left-skewed chain (`Split(n - 1, 1)`) under DeterministicTicks on 4 workers.
    let det_sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 1024)).unwrap();
    let left_sum = det_sched.scope(|ctx| {
        ctx.divide_and_conquer(
            (0usize, DEPTH),
            &|(lo, hi)| {
                if hi - lo <= 1 {
                    SplitResult::Leaf((lo, hi))
                } else {
                    SplitResult::Split((lo, hi - 1), (hi - 1, hi))
                }
            },
            &|(lo, _)| lo as u64,
            &|l, r| l + r,
        )
    });
    assert_eq!(left_sum, right_sum);
}

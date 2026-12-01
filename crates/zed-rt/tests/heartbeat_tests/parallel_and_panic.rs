//! Bit-identical canonical parallel reduction, scoped mutable parallelism,
//! cooperative deadlock freedom, and strict panic-propagation / zero-leak tests.

use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Barrier};
use std::time::Duration;

use zed_rt::{
    CANON_NAN_BITS, CanonicalF64Sum, HeartbeatConfig, HeartbeatScheduler, Scheduler,
    canonical_tree_split,
};

fn trigger_unwind(tag: &'static str) -> ! {
    resume_unwind(Box::new(tag))
}

#[derive(Debug)]
struct DropGuard {
    drops: Arc<AtomicUsize>,
}

impl Drop for DropGuard {
    fn drop(&mut self) {
        self.drops.fetch_add(1, Ordering::Relaxed);
    }
}

fn canon_f64(v: f64) -> f64 {
    if v.is_nan() {
        f64::from_bits(CANON_NAN_BITS)
    } else {
        v
    }
}

#[test]
fn canonical_tree_split_exact_values() {
    let expected = [
        (0, 0),
        (1, 0),
        (2, 1),
        (3, 2),
        (4, 2),
        (5, 4),
        (6, 4),
        (7, 4),
        (8, 4),
        (9, 8),
        (15, 8),
        (16, 8),
        (17, 16),
        (32, 16),
        (33, 32),
    ];
    for (n, split) in expected {
        assert_eq!(canonical_tree_split(n), split, "mismatch for n={n}");
    }
}

#[test]
fn par_reduce_canonical_tree_bit_identical_f64_across_worker_counts() {
    // Non-associative IEEE-754 stream with cancellation, subnormals, signed zeros.
    let mut base_stream = Vec::with_capacity(2_053);
    for i in 0..2_048usize {
        let v = match i % 7 {
            0 => 1e16,
            1 => 0.1 * ((i as f64) + 1.0),
            2 => -1e16,
            3 => 0.2,
            4 => 0.3,
            5 => -0.0,
            _ => f64::MIN_POSITIVE / 1024.0 * ((i % 13) as f64 - 6.0),
        };
        base_stream.push(v);
    }

    let lengths = [0usize, 1, 2, 3, 4, 5, 7, 17, 63, 64, 65, 513, 2_048];
    let configs = [
        HeartbeatConfig::with_workers(1),
        HeartbeatConfig::deterministic(2, 1),
        HeartbeatConfig::deterministic(4, 17),
        HeartbeatConfig::deterministic(8, 3),
        HeartbeatConfig::deterministic(16, 7),
        HeartbeatConfig::manual(4, Duration::from_micros(100)),
    ];

    for cfg in configs {
        let sched = HeartbeatScheduler::new(cfg).unwrap();
        for &len in &lengths {
            let slice = &base_stream[..len];
            let expected = CanonicalF64Sum::reduce_slice(slice);
            let got = sched.scope(|ctx| {
                ctx.par_reduce_canonical_tree(slice, -0.0f64, &|&v| canon_f64(v), &|l, r| {
                    canon_f64(l + r)
                })
            });
            assert_eq!(
                got.to_bits(),
                expected.to_bits(),
                "bit mismatch for len={len}, cfg={cfg:?}: got={got:?} expected={expected:?}"
            );
        }
    }

    // Special IEEE values: ±Inf, NaN canonicalization, -0.0 + -0.0 == -0.0.
    let specials: [&[f64]; 4] = [
        &[-0.0, -0.0, -0.0],
        &[-0.0, 0.0, -0.0],
        &[1.0, f64::INFINITY, -1.0, f64::NEG_INFINITY],
        &[0.5, f64::from_bits(0x7ff8_0000_0000_1234), 2.0],
    ];
    let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 1)).unwrap();
    for slice in specials {
        let expected = CanonicalF64Sum::reduce_slice(slice);
        let got = sched.scope(|ctx| {
            ctx.par_reduce_canonical_tree(slice, -0.0f64, &|&v| canon_f64(v), &|l, r| {
                canon_f64(l + r)
            })
        });
        assert_eq!(got.to_bits(), expected.to_bits());
    }
}

#[test]
fn par_for_each_mut_non_static_borrows_across_workers() {
    let offset = 1_000u64;
    for workers in [1usize, 2, 4, 8] {
        let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(workers, 16)).unwrap();

        // Empty and single-element edge cases.
        let mut empty: [u64; 0] = [];
        sched.scope(|ctx| ctx.par_for_each_mut(&mut empty, &|x| *x += offset));

        let mut single = [7u64];
        sched.scope(|ctx| ctx.par_for_each_mut(&mut single, &|x| *x += offset));
        assert_eq!(single, [1_007]);

        // 4,096 elements capturing non-'static `&offset`.
        let mut buf: Vec<u64> = (0..4_096u64).collect();
        sched.scope(|ctx| {
            ctx.par_for_each_mut(&mut buf, &|x| {
                *x = (*x).wrapping_mul(3) + offset;
            });
        });
        for (i, &val) in buf.iter().enumerate() {
            assert_eq!(val, (i as u64) * 3 + offset);
        }
    }
}

#[test]
fn panic_in_left_branch_reclaimed_zero_leak() {
    // 2 workers (1 background thread). Occupy the sole background worker on a
    // barrier inside an outer join, then issue an inner promoted join where `fa`
    // panics immediately so `fb` stays in the injector and is reclaimed unrun.
    let (sched, clock) =
        HeartbeatScheduler::new_with_clock(HeartbeatConfig::manual(2, Duration::from_micros(100)))
            .unwrap();
    let drops = Arc::new(AtomicUsize::new(0));
    let worker_entered = Arc::new(Barrier::new(2));
    let release_worker = Arc::new(Barrier::new(2));

    clock.pulse_n(2);
    let panic_res = catch_unwind(AssertUnwindSafe(|| {
        sched.scope(|ctx| {
            let enter1 = Arc::clone(&worker_entered);
            let rel1 = Arc::clone(&release_worker);
            let enter2 = Arc::clone(&worker_entered);
            let rel2 = Arc::clone(&release_worker);
            let d_outer = Arc::clone(&drops);
            ctx.join(
                move |c| {
                    // Wait until the sole background worker is parked in `fb_outer`.
                    enter1.wait();
                    let inner_res = catch_unwind(AssertUnwindSafe(|| {
                        let guard = DropGuard {
                            drops: Arc::clone(&d_outer),
                        };
                        c.join(
                            |_| -> usize {
                                trigger_unwind("left-reclaimed-boom");
                            },
                            move |_| {
                                let _keep = guard;
                                99usize
                            },
                        )
                    }));
                    rel1.wait();
                    let payload = inner_res.unwrap_err();
                    let msg = payload
                        .downcast_ref::<&str>()
                        .copied()
                        .unwrap_or("unexpected");
                    assert_eq!(msg, "left-reclaimed-boom");
                    // Reclaimed `JobSlot` dropped `fb` cleanly via `JOB_QUEUED` path!
                    assert_eq!(d_outer.load(Ordering::Relaxed), 1);
                },
                move |_| {
                    enter2.wait();
                    rel2.wait();
                },
            );
        });
    }));
    assert!(panic_res.is_ok());
    assert_eq!(drops.load(Ordering::Relaxed), 1);
    assert!(sched.stats().local_popped_tasks >= 1);
}

#[test]
fn panic_in_left_branch_while_right_stolen_awaits_and_zero_leak() {
    let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 1)).unwrap();

    // Case 1: `fa` panics while stolen `fb` succeeds returning a `DropGuard`.
    let drops = Arc::new(AtomicUsize::new(0));
    let fb_finished = Arc::new(AtomicBool::new(false));
    let sync = Arc::new(Barrier::new(2));

    let res = catch_unwind(AssertUnwindSafe(|| {
        let s1 = Arc::clone(&sync);
        let s2 = Arc::clone(&sync);
        let done = Arc::clone(&fb_finished);
        let d = Arc::clone(&drops);
        sched.scope(|ctx| {
            ctx.join(
                move |_| -> usize {
                    s1.wait();
                    trigger_unwind("left-stolen-boom");
                },
                move |_| {
                    s2.wait();
                    std::thread::sleep(Duration::from_millis(2));
                    done.store(true, Ordering::Release);
                    DropGuard { drops: d }
                },
            )
        })
    }));
    // `fb` MUST have completed AND its `DropGuard` MUST be dropped before `join` unwound!
    assert!(fb_finished.load(Ordering::Acquire));
    assert_eq!(drops.load(Ordering::Relaxed), 1);
    let payload = res.unwrap_err();
    assert_eq!(payload.downcast_ref::<&str>(), Some(&"left-stolen-boom"));

    // Case 2: BOTH `fa` and stolen `fb` panic -> left panic wins deterministically.
    let sync2 = Arc::new(Barrier::new(2));
    let res2 = catch_unwind(AssertUnwindSafe(|| {
        let s1 = Arc::clone(&sync2);
        let s2 = Arc::clone(&sync2);
        sched.scope(|ctx| {
            ctx.join(
                move |_| -> usize {
                    s1.wait();
                    trigger_unwind("left-wins-double-panic");
                },
                move |_| -> usize {
                    s2.wait();
                    trigger_unwind("right-secondary-panic");
                },
            )
        })
    }));
    let payload2 = res2.unwrap_err();
    assert_eq!(
        payload2.downcast_ref::<&str>(),
        Some(&"left-wins-double-panic")
    );

    // Pool stays 100% healthy after double panic.
    let ok = sched.scope(|ctx| ctx.join(|_| 20u64, |_| 22u64));
    assert_eq!(ok, (20, 22));
}

#[test]
fn panic_in_right_branch_stolen_propagates_and_worker_survives() {
    let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(2, 1)).unwrap();
    let drops = Arc::new(AtomicUsize::new(0));
    let sync = Arc::new(Barrier::new(2));

    let res = catch_unwind(AssertUnwindSafe(|| {
        let s1 = Arc::clone(&sync);
        let s2 = Arc::clone(&sync);
        let d = Arc::clone(&drops);
        sched.scope(|ctx| {
            ctx.join(
                move |_| {
                    s1.wait();
                    DropGuard { drops: d }
                },
                move |_| -> usize {
                    s2.wait();
                    trigger_unwind("right-worker-boom");
                },
            )
        })
    }));
    let payload = res.unwrap_err();
    assert_eq!(payload.downcast_ref::<&str>(), Some(&"right-worker-boom"));
    assert_eq!(drops.load(Ordering::Relaxed), 1);
    assert!(sched.stats().panics_caught >= 1);

    // Sole background worker survived and continues executing stolen jobs!
    for i in 0..32usize {
        let sync_i = Arc::new(Barrier::new(2));
        let a1 = Arc::clone(&sync_i);
        let a2 = Arc::clone(&sync_i);
        let (x, y) = sched.scope(|ctx| {
            ctx.join(
                move |_| {
                    a1.wait();
                    i
                },
                move |_| {
                    a2.wait();
                    i * 2
                },
            )
        });
        assert_eq!((x, y), (i, i * 2));
    }
}

#[test]
fn panic_in_par_for_each_scheduler_join_and_cooperative_helping() {
    let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(2, 1)).unwrap();

    // Panic inside `par_for_each_mut`.
    let mut vals: Vec<usize> = (0..128).collect();
    let r1 = catch_unwind(AssertUnwindSafe(|| {
        sched.scope(|ctx| {
            ctx.par_for_each_mut(&mut vals, &|x| {
                if *x == 97 {
                    trigger_unwind("for-each-97");
                }
                *x += 1;
            });
        });
    }));
    assert_eq!(r1.unwrap_err().downcast_ref::<&str>(), Some(&"for-each-97"));

    // Panic inside `Scheduler::join`.
    let r2 = catch_unwind(AssertUnwindSafe(|| {
        sched.join(|| 1usize, || -> usize { trigger_unwind("trait-join-boom") })
    }));
    assert_eq!(
        r2.unwrap_err().downcast_ref::<&str>(),
        Some(&"trait-join-boom")
    );

    // Deeply nested joins on 2 workers exercise `help_one()` and condvar waits
    // with zero deadlock (barrier proves the background worker is actively stealing).
    fn fib_dc(ctx: &zed_rt::WorkerCtx<'_>, n: u32) -> u64 {
        if n <= 1 {
            return u64::from(n);
        }
        let (a, b) = ctx.join(|c| fib_dc(c, n - 1), |c| fib_dc(c, n - 2));
        a + b
    }
    let sync = Arc::new(Barrier::new(2));
    let s1 = Arc::clone(&sync);
    let s2 = Arc::clone(&sync);
    let (fib14_a, fib14_b) = sched.scope(|ctx| {
        ctx.join(
            move |c| {
                s1.wait();
                fib_dc(c, 14)
            },
            move |c| {
                s2.wait();
                fib_dc(c, 14)
            },
        )
    });
    assert_eq!((fib14_a, fib14_b), (377, 377));
    assert!(sched.stats().stolen_tasks > 0);
}

#[test]
fn worker_peer_steal_and_cooperative_helping() {
    // 4 workers (3 background threads): Worker A promotes `fb` onto its local
    // Chase–Lev deque and rendezvous via `Barrier(2)` with Worker B stealing it
    // directly from Worker A's `RawWorkStealer`, then waits on `completion_cv`
    // while `fb` sleeps briefly (exercising local-deque steal, spin, and condvar wait).
    let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 1)).unwrap();
    let outer_sync = Arc::new(Barrier::new(2));
    let peer_sync = Arc::new(Barrier::new(2));
    let saw_two_distinct_workers = Arc::new(AtomicBool::new(false));

    let res = sched.scope(|ctx| {
        let o1 = Arc::clone(&outer_sync);
        let o2 = Arc::clone(&outer_sync);
        let p1 = Arc::clone(&peer_sync);
        let p2 = Arc::clone(&peer_sync);
        let distinct = Arc::clone(&saw_two_distinct_workers);
        ctx.join(
            move |_| {
                // Stay parked on `o1` until Worker A + Worker B finish their peer steal,
                // guaranteeing `worker_b` is a distinct pool worker (never the caller thread).
                o1.wait();
                7u64
            },
            move |worker_a| {
                let id_a = worker_a.worker_id();
                let (la, lb) = worker_a.join(
                    move |_| {
                        p1.wait();
                        10u64
                    },
                    move |worker_b| {
                        let id_b = worker_b.worker_id();
                        if id_a.is_some() && id_b.is_some() && id_a != id_b {
                            distinct.store(true, Ordering::Relaxed);
                        }
                        p2.wait();
                        std::thread::sleep(Duration::from_millis(2));
                        32u64
                    },
                );
                o2.wait();
                la + lb
            },
        )
    });
    assert_eq!(res, (7, 42));
    assert!(saw_two_distinct_workers.load(Ordering::Relaxed));
    assert!(sched.stats().stolen_tasks >= 2);

    // Explicitly exercise `WorkerCtx::help_one()` returning `true`:
    // 2 workers (1 background worker). `start_sync` proves Worker 0 stole `fb`,
    // then the caller thread returns from `fa` into `wait_for_completion` and
    // MUST steal `h2` via `help_one()` to unblock `h1.wait()` on Worker 0.
    let sched2 = HeartbeatScheduler::new(HeartbeatConfig::deterministic(2, 1)).unwrap();
    let start_sync = Arc::new(Barrier::new(2));
    let help_sync = Arc::new(Barrier::new(2));
    let st1 = Arc::clone(&start_sync);
    let st2 = Arc::clone(&start_sync);
    let h1 = Arc::clone(&help_sync);
    let h2 = Arc::clone(&help_sync);
    let helped = sched2.scope(|ctx| {
        ctx.join(
            move |_| {
                st1.wait();
                1u64
            },
            move |w| {
                st2.wait();
                let (x, y) = w.join(
                    move |_| {
                        h1.wait();
                        20u64
                    },
                    move |_| {
                        h2.wait();
                        22u64
                    },
                );
                x + y
            },
        )
    });
    assert_eq!(helped, (1, 42));
}

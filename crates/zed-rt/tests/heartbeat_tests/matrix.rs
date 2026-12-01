//! Single-monomorphization outcome matrix exercising every branch of
//! `WorkerCtx::join` / `join_forced_promote` and `JobSlot::drop` cleanly.

use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::{Arc, Barrier};
use std::time::Duration;

use zed_rt::{HeartbeatConfig, HeartbeatScheduler, WorkerCtx};

fn matrix_join(
    ctx: &WorkerCtx<'_>,
    depth: usize,
    barrier: Option<Arc<Barrier>>,
    panic_left: bool,
    panic_right: bool,
) -> (usize, usize) {
    let b1 = barrier.clone();
    let b2 = barrier;
    ctx.join(
        move |c| {
            if let Some(bar) = b1 {
                bar.wait();
            }
            if depth > 0 {
                let (x, y) = matrix_join(c, depth - 1, None, false, false);
                return x + y;
            }
            if panic_left {
                resume_unwind(Box::new("matrix-left-boom"));
            }
            10usize
        },
        move |_| {
            if let Some(bar) = b2 {
                bar.wait();
            }
            if panic_right {
                resume_unwind(Box::new("matrix-right-boom"));
            }
            32usize
        },
    )
}

#[test]
fn single_monomorphization_covers_all_join_and_drop_outcomes() {
    // 1. Inline (`!should_promote()`).
    let s1 = HeartbeatScheduler::new(HeartbeatConfig::with_workers(1)).unwrap();
    assert_eq!(
        s1.scope(|ctx| matrix_join(ctx, 0, None, false, false)),
        (10, 32)
    );

    // 2 & 3. Promoted + reclaimed `Ok` and reclaimed `Err(pa)` (`JOB_QUEUED` drop).
    let (s_man, clock) =
        HeartbeatScheduler::new_with_clock(HeartbeatConfig::manual(2, Duration::from_micros(100)))
            .unwrap();
    let entered = Arc::new(Barrier::new(2));
    let release = Arc::new(Barrier::new(2));
    clock.pulse_n(3);
    s_man.scope(|ctx| {
        let e1 = Arc::clone(&entered);
        let r1 = Arc::clone(&release);
        let e2 = Arc::clone(&entered);
        let r2 = Arc::clone(&release);
        ctx.join(
            move |c| {
                e1.wait();
                assert_eq!(matrix_join(c, 0, None, false, false), (10, 32));
                let err_l = catch_unwind(AssertUnwindSafe(|| matrix_join(c, 0, None, true, false)))
                    .unwrap_err();
                assert_eq!(err_l.downcast_ref::<&str>(), Some(&"matrix-left-boom"));
                r1.wait();
            },
            move |_| {
                e2.wait();
                r2.wait();
            },
        );
    });

    // 4, 5, 6. Promoted + stolen `Ok`, stolen `Err(pa)` (`JOB_COMPLETED` drop), stolen `Err(pb)`.
    let s4 = HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 1)).unwrap();
    let ok = s4.scope(|ctx| matrix_join(ctx, 0, Some(Arc::new(Barrier::new(2))), false, false));
    assert_eq!(ok, (10, 32));

    let err_stolen_l = catch_unwind(AssertUnwindSafe(|| {
        s4.scope(|ctx| matrix_join(ctx, 0, Some(Arc::new(Barrier::new(2))), true, false))
    }))
    .unwrap_err();
    assert_eq!(
        err_stolen_l.downcast_ref::<&str>(),
        Some(&"matrix-left-boom")
    );

    let err_stolen_r = catch_unwind(AssertUnwindSafe(|| {
        s4.scope(|ctx| matrix_join(ctx, 0, Some(Arc::new(Barrier::new(2))), false, true))
    }))
    .unwrap_err();
    assert_eq!(
        err_stolen_r.downcast_ref::<&str>(),
        Some(&"matrix-right-boom")
    );

    // 7. Bounded local deque full (`Err(())` inline fallback) inside the same monomorphization.
    let tiny = HeartbeatScheduler::new(HeartbeatConfig {
        initial_deque_capacity: 4,
        max_deque_capacity: 4,
        max_unfolding_depth: 12,
        ..HeartbeatConfig::deterministic(2, 1)
    })
    .unwrap();
    let g = Arc::new(Barrier::new(2));
    let g1 = Arc::clone(&g);
    let g2 = Arc::clone(&g);
    let (_, sum) = tiny.scope(|ctx| {
        ctx.join(
            move |_| {
                g1.wait();
                0usize
            },
            move |wctx| {
                let (a, b) = matrix_join(wctx, 6, None, false, false);
                g2.wait();
                a + b
            },
        )
    });
    assert_eq!(sum, 10 + 7 * 32);
}

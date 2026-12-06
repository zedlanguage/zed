//! Unit, concurrency, priority-dispatch, cooperative-cancellation, cross-heap
//! snapshot, and C-ABI verification tests for [`CancelGroup`], [`CancelToken`],
//! [`TaskPriority`], [`HeartbeatScheduler::idle_workers`], and `zed_rt_par_bool_*`.

use std::sync::Arc;
use std::sync::Barrier;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use zed_rt::abi::{
    PAR_BOOL_CANCELLED_ATOM, ParBoolLaneFn, zed_rt_ctx_is_cancelled,
    zed_rt_par_bool_combine_full_scan, zed_rt_par_bool_run, zed_rt_stack_enter, zed_rt_stack_leave,
};
use zed_rt::{
    CancelGroup, CancelToken, HeartbeatConfig, HeartbeatScheduler, ParBoolLaneResult,
    ParBoolOutcome, RtContext, RtParBoolOp, Scheduler, SerialScheduler, TaskPriority, Word,
    builtin_atom, eval_par_bool_parallel, eval_par_bool_serial, eval_par_bool_with_group,
};

#[test]
fn cancel_token_recursive_tree_and_priority_promotion() {
    let root = CancelToken::default();
    assert_eq!(root.priority(), TaskPriority::Mandatory);
    assert!(!root.is_cancelled());
    let sched_hb = HeartbeatScheduler::new(HeartbeatConfig::deterministic(1, 1)).expect("1w");
    sched_hb.scope(|wctx| {
        assert!(!root.check_heartbeat(wctx));
    });

    let mut deep_nodes = Vec::with_capacity(2048);
    let mut cur = root.child_with_priority(TaskPriority::Speculative);
    assert_eq!(cur.priority(), TaskPriority::Speculative);
    cur.promote_to_mandatory();
    assert_eq!(cur.priority(), TaskPriority::Mandatory);
    deep_nodes.push(cur.clone());
    for _ in 0..2047 {
        cur = cur.child();
        deep_nodes.push(cur.clone());
    }
    let sibling = root.child_with_priority(TaskPriority::Speculative);
    assert!(!sibling.is_cancelled());

    root.cancel();
    assert!(root.is_cancelled());
    sched_hb.scope(|wctx| {
        assert!(root.check_heartbeat(wctx));
    });
    sched_hb.shutdown();
    assert!(sibling.is_cancelled());
    for tok in &deep_nodes {
        assert!(tok.is_cancelled());
    }
    // Idempotent second cancel and spawning child after parent already cancelled.
    root.cancel();
    let late_child = root.child();
    assert!(late_child.is_cancelled());
}

#[test]
fn cancel_group_lane_controls_parent_link_and_winner_cas() {
    let parent = CancelToken::new();
    let group = CancelGroup::with_parent(
        &parent,
        &[
            TaskPriority::Mandatory,
            TaskPriority::Speculative,
            TaskPriority::Speculative,
        ],
    );
    assert_eq!(group.lane_count(), 3);
    assert_eq!(group.lane_priority(0), Some(TaskPriority::Mandatory));
    assert_eq!(group.lane_priority(1), Some(TaskPriority::Speculative));
    assert_eq!(group.lane_priority(99), None);
    assert!(group.lane_token(0).is_some());
    assert!(group.lane_token(99).is_none());
    assert!(!group.is_cancelled());
    assert!(!group.is_lane_cancelled(1));
    assert!(group.is_lane_cancelled(99));

    group.promote_to_mandatory(1);
    assert_eq!(group.lane_priority(1), Some(TaskPriority::Mandatory));
    group.promote_to_mandatory(99);

    group.cancel_lane(2);
    assert!(group.is_lane_cancelled(2));
    assert!(!group.is_lane_cancelled(0));
    group.cancel_lane(99);

    assert!(group.claim_winner(1));
    assert_eq!(group.winner(), Some(1));
    assert!(!group.claim_winner(0));
    assert!(group.is_lane_cancelled(0));
    assert!(!group.is_lane_cancelled(1));
    assert!(group.is_lane_cancelled(2));

    // Parent cancellation cancels the group and all lanes, including the winner.
    parent.cancel();
    assert!(group.is_cancelled());
    assert!(group.is_lane_cancelled(1));

    // Concurrent CAS contention: strictly one thread claims the winner slot.
    let race_group = Arc::new(CancelGroup::new(8));
    let bar = Arc::new(Barrier::new(8));
    let wins = Arc::new(AtomicUsize::new(0));
    let mut handles = Vec::new();
    for lane in 0..8 {
        let g = Arc::clone(&race_group);
        let b = Arc::clone(&bar);
        let w = Arc::clone(&wins);
        handles.push(std::thread::spawn(move || {
            b.wait();
            if g.claim_winner(lane) {
                w.fetch_add(1, Ordering::AcqRel);
            }
        }));
    }
    for h in handles {
        h.join().expect("join racer");
    }
    assert_eq!(wins.load(Ordering::Acquire), 1);
    let win_idx = race_group.winner().expect("winner claimed");
    for lane in 0..8 {
        assert_eq!(race_group.is_lane_cancelled(lane), lane != win_idx);
    }
}

#[test]
fn strict_mandatory_before_speculative_dispatch_and_live_promotion() {
    // 1. Serial execution enforces strict Mandatory > Speculative ordering.
    let serial = SerialScheduler;
    assert_eq!(serial.idle_workers(), 0);
    let group = CancelGroup::with_priorities(&[
        TaskPriority::Speculative,
        TaskPriority::Mandatory,
        TaskPriority::Speculative,
        TaskPriority::Mandatory,
    ]);
    let mut order = Vec::new();
    let out = group.run_serial(&serial, |idx, _tok| {
        order.push(idx);
        idx
    });
    assert_eq!(order, vec![1, 3, 0, 2]);
    assert_eq!(out, vec![Some(0), Some(1), Some(2), Some(3)]);

    // Empty group returns empty results.
    let empty_g = CancelGroup::new(0);
    assert!(empty_g.run_serial(&serial, |i, _| i).is_empty());

    // 2. Live promotion of queued speculative lane moves it ahead of older speculative lanes.
    let promo_group = CancelGroup::with_priorities(&[
        TaskPriority::Mandatory,
        TaskPriority::Speculative,
        TaskPriority::Speculative,
        TaskPriority::Speculative,
    ]);
    let mut promo_order = Vec::new();
    let _ = promo_group.run_serial(&serial, |idx, _tok| {
        promo_order.push(idx);
        if idx == 0 {
            // Double-promote lane 3 (exercises duplicate queue skip) and promote running lane 0 (already claimed).
            promo_group.promote_to_mandatory(3);
            promo_group.promote_to_mandatory(3);
            promo_group.promote_to_mandatory(0);
        }
    });
    assert_eq!(promo_order, vec![0, 3, 1, 2]);

    // 3. Multi-worker 1-worker HeartbeatScheduler enforces Mandatory > Speculative.
    let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(1, 1)).expect("1w pool");
    let order_par = std::sync::Mutex::new(Vec::new());
    let group_par = CancelGroup::with_priorities(&[
        TaskPriority::Speculative,
        TaskPriority::Mandatory,
        TaskPriority::Speculative,
        TaskPriority::Mandatory,
    ]);
    let res = group_par.run_parallel(&sched, |idx, _tok, _ctx| {
        order_par.lock().expect("lock").push(idx);
        idx * 10
    });
    assert_eq!(res, vec![Some(0), Some(10), Some(20), Some(30)]);
    let recorded = order_par.into_inner().expect("inner");
    assert_eq!(&recorded[0..2], &[1, 3]);
    assert_eq!(&recorded[2..4], &[0, 2]);

    // All-speculative parallel group exercises speculative driver priority path.
    let spec_only =
        CancelGroup::with_priorities(&[TaskPriority::Speculative, TaskPriority::Speculative]);
    let spec_res = spec_only.run_parallel(&sched, |idx, _, _| idx + 1);
    assert_eq!(spec_res, vec![Some(1), Some(2)]);

    // Empty parallel group returns empty.
    assert!(empty_g.run_parallel(&sched, |i, _, _| i).is_empty());
    sched.shutdown();
}

fn matrix_join_priority(
    ctx: &zed_rt::WorkerCtx<'_>,
    priority: TaskPriority,
    barrier: Option<Arc<Barrier>>,
    panic_left: bool,
    panic_right: bool,
) -> (usize, usize) {
    let b1 = barrier.clone();
    let b2 = barrier;
    ctx.join_with_priority(
        priority,
        move |_| {
            if let Some(bar) = b1 {
                bar.wait();
            }
            if panic_left {
                std::panic::resume_unwind(Box::new("priority-left-boom"));
            }
            11usize
        },
        move |_| {
            if let Some(bar) = b2 {
                bar.wait();
            }
            if panic_right {
                std::panic::resume_unwind(Box::new("priority-right-boom"));
            }
            33usize
        },
    )
}

#[test]
fn idle_workers_query_and_priority_join_on_heartbeat_scheduler() {
    let serial = SerialScheduler;
    assert_eq!(serial.idle_workers(), 0);

    let sched1 = HeartbeatScheduler::new(HeartbeatConfig::deterministic(1, 1)).expect("1w pool");
    assert_eq!(sched1.idle_workers(), 0);
    // 1-worker `join_with_priority` exercises the zero-overhead inline fast path.
    assert_eq!(
        sched1.scope(|c| matrix_join_priority(c, TaskPriority::Speculative, None, false, false)),
        (11, 33)
    );
    sched1.shutdown();

    let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 1)).expect("4w pool");
    assert_eq!(sched.worker_count(), 4);
    // 4-worker pool has 3 spare background workers alongside the caller thread.
    assert_eq!(sched.idle_workers(), 3);

    // Saturate all 4 workers simultaneously and observe `idle_workers() == 0` inside workers.
    let bar = Arc::new(Barrier::new(4));
    let observed_saturated = Arc::new(AtomicUsize::new(usize::MAX));
    let group = CancelGroup::new(4);
    let _ = group.run_parallel(&sched, |_idx, _tok, wctx| {
        bar.wait();
        let idle = wctx.idle_workers();
        observed_saturated.fetch_min(idle, Ordering::AcqRel);
        bar.wait();
    });
    assert_eq!(observed_saturated.load(Ordering::Acquire), 0);
    // Background workers decrement `busy_workers` immediately after `JobHeader::execute`
    // notifies completion; wait cleanly for all 3 background workers to re-enter idle.
    let idle_deadline = Instant::now() + Duration::from_secs(2);
    while sched.idle_workers() < 3 && Instant::now() < idle_deadline {
        std::thread::yield_now();
    }
    assert_eq!(sched.idle_workers(), 3);

    // Single-monomorphization matrix over `WorkerCtx::join_with_priority`.
    assert_eq!(
        sched.scope(|c| matrix_join_priority(c, TaskPriority::Mandatory, None, false, false)),
        (11, 33)
    );
    assert_eq!(
        sched.scope(|c| matrix_join_priority(
            c,
            TaskPriority::Speculative,
            Some(Arc::new(Barrier::new(2))),
            false,
            false
        )),
        (11, 33)
    );
    let left_panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        sched.scope(|c| matrix_join_priority(c, TaskPriority::Speculative, None, true, false));
    }));
    assert!(left_panic.is_err());
    let right_panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        sched.scope(|c| {
            matrix_join_priority(
                c,
                TaskPriority::Speculative,
                Some(Arc::new(Barrier::new(2))),
                false,
                true,
            )
        });
    }));
    assert!(right_panic.is_err());
    sched.shutdown();
}

#[test]
fn eval_par_bool_parallel_and_serial_temporal_cancellation_and_errors() {
    assert!(!RtParBoolOp::And.absorbing());
    assert!(RtParBoolOp::And.identity());
    assert!(RtParBoolOp::Or.absorbing());
    assert!(!RtParBoolOp::Or.identity());

    let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 1)).expect("4w pool");
    let serial = SerialScheduler;

    // 0-lane identity.
    assert_eq!(
        eval_par_bool_parallel::<u32, _>(RtParBoolOp::And, false, &sched, 0, |_, _, _| {
            ParBoolLaneResult::Bool(false)
        }),
        ParBoolOutcome::Bool(true)
    );
    assert_eq!(
        eval_par_bool_serial::<u32, _>(RtParBoolOp::Or, false, &serial, 0, |_, _| {
            ParBoolLaneResult::Bool(true)
        }),
        ParBoolOutcome::Bool(false)
    );

    // Real multi-worker temporal cancellation: lane 0 spins until cancelled, lane 1 returns false!
    let lane0_cancelled = Arc::new(AtomicBool::new(false));
    let lane0_iters = Arc::new(AtomicUsize::new(0));
    let started = Instant::now();
    let c0 = Arc::clone(&lane0_cancelled);
    let it0 = Arc::clone(&lane0_iters);
    let out =
        eval_par_bool_parallel::<u32, _>(RtParBoolOp::And, false, &sched, 2, |idx, tok, wctx| {
            if idx == 0 {
                for _ in 0..100_000_000usize {
                    it0.fetch_add(1, Ordering::Relaxed);
                    if tok.check_heartbeat(wctx) {
                        c0.store(true, Ordering::Release);
                        return ParBoolLaneResult::Cancelled;
                    }
                    std::hint::spin_loop();
                }
                ParBoolLaneResult::Bool(true)
            } else {
                ParBoolLaneResult::Bool(false)
            }
        });
    assert_eq!(out, ParBoolOutcome::Bool(false));
    assert!(
        started.elapsed() < Duration::from_secs(2),
        "temporal cancellation stalled"
    );

    // Full-scan evaluates ALL lanes even after seeing absorbing false.
    let visited = Arc::new(AtomicUsize::new(0));
    let v_ref = Arc::clone(&visited);
    let full_out =
        eval_par_bool_parallel::<u32, _>(RtParBoolOp::And, true, &sched, 4, |idx, _, _| {
            v_ref.fetch_add(1, Ordering::AcqRel);
            ParBoolLaneResult::Bool(idx != 0)
        });
    assert_eq!(full_out, ParBoolOutcome::Bool(false));
    assert_eq!(visited.load(Ordering::Acquire), 4);

    // Serial absorbing short-circuit claims winner and skips remaining lanes.
    let mut serial_seen = 0usize;
    let abs_ser = eval_par_bool_serial::<u32, _>(RtParBoolOp::And, false, &serial, 3, |idx, _| {
        serial_seen += 1;
        ParBoolLaneResult::Bool(idx != 0)
    });
    assert_eq!(abs_ser, ParBoolOutcome::Bool(false));
    assert_eq!(serial_seen, 1);

    // Failure short-circuit & full-scan first-error order.
    let err_out = eval_par_bool_serial::<u32, _>(RtParBoolOp::Or, false, &serial, 3, |idx, _| {
        if idx == 0 {
            ParBoolLaneResult::Bool(false)
        } else if idx == 1 {
            ParBoolLaneResult::Failure(77)
        } else {
            ParBoolLaneResult::Bool(true)
        }
    });
    assert_eq!(err_out, ParBoolOutcome::Failure(77));

    let full_err = eval_par_bool_serial::<u32, _>(RtParBoolOp::Or, true, &serial, 3, |idx, _| {
        if idx == 0 {
            ParBoolLaneResult::Bool(true)
        } else if idx == 1 {
            ParBoolLaneResult::Failure(88)
        } else {
            ParBoolLaneResult::Failure(99)
        }
    });
    assert_eq!(full_err, ParBoolOutcome::Failure(88));

    // Pre-cancelled parent token causes `eval_par_bool_with_group` to return `Cancelled`.
    let parent = CancelToken::new();
    let child_group =
        CancelGroup::with_parent(&parent, &[TaskPriority::Mandatory, TaskPriority::Mandatory]);
    parent.cancel();
    let canc_out = eval_par_bool_with_group::<u32, _>(
        RtParBoolOp::And,
        false,
        &sched,
        &child_group,
        |_, _, _| ParBoolLaneResult::Bool(true),
    );
    assert_eq!(canc_out, ParBoolOutcome::Cancelled);

    // Lane actively returns `Cancelled` under cancelled group -> `ParBoolOutcome::Cancelled`.
    let g2 = CancelGroup::new(2);
    let canc2 =
        eval_par_bool_with_group::<u32, _>(RtParBoolOp::And, false, &sched, &g2, |_, tok, _| {
            g2.cancel_all();
            if tok.is_cancelled() {
                ParBoolLaneResult::Cancelled
            } else {
                ParBoolLaneResult::Bool(true)
            }
        });
    assert_eq!(canc2, ParBoolOutcome::Cancelled);

    // Empty group via `eval_par_bool_with_group`.
    let g0 = CancelGroup::new(0);
    assert_eq!(
        eval_par_bool_with_group::<u32, _>(RtParBoolOp::Or, false, &sched, &g0, |_, _, _| {
            ParBoolLaneResult::Bool(true)
        }),
        ParBoolOutcome::Bool(false)
    );
    sched.shutdown();
}

#[expect(
    unsafe_code,
    reason = "test lane exercises C-ABI ParBoolLaneFn signature"
)]
unsafe extern "C" fn lane_ret_true(
    _ctx: *mut RtContext,
    _env: *const Word,
    _flag: *const u8,
) -> Word {
    Word::bool(true)
}

#[expect(
    unsafe_code,
    reason = "test lane exercises C-ABI ParBoolLaneFn returning bare scalar atom"
)]
unsafe extern "C" fn lane_ret_bare_atom(
    _ctx: *mut RtContext,
    _env: *const Word,
    _flag: *const u8,
) -> Word {
    Word::atom(777)
}

#[expect(
    unsafe_code,
    reason = "C-ABI lane thunk signature for testing fueled cancellation"
)]
unsafe extern "C" fn lane_ret_cancelled(
    _ctx: *mut RtContext,
    _env: *const Word,
    _flag: *const u8,
) -> Word {
    Word::atom(PAR_BOOL_CANCELLED_ATOM)
}

#[expect(
    unsafe_code,
    reason = "test lane exercises C-ABI ParBoolLaneFn signature"
)]
unsafe extern "C" fn lane_ret_false(
    _ctx: *mut RtContext,
    _env: *const Word,
    _flag: *const u8,
) -> Word {
    Word::bool(false)
}

#[expect(
    unsafe_code,
    reason = "test lane exercises C-ABI ParBoolLaneFn with RtHeap alloc/drop and cancel polling"
)]
unsafe extern "C" fn lane_spin_alloc_until_cancelled(
    ctx: *mut RtContext,
    _env: *const Word,
    flag: *const u8,
) -> Word {
    // SAFETY: `ctx` is an exclusive lane-local `RtContext` and `flag` points to live `AtomicBool`.
    let c = unsafe { &mut *ctx };
    for i in 0..50_000_000u64 {
        if i % 64 == 0
            && let Ok(s) = c.heap.alloc_rope_str("transient-lane-obj")
        {
            // SAFETY: `s` was just allocated on `c.heap` with refcount 1.
            let _ = unsafe { c.heap.dec_rc(s) };
        }
        // SAFETY: `flag` points to the live lane cancellation byte for the duration of the lane.
        let cancelled = unsafe { std::ptr::read_volatile(flag) != 0 };
        // SAFETY: `ctx` is a valid exclusive lane-local `RtContext`.
        if cancelled || unsafe { zed_rt_ctx_is_cancelled(ctx) != 0 } {
            return Word::atom(PAR_BOOL_CANCELLED_ATOM);
        }
    }
    Word::bool(true)
}

#[expect(
    unsafe_code,
    reason = "test lane builds rich RtHeap container graph to exercise cross-heap snapshot cloning"
)]
unsafe extern "C" fn lane_build_rich_atom_payload(
    ctx: *mut RtContext,
    _env: *const Word,
    _flag: *const u8,
) -> Word {
    // SAFETY: `ctx` is an exclusive lane-local `RtContext`.
    let c = unsafe { &mut *ctx };
    let mut build = || -> Result<Word, zed_rt::RtError> {
        let s1 = "a".repeat(800);
        let s2 = "b".repeat(800);
        let r1 = c.heap.alloc_rope_str(&s1)?;
        let r2 = c.heap.alloc_rope_str(&s2)?;
        // SAFETY: `r1` and `r2` are live `Rope` words on `c.heap` (sum > 1024B -> `RopeConcat`).
        let rcat = unsafe { c.heap.rope_concat(r1, r2)? };
        let bs = c.heap.alloc_bytes(b"raw-bytes")?;
        // SAFETY: `bs` is a live `Bytes` word on `c.heap`.
        let bslice = unsafe { c.heap.bytes_slice(bs, 0, 3)? };
        let b_empty = c.heap.alloc_bytes(&[])?;
        let big = c.heap.alloc_bigint(1, &[0x1234_5678, 0x9abc_def0])?;
        let big_neg = c.heap.alloc_bigint(-1, &[99])?;
        let big_zero = c.heap.alloc_bigint(0, &[])?;
        let rng = c.heap.alloc_range(1, 10, 1, false)?;
        let rng_open = c.heap.alloc_range_open(5, 2)?;
        // SAFETY: all array elements are scalar `Word` values.
        let arr = unsafe {
            c.heap
                .alloc_array(&[Word::int(42), Word::f64(3.5), Word::unit()])?
        };
        // SAFETY: all record field values are scalar `Word` values.
        let rec = unsafe {
            c.heap
                .alloc_record(&[(7, Word::bool(true)), (9, Word::atom(123))])?
        };
        let pv_empty = c.heap.alloc_pvec_empty()?;
        let mut pv = c.heap.alloc_pvec_empty()?;
        for i in 0..80i64 {
            // SAFETY: `pv` is a live `PVec` word on `c.heap`.
            pv = unsafe { c.heap.pvec_push(pv, Word::int(i))? };
        }
        // SAFETY: `pv` is a live 80-element `PVec` (slice len 74 > 64 produces chunk-tree mode).
        let pv_chunk = unsafe { c.heap.pvec_slice(pv, 1, 75)? };
        let pm0 = c.heap.alloc_pmap_empty()?;
        // SAFETY: `pm0` is a live `PMap` word on `c.heap`.
        let pm1 = unsafe { c.heap.pmap_insert(pm0, Word::int(1), Word::int(2))? };
        // SAFETY: `pm1` is a live `PMap` word on `c.heap`.
        let pm2 = unsafe { c.heap.pmap_insert(pm1, Word::int(3), Word::int(4))? };
        let ps0 = c.heap.alloc_pset_empty()?;
        // SAFETY: `ps0` is a live `PSet` word on `c.heap`.
        let ps1 = unsafe { c.heap.pset_insert(ps0, Word::int(5))? };
        // SAFETY: `ps1` is a live `PSet` word on `c.heap`.
        let ps2 = unsafe { c.heap.pset_insert(ps1, Word::int(7))? };
        // SAFETY: scalar `Word::int` items require no RC ownership transfer.
        let seq = unsafe { c.heap.alloc_pam_seq(&[Word::int(8), Word::int(9)])? };
        // SAFETY: all tuple elements are live heap words on `c.heap`.
        let tup = unsafe {
            c.heap.alloc_tuple(&[
                rcat, bslice, b_empty, big, big_neg, big_zero, rng, rng_open, arr, rec, pv_empty,
                pv, pv_chunk, pm2, ps2, seq,
            ])?
        };
        // SAFETY: `tup` is a live heap word on `c.heap`.
        let payload_atom = unsafe { c.heap.alloc_atom_payload(555, tup)? };
        for w in [
            r1, r2, rcat, bs, bslice, b_empty, big, big_neg, big_zero, rng, rng_open, arr, rec,
            pv_empty, pv, pv_chunk, pm2, ps2, seq, tup,
        ] {
            // SAFETY: each handle in the array holds one owned refcount on `c.heap`.
            unsafe { c.heap.dec_rc(w)? };
        }
        Ok(payload_atom)
    };
    match build() {
        Ok(w) => w,
        Err(_) => Word::atom(builtin_atom::TYPE_MISMATCH),
    }
}

#[expect(
    unsafe_code,
    reason = "test lane launches nested zed_rt_par_bool_run to verify recursive parent->child cancellation"
)]
unsafe extern "C" fn lane_nested_spin(
    ctx: *mut RtContext,
    _env: *const Word,
    _flag: *const u8,
) -> Word {
    let inner: [ParBoolLaneFn; 2] = [
        lane_spin_alloc_until_cancelled,
        lane_spin_alloc_until_cancelled,
    ];
    // SAFETY: `ctx` is an exclusive lane-local `RtContext` and `inner` holds 2 valid thunks.
    unsafe { zed_rt_par_bool_run(ctx, 0, inner.as_ptr(), inner.len(), std::ptr::null(), 0) }
}

#[expect(
    unsafe_code,
    reason = "test lane checks forwarded cancel_flag_ptr and fuel stack visibility"
)]
unsafe extern "C" fn lane_check_fuel_active(
    ctx: *mut RtContext,
    _env: *const Word,
    _flag: *const u8,
) -> Word {
    // SAFETY: `ctx` is a valid live `RtContext`.
    let c = unsafe { &*ctx };
    Word::bool(!c.fuel.is_empty())
}

#[test]
#[expect(
    unsafe_code,
    reason = "test exercises unsafe C-ABI zed_rt_par_bool_* and raw RtHeap APIs"
)]
fn c_abi_par_bool_run_cancellation_clone_and_full_scan_have_zero_leaks() {
    let mut ctx = RtContext::with_limits(64, 64 * 1024 * 1024);

    // 1. Read-only `zed_rt_ctx_is_cancelled` & `zed_rt_stack_enter` via `RtContext::cancel_token`.
    // SAFETY: null context is explicitly handled by `zed_rt_ctx_is_cancelled`.
    assert_eq!(unsafe { zed_rt_ctx_is_cancelled(std::ptr::null_mut()) }, 0);
    // SAFETY: `ctx` is a valid live `RtContext`.
    assert_eq!(unsafe { zed_rt_ctx_is_cancelled(&raw mut ctx) }, 0);
    assert!(ctx.cancel_token().is_none());
    let tok = CancelToken::new();
    let _ = ctx.set_cancel_token(Some(tok.clone()));
    assert!(ctx.cancel_token().is_some());
    // SAFETY: `ctx` is live and read-only check must not mutate `ctx.fuel`.
    assert_eq!(unsafe { zed_rt_ctx_is_cancelled(&raw mut ctx) }, 0);
    assert!(ctx.fuel.is_empty());
    // Single-lane path forwards active cancel flag cleanly while uncancelled.
    let one_lane: [ParBoolLaneFn; 1] = [lane_ret_true];
    // SAFETY: `ctx` and `one_lane` are valid for 1 lane.
    let one_ok =
        unsafe { zed_rt_par_bool_run(&raw mut ctx, 0, one_lane.as_ptr(), 1, std::ptr::null(), 0) };
    assert_eq!(one_ok, Word::bool(true));
    tok.cancel();
    // SAFETY: `ctx` is live.
    assert_eq!(unsafe { zed_rt_ctx_is_cancelled(&raw mut ctx) }, 1);
    // SAFETY: `ctx` is live.
    let se = unsafe { zed_rt_stack_enter(&raw mut ctx) };
    assert_eq!(se, Word::atom(PAR_BOOL_CANCELLED_ATOM));
    // Pre-cancelled `zed_rt_par_bool_run` returns `PAR_BOOL_CANCELLED_ATOM`.
    // SAFETY: `ctx` and `one_lane` are valid for 1 lane.
    let pre_canc =
        unsafe { zed_rt_par_bool_run(&raw mut ctx, 0, one_lane.as_ptr(), 1, std::ptr::null(), 0) };
    assert_eq!(pre_canc, Word::atom(PAR_BOOL_CANCELLED_ATOM));
    let _ = ctx.set_cancel_token(None);
    // SAFETY: `ctx` is live and paired with `zed_rt_stack_leave`.
    assert_eq!(unsafe { zed_rt_stack_enter(&raw mut ctx) }, Word::unit());
    // SAFETY: matches preceding `zed_rt_stack_enter`.
    unsafe { zed_rt_stack_leave(&raw mut ctx) };

    // 1b. Pre-cancelled parent CancelGroup returns `ParBoolOutcome::Cancelled` for BOTH And and Or!
    let sched_pre = HeartbeatScheduler::new(HeartbeatConfig::deterministic(2, 1)).expect("2w");
    for op in [RtParBoolOp::And, RtParBoolOp::Or] {
        let p_tok = CancelToken::new();
        p_tok.cancel();
        let grp =
            CancelGroup::with_parent(&p_tok, &[TaskPriority::Mandatory, TaskPriority::Mandatory]);
        let out = eval_par_bool_with_group::<u32, _>(op, false, &sched_pre, &grp, |_, _, _| {
            ParBoolLaneResult::Bool(op.identity())
        });
        assert_eq!(out, ParBoolOutcome::Cancelled);
    }
    sched_pre.shutdown();

    // 1c. Active `@fuel` scope on `RtContext` runs `ParBool` lanes serially preserving `ctx.fuel`!
    let _ = ctx.fuel.enter(7, 0x1000);
    let fuel_lanes: [ParBoolLaneFn; 2] = [lane_check_fuel_active, lane_ret_true];
    // SAFETY: `ctx` and `fuel_lanes` are valid for 2 lanes.
    let fuel_ok = unsafe {
        zed_rt_par_bool_run(
            &raw mut ctx,
            0,
            fuel_lanes.as_ptr(),
            fuel_lanes.len(),
            std::ptr::null(),
            0,
        )
    };
    assert_eq!(fuel_ok, Word::bool(true));
    let fuel_short: [ParBoolLaneFn; 2] = [lane_ret_false, lane_check_fuel_active];
    // SAFETY: `ctx` and `fuel_short` are valid for 2 lanes.
    let fuel_short_res = unsafe {
        zed_rt_par_bool_run(
            &raw mut ctx,
            0,
            fuel_short.as_ptr(),
            fuel_short.len(),
            std::ptr::null(),
            0,
        )
    };
    assert_eq!(fuel_short_res, Word::bool(false));
    let fuel_atom: [ParBoolLaneFn; 2] = [lane_ret_bare_atom, lane_ret_true];
    // SAFETY: `ctx` and `fuel_atom` are valid for 2 lanes.
    let fuel_atom_res = unsafe {
        zed_rt_par_bool_run(
            &raw mut ctx,
            0,
            fuel_atom.as_ptr(),
            fuel_atom.len(),
            std::ptr::null(),
            0,
        )
    };
    assert_eq!(fuel_atom_res, Word::atom(777));
    let fuel_canc: [ParBoolLaneFn; 2] = [lane_ret_cancelled, lane_ret_true];
    // SAFETY: `ctx` and `fuel_canc` are valid for 2 lanes.
    let fuel_canc_res = unsafe {
        zed_rt_par_bool_run(
            &raw mut ctx,
            0,
            fuel_canc.as_ptr(),
            fuel_canc.len(),
            std::ptr::null(),
            0,
        )
    };
    assert_eq!(fuel_canc_res, Word::atom(PAR_BOOL_CANCELLED_ATOM));
    ctx.fuel.exit(7);

    // 2. Null / invalid op / 0-lane / 1-lane edge cases.
    // SAFETY: null context is handled fail-closed by `zed_rt_par_bool_run`.
    let r_null = unsafe {
        zed_rt_par_bool_run(
            std::ptr::null_mut(),
            0,
            std::ptr::null(),
            0,
            std::ptr::null(),
            0,
        )
    };
    assert_eq!(r_null, Word::atom(builtin_atom::TYPE_MISMATCH));
    // SAFETY: invalid op code 9 is rejected fail-closed.
    let r_bad =
        unsafe { zed_rt_par_bool_run(&raw mut ctx, 9, std::ptr::null(), 0, std::ptr::null(), 0) };
    assert_eq!(r_bad, Word::atom(builtin_atom::TYPE_MISMATCH));
    // SAFETY: 0 lanes permits null pointers.
    let r_e0 =
        unsafe { zed_rt_par_bool_run(&raw mut ctx, 0, std::ptr::null(), 0, std::ptr::null(), 0) };
    assert_eq!(r_e0, Word::bool(true));
    // SAFETY: 0 lanes permits null pointers.
    let r_e1 =
        unsafe { zed_rt_par_bool_run(&raw mut ctx, 1, std::ptr::null(), 0, std::ptr::null(), 0) };
    assert_eq!(r_e1, Word::bool(false));
    // SAFETY: `one_lane` has length 1 and 0 captures.
    let r_one =
        unsafe { zed_rt_par_bool_run(&raw mut ctx, 0, one_lane.as_ptr(), 1, std::ptr::null(), 0) };
    assert_eq!(r_one, Word::bool(true));

    // 3. Multi-worker real temporal cancellation of spinning heap-allocating lane!
    let lanes_cancel: [ParBoolLaneFn; 2] = [lane_spin_alloc_until_cancelled, lane_ret_false];
    let t0 = Instant::now();
    // SAFETY: `lanes_cancel` has 2 valid C-ABI lane thunks and 0 captures.
    let res = unsafe {
        zed_rt_par_bool_run(
            &raw mut ctx,
            0,
            lanes_cancel.as_ptr(),
            lanes_cancel.len(),
            std::ptr::null(),
            0,
        )
    };
    assert_eq!(res, Word::bool(false));
    assert!(t0.elapsed() < Duration::from_secs(2));
    assert_eq!(ctx.heap.live_objects(), 0);

    // 3b. Nested multi-worker parent->child cancellation (`lane_nested_spin` &&& `lane_ret_false`).
    let lanes_nested: [ParBoolLaneFn; 2] = [lane_nested_spin, lane_ret_false];
    let t_nest = Instant::now();
    // SAFETY: `lanes_nested` has 2 valid C-ABI lane thunks and 0 captures.
    let res_nest = unsafe {
        zed_rt_par_bool_run(
            &raw mut ctx,
            0,
            lanes_nested.as_ptr(),
            lanes_nested.len(),
            std::ptr::null(),
            0,
        )
    };
    assert_eq!(res_nest, Word::bool(false));
    assert!(t_nest.elapsed() < Duration::from_secs(2));
    assert_eq!(ctx.heap.live_objects(), 0);

    // 4. Multi-worker lane returning rich heap `AtomPayload` containing EVERY container type!
    let lanes_rich: [ParBoolLaneFn; 2] = [lane_build_rich_atom_payload, lane_ret_true];
    // SAFETY: `lanes_rich` has 2 valid C-ABI lane thunks and 0 captures.
    let rich = unsafe {
        zed_rt_par_bool_run(
            &raw mut ctx,
            0,
            lanes_rich.as_ptr(),
            lanes_rich.len(),
            std::ptr::null(),
            0,
        )
    };
    assert!(rich.is_heap_ptr());
    // SAFETY: `rich` is a live `AtomPayload` heap word on `ctx.heap` holding all 16 cloned values.
    unsafe {
        let (rich_atom, tup) = ctx.heap.atom_payload_parts(rich).expect("parts");
        assert_eq!(rich_atom, 555);
        let elems = ctx.heap.tuple_items(tup).expect("tup").to_vec();
        assert_eq!(elems.len(), 16);
        assert_eq!(
            ctx.heap.rope_to_string(elems[0]).expect("rope"),
            format!("{}{}", "a".repeat(800), "b".repeat(800))
        );
        assert_eq!(ctx.heap.bytes_as_slice(elems[1]).expect("bytes"), b"raw");
        assert_eq!(ctx.heap.bytes_as_slice(elems[2]).expect("empty_bytes"), b"");
        assert_eq!(
            ctx.heap.bigint_parts(elems[3]).expect("big"),
            (1, &[0x1234_5678, 0x9abc_def0][..])
        );
        assert_eq!(
            ctx.heap.bigint_parts(elems[4]).expect("neg"),
            (-1, &[99][..])
        );
        assert_eq!(ctx.heap.bigint_parts(elems[5]).expect("zero"), (0, &[][..]));
        assert_eq!(ctx.heap.range_len(elems[6]).expect("rng"), Some(9));
        assert_eq!(ctx.heap.range_len(elems[7]).expect("open"), None);
        assert_eq!(ctx.heap.array_items(elems[8]).expect("arr").len(), 3);
        assert_eq!(ctx.heap.record_fields(elems[9]).expect("rec").len(), 2);
        assert_eq!(ctx.heap.pvec_len(elems[10]).expect("pvec_empty"), 0);
        assert_eq!(ctx.heap.pvec_len(elems[11]).expect("pvec"), 80);
        assert_eq!(
            ctx.heap.pvec_get(elems[11], 79).expect("pvec79"),
            Word::int(79)
        );
        assert_eq!(ctx.heap.pvec_len(elems[12]).expect("chunk"), 74);
        assert_eq!(
            ctx.heap.pvec_get(elems[12], 73).expect("chunk73"),
            Word::int(74)
        );
        assert_eq!(ctx.heap.pmap_len(elems[13]).expect("pmap"), 2);
        assert_eq!(
            ctx.heap.pmap_get(elems[13], Word::int(3)).expect("pmap3"),
            Some(Word::int(4))
        );
        assert_eq!(ctx.heap.pset_len(elems[14]).expect("pset"), 2);
        assert!(
            ctx.heap
                .pset_contains(elems[14], Word::int(7))
                .expect("pset7")
        );
        assert_eq!(ctx.heap.pam_seq_len(elems[15]).expect("seq"), 2);
        assert_eq!(
            ctx.heap.pam_seq_get(elems[15], 1).expect("seq1"),
            Word::int(9)
        );
        ctx.heap.dec_rc(rich).expect("drop rich");
    }
    assert_eq!(ctx.heap.live_objects(), 0);

    // 4b. Multi-worker lane returning a bare scalar failure atom exercises scalar snapshot/materialize.
    let lanes_bare: [ParBoolLaneFn; 2] = [lane_ret_bare_atom, lane_ret_true];
    // SAFETY: `lanes_bare` has 2 valid C-ABI lane thunks and 0 captures.
    let bare = unsafe {
        zed_rt_par_bool_run(
            &raw mut ctx,
            0,
            lanes_bare.as_ptr(),
            lanes_bare.len(),
            std::ptr::null(),
            0,
        )
    };
    assert_eq!(bare, Word::atom(777));

    // 5. `zed_rt_par_bool_combine_full_scan` (error paths + multi-atom cleanup).
    // SAFETY: null context is handled fail-closed.
    let fs_null =
        unsafe { zed_rt_par_bool_combine_full_scan(std::ptr::null_mut(), 0, std::ptr::null(), 0) };
    assert_eq!(fs_null, Word::atom(builtin_atom::TYPE_MISMATCH));
    // SAFETY: invalid op code 7 is rejected fail-closed.
    let fs_bad = unsafe { zed_rt_par_bool_combine_full_scan(&raw mut ctx, 7, std::ptr::null(), 0) };
    assert_eq!(fs_bad, Word::atom(builtin_atom::TYPE_MISMATCH));
    let bs = [Word::bool(true), Word::bool(false), Word::bool(true)];
    // SAFETY: `bs` points to 3 valid `Word` values.
    let fs_and =
        unsafe { zed_rt_par_bool_combine_full_scan(&raw mut ctx, 0, bs.as_ptr(), bs.len()) };
    assert_eq!(fs_and, Word::bool(false));
    // SAFETY: `bs` points to 3 valid `Word` values.
    let fs_or =
        unsafe { zed_rt_par_bool_combine_full_scan(&raw mut ctx, 1, bs.as_ptr(), bs.len()) };
    assert_eq!(fs_or, Word::bool(true));
    let p1 = ctx.heap.alloc_rope_str("err-1").expect("p1");
    // SAFETY: `p1` is a live heap word on `ctx.heap`.
    let a1 = unsafe { ctx.heap.alloc_atom_payload(101, p1).expect("a1") };
    let p2 = ctx.heap.alloc_rope_str("err-2").expect("p2");
    // SAFETY: `p2` is a live heap word on `ctx.heap`.
    let a2 = unsafe { ctx.heap.alloc_atom_payload(202, p2).expect("a2") };
    // SAFETY: `p1` and `p2` are retained by `a1` and `a2`; drop our local references.
    unsafe {
        ctx.heap.dec_rc(p1).expect("dp1");
        ctx.heap.dec_rc(p2).expect("dp2");
    }
    let words = [Word::bool(true), a1, a2];
    // SAFETY: `words` transfers ownership of `a1` and `a2` to `zed_rt_par_bool_combine_full_scan`.
    let combined =
        unsafe { zed_rt_par_bool_combine_full_scan(&raw mut ctx, 0, words.as_ptr(), words.len()) };
    // SAFETY: `combined` is a live `AtomPayload` heap word on `ctx.heap`.
    let comb_atom = unsafe { ctx.heap.atom_payload_parts(combined).expect("parts").0 };
    assert_eq!(comb_atom, 101);
    // SAFETY: `combined` is the single surviving owned winner handle.
    unsafe { ctx.heap.dec_rc(combined).expect("drop winner") };
    assert_eq!(ctx.heap.live_objects(), 0);
}

#[test]
fn speculative_injector_reclaim_while_worker_occupied() {
    // Reclaim a `TaskPriority::Speculative` job from `speculative_injector` while the lone
    // background worker is occupied on a mandatory job (`try_reclaim_injector` speculative path).
    let sched2 = HeartbeatScheduler::new(HeartbeatConfig::deterministic(2, 1)).expect("2w");
    let hold_start = Arc::new(Barrier::new(2));
    let hold_release = Arc::new(Barrier::new(2));
    let hs = Arc::clone(&hold_start);
    let hr = Arc::clone(&hold_release);
    let out = sched2.scope(|ctx| {
        ctx.join_with_priority(
            TaskPriority::Mandatory,
            |inner| {
                hold_start.wait();
                let spec_res =
                    inner.join_with_priority(TaskPriority::Speculative, |_| 100usize, |_| 200usize);
                hold_release.wait();
                spec_res
            },
            move |_| {
                hs.wait();
                hr.wait();
                1usize
            },
        )
    });
    assert_eq!(out, ((100, 200), 1));
    sched2.shutdown();
}

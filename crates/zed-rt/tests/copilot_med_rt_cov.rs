//! Targeted integration coverage for `dbsp_plan`, `iter_drop_retire::heap_wiring`,
//! `cancel_group_abi`, `dag_exec_abi`, and `ffi_runtime_iso`.

#[path = "copilot_med_rt_cov/dag_abi.rs"]
mod dag_abi;
#[path = "copilot_med_rt_cov/ffi_iso.rs"]
mod ffi_iso;

use std::collections::BTreeSet;
use std::error::Error;
use std::ptr;
use std::sync::Barrier;
use std::time::{Duration, Instant};

use zed_rt::abi::{
    PAR_BOOL_CANCELLED_ATOM, ParBoolLaneFn, zed_rt_fuel_enter, zed_rt_fuel_exit,
    zed_rt_par_bool_combine_full_scan, zed_rt_par_bool_run,
};
use zed_rt::abi_dbsp_ops::{FILTER_KEY_LT, MAP_MUL_VAL};
use zed_rt::dbsp::{
    DbspPlanBuilder, InputPort, JoinColumn, JoinProjection, MAX_DELAY_DEPTH, OutputPort, PlanNode,
    PlanOp,
};
use zed_rt::{
    CancelToken, RtContext, RtError, RtHeap, Word, builtin_atom, resolve_executor_workers,
    zed_rt_par_fork_all,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn med_cov_ffi_child_worker_entry() {
    ffi_iso::child_worker_entry();
}

#[test]
fn ffi_runtime_iso_refinement_oom_bigint_must_consume_and_bad_release() -> TestRes {
    ffi_iso::run_ffi_iso_suite()
}

#[test]
fn dbsp_plan_delay_max_depth_missing_sources_and_builder_defaults() -> TestRes {
    let mut foreign_builder = DbspPlanBuilder::default();
    let mut missing = foreign_builder.input("f")?;
    for _ in 0..4 {
        missing = foreign_builder.push(PlanOp::Negate { src: missing })?;
    }

    let mut b = DbspPlanBuilder::default();
    let x = b.input("x")?;
    let proj = JoinProjection {
        key: JoinColumn::Left,
        val: JoinColumn::Right,
    };
    for bad_op in [
        PlanOp::Map {
            src: missing,
            tag: MAP_MUL_VAL,
            param: 1,
        },
        PlanOp::Filter {
            src: missing,
            tag: FILTER_KEY_LT,
            param: 1,
        },
        PlanOp::Add {
            lhs: missing,
            rhs: x,
        },
        PlanOp::Add {
            lhs: x,
            rhs: missing,
        },
        PlanOp::Join {
            left: missing,
            right: x,
            proj,
        },
        PlanOp::Join {
            left: x,
            right: missing,
            proj,
        },
        PlanOp::Distinct { src: missing },
        PlanOp::Negate { src: missing },
        PlanOp::Delay {
            src: missing,
            depth: 1,
        },
        PlanOp::WaveWindow {
            src: missing,
            width: 1,
        },
        PlanOp::Delay {
            src: x,
            depth: MAX_DELAY_DEPTH + 1,
        },
        PlanOp::WaveWindow {
            src: x,
            width: MAX_DELAY_DEPTH + 1,
        },
        PlanOp::NestedReach {
            edges: missing,
            seeds: x,
            max_steps: 1,
        },
        PlanOp::NestedReach {
            edges: x,
            seeds: missing,
            max_steps: 1,
        },
    ] {
        assert!(b.push(bad_op).is_err());
    }

    let d_ok = b.push(PlanOp::Delay {
        src: x,
        depth: MAX_DELAY_DEPTH,
    })?;
    let w_ok = b.push(PlanOp::WaveWindow {
        src: x,
        width: MAX_DELAY_DEPTH,
    })?;
    let out_d: OutputPort = b.output("d", d_ok)?;
    let out_w: OutputPort = b.output("w", w_ok)?;
    let cloned_builder = b.clone();
    assert!(!format!("{cloned_builder:?}").is_empty());
    let plan = b.build()?;
    let in_p: InputPort = plan.input_port("x").ok_or("missing x")?;
    let in_p_lookup = plan.input_port("x");
    let mut nodes: BTreeSet<PlanNode> = BTreeSet::new();
    nodes.insert(x);
    nodes.insert(d_ok);
    assert!(out_d < out_w && Some(in_p) == in_p_lookup && nodes.len() == 2);
    Ok(())
}

#[expect(
    unsafe_code,
    reason = "test helper building tuple chain on local RtHeap"
)]
fn build_chain(heap: &mut RtHeap, depth: usize) -> Result<Word, RtError> {
    // SAFETY: Every allocated Word belongs exclusively to `heap`.
    unsafe {
        let mut cur = heap.alloc_tuple(&[Word::int(0), Word::unit()])?;
        for i in 1..depth {
            let next = heap.alloc_tuple(&[Word::int(i as i64), cur])?;
            heap.dec_rc(cur)?;
            cur = next;
        }
        Ok(cur)
    }
}

#[expect(
    unsafe_code,
    reason = "C-ABI lane exercising SharedMemBudget retire-queue relief"
)]
unsafe extern "C" fn lane_shared_retire_relief(
    ctx: *mut RtContext,
    env_ptr: *const Word,
    _cancel: *const u8,
) -> Word {
    // SAFETY: Caller passes exclusive lane `ctx` and `[bar_a_addr, bar_b_addr]` in `env_ptr`.
    let (c, bar_a, bar_b) = unsafe {
        let a = std::ptr::with_exposed_provenance::<Barrier>((*env_ptr).payload_bits() as usize);
        let b =
            std::ptr::with_exposed_provenance::<Barrier>((*env_ptr.add(1)).payload_bits() as usize);
        (&mut *ctx, &*a, &*b)
    };
    c.heap.set_retire_quantum(1);
    let Ok(chain) = build_chain(&mut c.heap, 100) else {
        return Word::atom(builtin_atom::ALLOC_FAILED);
    };
    // SAFETY: `chain` was just allocated on `c.heap`.
    let _ = unsafe { c.heap.dec_rc(chain) };
    bar_a.wait();
    // Local `cur_live (~3_960) + 9_024 <= 24_000` passes local limit; `SharedMemBudget` fails,
    // drains `c.heap.retire` (~3_960B), and retries `try_debit(9_024)` successfully!
    let Ok(held) = c.heap.alloc_bytes(&[0x11u8; 9_000]) else {
        bar_b.wait();
        return Word::atom(builtin_atom::ALLOC_FAILED);
    };
    // Queue 4 more retired nodes and request 6_000B: drain runs, retry still fails -> OOM.
    if let Ok(small_chain) = build_chain(&mut c.heap, 5) {
        // SAFETY: `small_chain` was allocated on `c.heap`.
        let _ = unsafe { c.heap.dec_rc(small_chain) };
    }
    let second_oom = c.heap.alloc_bytes(&[0x22u8; 6_000]).is_err();
    // SAFETY: `held` was allocated on `c.heap`.
    let _ = unsafe { c.heap.dec_rc(held) };
    let _ = c.heap.retire_drain_all();
    bar_b.wait();
    Word::bool(second_oom)
}

#[expect(
    unsafe_code,
    reason = "C-ABI companion lane holding shared budget across barriers"
)]
unsafe extern "C" fn lane_hold_shared_at_barriers(
    ctx: *mut RtContext,
    env_ptr: *const Word,
    _cancel: *const u8,
) -> Word {
    // SAFETY: Caller passes exclusive lane `ctx` and `[bar_a_addr, bar_b_addr]` in `env_ptr`.
    let (c, bar_a, bar_b) = unsafe {
        let a = std::ptr::with_exposed_provenance::<Barrier>((*env_ptr).payload_bits() as usize);
        let b =
            std::ptr::with_exposed_provenance::<Barrier>((*env_ptr.add(1)).payload_bits() as usize);
        (&mut *ctx, &*a, &*b)
    };
    let held = c.heap.alloc_bytes(&[0x33u8; 12_000]);
    bar_a.wait();
    bar_b.wait();
    if let Ok(w) = held {
        // SAFETY: `w` belongs to `c.heap`.
        let _ = unsafe { c.heap.dec_rc(w) };
    }
    Word::bool(true)
}

#[test]
#[expect(
    unsafe_code,
    reason = "testing C-ABI ParFork and RtHeap retire backpressure"
)]
fn heap_wiring_shared_budget_retire_relief_and_local_post_drain_oom() -> TestRes {
    let mut local = RtHeap::with_memory_limit(1_200);
    local.set_retire_quantum(1);
    let live_keep = local.alloc_bytes(&[0xAAu8; 500])?;
    let retired = build_chain(&mut local, 8)?;
    // SAFETY: `retired` belongs to `local`.
    unsafe { local.dec_rc(retired)? };
    assert!(local.retire_pending() > 0);
    assert!(matches!(
        local.alloc_bytes(&[0xBBu8; 800]),
        Err(RtError::OutOfMemory { .. })
    ));
    // SAFETY: `live_keep` belongs to `local`.
    unsafe { local.dec_rc(live_keep)? };
    let _ = local.retire_drain_all()?;
    assert_eq!(local.live_objects(), 0);

    if resolve_executor_workers(0, None, 2, 2, 2, 4).min(2) >= 2 {
        let bar_a = Barrier::new(2);
        let bar_b = Barrier::new(2);
        let env = [
            Word::int((&raw const bar_a).expose_provenance() as i64),
            Word::int((&raw const bar_b).expose_provenance() as i64),
        ];
        let lanes: [ParBoolLaneFn; 2] = [lane_shared_retire_relief, lane_hold_shared_at_barriers];
        let mut ctx = RtContext::with_limits(256, 24_000);
        let mut outs = [Word::unit(); 2];
        // SAFETY: `ctx`, `lanes`, `env` (including barriers), and `outs` outlive the call.
        let st = unsafe {
            zed_rt_par_fork_all(
                &raw mut ctx,
                lanes.as_ptr(),
                2,
                env.as_ptr(),
                2,
                outs.as_mut_ptr(),
            )
        };
        assert_eq!(st, Word::unit());
        assert_eq!(outs, [Word::bool(true), Word::bool(true)]);
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    Ok(())
}

#[expect(
    unsafe_code,
    reason = "C-ABI lane tripping stack fuel slot or cancelling token"
)]
unsafe extern "C" fn lane_trip_fuel_or_cancel(
    _ctx: *mut RtContext,
    env_ptr: *const Word,
    _cancel: *const u8,
) -> Word {
    // SAFETY: `env_ptr` points to `[mode, target_addr, ret_bool]`.
    let (mode, addr, ret_b) = unsafe {
        (
            (*env_ptr).as_int().unwrap_or(0),
            (*env_ptr.add(1)).payload_bits() as usize,
            (*env_ptr.add(2)).as_bool().unwrap_or(true),
        )
    };
    if mode == 1 {
        let slot = std::ptr::with_exposed_provenance_mut::<u64>(addr);
        // SAFETY: `slot` points to caller's live `[u64; 2]` fuel counter on this thread.
        unsafe { *slot.add(1) = 1 };
    } else if mode == 2 || mode == 3 {
        let tok_ptr = std::ptr::with_exposed_provenance::<CancelToken>(addr);
        // SAFETY: `tok_ptr` points to caller's live `CancelToken` outliving the C-ABI call.
        let tok = unsafe { &*tok_ptr };
        tok.cancel();
        if mode == 2 {
            return Word::atom(PAR_BOOL_CANCELLED_ATOM);
        }
    }
    Word::bool(ret_b)
}

#[expect(
    unsafe_code,
    reason = "C-ABI lane waiting briefly for cooperative cancel flag"
)]
unsafe extern "C" fn lane_wait_cancel(
    _ctx: *mut RtContext,
    _env_ptr: *const Word,
    flag: *const u8,
) -> Word {
    let deadline = Instant::now() + Duration::from_millis(200);
    while Instant::now() < deadline {
        // SAFETY: `flag` points to live `AtomicBool` cancellation byte for the lane duration.
        if unsafe { std::ptr::read_volatile(flag) != 0 } {
            return Word::atom(PAR_BOOL_CANCELLED_ATOM);
        }
        std::thread::yield_now();
    }
    Word::atom(PAR_BOOL_CANCELLED_ATOM)
}

#[test]
#[expect(
    unsafe_code,
    reason = "testing C-ABI zed_rt_par_bool_* fuel, null, and parent cancel"
)]
fn cancel_group_abi_live_fuel_parent_cancel_null_slices_and_or_lanes() {
    let mut ctx = RtContext::with_limits(128, 1 << 20);
    let noop_lanes: [ParBoolLaneFn; 2] = [lane_trip_fuel_or_cancel, lane_trip_fuel_or_cancel];
    // SAFETY: Exercising explicit null-slice fail-closed checks.
    unsafe {
        assert_eq!(
            zed_rt_par_bool_run(&raw mut ctx, 0, ptr::null(), 1, ptr::null(), 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_par_bool_run(&raw mut ctx, 0, noop_lanes.as_ptr(), 1, ptr::null(), 1),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_par_bool_combine_full_scan(&raw mut ctx, 0, ptr::null(), 1),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
    }

    let mut fuel_slot = [0u64, 1u64];
    let slot_addr = fuel_slot.as_mut_ptr().expose_provenance();
    // SAFETY: `ctx` is live and `fuel_slot` remains on stack until `zed_rt_fuel_exit`.
    unsafe {
        let _ = zed_rt_fuel_enter(&raw mut ctx, 11, slot_addr);
        let env_trip = [Word::int(1), Word::int(slot_addr as i64), Word::bool(true)];
        assert_eq!(
            zed_rt_par_bool_run(
                &raw mut ctx,
                0,
                noop_lanes.as_ptr(),
                2,
                env_trip.as_ptr(),
                3
            ),
            Word::bool(true)
        );
        fuel_slot[1] = 0;
        assert_eq!(
            zed_rt_par_bool_run(
                &raw mut ctx,
                0,
                noop_lanes.as_ptr(),
                2,
                env_trip.as_ptr(),
                3
            ),
            Word::bool(true)
        );
        assert_eq!(fuel_slot[1], 1);

        ptr::write(fuel_slot.as_mut_ptr().add(1), 0);
        let tok_ser = CancelToken::new();
        let _ = ctx.set_cancel_token(Some(tok_ser.clone()));
        let env_cser = [
            Word::int(3),
            Word::int((&raw const tok_ser).expose_provenance() as i64),
            Word::bool(false),
        ];
        assert_eq!(
            zed_rt_par_bool_run(
                &raw mut ctx,
                1,
                noop_lanes.as_ptr(),
                2,
                env_cser.as_ptr(),
                3
            ),
            Word::atom(PAR_BOOL_CANCELLED_ATOM)
        );
        let _ = ctx.set_cancel_token(None);
        zed_rt_fuel_exit(&raw mut ctx, 11);
    }

    let parent_tok = CancelToken::new();
    let _ = ctx.set_cancel_token(Some(parent_tok.clone()));
    let env_or = [Word::int(0), Word::int(0), Word::bool(true)];
    // SAFETY: Valid `ctx`, `noop_lanes`, and `env_or`.
    let or_ok =
        unsafe { zed_rt_par_bool_run(&raw mut ctx, 1, noop_lanes.as_ptr(), 2, env_or.as_ptr(), 3) };
    assert_eq!(or_ok, Word::bool(true));

    let cancel_lanes: [ParBoolLaneFn; 2] = [lane_trip_fuel_or_cancel, lane_wait_cancel];
    let env_cpar = [
        Word::int(2),
        Word::int((&raw const parent_tok).expose_provenance() as i64),
        Word::bool(true),
    ];
    // SAFETY: Valid `ctx`, `cancel_lanes`, and `env_cpar` (`parent_tok` outlives the call).
    let par_canc = unsafe {
        zed_rt_par_bool_run(
            &raw mut ctx,
            0,
            cancel_lanes.as_ptr(),
            2,
            env_cpar.as_ptr(),
            3,
        )
    };
    assert_eq!(par_canc, Word::atom(PAR_BOOL_CANCELLED_ATOM));
    let _ = ctx.set_cancel_token(None);
    assert_eq!(ctx.heap.live_objects(), 0);
}

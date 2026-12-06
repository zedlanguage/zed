//! Unit, multi-worker concurrency, speculative cancellation, DAG-postorder
//! reclamation, and C-ABI zero-leak (`live_objects() == 0`) tests for
//! `zed-rt::dag_exec` (`R7-02b/par-fork-plan`).

use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Barrier, Mutex};
use std::time::Duration;

use zed_rt::abi::{
    DagChunkFn, PAR_BOOL_CANCELLED_ATOM, ParBoolLaneFn, RtDagScheduleDesc, zed_rt_dag_schedule_run,
    zed_rt_par_fork_all, zed_rt_par_fork_spec_select,
};
use zed_rt::dag_exec::{
    DagChunkOutcome, DagExecError, DagExecFailure, DagExecPlan, DagExecScratch, ParForkOutcome,
    SpecBranchResult, SpecPolicyRuntime, SpecPortTx, eval_par_fork_all, eval_par_fork_all_serial,
    eval_par_fork_cancel, eval_speculative_select, eval_speculative_select_serial,
    execute_dag_parallel, execute_dag_serial, execute_dag_serial_with_scratch,
};
use zed_rt::{
    CancelToken, HeartbeatConfig, HeartbeatScheduler, ParBoolLaneResult, ParBoolOutcome, RtContext,
    RtParBoolOp, Word, builtin_atom,
};

#[test]
fn spec_policy_runtime_and_port_tx_unit_behavior() {
    let mut pol = SpecPolicyRuntime::default();
    assert!(pol.allows_speculation(1));
    assert!(!pol.allows_speculation(0));
    pol.no_speculate = true;
    assert!(!pol.allows_speculation(4));
    pol.no_speculate = false;
    pol.spec_arm_mask = 0;
    assert!(!pol.allows_speculation(4));
    pol.spec_arm_mask = 0b11;
    pol.spec_mem_headroom_pct = 0;
    assert!(!pol.allows_speculation(4));
    pol.spec_mem_headroom_pct = 51;
    assert!(!pol.allows_speculation(4));
    pol.spec_mem_headroom_pct = 25;
    pol.remaining_mem_bytes = Some(1000);
    pol.spec_alloc_estimate_bytes = 250;
    assert!(pol.allows_speculation(2));
    pol.spec_alloc_estimate_bytes = 251;
    assert!(!pol.allows_speculation(2));

    let mut tx = SpecPortTx::new();
    assert!(tx.is_empty());
    tx.record(10u32);
    tx.record(20u32);
    assert_eq!(tx.len(), 2);
    let mut sink = Vec::new();
    tx.clone().commit(&mut sink);
    assert_eq!(sink, vec![10, 20]);
    tx.rollback();
    assert!(tx.is_empty());
}

#[test]
fn par_fork_all_and_cancel_1thread_vs_4thread_bit_exact() {
    let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 1)).expect("4w pool");

    // 1. Empty All.
    let empty: ParForkOutcome<u64, u32> =
        eval_par_fork_all(0, &sched, None, |_, _, _| SpecBranchResult::Ok(0));
    assert_eq!(empty, ParForkOutcome::Values(Vec::new()));

    // 2. 1-thread == 4-thread bit-exact All across 8 branches.
    let serial_ok =
        eval_par_fork_all_serial::<u64, u32, _>(8, |i| SpecBranchResult::Ok((i as u64) * 7 + 3));
    let par_ok = eval_par_fork_all::<u64, u32, _>(8, &sched, None, |i, _, _| {
        SpecBranchResult::Ok((i as u64) * 7 + 3)
    });
    assert_eq!(serial_ok, par_ok);

    // 3. Lowest-index failure determinism and sibling cancellation.
    let par_err = eval_par_fork_all::<u64, u32, _>(4, &sched, None, |i, _, _| match i {
        1 => SpecBranchResult::Err(101),
        3 => SpecBranchResult::Err(303),
        _ => SpecBranchResult::Ok(i as u64),
    });
    assert_eq!(par_err, ParForkOutcome::Failure(101));

    // 4. Pre-cancelled parent token returns Cancelled.
    let parent = CancelToken::new();
    parent.cancel();
    let par_can = eval_par_fork_all::<u64, u32, _>(4, &sched, Some(&parent), |i, _, _| {
        SpecBranchResult::Ok(i as u64)
    });
    assert_eq!(par_can, ParForkOutcome::Cancelled);

    // 5. CancelOnFalse / CancelOnTrue delegation (serial == parallel).
    let c_ser = eval_par_fork_cancel::<u32, _>(RtParBoolOp::And, 4, None, |i, _| {
        ParBoolLaneResult::Bool(i != 2)
    });
    let c_par = eval_par_fork_cancel::<u32, _>(RtParBoolOp::And, 4, Some(&sched), |i, _| {
        ParBoolLaneResult::Bool(i != 2)
    });
    assert_eq!(c_ser, ParBoolOutcome::Bool(false));
    assert_eq!(c_par, ParBoolOutcome::Bool(false));

    sched.shutdown();
}

#[test]
fn speculative_select_suppresses_nontaken_failures_rolls_back_ports_and_honors_flags() {
    let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 1)).expect("4w pool");
    let pol = SpecPolicyRuntime {
        no_speculate: false,
        spec_mem_headroom_pct: 25,
        spec_arm_mask: 0b11,
        remaining_mem_bytes: Some(1_000_000),
        spec_alloc_estimate_bytes: 1_000,
    };

    // 1. Speculative run: condition waits briefly, chooses arm 0; arm 1 FAILS & buffers a port write.
    // Arm 1's failure MUST be suppressed and its SpecPortTx rolled back; ONLY arm 0 commits!
    let mut par_sink = Vec::new();
    let (par_out, stats) = eval_speculative_select(
        2,
        pol,
        &sched,
        None,
        |_tok| {
            std::thread::sleep(Duration::from_millis(5));
            SpecBranchResult::Ok(0usize)
        },
        |arm, _tok, tx| {
            if arm == 0 {
                tx.record("arm0-win");
                SpecBranchResult::Ok(42i64)
            } else {
                tx.record("arm1-ghost-must-not-commit");
                SpecBranchResult::Err("non_taken_div_zero")
            }
        },
        &mut par_sink,
    );
    let mut ser_sink = Vec::new();
    let ser_out = eval_speculative_select_serial(
        2,
        |_tok| SpecBranchResult::Ok(0usize),
        |arm, _tok, tx| {
            if arm == 0 {
                tx.record("arm0-win");
                SpecBranchResult::Ok(42i64)
            } else {
                tx.record("arm1-ghost-must-not-commit");
                SpecBranchResult::Err("non_taken_div_zero")
            }
        },
        &mut ser_sink,
    );
    assert_eq!(
        par_out,
        ParForkOutcome::Selected {
            arm_idx: 0,
            value: 42
        }
    );
    assert_eq!(par_out, ser_out);
    assert_eq!(par_sink, vec!["arm0-win"]);
    assert_eq!(par_sink, ser_sink);
    assert!(stats.speculated);
    assert!(stats.promoted_winner);
    assert_eq!(stats.suppressed_failures, 1);
    assert_eq!(stats.rolled_back_txs, 1);

    // 2. `--no-speculate` forces non-speculative serial path with identical result.
    let mut pol_off = pol;
    pol_off.no_speculate = true;
    let mut off_sink = Vec::new();
    let (off_out, off_stats) = eval_speculative_select::<i64, u32, usize, _, _>(
        2,
        pol_off,
        &sched,
        None,
        |_| SpecBranchResult::Ok(0),
        |arm, _, tx| {
            tx.record(arm);
            SpecBranchResult::Ok(99)
        },
        &mut off_sink,
    );
    assert_eq!(
        off_out,
        ParForkOutcome::Selected {
            arm_idx: 0,
            value: 99
        }
    );
    assert!(!off_stats.speculated);
    assert_eq!(off_sink, vec![0]);

    // 3. Asymmetric spec_arm_mask = 0b01 when condition picks unmasked arm 1 -> executes arm 1 cleanly.
    let mut pol_asym = pol;
    pol_asym.spec_arm_mask = 0b01;
    let mut asym_sink = Vec::new();
    let (asym_out, _asym_stats) = eval_speculative_select::<i64, u32, usize, _, _>(
        2,
        pol_asym,
        &sched,
        None,
        |_| SpecBranchResult::Ok(1),
        |arm, _, tx| {
            tx.record(arm);
            SpecBranchResult::Ok(arm as i64 * 100)
        },
        &mut asym_sink,
    );
    assert_eq!(
        asym_out,
        ParForkOutcome::Selected {
            arm_idx: 1,
            value: 100
        }
    );
    assert_eq!(asym_sink, vec![1]);

    // 4. Condition failure cancels arms and commits zero port writes.
    let mut err_sink = Vec::new();
    let (err_out, _) = eval_speculative_select(
        2,
        pol,
        &sched,
        None,
        |_| SpecBranchResult::Err("cond_boom"),
        |arm, _, tx| {
            tx.record(arm);
            SpecBranchResult::Ok(1)
        },
        &mut err_sink,
    );
    assert_eq!(err_out, ParForkOutcome::Failure("cond_boom"));
    assert!(err_sink.is_empty());

    sched.shutdown();
}

#[test]
fn dag_exec_plan_postorder_reclamation_and_parallel_parity() {
    // Error paths & Display coverage.
    assert_eq!(
        DagExecPlan::new(0, vec![], &[], vec![]).unwrap_err(),
        DagExecError::EmptySchedule
    );
    assert_eq!(
        DagExecPlan::new(2, vec![1], &[], vec![]).unwrap_err(),
        DagExecError::LengthMismatch
    );
    assert_eq!(
        DagExecPlan::new(2, vec![2, 1], &[], vec![5]).unwrap_err(),
        DagExecError::InvalidOutput
    );
    assert_eq!(
        DagExecPlan::new(2, vec![2, 1], &[(0, 0)], vec![1]).unwrap_err(),
        DagExecError::InvalidEdge
    );
    assert_eq!(
        DagExecPlan::new(2, vec![2, 1], &[(0, 1), (1, 0)], vec![1]).unwrap_err(),
        DagExecError::CyclicSchedule
    );
    assert!(!DagExecError::SchedulerInitFailed.to_string().is_empty());

    // Diamond DAG: 0 -> {1, 2} -> 3; output_chunks = [3].
    let plan = DagExecPlan::new(
        4,
        vec![100, 60, 50, 20],
        &[(0, 1), (0, 2), (1, 3), (2, 3)],
        vec![3],
    )
    .expect("diamond plan");
    assert_eq!(plan.chunk_count(), 4);
    assert_eq!(plan.successors(0), &[1, 2]);
    assert_eq!(plan.predecessors(3), &[1, 2]);
    assert_eq!(plan.output_chunks(), &[3]);
    assert_eq!(plan.heft_rank(0), 100);

    // 1. Serial with reusable scratch + exact postorder reclamation check.
    let mut scratch = DagExecScratch::for_plan(&plan);
    let vals_ser = Mutex::new([0i64; 4]);
    let mut reclaimed_ser = Vec::new();
    execute_dag_serial_with_scratch(
        &plan,
        &mut scratch,
        |cid| {
            let mut g = vals_ser.lock().unwrap();
            g[cid] = match cid {
                0 => 10,
                1 => g[0] + 5,
                2 => g[0] * 3,
                3 => g[1] + g[2],
                _ => 0,
            };
            DagChunkOutcome::<u32>::Ok
        },
        |rc| reclaimed_ser.push(rc),
    )
    .expect("serial scratch");
    assert_eq!(vals_ser.lock().unwrap()[3], 45);
    // Intermediate chunks 0, 1, 2 MUST be reclaimed; output chunk 3 MUST NOT be reclaimed!
    reclaimed_ser.sort_unstable();
    assert_eq!(reclaimed_ser, vec![0, 1, 2]);

    // 2. Parallel 4-worker execution produces bit-exact value & exact reclamation set.
    let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 1)).expect("4w pool");
    let vals_par: Vec<AtomicUsize> = (0..4).map(|_| AtomicUsize::new(0)).collect();
    let reclaimed_par = Mutex::new(Vec::new());
    execute_dag_parallel(
        &plan,
        &sched,
        None,
        |cid, _tok| {
            let v = match cid {
                0 => 10,
                1 => vals_par[0].load(Ordering::Acquire) + 5,
                2 => vals_par[0].load(Ordering::Acquire) * 3,
                3 => vals_par[1].load(Ordering::Acquire) + vals_par[2].load(Ordering::Acquire),
                _ => 0,
            };
            vals_par[cid].store(v, Ordering::Release);
            DagChunkOutcome::<u32>::Ok
        },
        |rc| reclaimed_par.lock().unwrap().push(rc),
    )
    .expect("parallel dag");
    assert_eq!(vals_par[3].load(Ordering::Acquire), 45);
    let mut rp = reclaimed_par.into_inner().unwrap();
    rp.sort_unstable();
    assert_eq!(rp, vec![0, 1, 2]);

    // 3. Failure in chunk 1 aborts chunk 3 and returns deterministic error.
    let ser_err = execute_dag_serial(
        &plan,
        |cid| {
            if cid == 1 {
                DagChunkOutcome::Err(77u32)
            } else {
                DagChunkOutcome::Ok
            }
        },
        |_| {},
    );
    let par_err = execute_dag_parallel(
        &plan,
        &sched,
        None,
        |cid, _| {
            if cid == 1 {
                DagChunkOutcome::Err(77u32)
            } else {
                DagChunkOutcome::Ok
            }
        },
        |_| {},
    );
    assert_eq!(ser_err, Err(DagExecFailure::Chunk(77)));
    assert_eq!(par_err, Err(DagExecFailure::Chunk(77)));
    sched.shutdown();
}

#[expect(
    unsafe_code,
    reason = "C-ABI test lane allocating a heap tuple from env[0]"
)]
unsafe extern "C" fn abi_lane_make_tuple(
    ctx: *mut RtContext,
    env_ptr: *const Word,
    _cancel: *const u8,
) -> Word {
    // SAFETY: Valid test `ctx` and `env_ptr` pointing to at least 1 `Word`.
    let (c, x) = unsafe { (&mut *ctx, (*env_ptr).as_int().unwrap_or(0)) };
    let elems = [Word::int(x + 1), Word::int(x + 2)];
    // SAFETY: `elems` are valid immediate integer words on live `c.heap`.
    unsafe {
        c.heap
            .alloc_tuple(&elems)
            .unwrap_or(Word::atom(builtin_atom::ALLOC_FAILED))
    }
}

#[expect(unsafe_code, reason = "C-ABI test lane returning a failure atom")]
unsafe extern "C" fn abi_lane_fail(
    _ctx: *mut RtContext,
    _env_ptr: *const Word,
    _cancel: *const u8,
) -> Word {
    Word::atom(builtin_atom::DIV_BY_ZERO)
}

#[expect(unsafe_code, reason = "C-ABI test cond lane returning Bool(true)")]
unsafe extern "C" fn abi_cond_true(
    _ctx: *mut RtContext,
    _env_ptr: *const Word,
    _cancel: *const u8,
) -> Word {
    Word::bool(true)
}

#[expect(
    unsafe_code,
    reason = "C-ABI test DAG chunk writing a heap tuple output"
)]
unsafe extern "C" fn abi_dag_chunk_make(
    ctx: *mut RtContext,
    in_ptr: *const Word,
    _cancel: *const u8,
    out_ptr: *mut Word,
) -> Word {
    // SAFETY: Exclusive `ctx`, valid 1-word `in_ptr` and `out_ptr`.
    let (c, x) = unsafe { (&mut *ctx, (*in_ptr).as_int().unwrap_or(0)) };
    // SAFETY: Immediate integer words on live `c.heap`, writable `out_ptr[0]`.
    unsafe {
        let t = c
            .heap
            .alloc_tuple(&[Word::int(x), Word::int(x * 10)])
            .unwrap_or(Word::atom(builtin_atom::ALLOC_FAILED));
        *out_ptr = t;
    }
    Word::unit()
}

#[expect(unsafe_code, reason = "C-ABI test DAG chunk summing tuple fields")]
unsafe extern "C" fn abi_dag_chunk_sum(
    ctx: *mut RtContext,
    in_ptr: *const Word,
    _cancel: *const u8,
    out_ptr: *mut Word,
) -> Word {
    // SAFETY: Exclusive `ctx`, valid 1-word `in_ptr` holding a tuple and `out_ptr`.
    let (c, tup) = unsafe { (&*ctx, *in_ptr) };
    // SAFETY: `tup` is a live 2-element tuple on `c.heap`.
    let (a, b) = unsafe {
        (
            c.heap
                .tuple_get(tup, 0)
                .ok()
                .and_then(Word::as_int)
                .unwrap_or(0),
            c.heap
                .tuple_get(tup, 1)
                .ok()
                .and_then(Word::as_int)
                .unwrap_or(0),
        )
    };
    // SAFETY: Caller provides writable `out_ptr[0]`.
    unsafe { *out_ptr = Word::int(a + b) };
    Word::unit()
}

#[test]
#[expect(
    unsafe_code,
    reason = "Direct C-ABI tests for zed_rt_par_fork_* and zed_rt_dag_schedule_run"
)]
fn c_abi_par_fork_and_dag_schedule_zero_leaks_and_fail_closed() {
    let mut ctx = RtContext::default();
    let env = [Word::int(7)];

    // 1. zed_rt_par_fork_all success with heap tuples -> live_objects() == 0 after release.
    let lanes: [ParBoolLaneFn; 2] = [abi_lane_make_tuple, abi_lane_make_tuple];
    let mut outs = [Word::unit(); 2];
    // SAFETY: Valid `ctx`, `lanes`, `env`, and writable `outs` buffers of matching lengths.
    let st = unsafe {
        zed_rt_par_fork_all(
            &mut ctx,
            lanes.as_ptr(),
            lanes.len(),
            env.as_ptr(),
            env.len(),
            outs.as_mut_ptr(),
        )
    };
    assert_eq!(st, Word::unit());
    for w in outs {
        // SAFETY: `w` is a live owned heap tuple returned by `zed_rt_par_fork_all`.
        let (a, b) = unsafe {
            let a = ctx.heap.tuple_get(w, 0).unwrap();
            let b = ctx.heap.tuple_get(w, 1).unwrap();
            ctx.heap.dec_rc(w).unwrap();
            (a, b)
        };
        assert_eq!(a.as_int(), Some(8));
        assert_eq!(b.as_int(), Some(9));
    }
    assert_eq!(ctx.heap.live_objects(), 0);

    // 2. zed_rt_par_fork_all failure frees winning lane heap tuple cleanly -> live_objects() == 0!
    let fail_lanes: [ParBoolLaneFn; 2] = [abi_lane_make_tuple, abi_lane_fail];
    let mut fail_outs = [Word::unit(); 2];
    // SAFETY: Valid `ctx`, `fail_lanes`, `env`, and writable `fail_outs`.
    let st_err = unsafe {
        zed_rt_par_fork_all(
            &mut ctx,
            fail_lanes.as_ptr(),
            fail_lanes.len(),
            env.as_ptr(),
            env.len(),
            fail_outs.as_mut_ptr(),
        )
    };
    assert_eq!(st_err, Word::atom(builtin_atom::DIV_BY_ZERO));
    assert_eq!(ctx.heap.live_objects(), 0);

    // 3. zed_rt_par_fork_spec_select suppresses non-taken failing arm & returns heap tuple.
    let spec_lanes: [ParBoolLaneFn; 3] = [abi_cond_true, abi_lane_make_tuple, abi_lane_fail];
    // SAFETY: Valid `ctx`, 3-lane `spec_lanes`, and `env`.
    let spec_res = unsafe {
        zed_rt_par_fork_spec_select(
            &mut ctx,
            spec_lanes.as_ptr(),
            spec_lanes.len(),
            0b11,
            25,
            env.as_ptr(),
            env.len(),
        )
    };
    // SAFETY: `spec_res` is a live owned heap tuple returned by `zed_rt_par_fork_spec_select`.
    let s0 = unsafe {
        let s = ctx.heap.tuple_get(spec_res, 0).unwrap();
        ctx.heap.dec_rc(spec_res).unwrap();
        s
    };
    assert_eq!(s0.as_int(), Some(8));
    assert_eq!(ctx.heap.live_objects(), 0);

    // 4. zed_rt_dag_schedule_run with heap-allocated intermediate tuple -> reclaimed -> live_objects() == 0!
    let chunk_fns: [DagChunkFn; 2] = [abi_dag_chunk_make, abi_dag_chunk_sum];
    let ranks = [100u64, 50u64];
    let efrom = [0u32];
    let eto = [1u32];
    let in_offs = [0u32, 1, 2];
    let in_kind = [0u8, 1];
    let in_a = [0u32, 0];
    let in_b = [0u32, 0];
    let res_cnts = [1u32, 1];
    let out_ch = [1u32];
    let out_ri = [0u32];
    let desc = RtDagScheduleDesc {
        chunk_fns: chunk_fns.as_ptr(),
        chunk_count: 2,
        chunk_heft_ranks: ranks.as_ptr(),
        edge_from: efrom.as_ptr(),
        edge_to: eto.as_ptr(),
        edge_count: 1,
        input_offsets: in_offs.as_ptr(),
        input_src_kind: in_kind.as_ptr(),
        input_src_a: in_a.as_ptr(),
        input_src_b: in_b.as_ptr(),
        total_inputs: 2,
        chunk_result_counts: res_cnts.as_ptr(),
        out_src_chunk: out_ch.as_ptr(),
        out_src_ridx: out_ri.as_ptr(),
        out_count: 1,
    };
    let mut dag_out = [Word::unit(); 1];
    // SAFETY: All slices inside `desc`, `env`, and `dag_out` remain live for the duration of the call.
    let dag_st = unsafe {
        zed_rt_dag_schedule_run(
            &mut ctx,
            &desc,
            env.as_ptr(),
            env.len(),
            dag_out.as_mut_ptr(),
            1,
        )
    };
    assert_eq!(dag_st, Word::unit());
    assert_eq!(dag_out[0].as_int(), Some(77)); // 7 + 70
    assert_eq!(ctx.heap.live_objects(), 0);

    // 5. Fail-closed checks: null pointers and cancelled ctx.
    // SAFETY: Testing explicit null-descriptor fail-closed guard.
    let bad_null = unsafe {
        zed_rt_dag_schedule_run(
            &mut ctx,
            std::ptr::null(),
            env.as_ptr(),
            1,
            dag_out.as_mut_ptr(),
            1,
        )
    };
    assert_eq!(bad_null, Word::atom(builtin_atom::TYPE_MISMATCH));
    // SAFETY: Testing arity-mismatch fail-closed guard (`lanes.len() == 2 != 3`).
    let bad_spec = unsafe {
        zed_rt_par_fork_spec_select(&mut ctx, lanes.as_ptr(), 2, 0b11, 25, env.as_ptr(), 1)
    };
    assert_eq!(bad_spec, Word::atom(builtin_atom::TYPE_MISMATCH));
    let tok = CancelToken::new();
    tok.cancel();
    let _ = ctx.set_cancel_token(Some(tok));
    // SAFETY: Testing pre-cancelled `ctx` fast-path on valid buffers.
    let can_all = unsafe {
        zed_rt_par_fork_all(
            &mut ctx,
            lanes.as_ptr(),
            2,
            env.as_ptr(),
            1,
            outs.as_mut_ptr(),
        )
    };
    assert_eq!(can_all, Word::atom(PAR_BOOL_CANCELLED_ATOM));
    // SAFETY: Testing pre-cancelled `ctx` fast-path on valid descriptor and output buffer.
    let can_dag = unsafe {
        zed_rt_dag_schedule_run(&mut ctx, &desc, env.as_ptr(), 1, dag_out.as_mut_ptr(), 1)
    };
    assert_eq!(can_dag, Word::atom(PAR_BOOL_CANCELLED_ATOM));
}

#[test]
fn dag_exec_unified_par_fork_and_heft_tie_edges() {
    let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 1)).expect("sched");

    // 1. Unified (i64, u32, u32) exhaustive sweep of eval_par_fork_all, serial, cancel, spec_select.
    let pre_can = CancelToken::new();
    pre_can.cancel();
    let live_tok = CancelToken::new();

    assert_eq!(
        eval_par_fork_all::<i64, u32, _>(0, &sched, None, |_, _, _| SpecBranchResult::Ok(0)),
        ParForkOutcome::Values(Vec::new())
    );
    assert_eq!(
        eval_par_fork_all::<i64, u32, _>(2, &sched, Some(&live_tok), |i, _, _| {
            SpecBranchResult::Ok(i as i64 * 10)
        }),
        ParForkOutcome::Values(vec![0, 10])
    );
    assert_eq!(
        eval_par_fork_all::<i64, u32, _>(2, &sched, Some(&pre_can), |i, _, _| {
            SpecBranchResult::Ok(i as i64)
        }),
        ParForkOutcome::Cancelled
    );
    let b3 = Barrier::new(3);
    let multi_err = eval_par_fork_all::<i64, u32, _>(3, &sched, None, |i, _, _| {
        b3.wait();
        match i {
            0 => SpecBranchResult::Err(11),
            1 => SpecBranchResult::Ok(42),
            _ => SpecBranchResult::Err(22),
        }
    });
    assert_eq!(multi_err, ParForkOutcome::Failure(11));

    assert_eq!(
        eval_par_fork_all_serial::<i64, u32, _>(2, |i| SpecBranchResult::Ok(i as i64 + 1)),
        ParForkOutcome::Values(vec![1, 2])
    );
    assert_eq!(
        eval_par_fork_all_serial::<i64, u32, _>(2, |i| {
            if i == 1 {
                SpecBranchResult::Err(3)
            } else {
                SpecBranchResult::Ok(1)
            }
        }),
        ParForkOutcome::Failure(3)
    );
    assert_eq!(
        eval_par_fork_all_serial::<i64, u32, _>(2, |_| SpecBranchResult::Cancelled),
        ParForkOutcome::Cancelled
    );

    assert_eq!(
        eval_par_fork_cancel::<u32, _>(RtParBoolOp::And, 2, Some(&sched), |_, _| {
            ParBoolLaneResult::Bool(true)
        }),
        ParBoolOutcome::Bool(true)
    );
    assert_eq!(
        eval_par_fork_cancel::<u32, _>(RtParBoolOp::Or, 2, None, |i, _| {
            ParBoolLaneResult::Bool(i == 1)
        }),
        ParBoolOutcome::Bool(true)
    );

    for mode in 0u8..6 {
        let mut sink: Vec<u32> = Vec::new();
        let out: ParForkOutcome<i64, u32> = eval_speculative_select_serial(
            2,
            |_| match mode {
                0 | 4 | 5 => SpecBranchResult::Ok(0),
                1 => SpecBranchResult::Ok(9),
                2 => SpecBranchResult::Err(77),
                _ => SpecBranchResult::Cancelled,
            },
            |arm, _, tx| {
                tx.record(arm as u32 + 1);
                match mode {
                    0 => SpecBranchResult::Ok(99),
                    4 => SpecBranchResult::Err(88),
                    _ => SpecBranchResult::Cancelled,
                }
            },
            &mut sink,
        );
        match mode {
            0 => {
                assert_eq!(
                    out,
                    ParForkOutcome::Selected {
                        arm_idx: 0,
                        value: 99
                    }
                );
                assert_eq!(sink, vec![1]);
            }
            1 | 3 | 5 => {
                assert_eq!(out, ParForkOutcome::Cancelled);
                assert!(sink.is_empty());
            }
            2 => assert_eq!(out, ParForkOutcome::Failure(77)),
            _ => assert_eq!(out, ParForkOutcome::Failure(88)),
        }
    }

    let mut sink: Vec<u32> = Vec::new();
    let high_mask = SpecPolicyRuntime {
        spec_arm_mask: 1 << 5,
        ..SpecPolicyRuntime::default()
    };
    let (out_hm, stats_hm) = eval_speculative_select::<i64, u32, u32, _, _>(
        2,
        high_mask,
        &sched,
        None,
        |_| SpecBranchResult::Ok(1),
        |a, _, tx| {
            tx.record(a as u32);
            SpecBranchResult::Ok(7)
        },
        &mut sink,
    );
    assert_eq!(
        out_hm,
        ParForkOutcome::Selected {
            arm_idx: 1,
            value: 7
        }
    );
    assert!(!stats_hm.speculated);
    sink.clear();

    let pol_all = SpecPolicyRuntime {
        spec_arm_mask: 0b11,
        ..SpecPolicyRuntime::default()
    };
    let (out_pc, _) = eval_speculative_select::<i64, u32, u32, _, _>(
        2,
        pol_all,
        &sched,
        Some(&pre_can),
        |tok| {
            if tok.is_cancelled() {
                SpecBranchResult::Cancelled
            } else {
                SpecBranchResult::Ok(0)
            }
        },
        |_, _, _| SpecBranchResult::Ok(1),
        &mut sink,
    );
    assert_eq!(out_pc, ParForkOutcome::Cancelled);

    let first_try = AtomicBool::new(true);
    let (out_retry, _) = eval_speculative_select::<i64, u32, u32, _, _>(
        2,
        pol_all,
        &sched,
        Some(&live_tok),
        |_| SpecBranchResult::Ok(0),
        |arm, _, tx| {
            tx.record(arm as u32 + 10);
            if arm == 0 && first_try.swap(false, Ordering::AcqRel) {
                SpecBranchResult::Cancelled
            } else {
                SpecBranchResult::Ok(55)
            }
        },
        &mut sink,
    );
    assert_eq!(
        out_retry,
        ParForkOutcome::Selected {
            arm_idx: 0,
            value: 55
        }
    );
    assert_eq!(sink, vec![10]);
    sink.clear();

    let b_disc = Barrier::new(3);
    let (out_disc, st_disc) = eval_speculative_select::<i64, u32, u32, _, _>(
        2,
        pol_all,
        &sched,
        None,
        |_| {
            b_disc.wait();
            SpecBranchResult::Err(404)
        },
        |arm, _, tx| {
            let r = if arm == 0 {
                SpecBranchResult::Ok(1)
            } else {
                tx.record(99);
                SpecBranchResult::Err(500)
            };
            b_disc.wait();
            r
        },
        &mut sink,
    );
    assert_eq!(out_disc, ParForkOutcome::Failure(404));
    assert_eq!(st_disc.suppressed_failures, 1);
    assert_eq!(st_disc.rolled_back_txs, 1);
    assert!(sink.is_empty());

    let pol_arm0 = SpecPolicyRuntime {
        spec_arm_mask: 0b01,
        ..SpecPolicyRuntime::default()
    };
    let (out_unm, _) = eval_speculative_select::<i64, u32, u32, _, _>(
        2,
        pol_arm0,
        &sched,
        None,
        |_| SpecBranchResult::Ok(1),
        |arm, _, tx| {
            tx.record(arm as u32);
            if arm == 1 {
                SpecBranchResult::Err(606)
            } else {
                SpecBranchResult::Ok(1)
            }
        },
        &mut sink,
    );
    assert_eq!(out_unm, ParForkOutcome::Failure(606));
    assert!(sink.is_empty());

    let pol_nospec = SpecPolicyRuntime {
        no_speculate: true,
        spec_arm_mask: 0b11,
        ..SpecPolicyRuntime::default()
    };
    let (out_ns, st_ns) = eval_speculative_select::<i64, u32, u32, _, _>(
        2,
        pol_nospec,
        &sched,
        None,
        |_| SpecBranchResult::Ok(0),
        |_, _, _| SpecBranchResult::Ok(123),
        &mut sink,
    );
    assert_eq!(
        out_ns,
        ParForkOutcome::Selected {
            arm_idx: 0,
            value: 123
        }
    );
    assert!(!st_ns.speculated);

    // 2. Multi-root equal HEFT ranks, dead non-output leaf, parallel dual-Err tie-break, Cancelled.
    let tie_plan =
        DagExecPlan::new(4, vec![50, 50, 50, 10], &[(0, 3), (1, 3)], vec![3]).expect("tie plan");
    let mut scr = DagExecScratch::for_plan(&tie_plan);
    let mut reclaimed = Vec::new();
    execute_dag_serial_with_scratch(
        &tie_plan,
        &mut scr,
        |_cid| DagChunkOutcome::<u32>::Ok,
        |r| reclaimed.push(r),
    )
    .expect("serial tie");
    assert!(reclaimed.contains(&2));

    let reclaimed_par = Mutex::new(Vec::new());
    execute_dag_parallel(
        &tie_plan,
        &sched,
        None,
        |_cid, _tok| DagChunkOutcome::<u32>::Ok,
        |r| {
            if let Ok(mut g) = reclaimed_par.lock() {
                g.push(r);
            }
        },
    )
    .expect("par tie");
    assert!(reclaimed_par.lock().expect("lock").contains(&2));

    let b_err = Barrier::new(2);
    let dual_res = execute_dag_parallel(
        &tie_plan,
        &sched,
        None,
        |cid, _tok| match cid {
            0 | 1 => {
                b_err.wait();
                DagChunkOutcome::Err(100 + cid as u32)
            }
            _ => DagChunkOutcome::Ok,
        },
        |_| {},
    );
    assert_eq!(dual_res, Err(DagExecFailure::Chunk(100)));
    sched.shutdown();
}

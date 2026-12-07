//! Edge-case coverage for `zed-rt::dag_exec`, `dag_exec_abi`, and
//! `dag_exec_abi_dag`: error `Display`, serial/parallel cancellation & rollback,
//! multi-fanout HEFT heap ordering, dynamic scratch growth, and C-ABI fuel/null
//! fail-closed paths (`R7-02b/par-fork-plan`).

use zed_rt::cancel_group_abi::{PAR_BOOL_CANCELLED_ATOM, ParBoolLaneFn};
use zed_rt::{
    CancelToken, DagChunkFn, DagChunkOutcome, DagExecError, DagExecFailure, DagExecPlan,
    DagExecScratch, HeartbeatConfig, HeartbeatScheduler, ParForkOutcome, RtContext,
    RtDagScheduleDesc, SpecBranchResult, SpecPolicyRuntime, Word, builtin_atom,
    eval_par_fork_all_serial, eval_speculative_select, eval_speculative_select_serial,
    execute_dag_parallel, execute_dag_serial_with_scratch, zed_rt_dag_schedule_run,
    zed_rt_par_fork_all, zed_rt_par_fork_spec_select,
};

#[expect(unsafe_code, reason = "C-ABI test lane allocating a heap tuple")]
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

#[expect(unsafe_code, reason = "C-ABI test lane returning failure atom")]
unsafe extern "C" fn abi_lane_fail(
    _ctx: *mut RtContext,
    _env_ptr: *const Word,
    _cancel: *const u8,
) -> Word {
    Word::atom(builtin_atom::DIV_BY_ZERO)
}

#[expect(unsafe_code, reason = "C-ABI test cond lane returning int index 1")]
unsafe extern "C" fn abi_cond_int_one(
    _ctx: *mut RtContext,
    _env_ptr: *const Word,
    _cancel: *const u8,
) -> Word {
    Word::int(1)
}

#[expect(
    unsafe_code,
    reason = "C-ABI test lane returning PAR_BOOL_CANCELLED_ATOM"
)]
unsafe extern "C" fn abi_lane_cancelled(
    _ctx: *mut RtContext,
    _env_ptr: *const Word,
    _cancel: *const u8,
) -> Word {
    Word::atom(PAR_BOOL_CANCELLED_ATOM)
}

#[expect(unsafe_code, reason = "C-ABI test cond lane returning Bool(false)")]
unsafe extern "C" fn abi_cond_bool_false(
    _ctx: *mut RtContext,
    _env_ptr: *const Word,
    _cancel: *const u8,
) -> Word {
    Word::bool(false)
}

#[expect(
    unsafe_code,
    reason = "C-ABI test cond lane returning negative Int(-1)"
)]
unsafe extern "C" fn abi_cond_neg_int(
    _ctx: *mut RtContext,
    _env_ptr: *const Word,
    _cancel: *const u8,
) -> Word {
    Word::int(-1)
}

#[expect(unsafe_code, reason = "C-ABI test cond lane returning invalid Unit")]
unsafe extern "C" fn abi_cond_unit(
    _ctx: *mut RtContext,
    _env_ptr: *const Word,
    _cancel: *const u8,
) -> Word {
    Word::unit()
}

#[expect(unsafe_code, reason = "C-ABI test DAG chunk allocating a heap tuple")]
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

#[expect(unsafe_code, reason = "C-ABI test DAG chunk returning failure atom")]
unsafe extern "C" fn abi_dag_chunk_fail(
    _ctx: *mut RtContext,
    _in_ptr: *const Word,
    _cancel: *const u8,
    _out_ptr: *mut Word,
) -> Word {
    Word::atom(builtin_atom::DIV_BY_ZERO)
}

#[test]
#[expect(
    unsafe_code,
    reason = "Exhaustive coverage for dag_exec, par_fork, schedule, and C-ABI error/serial paths"
)]
fn dag_exec_and_c_abi_exhaustive_edge_and_cancellation_paths() {
    // 1. Display impl for all 5 DagExecError variants.
    for err in [
        DagExecError::EmptySchedule,
        DagExecError::InvalidEdge,
        DagExecError::CyclicSchedule,
        DagExecError::LengthMismatch,
        DagExecError::InvalidOutput,
    ] {
        assert!(!format!("{err}").is_empty());
    }

    // 2. par_fork serial/parallel error & cancellation paths.
    let pre_can = CancelToken::new();
    pre_can.cancel();
    let ser_err: ParForkOutcome<i64, u32> = eval_par_fork_all_serial(2, |i| {
        if i == 1 {
            SpecBranchResult::Err(9)
        } else {
            SpecBranchResult::Ok(1)
        }
    });
    assert_eq!(ser_err, ParForkOutcome::Failure(9));
    let ser_can: ParForkOutcome<i64, u32> =
        eval_par_fork_all_serial(2, |_| SpecBranchResult::Cancelled);
    assert_eq!(ser_can, ParForkOutcome::Cancelled);

    let mut sink: Vec<i64> = Vec::new();
    let sc_err: ParForkOutcome<i64, u32> = eval_speculative_select_serial(
        2,
        |_| SpecBranchResult::Err(5),
        |_, _, _| SpecBranchResult::Ok(1),
        &mut sink,
    );
    assert_eq!(sc_err, ParForkOutcome::Failure(5));
    let sc_can: ParForkOutcome<i64, u32> = eval_speculative_select_serial(
        2,
        |_| SpecBranchResult::Cancelled,
        |_, _, _| SpecBranchResult::Ok(1),
        &mut sink,
    );
    assert_eq!(sc_can, ParForkOutcome::Cancelled);
    let sa_err: ParForkOutcome<i64, u32> = eval_speculative_select_serial(
        2,
        |_| SpecBranchResult::Ok(0),
        |_, _, tx| {
            tx.record(99);
            SpecBranchResult::Err(12)
        },
        &mut sink,
    );
    assert_eq!(sa_err, ParForkOutcome::Failure(12));
    assert!(sink.is_empty());
    let sa_can: ParForkOutcome<i64, u32> = eval_speculative_select_serial(
        2,
        |_| SpecBranchResult::Ok(0),
        |_, _, tx| {
            tx.record(88);
            SpecBranchResult::Cancelled
        },
        &mut sink,
    );
    assert_eq!(sa_can, ParForkOutcome::Cancelled);
    assert!(sink.is_empty());

    let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 1)).expect("pool");
    let no_spec = SpecPolicyRuntime {
        no_speculate: true,
        ..SpecPolicyRuntime::default()
    };
    let (pol_out, _) = eval_speculative_select(
        2,
        no_spec,
        &sched,
        None,
        |_| SpecBranchResult::<usize, u32>::Ok(1),
        |idx, _, _| SpecBranchResult::Ok(idx * 10),
        &mut sink,
    );
    assert_eq!(
        pol_out,
        ParForkOutcome::Selected {
            arm_idx: 1,
            value: 10
        }
    );

    let (can_out, _) = eval_speculative_select(
        2,
        SpecPolicyRuntime::default(),
        &sched,
        Some(&pre_can),
        |_| SpecBranchResult::<usize, u32>::Ok(0),
        |_, _, _| SpecBranchResult::Ok(1),
        &mut sink,
    );
    assert_eq!(can_out, ParForkOutcome::Cancelled);

    // Non-speculated winning arm (arm 1, mask = 0b01) returning Err and Cancelled.
    let mask_arm0 = SpecPolicyRuntime {
        spec_arm_mask: 0b01,
        ..SpecPolicyRuntime::default()
    };
    let (ns_err, _) = eval_speculative_select(
        2,
        mask_arm0,
        &sched,
        None,
        |_| SpecBranchResult::<usize, u32>::Ok(1),
        |idx, _, tx| {
            tx.record(idx as i64);
            if idx == 1 {
                SpecBranchResult::Err(33)
            } else {
                SpecBranchResult::Ok(1)
            }
        },
        &mut sink,
    );
    assert_eq!(ns_err, ParForkOutcome::Failure(33));
    let (ns_can, _) = eval_speculative_select(
        2,
        mask_arm0,
        &sched,
        None,
        |_| SpecBranchResult::<usize, u32>::Ok(1),
        |idx, _, _| {
            if idx == 1 {
                SpecBranchResult::Cancelled
            } else {
                SpecBranchResult::Ok(1)
            }
        },
        &mut sink,
    );
    assert_eq!(ns_can, ParForkOutcome::Cancelled);

    // Speculated winning arm returning Err triggers rollback + direct re-run.
    let (sp_err, _) = eval_speculative_select(
        2,
        SpecPolicyRuntime::default(),
        &sched,
        None,
        |_| SpecBranchResult::<usize, u32>::Ok(0),
        |_, _, tx| {
            tx.record(77);
            SpecBranchResult::<i64, u32>::Err(44)
        },
        &mut sink,
    );
    assert_eq!(sp_err, ParForkOutcome::Failure(44));
    assert!(sink.is_empty());

    // 3. DagExecPlan with 6 chunks (multi-fanout sort, heap sift-up/sift-down, dynamic scratch grow, cancel).
    let plan6 = DagExecPlan::new(
        6,
        vec![200, 10, 90, 50, 120, 5],
        &[
            (0, 1),
            (0, 2),
            (0, 3),
            (0, 4),
            (1, 5),
            (2, 5),
            (3, 5),
            (4, 5),
        ],
        vec![5],
    )
    .expect("plan6");
    let tiny_plan = DagExecPlan::new(1, vec![10], &[], vec![0]).expect("tiny");
    let mut small_scratch = DagExecScratch::for_plan(&tiny_plan);
    let mut order = Vec::new();
    let mut reclaimed = Vec::new();
    execute_dag_serial_with_scratch(
        &plan6,
        &mut small_scratch,
        |cid| {
            order.push(cid);
            DagChunkOutcome::<u8>::Ok
        },
        |rc| reclaimed.push(rc),
    )
    .expect("ser6");
    assert_eq!(order, vec![0, 4, 2, 3, 1, 5]);
    assert!(reclaimed.contains(&0));
    let can_ser = execute_dag_serial_with_scratch(
        &plan6,
        &mut small_scratch,
        |cid| {
            if cid == 4 {
                DagChunkOutcome::<u8>::Cancelled
            } else {
                DagChunkOutcome::Ok
            }
        },
        |_| {},
    );
    assert_eq!(can_ser, Err(DagExecFailure::Cancelled));
    let can_par = execute_dag_parallel(
        &plan6,
        &sched,
        Some(&pre_can),
        |_, _| DagChunkOutcome::<u8>::Ok,
        |_| {},
    );
    assert_eq!(can_par, Err(DagExecFailure::Cancelled));
    sched.shutdown();

    // 4. C-ABI fuel-serial, null/bad-arg, cond-int/unit/fail, and failing DAG chunk paths.
    let mut ctx = RtContext::default();
    let env = [Word::int(5)];
    let lanes_ok: [ParBoolLaneFn; 2] = [abi_lane_make_tuple, abi_lane_make_tuple];
    let lanes_fail: [ParBoolLaneFn; 2] = [abi_lane_make_tuple, abi_lane_fail];
    let mut outs = [Word::unit(); 2];

    // SAFETY: Explicitly exercising null pointer fail-closed guards.
    unsafe {
        assert_eq!(
            zed_rt_par_fork_all(
                &mut ctx,
                std::ptr::null(),
                1,
                env.as_ptr(),
                1,
                outs.as_mut_ptr()
            ),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_par_fork_all(
                std::ptr::null_mut(),
                lanes_ok.as_ptr(),
                2,
                env.as_ptr(),
                1,
                outs.as_mut_ptr()
            ),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_par_fork_spec_select(
                std::ptr::null_mut(),
                lanes_ok.as_ptr(),
                3,
                0b11,
                25,
                env.as_ptr(),
                1
            ),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
    }

    let mut fuel_ctx = RtContext::default();
    let _ = fuel_ctx.fuel.enter(1, 0);
    // SAFETY: Valid fueled `RtContext`, lanes, env, and writable outs.
    unsafe {
        let st = zed_rt_par_fork_all(
            &mut fuel_ctx,
            lanes_ok.as_ptr(),
            2,
            env.as_ptr(),
            1,
            outs.as_mut_ptr(),
        );
        assert_eq!(st, Word::unit());
        for w in outs {
            fuel_ctx.heap.dec_rc(w).unwrap();
        }
        assert_eq!(fuel_ctx.heap.live_objects(), 0);

        let st_fail = zed_rt_par_fork_all(
            &mut fuel_ctx,
            lanes_fail.as_ptr(),
            2,
            env.as_ptr(),
            1,
            outs.as_mut_ptr(),
        );
        assert_eq!(st_fail, Word::atom(builtin_atom::DIV_BY_ZERO));
        assert_eq!(fuel_ctx.heap.live_objects(), 0);

        let sp_int: [ParBoolLaneFn; 3] = [abi_cond_int_one, abi_lane_fail, abi_lane_make_tuple];
        let w_ser = zed_rt_par_fork_spec_select(
            &mut fuel_ctx,
            sp_int.as_ptr(),
            3,
            0b11,
            25,
            env.as_ptr(),
            1,
        );
        fuel_ctx.heap.dec_rc(w_ser).unwrap();
        assert_eq!(fuel_ctx.heap.live_objects(), 0);

        let sp_cfail: [ParBoolLaneFn; 3] =
            [abi_lane_fail, abi_lane_make_tuple, abi_lane_make_tuple];
        assert_eq!(
            zed_rt_par_fork_spec_select(
                &mut fuel_ctx,
                sp_cfail.as_ptr(),
                3,
                0b11,
                25,
                env.as_ptr(),
                1
            ),
            Word::atom(builtin_atom::DIV_BY_ZERO)
        );
        let sp_badc: [ParBoolLaneFn; 3] = [abi_cond_unit, abi_lane_make_tuple, abi_lane_make_tuple];
        assert_eq!(
            zed_rt_par_fork_spec_select(
                &mut fuel_ctx,
                sp_badc.as_ptr(),
                3,
                0b11,
                25,
                env.as_ptr(),
                1
            ),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );

        let w_par =
            zed_rt_par_fork_spec_select(&mut ctx, sp_int.as_ptr(), 3, 0b11, 25, env.as_ptr(), 1);
        ctx.heap.dec_rc(w_par).unwrap();
        assert_eq!(
            zed_rt_par_fork_spec_select(&mut ctx, sp_cfail.as_ptr(), 3, 0b11, 25, env.as_ptr(), 1),
            Word::atom(builtin_atom::DIV_BY_ZERO)
        );
        assert_eq!(
            zed_rt_par_fork_spec_select(&mut ctx, sp_badc.as_ptr(), 3, 0b11, 25, env.as_ptr(), 1),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(ctx.heap.live_objects(), 0);
    }

    let f_fns: [DagChunkFn; 2] = [abi_dag_chunk_make, abi_dag_chunk_fail];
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
    let fail_desc = RtDagScheduleDesc {
        chunk_fns: f_fns.as_ptr(),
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
    // SAFETY: All slices inside `fail_desc`, `env`, and `dag_out` remain live for the call.
    unsafe {
        let df = zed_rt_dag_schedule_run(
            &mut ctx,
            &fail_desc,
            env.as_ptr(),
            1,
            dag_out.as_mut_ptr(),
            1,
        );
        assert_eq!(df, Word::atom(builtin_atom::DIV_BY_ZERO));
        assert_eq!(ctx.heap.live_objects(), 0);
        assert_eq!(
            zed_rt_dag_schedule_run(
                &mut ctx,
                &fail_desc,
                env.as_ptr(),
                1,
                dag_out.as_mut_ptr(),
                0
            ),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_dag_schedule_run(
                &mut ctx,
                &fail_desc,
                std::ptr::null(),
                1,
                dag_out.as_mut_ptr(),
                1
            ),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_dag_schedule_run(
                std::ptr::null_mut(),
                &fail_desc,
                env.as_ptr(),
                1,
                dag_out.as_mut_ptr(),
                1
            ),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        let mut empty_desc = fail_desc;
        empty_desc.chunk_count = 0;
        empty_desc.out_count = 0;
        assert_eq!(
            zed_rt_dag_schedule_run(
                &mut ctx,
                &empty_desc,
                env.as_ptr(),
                1,
                std::ptr::null_mut(),
                0
            ),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "Exercises budgeted C-ABI mem_budget closures, fuel=1 workers, out_len==0, and null desc/sub-ptr checks"
)]
fn dag_exec_budgeted_c_abi_and_null_descriptor_edges() {
    let pre_can = CancelToken::new();
    pre_can.cancel();
    let mut bctx = RtContext::with_limits(64, 1 << 20);
    let env = [Word::int(7)];
    let lanes_ok: [ParBoolLaneFn; 2] = [abi_lane_make_tuple, abi_lane_make_tuple];
    let mut outs = [Word::unit(); 2];
    let sp_ok: [ParBoolLaneFn; 3] = [abi_cond_int_one, abi_lane_make_tuple, abi_lane_make_tuple];
    let dag_fns: [DagChunkFn; 2] = [abi_dag_chunk_make, abi_dag_chunk_make];
    let ranks = [100u64, 50u64];
    let efrom = [0u32];
    let eto = [1u32];
    let in_offs = [0u32, 1, 2];
    let in_kind = [0u8, 0];
    let in_a = [0u32, 0];
    let in_b = [0u32, 0];
    let res_cnts = [1u32, 1];
    let out_ch = [1u32];
    let out_ri = [0u32];
    let ok_desc = RtDagScheduleDesc {
        chunk_fns: dag_fns.as_ptr(),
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

    // SAFETY: All pointers reference valid stack arrays and live `bctx`.
    unsafe {
        let st = zed_rt_par_fork_all(
            &mut bctx,
            lanes_ok.as_ptr(),
            2,
            env.as_ptr(),
            1,
            outs.as_mut_ptr(),
        );
        assert_eq!(st, Word::unit());
        for w in outs {
            bctx.heap.dec_rc(w).expect("dec all");
        }
        let sw =
            zed_rt_par_fork_spec_select(&mut bctx, sp_ok.as_ptr(), 3, 0b11, 25, env.as_ptr(), 1);
        bctx.heap.dec_rc(sw).expect("dec spec");

        let ds = zed_rt_dag_schedule_run(
            &mut bctx,
            &ok_desc,
            env.as_ptr(),
            1,
            dag_out.as_mut_ptr(),
            1,
        );
        assert_eq!(ds, Word::unit());
        bctx.heap.dec_rc(dag_out[0]).expect("dec dag");

        // Fuel-active DagSchedule run (workers = 1) + 0-output valid DagSchedule run.
        bctx.fuel.enter(1, 0);
        let mut zero_out_desc = ok_desc;
        zero_out_desc.out_count = 0;
        zero_out_desc.out_src_chunk = std::ptr::null();
        zero_out_desc.out_src_ridx = std::ptr::null();
        let ds0 = zed_rt_dag_schedule_run(
            &mut bctx,
            &zero_out_desc,
            env.as_ptr(),
            1,
            std::ptr::null_mut(),
            0,
        );
        assert_eq!(ds0, Word::unit());
        bctx.fuel.exit(1);

        // Null desc_ptr and every null sub-array pointer fail closed with TYPE_MISMATCH.
        assert_eq!(
            zed_rt_dag_schedule_run(
                &mut bctx,
                std::ptr::null(),
                env.as_ptr(),
                1,
                dag_out.as_mut_ptr(),
                1
            ),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        for field_idx in 0u8..11 {
            let mut d = RtDagScheduleDesc {
                chunk_fns: dag_fns.as_ptr(),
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
            match field_idx {
                0 => d.chunk_fns = std::ptr::null(),
                1 => d.chunk_heft_ranks = std::ptr::null(),
                2 => d.edge_from = std::ptr::null(),
                3 => d.edge_to = std::ptr::null(),
                4 => d.input_offsets = std::ptr::null(),
                5 => d.input_src_kind = std::ptr::null(),
                6 => d.input_src_a = std::ptr::null(),
                7 => d.input_src_b = std::ptr::null(),
                8 => d.chunk_result_counts = std::ptr::null(),
                9 => d.out_src_chunk = std::ptr::null(),
                _ => d.out_src_ridx = std::ptr::null(),
            }
            assert_eq!(
                zed_rt_dag_schedule_run(&mut bctx, &d, env.as_ptr(), 1, dag_out.as_mut_ptr(), 1),
                Word::atom(builtin_atom::TYPE_MISMATCH)
            );
        }

        // Additional dag_exec_abi.rs edge paths: null out_ptr, null lanes_ptr, cancelled ctx/lanes, Bool(false), Int(-1).
        assert_eq!(
            zed_rt_par_fork_all(
                &mut bctx,
                lanes_ok.as_ptr(),
                2,
                env.as_ptr(),
                1,
                std::ptr::null_mut()
            ),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_par_fork_spec_select(&mut bctx, std::ptr::null(), 3, 0b11, 25, env.as_ptr(), 1),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        let lanes_can: [ParBoolLaneFn; 2] = [abi_lane_cancelled, abi_lane_make_tuple];
        assert_eq!(
            zed_rt_par_fork_all(
                &mut bctx,
                lanes_can.as_ptr(),
                2,
                env.as_ptr(),
                1,
                outs.as_mut_ptr()
            ),
            Word::atom(PAR_BOOL_CANCELLED_ATOM)
        );
        let sp_can: [ParBoolLaneFn; 3] =
            [abi_lane_cancelled, abi_lane_make_tuple, abi_lane_make_tuple];
        assert_eq!(
            zed_rt_par_fork_spec_select(&mut bctx, sp_can.as_ptr(), 3, 0b11, 25, env.as_ptr(), 1),
            Word::atom(PAR_BOOL_CANCELLED_ATOM)
        );
        let sp_false: [ParBoolLaneFn; 3] = [
            abi_cond_bool_false,
            abi_lane_make_tuple,
            abi_lane_make_tuple,
        ];
        let wf =
            zed_rt_par_fork_spec_select(&mut bctx, sp_false.as_ptr(), 3, 0b11, 25, env.as_ptr(), 1);
        bctx.heap.dec_rc(wf).expect("dec false");
        let sp_neg: [ParBoolLaneFn; 3] =
            [abi_cond_neg_int, abi_lane_make_tuple, abi_lane_make_tuple];
        assert_eq!(
            zed_rt_par_fork_spec_select(&mut bctx, sp_neg.as_ptr(), 3, 0b11, 25, env.as_ptr(), 1),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        let _ = bctx.set_cancel_token(Some(pre_can));
        assert_eq!(
            zed_rt_par_fork_spec_select(&mut bctx, sp_ok.as_ptr(), 3, 0b11, 25, env.as_ptr(), 1),
            Word::atom(PAR_BOOL_CANCELLED_ATOM)
        );
        let _ = bctx.set_cancel_token(None);
    }
    assert_eq!(bctx.heap.live_objects(), 0);
}

#[expect(
    unsafe_code,
    reason = "C-ABI lane builds IntervalSet, small PVec, and atomic-RC PMap for cross-heap snapshot"
)]
unsafe extern "C" fn abi_lane_interval_set_small_pvec_atomic_pmap(
    ctx: *mut RtContext,
    _env: *const Word,
    _flag: *const u8,
) -> Word {
    // SAFETY: `ctx` is an exclusive lane-local `RtContext`.
    let c = unsafe { &mut *ctx };
    let mut build = || -> Result<Word, zed_rt::RtError> {
        let iset = c.heap.alloc_interval_set(&[(0, 5), (10, 20)])?;
        let pv0 = c.heap.alloc_pvec_empty()?;
        let pm0 = c.heap.alloc_pmap_empty()?;
        // SAFETY: `iset`, `pv0`, `pm0` are live words on `c.heap`; all intermediates released below.
        unsafe {
            let pv_sm = c.heap.pvec_push(pv0, Word::int(1))?;
            let pm = c.heap.pmap_insert(pm0, Word::int(1), Word::int(2))?;
            c.heap.promote_rc_atomic(pm)?;
            let tup = c.heap.alloc_tuple(&[iset, pv_sm, pm])?;
            let atom = c.heap.alloc_atom_payload(556, tup)?;
            for w in [iset, pv_sm, pm, tup] {
                c.heap.dec_rc(w)?;
            }
            Ok(atom)
        }
    };
    build().unwrap_or(Word::atom(builtin_atom::TYPE_MISMATCH))
}

#[expect(
    unsafe_code,
    reason = "C-ABI lane returns null HEAP_PTR word to cover snapshot_word ptr_of fallback"
)]
unsafe extern "C" fn abi_lane_null_heap_word(
    _ctx: *mut RtContext,
    _env: *const Word,
    _flag: *const u8,
) -> Word {
    // SAFETY: intentionally constructs a null HEAP_PTR sentinel for fail-closed ptr_of handling.
    unsafe { Word::from_raw_parts(zed_rt::tag::HEAP_PTR, 0) }
}

#[expect(
    unsafe_code,
    reason = "C-ABI lane returns bool true as companion ParBool lane"
)]
unsafe extern "C" fn abi_lane_true_for_is(
    _ctx: *mut RtContext,
    _env: *const Word,
    _flag: *const u8,
) -> Word {
    Word::bool(true)
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercises C-ABI zed_rt_par_bool_run cross-heap snapshot for IntervalSet and atomic PMap"
)]
fn par_bool_snapshots_interval_set_small_pvec_atomic_pmap_and_null_heap() {
    let mut ctx = RtContext::with_limits(64, 64 * 1024 * 1024);
    let lanes: [ParBoolLaneFn; 2] = [
        abi_lane_interval_set_small_pvec_atomic_pmap,
        abi_lane_true_for_is,
    ];
    let null_lanes: [ParBoolLaneFn; 2] = [abi_lane_null_heap_word, abi_lane_true_for_is];
    // SAFETY: `ctx`, `lanes`, and `null_lanes` are valid for 2 C-ABI ParBool lanes.
    unsafe {
        let res = zed_rt::abi::zed_rt_par_bool_run(
            &raw mut ctx,
            0,
            lanes.as_ptr(),
            2,
            std::ptr::null(),
            0,
        );
        let (id, _) = ctx
            .heap
            .atom_payload_parts(res)
            .unwrap_or((0, Word::unit()));
        assert_eq!(id, 556);
        assert!(ctx.heap.dec_rc(res).is_ok());
        let bad = zed_rt::abi::zed_rt_par_bool_run(
            &raw mut ctx,
            0,
            null_lanes.as_ptr(),
            2,
            std::ptr::null(),
            0,
        );
        assert_eq!(bad, Word::atom(builtin_atom::TYPE_MISMATCH));
    }
    assert_eq!(ctx.heap.live_objects(), 0);
}

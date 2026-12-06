//! Round-2 `#1077` regressions for `zed-rt::dag_exec`, `dag_exec_abi`,
//! `dag_exec_abi_dag`, and `dag_exec_clone` (`R7-02b/par-fork-plan`).
//!
//! Covers P0-1 (parallel `DagSchedule` sibling cancellation without livelock,
//! `PAR_BOOL_CANCELLED_ATOM` return + zeroed `out_slice`, `@fuel` serial-on-parent
//! execution, malformed C-ABI descriptor bounds validation, `ALLOC_FAILED`
//! partial-materialization rollback, and reserved internal `AtomPayload` tags)
//! and P0-2 (`SpeculativeSelect` heap-cond RC release and `parent_tok` propagation
//! on serial fallback and direct-arm retry paths).

use std::sync::Barrier;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use zed_rt::cancel_group_abi::{PAR_BOOL_CANCELLED_ATOM, ParBoolLaneFn};
use zed_rt::{
    CancelToken, DagChunkFn, DagChunkOutcome, DagExecFailure, DagExecPlan, HeartbeatConfig,
    HeartbeatScheduler, ParForkOutcome, RtContext, RtDagScheduleDesc, SpecBranchResult,
    SpecPolicyRuntime, Word, builtin_atom, eval_par_fork_all, eval_speculative_select,
    execute_dag_parallel, zed_rt_dag_schedule_run, zed_rt_par_fork_all,
    zed_rt_par_fork_spec_select,
};

#[expect(unsafe_code, reason = "C-ABI test lane allocating a heap string")]
unsafe extern "C" fn lane_alloc_str(
    ctx: *mut RtContext,
    _env_ptr: *const Word,
    _cancel: *const u8,
) -> Word {
    // SAFETY: Caller passes valid exclusive `ctx`.
    let c = unsafe { &mut *ctx };
    c.heap
        .alloc_rope_str("not-a-bool-or-int")
        .unwrap_or(Word::atom(builtin_atom::ALLOC_FAILED))
}

#[expect(unsafe_code, reason = "C-ABI test lane allocating a 4-word tuple")]
unsafe extern "C" fn lane_alloc_big_tuple(
    ctx: *mut RtContext,
    env_ptr: *const Word,
    _cancel: *const u8,
) -> Word {
    // SAFETY: Caller passes valid `ctx` and `env_ptr`.
    let (c, x) = unsafe { (&mut *ctx, (*env_ptr).as_int().unwrap_or(0)) };
    let elems = [
        Word::int(x),
        Word::int(x + 1),
        Word::int(x + 2),
        Word::int(x + 3),
    ];
    // SAFETY: Immediate integer words on live `c.heap`.
    unsafe {
        c.heap
            .alloc_tuple(&elems)
            .unwrap_or(Word::atom(builtin_atom::ALLOC_FAILED))
    }
}

#[expect(
    unsafe_code,
    reason = "C-ABI test lane returning reserved INTERNAL_RAT_TAG payload"
)]
unsafe extern "C" fn lane_alloc_internal_rat(
    ctx: *mut RtContext,
    _env_ptr: *const Word,
    _cancel: *const u8,
) -> Word {
    // SAFETY: Caller passes valid exclusive `ctx`.
    let c = unsafe { &mut *ctx };
    // `INTERNAL_RAT_TAG = u32::MAX - 1` must NOT be misclassified as a failure atom.
    // SAFETY: Immediate integer payload on live `c.heap`.
    unsafe {
        c.heap
            .alloc_atom_payload(u32::MAX - 1, Word::int(7))
            .unwrap_or(Word::atom(builtin_atom::ALLOC_FAILED))
    }
}

#[expect(unsafe_code, reason = "C-ABI test lane returning immediate Int(42)")]
unsafe extern "C" fn lane_const_42(
    _ctx: *mut RtContext,
    _env_ptr: *const Word,
    _cancel: *const u8,
) -> Word {
    Word::int(42)
}

#[expect(
    unsafe_code,
    reason = "C-ABI DAG chunk immediately returning PAR_BOOL_CANCELLED_ATOM"
)]
unsafe extern "C" fn chunk_cancel_self(
    _ctx: *mut RtContext,
    _in_ptr: *const Word,
    _cancel: *const u8,
    _out_ptr: *mut Word,
) -> Word {
    Word::atom(PAR_BOOL_CANCELLED_ATOM)
}

#[expect(
    unsafe_code,
    reason = "C-ABI DAG chunk allocating heap tuple and polling cancel_flag"
)]
unsafe extern "C" fn chunk_wait_cancel_or_tuple(
    ctx: *mut RtContext,
    _in_ptr: *const Word,
    cancel: *const u8,
    out_ptr: *mut Word,
) -> Word {
    // SAFETY: Valid `ctx`, `cancel`, and `out_ptr`.
    let c = unsafe { &mut *ctx };
    // SAFETY: Immediate integer words on live `c.heap`.
    let t = unsafe {
        c.heap
            .alloc_tuple(&[Word::int(1), Word::int(2)])
            .unwrap_or(Word::atom(builtin_atom::ALLOC_FAILED))
    };
    for _ in 0..10_000 {
        // SAFETY: `cancel` points to the lane's live atomic cancel flag byte.
        if unsafe { std::ptr::read_volatile(cancel) } != 0 {
            // SAFETY: `t` was allocated on `c.heap` above.
            let _ = unsafe { c.heap.dec_rc(t) };
            return Word::atom(PAR_BOOL_CANCELLED_ATOM);
        }
        std::thread::yield_now();
    }
    // SAFETY: `out_ptr` has 1 writable `Word` slot.
    unsafe { *out_ptr = t };
    Word::unit()
}

#[expect(
    unsafe_code,
    reason = "C-ABI DAG chunk checking and decrementing caller's live @fuel slot"
)]
unsafe extern "C" fn chunk_tick_fuel(
    ctx: *mut RtContext,
    in_ptr: *const Word,
    _cancel: *const u8,
    out_ptr: *mut Word,
) -> Word {
    // SAFETY: Caller passes valid exclusive `ctx`, `in_ptr`, and `out_ptr`.
    let c = unsafe { &mut *ctx };
    // If `scc_id = 99` is active on caller's `FuelScopeStack`, `enter(99, 0)` returns
    // the existing live `slot_addr != 0` without pushing a new frame!
    let slot_addr = c.fuel.enter(99, 0);
    if slot_addr == 0 {
        c.fuel.exit(99);
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    }
    // SAFETY: Test installed a live `[rem: u64, tripped: u64]` counter at `slot_addr`.
    let slot = unsafe { &mut *(slot_addr as *mut [u64; 2]) };
    if slot[0] == 0 {
        slot[1] = 1;
        return Word::atom(builtin_atom::TIMEOUT);
    }
    slot[0] -= 1;
    // SAFETY: `in_ptr` and `out_ptr` each hold at least 1 `Word`.
    unsafe {
        let x = (*in_ptr).as_int().unwrap_or(0);
        *out_ptr = Word::int(x + 10);
    }
    Word::unit()
}

#[expect(
    unsafe_code,
    reason = "C-ABI test chunk cancelling parent RtContext during serial execution"
)]
unsafe extern "C" fn chunk_cancel_parent_ok(
    ctx: *mut RtContext,
    _ins: *const Word,
    _cancel: *const u8,
    outs: *mut Word,
) -> Word {
    // SAFETY: Valid exclusive `ctx` and 1-word `outs`.
    let c = unsafe { &mut *ctx };
    let tok = CancelToken::new();
    tok.cancel();
    let _ = c.set_cancel_token(Some(tok));
    // SAFETY: Caller provides 1-word output buffer.
    unsafe { *outs = Word::int(1) };
    Word::unit()
}

#[expect(unsafe_code, reason = "C-ABI DAG chunk producing a heap 4-word tuple")]
unsafe extern "C" fn chunk_make_big_tuple(
    ctx: *mut RtContext,
    in_ptr: *const Word,
    _cancel: *const u8,
    out_ptr: *mut Word,
) -> Word {
    // SAFETY: Valid `ctx`, `in_ptr`, and `out_ptr`.
    let (c, x) = unsafe { (&mut *ctx, (*in_ptr).as_int().unwrap_or(0)) };
    let elems = [
        Word::int(x),
        Word::int(x + 1),
        Word::int(x + 2),
        Word::int(x + 3),
    ];
    // SAFETY: Immediate integer words on live `c.heap`.
    let w = unsafe {
        c.heap
            .alloc_tuple(&elems)
            .unwrap_or(Word::atom(builtin_atom::ALLOC_FAILED))
    };
    // SAFETY: `out_ptr` has 1 writable `Word` slot.
    unsafe { *out_ptr = w };
    Word::unit()
}

#[expect(
    unsafe_code,
    reason = "C-ABI DAG chunk producing a compound heap tree covering dag_exec_clone"
)]
unsafe extern "C" fn chunk_make_rich_heap(
    ctx: *mut RtContext,
    _in_ptr: *const Word,
    _cancel: *const u8,
    out_ptr: *mut Word,
) -> Word {
    // SAFETY: Valid `ctx` and `out_ptr`.
    let c = unsafe { &mut *ctx };
    let Ok(s) = c.heap.alloc_rope_str("clone-me") else {
        return Word::atom(builtin_atom::ALLOC_FAILED);
    };
    // SAFETY: All operands are valid live words on `c.heap`.
    let tup = unsafe {
        let Ok(arr) = c.heap.alloc_array(&[s, Word::int(9)]) else {
            let _ = c.heap.dec_rc(s);
            return Word::atom(builtin_atom::ALLOC_FAILED);
        };
        let _ = c.heap.dec_rc(s);
        let Ok(clo) = c.heap.alloc_closure(0x1234, 1, &[Word::int(3)]) else {
            let _ = c.heap.dec_rc(arr);
            return Word::atom(builtin_atom::ALLOC_FAILED);
        };
        let Ok(ap) = c.heap.alloc_atom_payload(u32::MAX - 1, Word::int(5)) else {
            let _ = c.heap.dec_rc(arr);
            let _ = c.heap.dec_rc(clo);
            return Word::atom(builtin_atom::ALLOC_FAILED);
        };
        let Ok(t) = c.heap.alloc_tuple(&[arr, clo, ap]) else {
            let _ = c.heap.dec_rc(arr);
            let _ = c.heap.dec_rc(clo);
            let _ = c.heap.dec_rc(ap);
            return Word::atom(builtin_atom::ALLOC_FAILED);
        };
        let _ = c.heap.dec_rc(arr);
        let _ = c.heap.dec_rc(clo);
        let _ = c.heap.dec_rc(ap);
        t
    };
    // SAFETY: `out_ptr` has 1 writable `Word` slot.
    unsafe { *out_ptr = tup };
    Word::unit()
}

#[expect(
    unsafe_code,
    reason = "C-ABI DAG chunk forwarding input[0] to output[0]"
)]
unsafe extern "C" fn chunk_passthrough(
    ctx: *mut RtContext,
    in_ptr: *const Word,
    _cancel: *const u8,
    out_ptr: *mut Word,
) -> Word {
    // SAFETY: Valid `ctx`, `in_ptr`, and `out_ptr`.
    unsafe {
        let c = &mut *ctx;
        let w = *in_ptr;
        let _ = c.heap.inc_rc(w);
        *out_ptr = w;
    }
    Word::unit()
}

#[test]
fn p0_1_parallel_dag_sibling_cancel_has_no_livelock_and_returns_cancelled() {
    let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(3, 1)).expect("sched");
    let plan = DagExecPlan::from_slices(3, &[100, 90, 10], &[(0, 2), (1, 2)], &[2]).expect("plan");
    let started_both = Barrier::new(2);
    let chunk2_ran = AtomicBool::new(false);

    let res = execute_dag_parallel(
        &plan,
        &sched,
        None,
        |cid, tok| match cid {
            0 => {
                started_both.wait();
                DagChunkOutcome::<u32>::Cancelled
            }
            1 => {
                started_both.wait();
                while !tok.is_cancelled() {
                    std::thread::yield_now();
                }
                DagChunkOutcome::Cancelled
            }
            _ => {
                chunk2_ran.store(true, Ordering::Release);
                DagChunkOutcome::Ok
            }
        },
        |_| {},
    );
    assert_eq!(res, Err(DagExecFailure::Cancelled));
    assert!(!chunk2_ran.load(Ordering::Acquire));
    sched.shutdown();
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercises C-ABI DagSchedule and ParFork entrypoints"
)]
fn p0_1_c_abi_dag_cancel_fuel_bounds_and_alloc_failed_rollback() {
    // 1. C-ABI parallel DAG cancellation returns PAR_BOOL_CANCELLED_ATOM, zeros out_slice, 0 leaks.
    let mut ctx = RtContext::default();
    let fns: [DagChunkFn; 3] = [
        chunk_cancel_self,
        chunk_wait_cancel_or_tuple,
        chunk_passthrough,
    ];
    let ranks = [100u64, 90, 10];
    let edge_u = [0u32, 1];
    let edge_v = [2u32, 2];
    let in_offs = [0u32, 0, 0, 1];
    let in_kind = [1u8];
    let in_a = [0u32];
    let in_b = [0u32];
    let res_cnts = [1u32, 1, 1];
    let out_ch = [2u32];
    let out_ri = [0u32];
    let desc = RtDagScheduleDesc {
        chunk_fns: fns.as_ptr(),
        chunk_count: 3,
        chunk_heft_ranks: ranks.as_ptr(),
        edge_from: edge_u.as_ptr(),
        edge_to: edge_v.as_ptr(),
        edge_count: 2,
        input_offsets: in_offs.as_ptr(),
        input_src_kind: in_kind.as_ptr(),
        input_src_a: in_a.as_ptr(),
        input_src_b: in_b.as_ptr(),
        total_inputs: 1,
        chunk_result_counts: res_cnts.as_ptr(),
        out_src_chunk: out_ch.as_ptr(),
        out_src_ridx: out_ri.as_ptr(),
        out_count: 1,
    };
    let mut out = [Word::int(999)];
    // SAFETY: Valid `ctx`, `desc`, and writable `out`.
    let st = unsafe {
        zed_rt_dag_schedule_run(&mut ctx, &desc, std::ptr::null(), 0, out.as_mut_ptr(), 1)
    };
    assert_eq!(st, Word::atom(PAR_BOOL_CANCELLED_ATOM));
    assert_eq!(out[0], Word::unit());
    assert_eq!(ctx.heap.live_objects(), 0);

    // 2. Active `@fuel` runs serially on caller `ctx` and exhausts on chunk 1.
    let mut fuel_slot = [1u64, 0u64];
    let slot_addr = (&raw mut fuel_slot) as usize;
    let _ = ctx.fuel.enter(99, slot_addr);
    let fuel_fns: [DagChunkFn; 2] = [chunk_tick_fuel, chunk_tick_fuel];
    let fuel_ranks = [20u64, 10];
    let f_eu = [0u32];
    let f_ev = [1u32];
    let f_offs = [0u32, 1, 2];
    let f_kind = [0u8, 1];
    let f_a = [0u32, 0];
    let f_b = [0u32, 0];
    let f_rc = [1u32, 1];
    let f_oc = [1u32];
    let f_or = [0u32];
    let f_desc = RtDagScheduleDesc {
        chunk_fns: fuel_fns.as_ptr(),
        chunk_count: 2,
        chunk_heft_ranks: fuel_ranks.as_ptr(),
        edge_from: f_eu.as_ptr(),
        edge_to: f_ev.as_ptr(),
        edge_count: 1,
        input_offsets: f_offs.as_ptr(),
        input_src_kind: f_kind.as_ptr(),
        input_src_a: f_a.as_ptr(),
        input_src_b: f_b.as_ptr(),
        total_inputs: 2,
        chunk_result_counts: f_rc.as_ptr(),
        out_src_chunk: f_oc.as_ptr(),
        out_src_ridx: f_or.as_ptr(),
        out_count: 1,
    };
    let env_int = [Word::int(5)];
    let mut f_out = [Word::int(777)];
    // SAFETY: Valid `ctx` with active fuel slot, `f_desc`, `env_int`, `f_out`.
    let fst = unsafe {
        zed_rt_dag_schedule_run(
            &mut ctx,
            &f_desc,
            env_int.as_ptr(),
            1,
            f_out.as_mut_ptr(),
            1,
        )
    };
    ctx.fuel.exit(99);
    assert_eq!(fst, Word::atom(builtin_atom::TIMEOUT));
    assert_eq!(fuel_slot[1], 1);
    assert_eq!(f_out[0], Word::unit());
    assert_eq!(ctx.heap.live_objects(), 0);

    // 2b. Active `@fuel` succeeds when budget is sufficient (2 ticks for 2 chunks).
    let mut ok_slot = [2u64, 0u64];
    let _ = ctx.fuel.enter(99, (&raw mut ok_slot) as usize);
    // SAFETY: Valid `ctx` with 2 ticks of fuel, `f_desc`, `env_int`, `f_out`.
    let ok_st = unsafe {
        zed_rt_dag_schedule_run(
            &mut ctx,
            &f_desc,
            env_int.as_ptr(),
            1,
            f_out.as_mut_ptr(),
            1,
        )
    };
    ctx.fuel.exit(99);
    assert_eq!(ok_st, Word::unit());
    assert_eq!(f_out[0], Word::int(25));
    assert_eq!(ok_slot[0], 0);
    assert_eq!(ctx.heap.live_objects(), 0);

    // 2c. Active `@fuel` 3-chunk chain exercises serial-on-parent `on_reclaim` AND mid-DAG cancellation.
    let mut chain_slot = [3u64, 0u64];
    let _ = ctx.fuel.enter(99, (&raw mut chain_slot) as usize);
    let ch3_fns: [DagChunkFn; 3] = [chunk_tick_fuel, chunk_tick_fuel, chunk_tick_fuel];
    let ch3_ranks = [30u64, 20, 10];
    let ch3_eu = [0u32, 1];
    let ch3_ev = [1u32, 2];
    let ch3_offs = [0u32, 1, 2, 3];
    let ch3_kind = [0u8, 1, 1];
    let ch3_a = [0u32, 0, 1];
    let ch3_b = [0u32, 0, 0];
    let ch3_rc = [1u32, 1, 1];
    let ch3_oc = [2u32];
    let ch3_or = [0u32];
    let ch3_desc = RtDagScheduleDesc {
        chunk_fns: ch3_fns.as_ptr(),
        chunk_count: 3,
        chunk_heft_ranks: ch3_ranks.as_ptr(),
        edge_from: ch3_eu.as_ptr(),
        edge_to: ch3_ev.as_ptr(),
        edge_count: 2,
        input_offsets: ch3_offs.as_ptr(),
        input_src_kind: ch3_kind.as_ptr(),
        input_src_a: ch3_a.as_ptr(),
        input_src_b: ch3_b.as_ptr(),
        total_inputs: 3,
        chunk_result_counts: ch3_rc.as_ptr(),
        out_src_chunk: ch3_oc.as_ptr(),
        out_src_ridx: ch3_or.as_ptr(),
        out_count: 1,
    };
    let mut ch3_out = [Word::unit()];
    // SAFETY: Valid `ctx` with active fuel slot, `ch3_desc`, `env_int`, `ch3_out`.
    let ch3_st = unsafe {
        zed_rt_dag_schedule_run(
            &mut ctx,
            &ch3_desc,
            env_int.as_ptr(),
            1,
            ch3_out.as_mut_ptr(),
            1,
        )
    };
    ctx.fuel.exit(99);
    assert_eq!(ch3_st, Word::unit());
    assert_eq!(ch3_out[0], Word::int(35));

    let mut can_slot = [2u64, 0u64];
    let _ = ctx.fuel.enter(99, (&raw mut can_slot) as usize);
    let can_fns: [DagChunkFn; 2] = [chunk_cancel_self, chunk_tick_fuel];
    let can_desc = RtDagScheduleDesc {
        chunk_fns: can_fns.as_ptr(),
        chunk_count: 2,
        chunk_heft_ranks: fuel_ranks.as_ptr(),
        edge_from: f_eu.as_ptr(),
        edge_to: f_ev.as_ptr(),
        edge_count: 1,
        input_offsets: f_offs.as_ptr(),
        input_src_kind: f_kind.as_ptr(),
        input_src_a: f_a.as_ptr(),
        input_src_b: f_b.as_ptr(),
        total_inputs: 2,
        chunk_result_counts: f_rc.as_ptr(),
        out_src_chunk: f_oc.as_ptr(),
        out_src_ridx: f_or.as_ptr(),
        out_count: 1,
    };
    let mut can_out = [Word::int(88)];
    // SAFETY: Valid `ctx` with active fuel slot and `can_desc`.
    let can_st = unsafe {
        zed_rt_dag_schedule_run(
            &mut ctx,
            &can_desc,
            env_int.as_ptr(),
            1,
            can_out.as_mut_ptr(),
            1,
        )
    };
    ctx.fuel.exit(99);
    assert_eq!(can_st, Word::atom(PAR_BOOL_CANCELLED_ATOM));
    assert_eq!(can_out[0], Word::unit());
    assert_eq!(ctx.heap.live_objects(), 0);

    // 2c. Pre-cancelled RtContext cancels immediately in BOTH `@fuel` serial and parallel DAG paths.
    let pre_dag_tok = CancelToken::new();
    pre_dag_tok.cancel();
    ctx.set_cancel_token(Some(pre_dag_tok));
    ctx.fuel.enter(99, 100);
    let mut pre_out = [Word::int(55)];
    // SAFETY: Valid pre-cancelled `ctx` with active fuel slot and `f_desc`.
    let pre_ser = unsafe {
        zed_rt_dag_schedule_run(
            &mut ctx,
            &f_desc,
            env_int.as_ptr(),
            1,
            pre_out.as_mut_ptr(),
            1,
        )
    };
    ctx.fuel.exit(99);
    assert_eq!(pre_ser, Word::atom(PAR_BOOL_CANCELLED_ATOM));
    assert_eq!(pre_out[0], Word::unit());
    // Now without `@fuel` (parallel path):
    let mut pre_par_out = [Word::int(66)];
    // SAFETY: Valid pre-cancelled `ctx` without fuel slot and `f_desc`.
    let pre_par = unsafe {
        zed_rt_dag_schedule_run(
            &mut ctx,
            &f_desc,
            env_int.as_ptr(),
            1,
            pre_par_out.as_mut_ptr(),
            1,
        )
    };
    ctx.set_cancel_token(None);
    assert_eq!(pre_par, Word::atom(PAR_BOOL_CANCELLED_ATOM));
    assert_eq!(pre_par_out[0], Word::unit());
    assert_eq!(ctx.heap.live_objects(), 0);

    // 2d. Chunk 0 cancels parent mid-run under `@fuel` -> chunk 1 hits `p.is_cancelled()` in
    //     `run_serial_dag_chunk` and cancels cleanly with zeroed output.
    let mid_ser_fns: [DagChunkFn; 2] = [chunk_cancel_parent_ok, chunk_tick_fuel];
    let mid_ser_desc = RtDagScheduleDesc {
        chunk_fns: mid_ser_fns.as_ptr(),
        ..f_desc
    };
    ctx.fuel.enter(99, 100);
    let mut mid_ser_out = [Word::int(44)];
    // SAFETY: Valid `ctx` with fuel slot and `mid_ser_desc`.
    let mid_ser_st = unsafe {
        zed_rt_dag_schedule_run(
            &mut ctx,
            &mid_ser_desc,
            env_int.as_ptr(),
            1,
            mid_ser_out.as_mut_ptr(),
            1,
        )
    };
    ctx.fuel.exit(99);
    ctx.set_cancel_token(None);
    assert_eq!(mid_ser_st, Word::atom(PAR_BOOL_CANCELLED_ATOM));
    assert_eq!(mid_ser_out[0], Word::unit());
    assert_eq!(ctx.heap.live_objects(), 0);

    // 3. Malformed C-ABI descriptors fail closed with TYPE_MISMATCH without panicking.
    type BadDescCase<'a> = (
        &'a [u32],
        &'a [u8],
        &'a [u32],
        &'a [u32],
        &'a [u32],
        &'a [u32],
    );
    let bad_cases: &[BadDescCase<'_>] = &[
        (&[1, 0, 1], &[0], &[0], &[0], &[0], &[0]),
        (&[0, 1, 5], &[0], &[0], &[0], &[0], &[0]),
        (&[0, 1, 1], &[2], &[0], &[0], &[0], &[0]),
        (&[0, 1, 1], &[0], &[9], &[0], &[0], &[0]),
        (&[0, 1, 1], &[1], &[9], &[0], &[0], &[0]),
        (&[0, 1, 1], &[1], &[0], &[5], &[0], &[0]),
        (&[0, 1, 1], &[0], &[0], &[0], &[9], &[0]),
        (&[0, 1, 1], &[0], &[0], &[0], &[0], &[5]),
    ];
    for &(offs, kinds, a_arr, b_arr, oc, or_arr) in bad_cases {
        let bd = RtDagScheduleDesc {
            chunk_fns: fuel_fns.as_ptr(),
            chunk_count: 2,
            chunk_heft_ranks: fuel_ranks.as_ptr(),
            edge_from: f_eu.as_ptr(),
            edge_to: f_ev.as_ptr(),
            edge_count: 1,
            input_offsets: offs.as_ptr(),
            input_src_kind: kinds.as_ptr(),
            input_src_a: a_arr.as_ptr(),
            input_src_b: b_arr.as_ptr(),
            total_inputs: kinds.len(),
            chunk_result_counts: f_rc.as_ptr(),
            out_src_chunk: oc.as_ptr(),
            out_src_ridx: or_arr.as_ptr(),
            out_count: 1,
        };
        let mut bout = [Word::int(123)];
        // SAFETY: Testing bounds validation on valid pointers with out-of-range indices.
        let bst = unsafe {
            zed_rt_dag_schedule_run(&mut ctx, &bd, env_int.as_ptr(), 1, bout.as_mut_ptr(), 1)
        };
        assert_eq!(bst, Word::atom(builtin_atom::TYPE_MISMATCH));
        assert_eq!(bout[0], Word::unit());
    }

    // 4. ALLOC_FAILED partial-materialization rollback in `zed_rt_par_fork_all` and `zed_rt_dag_schedule_run`.
    let mut probe = RtContext::default();
    // SAFETY: Immediate integer words on live `probe.heap`.
    let probe_tup = unsafe {
        probe
            .heap
            .alloc_tuple(&[Word::int(0), Word::int(1), Word::int(2), Word::int(3)])
            .expect("probe tuple")
    };
    let one_tup_bytes = probe.heap.stats().live_bytes;
    // SAFETY: `probe_tup` was allocated on `probe.heap`.
    let _ = unsafe { probe.heap.dec_rc(probe_tup) };
    assert!(one_tup_bytes > 0);
    let tight_budget = one_tup_bytes + one_tup_bytes / 2;

    let mut tight_ctx = RtContext::with_limits(128, tight_budget);
    let lanes: [ParBoolLaneFn; 2] = [lane_alloc_big_tuple, lane_alloc_big_tuple];
    let mut fork_outs = [Word::int(1), Word::int(2)];
    // SAFETY: Valid `tight_ctx`, `lanes`, `env_int`, `fork_outs`.
    let pf_st = unsafe {
        zed_rt_par_fork_all(
            &mut tight_ctx,
            lanes.as_ptr(),
            2,
            env_int.as_ptr(),
            1,
            fork_outs.as_mut_ptr(),
        )
    };
    assert_eq!(pf_st, Word::atom(builtin_atom::ALLOC_FAILED));
    assert_eq!(fork_outs, [Word::unit(), Word::unit()]);
    assert_eq!(tight_ctx.heap.live_objects(), 0);

    let dag_fns: [DagChunkFn; 2] = [chunk_make_big_tuple, chunk_make_big_tuple];
    let dag_ranks = [20u64, 10];
    let d_offs = [0u32, 1, 2];
    let d_kind = [0u8, 0];
    let d_a = [0u32, 0];
    let d_b = [0u32, 0];
    let d_rc = [1u32, 1];
    let d_oc = [0u32, 1];
    let d_or = [0u32, 0];
    let dag_desc = RtDagScheduleDesc {
        chunk_fns: dag_fns.as_ptr(),
        chunk_count: 2,
        chunk_heft_ranks: dag_ranks.as_ptr(),
        edge_from: std::ptr::null(),
        edge_to: std::ptr::null(),
        edge_count: 0,
        input_offsets: d_offs.as_ptr(),
        input_src_kind: d_kind.as_ptr(),
        input_src_a: d_a.as_ptr(),
        input_src_b: d_b.as_ptr(),
        total_inputs: 2,
        chunk_result_counts: d_rc.as_ptr(),
        out_src_chunk: d_oc.as_ptr(),
        out_src_ridx: d_or.as_ptr(),
        out_count: 2,
    };
    let mut dag_outs = [Word::int(1), Word::int(2)];
    // SAFETY: Valid `tight_ctx`, `dag_desc`, `env_int`, `dag_outs`.
    let dst = unsafe {
        zed_rt_dag_schedule_run(
            &mut tight_ctx,
            &dag_desc,
            env_int.as_ptr(),
            1,
            dag_outs.as_mut_ptr(),
            2,
        )
    };
    assert_eq!(dst, Word::atom(builtin_atom::ALLOC_FAILED));
    assert_eq!(dag_outs, [Word::unit(), Word::unit()]);
    assert_eq!(tight_ctx.heap.live_objects(), 0);

    // 4b. Lane input materialization hits `ALLOC_FAILED` on 2nd env tuple and rolls back 1st!
    let mut env_tight = RtContext::with_limits(128, one_tup_bytes * 3 + one_tup_bytes / 2);
    let e_a = [Word::int(1), Word::int(2), Word::int(3), Word::int(4)];
    let e_b = [Word::int(5), Word::int(6), Word::int(7), Word::int(8)];
    // SAFETY: Immediate integer words on live `env_tight.heap`.
    let t_a = unsafe { env_tight.heap.alloc_tuple(&e_a).expect("ta") };
    // SAFETY: Immediate integer words on live `env_tight.heap`.
    let t_b = unsafe { env_tight.heap.alloc_tuple(&e_b).expect("tb") };
    let env_two = [t_a, t_b];
    let pass_fns: [DagChunkFn; 2] = [chunk_passthrough, chunk_passthrough];
    let (two_offs, two_kind, two_a, two_b) =
        ([0u32, 2, 4], [0u8, 0, 0, 0], [0u32, 1, 0, 1], [0u32; 4]);
    let two_desc = RtDagScheduleDesc {
        chunk_fns: pass_fns.as_ptr(),
        input_offsets: two_offs.as_ptr(),
        input_src_kind: two_kind.as_ptr(),
        input_src_a: two_a.as_ptr(),
        input_src_b: two_b.as_ptr(),
        total_inputs: 4,
        out_count: 1,
        ..dag_desc
    };
    let mut two_out = [Word::int(9)];
    // SAFETY: Valid `env_tight`, `two_desc`, `env_two`, `two_out`.
    let two_st = unsafe {
        zed_rt_dag_schedule_run(
            &mut env_tight,
            &two_desc,
            env_two.as_ptr(),
            2,
            two_out.as_mut_ptr(),
            1,
        )
    };
    assert_eq!(two_st, Word::atom(builtin_atom::ALLOC_FAILED));
    assert_eq!(two_out[0], Word::unit());
    // SAFETY: `t_a` and `t_b` were allocated on `env_tight.heap`.
    let _ = unsafe { env_tight.heap.dec_rc(t_a) };
    // SAFETY: `t_b` was allocated on `env_tight.heap`.
    let _ = unsafe { env_tight.heap.dec_rc(t_b) };
    assert_eq!(env_tight.heap.live_objects(), 0);

    // 5. Reserved INTERNAL_RAT_TAG (`u32::MAX - 1`) is NOT misclassified as a failure atom,
    //    and compound heap values clone cleanly across DAG chunks (`dag_exec_clone.rs`).
    let rat_lanes: [ParBoolLaneFn; 2] = [lane_alloc_internal_rat, lane_const_42];
    let mut rat_outs = [Word::unit(); 2];
    // SAFETY: Valid `ctx`, `rat_lanes`, `rat_outs`.
    let rst = unsafe {
        zed_rt_par_fork_all(
            &mut ctx,
            rat_lanes.as_ptr(),
            2,
            std::ptr::null(),
            0,
            rat_outs.as_mut_ptr(),
        )
    };
    assert_eq!(rst, Word::unit());
    assert_eq!(rat_outs[1], Word::int(42));
    // SAFETY: `rat_outs[0]` was materialized onto `ctx.heap`.
    let _ = unsafe { ctx.heap.dec_rc(rat_outs[0]) };
    assert_eq!(ctx.heap.live_objects(), 0);

    let rich_fns: [DagChunkFn; 2] = [chunk_make_rich_heap, chunk_passthrough];
    let r_offs = [0u32, 0, 1];
    let r_kind = [1u8];
    let r_a = [0u32];
    let r_b = [0u32];
    let r_oc = [1u32];
    let r_or = [0u32];
    let rich_desc = RtDagScheduleDesc {
        chunk_fns: rich_fns.as_ptr(),
        chunk_count: 2,
        chunk_heft_ranks: fuel_ranks.as_ptr(),
        edge_from: f_eu.as_ptr(),
        edge_to: f_ev.as_ptr(),
        edge_count: 1,
        input_offsets: r_offs.as_ptr(),
        input_src_kind: r_kind.as_ptr(),
        input_src_a: r_a.as_ptr(),
        input_src_b: r_b.as_ptr(),
        total_inputs: 1,
        chunk_result_counts: f_rc.as_ptr(),
        out_src_chunk: r_oc.as_ptr(),
        out_src_ridx: r_or.as_ptr(),
        out_count: 1,
    };
    let mut rich_out = [Word::unit()];
    // SAFETY: Valid `ctx`, `rich_desc`, `rich_out`.
    let rch_st = unsafe {
        zed_rt_dag_schedule_run(
            &mut ctx,
            &rich_desc,
            std::ptr::null(),
            0,
            rich_out.as_mut_ptr(),
            1,
        )
    };
    assert_eq!(rch_st, Word::unit());
    // SAFETY: `rich_out[0]` was materialized onto `ctx.heap`.
    let _ = unsafe { ctx.heap.dec_rc(rich_out[0]) };
    assert_eq!(ctx.heap.live_objects(), 0);
}

#[test]
#[expect(unsafe_code, reason = "exercises C-ABI SpeculativeSelect entrypoint")]
fn p0_2_spec_select_heap_cond_zero_leak_and_parent_tok_cancel_all_paths() {
    // 1. Heap-allocated Str condition fails with TYPE_MISMATCH and live_objects() == 0
    //    on BOTH serial (`spec_arm_mask == 0`) AND parallel (`spec_arm_mask == 0b11`) paths.
    let mut ctx = RtContext::default();
    let lanes: [ParBoolLaneFn; 3] = [lane_alloc_str, lane_const_42, lane_const_42];
    // SAFETY: Valid `ctx` and `lanes`.
    let ser = unsafe {
        zed_rt_par_fork_spec_select(&mut ctx, lanes.as_ptr(), 3, 0, 25, std::ptr::null(), 0)
    };
    assert_eq!(ser, Word::atom(builtin_atom::TYPE_MISMATCH));
    assert_eq!(ctx.heap.live_objects(), 0);

    // SAFETY: Valid `ctx` and `lanes`.
    let par = unsafe {
        zed_rt_par_fork_spec_select(&mut ctx, lanes.as_ptr(), 3, 0b11, 25, std::ptr::null(), 0)
    };
    assert_eq!(par, Word::atom(builtin_atom::TYPE_MISMATCH));
    assert_eq!(ctx.heap.live_objects(), 0);

    // 2. Pre-cancelled `parent_tok` cancels immediately on serial fallback paths
    //    (`!allows_speculation` AND `masked_arms.is_empty()`), executing zero arms.
    let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(2, 1)).expect("sched");
    let pre_can = CancelToken::new();
    pre_can.cancel();
    let calls = AtomicUsize::new(0);
    let mut sink: Vec<u32> = Vec::new();

    let pol_no_spec = SpecPolicyRuntime {
        no_speculate: true,
        spec_arm_mask: 0b11,
        ..SpecPolicyRuntime::default()
    };
    let (out1, _) = eval_speculative_select(
        2,
        pol_no_spec,
        &sched,
        Some(&pre_can),
        |_| {
            calls.fetch_add(1, Ordering::AcqRel);
            SpecBranchResult::Ok(0usize)
        },
        |_, _, _| {
            calls.fetch_add(1, Ordering::AcqRel);
            SpecBranchResult::<u32, u32>::Ok(1)
        },
        &mut sink,
    );
    assert_eq!(out1, ParForkOutcome::Cancelled);

    let pol_zero_mask = SpecPolicyRuntime {
        no_speculate: false,
        spec_arm_mask: 0,
        ..SpecPolicyRuntime::default()
    };
    let (out2, _) = eval_speculative_select(
        2,
        pol_zero_mask,
        &sched,
        Some(&pre_can),
        |_| {
            calls.fetch_add(1, Ordering::AcqRel);
            SpecBranchResult::Ok(0usize)
        },
        |_, _, _| {
            calls.fetch_add(1, Ordering::AcqRel);
            SpecBranchResult::<u32, u32>::Ok(1)
        },
        &mut sink,
    );
    assert_eq!(out2, ParForkOutcome::Cancelled);
    assert_eq!(calls.load(Ordering::Acquire), 0);

    // 2b. Pre-cancelled `parent_tok` cancels `eval_par_fork_all` and parallel `eval_speculative_select`.
    let all_can: ParForkOutcome<u32, u32> =
        eval_par_fork_all(2, &sched, Some(&pre_can), |_, _, _| {
            calls.fetch_add(1, Ordering::AcqRel);
            SpecBranchResult::Ok(1)
        });
    assert_eq!(all_can, ParForkOutcome::Cancelled);
    let pol_par = SpecPolicyRuntime {
        no_speculate: false,
        spec_arm_mask: 0b11,
        ..SpecPolicyRuntime::default()
    };
    let (out_par_can, _) = eval_speculative_select(
        2,
        pol_par,
        &sched,
        Some(&pre_can),
        |_| SpecBranchResult::Ok(0usize),
        |_, _, _| SpecBranchResult::<u32, u32>::Ok(1),
        &mut sink,
    );
    assert_eq!(out_par_can, ParForkOutcome::Cancelled);
    assert_eq!(calls.load(Ordering::Acquire), 0);

    // 2c. Branch returning Cancelled without parent cancel (`any_cancelled == true`) AND
    //     parallel SpeculativeSelect winner arm returning Cancelled -> retried -> Err/Cancelled.
    let any_can: ParForkOutcome<u32, u32> = eval_par_fork_all(2, &sched, None, |idx, _, _| {
        if idx == 0 {
            SpecBranchResult::Cancelled
        } else {
            SpecBranchResult::Ok(1)
        }
    });
    assert_eq!(any_can, ParForkOutcome::Cancelled);
    let attempts = AtomicUsize::new(0);
    let (out_retry_err, _) = eval_speculative_select(
        2,
        pol_par,
        &sched,
        None,
        |_| SpecBranchResult::Ok(0usize),
        |arm_idx, _, _| {
            if arm_idx == 0 && attempts.fetch_add(1, Ordering::AcqRel) == 0 {
                SpecBranchResult::Cancelled
            } else {
                SpecBranchResult::<u32, u32>::Err(77)
            }
        },
        &mut sink,
    );
    assert_eq!(out_retry_err, ParForkOutcome::Failure(77));
    let (out_retry_can, _) = eval_speculative_select(
        2,
        pol_par,
        &sched,
        None,
        |_| SpecBranchResult::Ok(0usize),
        |_, _, _| SpecBranchResult::<u32, u32>::Cancelled,
        &mut sink,
    );
    assert_eq!(out_retry_can, ParForkOutcome::Cancelled);

    // 3. Cancelling `parent_tok` during `cond_fn` before unmasked arm retry prevents `run_arm_direct`.
    let mid_can = CancelToken::new();
    let mid_can_c = mid_can.clone();
    let unmasked_arm_ran = AtomicBool::new(false);
    let pol_arm0_only = SpecPolicyRuntime {
        no_speculate: false,
        spec_arm_mask: 0b01,
        ..SpecPolicyRuntime::default()
    };
    let (out3, _) = eval_speculative_select(
        2,
        pol_arm0_only,
        &sched,
        Some(&mid_can),
        move |_| {
            mid_can_c.cancel();
            SpecBranchResult::Ok(1usize)
        },
        |arm_idx, _, _| {
            if arm_idx == 1 {
                unmasked_arm_ran.store(true, Ordering::Release);
            }
            SpecBranchResult::<u32, u32>::Ok(99)
        },
        &mut sink,
    );
    assert_eq!(out3, ParForkOutcome::Cancelled);
    assert!(!unmasked_arm_ran.load(Ordering::Acquire));

    // 4. Cancelling `parent_tok` during `cond_fn` on serial fallback (`no_speculate: true`)
    //    prevents arm execution and returns `ParForkOutcome::Cancelled`.
    let ser_can = CancelToken::new();
    let ser_can_c = ser_can.clone();
    let ser_arm_ran = AtomicBool::new(false);
    let (out4, _) = eval_speculative_select(
        2,
        pol_no_spec,
        &sched,
        Some(&ser_can),
        move |_| {
            ser_can_c.cancel();
            SpecBranchResult::Ok(0usize)
        },
        |_, _, _| {
            ser_arm_ran.store(true, Ordering::Release);
            SpecBranchResult::<u32, u32>::Ok(1)
        },
        &mut sink,
    );
    assert_eq!(out4, ParForkOutcome::Cancelled);
    assert!(!ser_arm_ran.load(Ordering::Acquire));
    sched.shutdown();
}

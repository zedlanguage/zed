//! Regression and branch-coverage tests for `SharedMemBudget` partitioning and
//! speculative headroom accounting across `ParFork`, `SpeculativeSelect`,
//! `DagSchedule`, and `ParBool`.

use std::error::Error;
use std::sync::Barrier;

use zed_rt::cancel_group_abi::{ParBoolLaneFn, zed_rt_par_bool_run};
use zed_rt::{
    DagChunkFn, RtContext, RtDagScheduleDesc, Word, builtin_atom, zed_rt_dag_schedule_run,
    zed_rt_par_fork_all, zed_rt_par_fork_spec_select,
};

type TestRes = Result<(), Box<dyn Error>>;

#[expect(
    unsafe_code,
    reason = "C-ABI test lane allocating env-specified byte buffer"
)]
unsafe extern "C" fn lane_alloc_bytes(
    ctx: *mut RtContext,
    env_ptr: *const Word,
    _cancel: *const u8,
) -> Word {
    // SAFETY: Test passes valid exclusive `ctx` and `env_ptr` with 1 integer `Word`.
    let (c, n) = unsafe { (&mut *ctx, (*env_ptr).as_int().unwrap_or(0)) };
    let len = usize::try_from(n).unwrap_or(0);
    let buf = vec![0x5Au8; len];
    c.heap
        .alloc_bytes(&buf)
        .unwrap_or(Word::atom(builtin_atom::ALLOC_FAILED))
}

#[expect(
    unsafe_code,
    reason = "C-ABI test condition lane returning integer arm 0"
)]
unsafe extern "C" fn cond_arm_zero_slow(
    _ctx: *mut RtContext,
    _env_ptr: *const Word,
    _cancel: *const u8,
) -> Word {
    std::thread::yield_now();
    Word::int(0)
}

#[expect(
    unsafe_code,
    reason = "C-ABI test ParBool lane holding bytes across barrier"
)]
unsafe extern "C" fn par_bool_hold_bytes_at_barrier(
    ctx: *mut RtContext,
    env_ptr: *const Word,
    _cancel: *const u8,
) -> Word {
    // SAFETY: Test passes `[byte_len, barrier_addr]` in `env_ptr[0..2]`.
    let (c, n, bar_addr) = unsafe {
        (
            &mut *ctx,
            (*env_ptr).as_int().unwrap_or(0),
            (*env_ptr.add(1)).payload() as usize,
        )
    };
    let len = usize::try_from(n).unwrap_or(0);
    let buf = vec![0xA5u8; len];
    let w = match c.heap.alloc_bytes(&buf) {
        Ok(word) => word,
        Err(_) => {
            if bar_addr != 0 {
                let bar = std::ptr::with_exposed_provenance::<Barrier>(bar_addr);
                // SAFETY: `bar` points to a live stack `Barrier` outliving `zed_rt_par_bool_run`.
                let _ = unsafe { (&*bar).wait() };
            }
            return Word::atom(builtin_atom::ALLOC_FAILED);
        }
    };
    if bar_addr != 0 {
        let bar = std::ptr::with_exposed_provenance::<Barrier>(bar_addr);
        // SAFETY: `bar` points to a live stack `Barrier` outliving `zed_rt_par_bool_run`.
        let _ = unsafe { (&*bar).wait() };
    }
    // SAFETY: `w` was freshly allocated on `c.heap` above.
    let _ = unsafe { c.heap.dec_rc(w) };
    Word::bool(true)
}

#[expect(unsafe_code, reason = "C-ABI test DagSchedule chunk allocating bytes")]
unsafe extern "C" fn dag_chunk_alloc(
    ctx: *mut RtContext,
    in_ptr: *const Word,
    _cancel: *const u8,
    out_ptr: *mut Word,
) -> Word {
    // SAFETY: Test passes 1 input `Word` (`byte_len`) and 1 output `Word` slot.
    let (c, n) = unsafe { (&mut *ctx, (*in_ptr).as_int().unwrap_or(0)) };
    let len = usize::try_from(n).unwrap_or(0);
    let buf = vec![0x3Cu8; len];
    match c.heap.alloc_bytes(&buf) {
        Ok(w) => {
            // SAFETY: `out_ptr` has capacity 1.
            unsafe { *out_ptr = w };
            Word::unit()
        }
        Err(_) => Word::atom(builtin_atom::ALLOC_FAILED),
    }
}

#[test]
fn par_fork_all_enforces_shared_memory_budget_across_lanes() -> TestRes {
    let lanes: [ParBoolLaneFn; 4] = [
        lane_alloc_bytes,
        lane_alloc_bytes,
        lane_alloc_bytes,
        lane_alloc_bytes,
    ];
    let env = [Word::int(4_096)];

    // 4 * 4 KiB = 16 KiB > 10_000-byte shared budget -> must fail closed with `ALLOC_FAILED`.
    let mut tight_ctx = RtContext::with_limits(256, 10_000);
    let mut outs = [Word::unit(); 4];
    #[expect(
        unsafe_code,
        reason = "calling C-ABI zed_rt_par_fork_all on valid stack slices"
    )]
    // SAFETY: `tight_ctx`, `lanes`, `env`, and `outs` are valid and exclusively owned.
    let tight_res = unsafe {
        zed_rt_par_fork_all(
            &raw mut tight_ctx,
            lanes.as_ptr(),
            lanes.len(),
            env.as_ptr(),
            env.len(),
            outs.as_mut_ptr(),
        )
    };
    assert_eq!(tight_res, Word::atom(builtin_atom::ALLOC_FAILED));
    assert_eq!(tight_ctx.heap.live_objects(), 0);

    // Under a 40_000-byte shared budget, all 4 lanes succeed and materialize cleanly.
    let mut ample_ctx = RtContext::with_limits(256, 40_000);
    #[expect(
        unsafe_code,
        reason = "calling C-ABI zed_rt_par_fork_all on valid stack slices"
    )]
    // SAFETY: `ample_ctx`, `lanes`, `env`, and `outs` are valid and exclusively owned.
    let ok_res = unsafe {
        zed_rt_par_fork_all(
            &raw mut ample_ctx,
            lanes.as_ptr(),
            lanes.len(),
            env.as_ptr(),
            env.len(),
            outs.as_mut_ptr(),
        )
    };
    assert_eq!(ok_res, Word::unit());
    for w in outs {
        #[expect(
            unsafe_code,
            reason = "releasing materialized output words on ample_ctx"
        )]
        // SAFETY: Every `w` in `outs` was materialized onto `ample_ctx.heap`.
        unsafe {
            ample_ctx.heap.dec_rc(w)?;
        }
    }
    assert_eq!(ample_ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn spec_select_caps_speculative_headroom_and_retries_winner_under_full_budget() -> TestRes {
    let lanes: [ParBoolLaneFn; 3] = [cond_arm_zero_slow, lane_alloc_bytes, lane_alloc_bytes];

    // 25% headroom of 16_384 = 4_096 bytes. Winning arm 0 needs ~8_300 bytes (> 4_096 spec cap,
    // <= 16_384 full budget): must retry lazily under full budget and succeed!
    let mut ctx_retry = RtContext::with_limits(256, 16_384);
    let env_fit = [Word::int(8_192)];
    #[expect(
        unsafe_code,
        reason = "calling C-ABI zed_rt_par_fork_spec_select on valid slices"
    )]
    // SAFETY: Valid `ctx_retry`, `lanes` (`len == 3`), and `env_fit`.
    let w_ok = unsafe {
        zed_rt_par_fork_spec_select(
            &raw mut ctx_retry,
            lanes.as_ptr(),
            lanes.len(),
            0b11,
            25,
            env_fit.as_ptr(),
            env_fit.len(),
        )
    };
    assert_ne!(w_ok, Word::atom(builtin_atom::ALLOC_FAILED));
    #[expect(unsafe_code, reason = "releasing selected output word on ctx_retry")]
    // SAFETY: `w_ok` is a live `Word` on `ctx_retry.heap`.
    unsafe {
        ctx_retry.heap.dec_rc(w_ok)?;
    }
    assert_eq!(ctx_retry.heap.live_objects(), 0);

    // Winning arm genuinely exceeding full 16_384-byte budget must still fail closed.
    let mut ctx_oom = RtContext::with_limits(256, 16_384);
    let env_huge = [Word::int(24_576)];
    #[expect(
        unsafe_code,
        reason = "calling C-ABI zed_rt_par_fork_spec_select on valid slices"
    )]
    // SAFETY: Valid `ctx_oom`, `lanes` (`len == 3`), and `env_huge`.
    let w_oom = unsafe {
        zed_rt_par_fork_spec_select(
            &raw mut ctx_oom,
            lanes.as_ptr(),
            lanes.len(),
            0b11,
            25,
            env_huge.as_ptr(),
            env_huge.len(),
        )
    };
    assert_eq!(w_oom, Word::atom(builtin_atom::ALLOC_FAILED));
    assert_eq!(ctx_oom.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn dag_schedule_and_par_bool_enforce_shared_memory_budget() -> TestRes {
    // 1. Two independent DAG chunks each allocating 6_000 bytes exceed a 10_000-byte budget.
    let chunk_fns: [DagChunkFn; 2] = [dag_chunk_alloc, dag_chunk_alloc];
    let ranks: [u64; 2] = [1, 1];
    let in_offs: [u32; 3] = [0, 1, 2];
    let in_kind: [u8; 2] = [0, 0];
    let in_a: [u32; 2] = [0, 0];
    let in_b: [u32; 2] = [0, 0];
    let res_cnts: [u32; 2] = [1, 1];
    let out_ch: [u32; 2] = [0, 1];
    let out_ri: [u32; 2] = [0, 0];
    let desc = RtDagScheduleDesc {
        chunk_fns: chunk_fns.as_ptr(),
        chunk_count: 2,
        chunk_heft_ranks: ranks.as_ptr(),
        edge_from: std::ptr::null(),
        edge_to: std::ptr::null(),
        edge_count: 0,
        input_offsets: in_offs.as_ptr(),
        input_src_kind: in_kind.as_ptr(),
        input_src_a: in_a.as_ptr(),
        input_src_b: in_b.as_ptr(),
        total_inputs: 2,
        chunk_result_counts: res_cnts.as_ptr(),
        out_src_chunk: out_ch.as_ptr(),
        out_src_ridx: out_ri.as_ptr(),
        out_count: 2,
    };
    let env_dag = [Word::int(6_000)];
    let mut dag_ctx = RtContext::with_limits(256, 10_000);
    let mut dag_outs = [Word::unit(); 2];
    #[expect(
        unsafe_code,
        reason = "calling C-ABI zed_rt_dag_schedule_run on valid stack desc"
    )]
    // SAFETY: `dag_ctx`, `desc`, `env_dag`, and `dag_outs` are valid for the duration of the call.
    let dag_res = unsafe {
        zed_rt_dag_schedule_run(
            &raw mut dag_ctx,
            &raw const desc,
            env_dag.as_ptr(),
            env_dag.len(),
            dag_outs.as_mut_ptr(),
            dag_outs.len(),
        )
    };
    assert_eq!(dag_res, Word::atom(builtin_atom::ALLOC_FAILED));
    assert_eq!(dag_ctx.heap.live_objects(), 0);

    // 2. Two concurrent ParBool lanes holding 6_000 bytes simultaneously at a barrier
    //    exceed a 10_000-byte parent budget.
    let workers = zed_rt::resolve_executor_workers(0, None, 2, 2, 2, 4).min(2);
    if workers >= 2 {
        let barrier = Barrier::new(2);
        let bar_addr = (&raw const barrier).expose_provenance();
        let bar_word = Word::int(bar_addr as i64);
        let pb_lanes: [ParBoolLaneFn; 2] = [
            par_bool_hold_bytes_at_barrier,
            par_bool_hold_bytes_at_barrier,
        ];
        let pb_env = [Word::int(6_000), bar_word];
        let mut pb_ctx = RtContext::with_limits(256, 10_000);
        #[expect(
            unsafe_code,
            reason = "calling C-ABI zed_rt_par_bool_run on valid stack slices"
        )]
        // SAFETY: `pb_ctx`, `pb_lanes`, and `pb_env` (including `barrier`) outlive the call.
        let pb_res = unsafe {
            zed_rt_par_bool_run(
                &raw mut pb_ctx,
                0,
                pb_lanes.as_ptr(),
                pb_lanes.len(),
                pb_env.as_ptr(),
                pb_env.len(),
            )
        };
        assert_eq!(pb_res, Word::atom(builtin_atom::ALLOC_FAILED));
        assert_eq!(pb_ctx.heap.live_objects(), 0);
    }
    Ok(())
}

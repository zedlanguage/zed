//! C-ABI runtime entrypoint bridging Cranelift JIT/AOT `NodeKind::DagSchedule`
//! lowering with [`crate::dag_exec::execute_dag_parallel`] (`R7-02b/par-fork-plan`).

use std::sync::{Arc, Mutex};

use crate::abi::{ctx_mut, slice_from_raw, slice_from_raw_mut};
use crate::cancel_group::{CancelToken, lock_unpoison};
use crate::cancel_group_abi::PAR_BOOL_CANCELLED_ATOM;
use crate::cancel_group_clone::{ClonedWord, materialize_word, snapshot_word};
use crate::dag_exec::schedule::execute_dag_serial_state;
use crate::dag_exec::{
    DagChunkOutcome, DagExecFailure, DagExecPlan, DagExecScratch, execute_dag_parallel,
};
use crate::dag_exec_abi::{
    is_failure_word, make_lane_ctx_shared, materialize_outputs_atomic, pool_worker_count,
};
use crate::dag_exec_clone::dup_cloned_word;
use crate::heap::budget::{BudgetHold, SharedMemBudget};
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom};

/// C-ABI signature of one compiled Cranelift `DagSchedule` chunk thunk:
/// `(ctx, chunk_inputs_ptr, cancel_flag_ptr, chunk_outputs_ptr) -> Word`.
///
/// Writes `result_count` owned [`Word`]s into `chunk_outputs_ptr` and returns
/// `Word::unit()` on success, or returns a failure atom on error.
pub type DagChunkFn =
    unsafe extern "C" fn(*mut RtContext, *const Word, *const u8, *mut Word) -> Word;

/// C-ABI descriptor passed to [`zed_rt_dag_schedule_run`].
#[repr(C)]
pub struct RtDagScheduleDesc {
    /// Compiled chunk thunk pointers (`chunk_count` entries).
    pub chunk_fns: *const DagChunkFn,
    /// Number of chunks (`>= 2`).
    pub chunk_count: usize,
    /// Per-chunk HEFT upward rank (`chunk_count` entries).
    pub chunk_heft_ranks: *const u64,
    /// Edge source chunk indices (`edge_count` entries).
    pub edge_from: *const u32,
    /// Edge destination chunk indices (`edge_count` entries).
    pub edge_to: *const u32,
    /// Number of transitive-reduced dependency edges.
    pub edge_count: usize,
    /// CSR offsets into `input_src_*` (`chunk_count + 1` entries).
    pub input_offsets: *const u32,
    /// Input source kinds (`0` = outer input, `1` = producer chunk output).
    pub input_src_kind: *const u8,
    /// Input source index A (`outer_slot` or `producer_chunk`).
    pub input_src_a: *const u32,
    /// Input source index B (`0` or `producer_result_idx`).
    pub input_src_b: *const u32,
    /// Total length of `input_src_*` arrays.
    pub total_inputs: usize,
    /// Per-chunk output count (`chunk_count` entries).
    pub chunk_result_counts: *const u32,
    /// Final schedule output source chunks (`out_count` entries).
    pub out_src_chunk: *const u32,
    /// Final schedule output source result indices (`out_count` entries).
    pub out_src_ridx: *const u32,
    /// Number of final schedule outputs.
    pub out_count: usize,
}

/// Executes a compiled `NodeKind::DagSchedule` partial-order chunk graph over
/// [`crate::heartbeat::HeartbeatScheduler`] using atomic readiness counters and exact DAG-postorder
/// output reclamation, writing `out_len` final [`Word`]s into `out_ptr`.
///
/// # Safety
/// `ctx` must be a valid exclusively-borrowed [`RtContext`]; `desc_ptr` must
/// point to a valid [`RtDagScheduleDesc`] whose arrays remain valid for this
/// call; `env_ptr` must point to `env_len` live atomically-promoted [`Word`]s;
/// `out_ptr` must be writable for `out_len` [`Word`]s.
#[expect(
    unsafe_code,
    reason = "C-ABI DagSchedule partial-order readiness executor"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dag_schedule_run(
    ctx: *mut RtContext,
    desc_ptr: *const RtDagScheduleDesc,
    env_ptr: *const Word,
    env_len: usize,
    out_ptr: *mut Word,
    out_len: usize,
) -> Word {
    // SAFETY: Caller guarantees aligned writable `out_ptr[..out_len]`.
    let Some(out_slice) = (unsafe { slice_from_raw_mut(out_ptr, out_len) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    out_slice.fill(Word::unit());
    if desc_ptr.is_null() || !desc_ptr.is_aligned() {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    }
    // SAFETY: Caller guarantees valid `desc_ptr`, `env_ptr[..env_len]`, and exclusive `ctx`.
    let (desc, Some(env), Some(parent)) =
        (unsafe { (&*desc_ptr, slice_from_raw(env_ptr, env_len), ctx_mut(ctx)) })
    else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if parent.is_cancelled() {
        return Word::atom(PAR_BOOL_CANCELLED_ATOM);
    }
    if desc.out_count != out_len {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    }
    // SAFETY: `desc` sub-arrays are validated for bounds inside `run_dag_desc`.
    unsafe { run_dag_desc(parent, desc, env, out_slice) }
}

struct DagDescSlices<'a> {
    fns: &'a [DagChunkFn],
    ranks: &'a [u64],
    efrom: &'a [u32],
    eto: &'a [u32],
    in_offs: &'a [u32],
    in_kind: &'a [u8],
    in_a: &'a [u32],
    in_b: &'a [u32],
    res_cnts: &'a [u32],
    out_ch: &'a [u32],
    out_ri: &'a [u32],
}

#[expect(
    unsafe_code,
    reason = "unpacking validated C-ABI RtDagScheduleDesc slices"
)]
unsafe fn unpack_dag_desc(desc: &RtDagScheduleDesc) -> Option<DagDescSlices<'_>> {
    let n = desc.chunk_count;
    // SAFETY: Caller guarantees every pointer/length pair in `RtDagScheduleDesc` is valid for `'a`.
    unsafe {
        Some(DagDescSlices {
            fns: slice_from_raw(desc.chunk_fns, n)?,
            ranks: slice_from_raw(desc.chunk_heft_ranks, n)?,
            efrom: slice_from_raw(desc.edge_from, desc.edge_count)?,
            eto: slice_from_raw(desc.edge_to, desc.edge_count)?,
            in_offs: slice_from_raw(desc.input_offsets, n + 1)?,
            in_kind: slice_from_raw(desc.input_src_kind, desc.total_inputs)?,
            in_a: slice_from_raw(desc.input_src_a, desc.total_inputs)?,
            in_b: slice_from_raw(desc.input_src_b, desc.total_inputs)?,
            res_cnts: slice_from_raw(desc.chunk_result_counts, n)?,
            out_ch: slice_from_raw(desc.out_src_chunk, desc.out_count)?,
            out_ri: slice_from_raw(desc.out_src_ridx, desc.out_count)?,
        })
    }
}

fn validate_dag_desc_indices(s: &DagDescSlices<'_>, n: usize, env_len: usize) -> bool {
    let total = s.in_kind.len();
    for cid in 0..n {
        let start = s.in_offs[cid] as usize;
        let end = s.in_offs[cid + 1] as usize;
        if start > end || end > total {
            return false;
        }
        for i in start..end {
            let ok = match s.in_kind[i] {
                0 => (s.in_a[i] as usize) < env_len,
                1 => {
                    let src = s.in_a[i] as usize;
                    src < n && (s.in_b[i] as usize) < (s.res_cnts[src] as usize)
                }
                _ => false,
            };
            if !ok {
                return false;
            }
        }
    }
    for (&ch_raw, &ri_raw) in s.out_ch.iter().zip(s.out_ri) {
        let ch = ch_raw as usize;
        if ch >= n || (ri_raw as usize) >= (s.res_cnts[ch] as usize) {
            return false;
        }
    }
    true
}

#[expect(
    unsafe_code,
    reason = "invoking compiled DagSchedule chunk thunks from validated C-ABI desc"
)]
unsafe fn run_dag_desc(
    parent: &mut RtContext,
    desc: &RtDagScheduleDesc,
    env: &[Word],
    out_slice: &mut [Word],
) -> Word {
    // SAFETY: Caller guarantees validity of `desc` sub-arrays.
    let Some(s) = (unsafe { unpack_dag_desc(desc) }) else {
        out_slice.fill(Word::unit());
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let n = desc.chunk_count;
    if !validate_dag_desc_indices(&s, n, env.len()) {
        out_slice.fill(Word::unit());
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    }
    let edges: Vec<(u32, u32)> = s.efrom.iter().copied().zip(s.eto.iter().copied()).collect();
    let out_chunks: Vec<usize> = s.out_ch.iter().map(|&c| c as usize).collect();
    let Ok(plan) = DagExecPlan::new(n, s.ranks.to_vec(), &edges, out_chunks) else {
        out_slice.fill(Word::unit());
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let workers = pool_worker_count(n);
    if !parent.fuel.is_empty() || workers <= 1 || crate::shared_pool::is_nested_parallel_context() {
        // SAFETY: `s` indices and slices validated above; runs serially on `parent`
        // preserving `@fuel` / `ZED_THREADS=1`.
        return unsafe { run_dag_serial_on_parent(parent, &plan, &s, env, out_slice) };
    }
    let Ok(sched) = crate::shared_pool::shared_pool() else {
        out_slice.fill(Word::unit());
        return Word::atom(builtin_atom::ALLOC_FAILED);
    };
    let _depth = crate::shared_pool::enter_depth_guard();
    let stack_limit = parent.stack.limit();
    let shared_budget = SharedMemBudget::from_heap(&parent.heap);
    let env_snaps: Vec<ClonedWord> = env
        .iter()
        .map(|&w| snapshot_word(&parent.heap, w))
        .collect();
    let chunk_slots: Vec<DagChunkSlot> = (0..n).map(|_| Mutex::new(None)).collect();
    let parent_tok = parent.cancel_token().cloned();

    let run_res = execute_dag_parallel(
        &plan,
        sched,
        parent_tok.as_ref(),
        |cid, tok| {
            run_single_dag_chunk(
                cid,
                &s,
                &env_snaps,
                &chunk_slots,
                stack_limit,
                shared_budget.as_ref(),
                tok,
            )
        },
        |reclaim_cid| {
            *lock_unpoison(&chunk_slots[reclaim_cid]) = None;
        },
    );
    finalize_dag_outputs(parent, run_res, s.out_ch, s.out_ri, &chunk_slots, out_slice)
}

#[expect(
    unsafe_code,
    reason = "single-chunk serial execution on caller RtContext preserving @fuel"
)]
unsafe fn run_serial_dag_chunk(
    p: &mut RtContext,
    cid: usize,
    s: &DagDescSlices<'_>,
    env: &[Word],
    slots: &mut [Option<Vec<Word>>],
) -> DagChunkOutcome<Word> {
    if p.is_cancelled() {
        return DagChunkOutcome::Cancelled;
    }
    let (start, end) = (s.in_offs[cid] as usize, s.in_offs[cid + 1] as usize);
    let mut c_ins = Vec::with_capacity(end - start);
    for i in start..end {
        let w = if s.in_kind[i] == 0 {
            env[s.in_a[i] as usize]
        } else {
            let Some(vec) = slots[s.in_a[i] as usize].as_ref() else {
                return DagChunkOutcome::Err(Word::atom(builtin_atom::TYPE_MISMATCH));
            };
            vec[s.in_b[i] as usize]
        };
        c_ins.push(w);
    }
    let mut c_outs = vec![Word::unit(); s.res_cnts[cid] as usize];
    let flag = p.cancel_flag_ptr();
    let parent_ptr: *mut RtContext = p;
    // SAFETY: Exclusive `parent_ptr`, validated thunk & input/output buffers.
    let status = unsafe { (s.fns[cid])(parent_ptr, c_ins.as_ptr(), flag, c_outs.as_mut_ptr()) };
    if p.is_cancelled() || status == Word::atom(PAR_BOOL_CANCELLED_ATOM) {
        let _ = p.heap.dec_rc_atomic_inner(status);
        for w in c_outs {
            let _ = p.heap.dec_rc_atomic_inner(w);
        }
        return DagChunkOutcome::Cancelled;
    }
    let fail = if is_failure_word(&p.heap, status) {
        Some(status)
    } else {
        c_outs
            .iter()
            .copied()
            .find(|&w| is_failure_word(&p.heap, w))
    };
    if let Some(err_w) = fail {
        let _ = p.heap.inc_rc_atomic_inner(err_w);
        let _ = p.heap.dec_rc_atomic_inner(status);
        for w in c_outs {
            let _ = p.heap.dec_rc_atomic_inner(w);
        }
        return DagChunkOutcome::Err(err_w);
    }
    slots[cid] = Some(c_outs);
    DagChunkOutcome::Ok
}

#[expect(
    unsafe_code,
    reason = "direct serial DagSchedule execution on caller RtContext preserving @fuel"
)]
unsafe fn run_dag_serial_on_parent(
    parent: &mut RtContext,
    plan: &DagExecPlan,
    s: &DagDescSlices<'_>,
    env: &[Word],
    out_slice: &mut [Word],
) -> Word {
    let mut state = (parent, vec![None::<Vec<Word>>; plan.chunk_count()]);
    let mut scratch = DagExecScratch::for_plan(plan);
    let res = execute_dag_serial_state(
        plan,
        &mut scratch,
        &mut state,
        // SAFETY: Single-threaded serial execution on exclusively borrowed `parent`.
        |(p, slots), cid| unsafe { run_serial_dag_chunk(p, cid, s, env, slots) },
        |(p, slots), reclaim_cid| {
            if let Some(ws) = slots[reclaim_cid].take() {
                for w in ws {
                    let _ = p.heap.dec_rc_atomic_inner(w);
                }
            }
        },
    );
    let (parent, slots) = state;
    let ret = match res {
        Ok(()) => {
            for (i, dst) in out_slice.iter_mut().enumerate() {
                if let Some(vec) = slots[s.out_ch[i] as usize].as_ref() {
                    let w = vec[s.out_ri[i] as usize];
                    let _ = parent.heap.inc_rc_atomic_inner(w);
                    *dst = w;
                } else {
                    *dst = Word::unit();
                }
            }
            Word::unit()
        }
        Err(DagExecFailure::Chunk(err_w)) => {
            out_slice.fill(Word::unit());
            err_w
        }
        Err(DagExecFailure::Cancelled) => {
            out_slice.fill(Word::unit());
            Word::atom(PAR_BOOL_CANCELLED_ATOM)
        }
    };
    for ws in slots.into_iter().flatten() {
        for w in ws {
            let _ = parent.heap.dec_rc_atomic_inner(w);
        }
    }
    ret
}

type DagChunkSlot = Mutex<Option<(Vec<ClonedWord>, BudgetHold)>>;

fn materialize_chunk_inputs(
    cid: usize,
    s: &DagDescSlices<'_>,
    env_snaps: &[ClonedWord],
    chunk_slots: &[DagChunkSlot],
    lane_ctx: &mut RtContext,
) -> Result<Vec<Word>, ClonedWord> {
    let (start, end) = (s.in_offs[cid] as usize, s.in_offs[cid + 1] as usize);
    let mut c_ins = Vec::with_capacity(end - start);
    for i in start..end {
        let cw = if s.in_kind[i] == 0 {
            dup_cloned_word(&env_snaps[s.in_a[i] as usize])
        } else {
            let guard = lock_unpoison(&chunk_slots[s.in_a[i] as usize]);
            let Some((vec, _hold)) = guard.as_ref() else {
                for prev in c_ins {
                    let _ = lane_ctx.heap.dec_rc_atomic_inner(prev);
                }
                return Err(ClonedWord::Scalar(Word::atom(builtin_atom::TYPE_MISMATCH)));
            };
            dup_cloned_word(&vec[s.in_b[i] as usize])
        };
        let mw = materialize_word(&mut lane_ctx.heap, cw);
        if mw == Word::atom(builtin_atom::ALLOC_FAILED) {
            for prev in c_ins {
                let _ = lane_ctx.heap.dec_rc_atomic_inner(prev);
            }
            return Err(ClonedWord::Scalar(Word::atom(builtin_atom::ALLOC_FAILED)));
        }
        c_ins.push(mw);
    }
    Ok(c_ins)
}

fn run_single_dag_chunk(
    cid: usize,
    s: &DagDescSlices<'_>,
    env_snaps: &[ClonedWord],
    chunk_slots: &[DagChunkSlot],
    stack_limit: u32,
    shared_budget: Option<&Arc<SharedMemBudget>>,
    tok: &CancelToken,
) -> DagChunkOutcome<ClonedWord> {
    if tok.is_cancelled() {
        return DagChunkOutcome::Cancelled;
    }
    let mut lane_ctx = make_lane_ctx_shared(stack_limit, shared_budget, tok);
    let c_ins = match materialize_chunk_inputs(cid, s, env_snaps, chunk_slots, &mut lane_ctx) {
        Ok(v) => v,
        Err(err) => return DagChunkOutcome::Err(err),
    };
    let rcnt = s.res_cnts[cid] as usize;
    let mut c_outs = vec![Word::unit(); rcnt];
    let flag = lane_ctx.cancel_flag_ptr();
    #[expect(
        unsafe_code,
        reason = "invoking compiled DagSchedule chunk thunk on exclusive lane_ctx"
    )]
    // SAFETY: Exclusive `lane_ctx`, valid thunk `s.fns[cid]`, valid `c_ins`/`c_outs`.
    let status =
        unsafe { (s.fns[cid])(&raw mut lane_ctx, c_ins.as_ptr(), flag, c_outs.as_mut_ptr()) };
    for w in c_ins {
        let _ = lane_ctx.heap.dec_rc_atomic_inner(w);
    }
    if tok.is_cancelled() || status == Word::atom(PAR_BOOL_CANCELLED_ATOM) {
        let _ = lane_ctx.heap.dec_rc_atomic_inner(status);
        for w in c_outs {
            let _ = lane_ctx.heap.dec_rc_atomic_inner(w);
        }
        return DagChunkOutcome::Cancelled;
    }
    let failed_word = if is_failure_word(&lane_ctx.heap, status) {
        Some(status)
    } else {
        c_outs
            .iter()
            .copied()
            .find(|&w| is_failure_word(&lane_ctx.heap, w))
    };
    if let Some(err_w) = failed_word {
        let err_cw = snapshot_word(&lane_ctx.heap, err_w);
        let _ = lane_ctx.heap.dec_rc_atomic_inner(status);
        for w in c_outs {
            let _ = lane_ctx.heap.dec_rc_atomic_inner(w);
        }
        return DagChunkOutcome::Err(err_cw);
    }
    let mut snapped = Vec::with_capacity(rcnt);
    for &w in &c_outs {
        snapped.push(snapshot_word(&lane_ctx.heap, w));
    }
    let hold = lane_ctx.heap.hold_and_release_words(c_outs);
    *lock_unpoison(&chunk_slots[cid]) = Some((snapped, hold));
    DagChunkOutcome::Ok
}

fn finalize_dag_outputs(
    parent: &mut RtContext,
    run_res: Result<(), DagExecFailure<ClonedWord>>,
    out_ch: &[u32],
    out_ri: &[u32],
    chunk_slots: &[DagChunkSlot],
    out_slice: &mut [Word],
) -> Word {
    match run_res {
        Ok(()) => {
            let mut vals = Vec::with_capacity(out_slice.len());
            for (&ch, &ri) in out_ch.iter().zip(out_ri) {
                let guard = lock_unpoison(&chunk_slots[ch as usize]);
                let Some(cw) = guard.as_ref().and_then(|(v, _)| v.get(ri as usize)) else {
                    out_slice.fill(Word::unit());
                    return Word::atom(builtin_atom::TYPE_MISMATCH);
                };
                vals.push(dup_cloned_word(cw));
            }
            for slot in chunk_slots {
                *lock_unpoison(slot) = None;
            }
            materialize_outputs_atomic(&mut parent.heap, vals, out_slice)
        }
        Err(DagExecFailure::Chunk(err_cw)) => {
            for slot in chunk_slots {
                *lock_unpoison(slot) = None;
            }
            out_slice.fill(Word::unit());
            materialize_word(&mut parent.heap, err_cw)
        }
        Err(DagExecFailure::Cancelled) => {
            out_slice.fill(Word::unit());
            Word::atom(PAR_BOOL_CANCELLED_ATOM)
        }
    }
}

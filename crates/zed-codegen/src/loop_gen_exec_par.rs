//! Multi-worker Cranelift JIT execution drivers for 2D stencil, 2D wavefront DP,
//! and parallel patch kernels (`R4-01b/par-seq-upd`).
//!
//! Every `unsafe extern "C" fn` call into finalized Cranelift machine code is
//! guarded by explicit slice-bounds, non-aliasing, and lifetime proofs.

use zed_rt::{
    CellOutcome, HeartbeatScheduler, OwnedWord, RankPatchOutcome, RtHeap, Stencil2DConfig,
    WavefrontError, par_patch_pvec_owned, wavefront_grid_step, wavefront_stencil_2d_step,
};

use crate::CodegenError;
use crate::loop_gen::{LoopExecPlan, LoopGenError};
use crate::loop_gen_emit::{CompiledEntry, CompiledLoopKernel};
use crate::loop_gen_exec::{eval_boundary_cell, eval_interior_cell_via_jit};
use crate::loop_gen_ref::combine_stencil_2d_vertical;

/// Executes Corpus `#26` 2D heat-diffusion 5-point stencil using boundary-unswitched
/// [`wavefront_stencil_2d_step`] + compiled Cranelift horizontal 3-point JIT kernel
/// (`weights = [1, 2, 1], divisor = 1` combined with vertical neighbors) over `sched`.
pub fn exec_stencil_2d_jit(
    kernel: &CompiledLoopKernel,
    sched: Option<&HeartbeatScheduler>,
    rows: usize,
    cols: usize,
    init: &[i64],
    steps: usize,
) -> Result<Vec<i64>, LoopGenError> {
    let (
        CompiledEntry::Stencil1D { interior, boundary },
        LoopExecPlan::Unswitched1DStencil {
            weights, divisor, ..
        },
    ) = (kernel.entry(), kernel.plan().exec_plan)
    else {
        return Err(LoopGenError::InvalidSpec {
            reason: "exec_stencil_2d_jit requires Unswitched1DStencil kernel",
        });
    };
    if kernel.plan().body.is_some() || weights != [1, 2, 1] || divisor != 1 {
        return Err(LoopGenError::InvalidSpec {
            reason: "exec_stencil_2d_jit requires body-less horizontal kernel weights=[1, 2, 1] and divisor=1",
        });
    }
    let Some(total) = rows.checked_mul(cols) else {
        return Err(LoopGenError::InvalidSpec {
            reason: "2D stencil dimensions overflow usize",
        });
    };
    if rows == 0 || cols == 0 || init.len() != total {
        return Err(bad_spec("2D stencil dimensions do not match init buffer"));
    }
    let cfg = Stencil2DConfig {
        rows,
        cols,
        top_halo: 1,
        bottom_halo: 1,
        left_halo: 1,
        right_halo: 1,
    };
    let mut cur = init.to_vec();
    let mut next = vec![0i64; total];
    for wave in 0..steps {
        wavefront_stencil_2d_step(
            sched,
            cfg,
            wave,
            &cur,
            &mut next,
            &|r, c, g| {
                let row_slice = &g[r * cols..(r + 1) * cols];
                match eval_boundary_cell(boundary, row_slice, c) {
                    CellOutcome::Ok(h) => {
                        CellOutcome::Ok(combine_stencil_2d_vertical(h, g, rows, cols, r, c))
                    }
                    CellOutcome::FailAtom(a) => CellOutcome::FailAtom(a),
                }
            },
            &|r, c, g| {
                let row_slice = &g[r * cols..(r + 1) * cols];
                match eval_interior_cell_via_jit(interior, row_slice, c) {
                    CellOutcome::Ok(h) => {
                        CellOutcome::Ok(combine_stencil_2d_vertical(h, g, rows, cols, r, c))
                    }
                    CellOutcome::FailAtom(a) => CellOutcome::FailAtom(a),
                }
            },
        )?;
        std::mem::swap(&mut cur, &mut next);
    }
    Ok(cur)
}

/// Executes Corpus `#3` Levenshtein (or body-bound 2D DP) via skewed anti-diagonal
/// [`wavefront_grid_step`] invoking the compiled native Cranelift `edit2d_cell`
/// kernel across `sched` (`1, 2, 4, 8` workers).
pub fn exec_edit_distance_jit(
    kernel: &CompiledLoopKernel,
    sched: Option<&HeartbeatScheduler>,
    a: &[u8],
    b: &[u8],
) -> Result<i64, LoopGenError> {
    let (CompiledEntry::Wavefront2DEdit(cell_fn), LoopExecPlan::Skewed2DWavefront { schedule, .. }) =
        (kernel.entry(), kernel.plan().exec_plan)
    else {
        return Err(LoopGenError::InvalidSpec {
            reason: "kernel is not Skewed2DWavefront",
        });
    };
    let Some((rows, cols, total)) = a
        .len()
        .checked_add(1)
        .zip(b.len().checked_add(1))
        .and_then(|(r, c)| r.checked_mul(c).map(|t| (r, c, t)))
    else {
        return Err(bad_spec("Wavefront2D grid dimensions overflow usize"));
    };
    let mut grid = vec![0i64; total];
    wavefront_grid_step(sched, rows, cols, schedule, &mut grid, &|r, c, g| {
        #[expect(
            unsafe_code,
            reason = "invoking finalized Cranelift Edit2dCellFn on bounds-checked DP grid and byte slices"
        )]
        // SAFETY: `cell_fn` is owned by `&CompiledLoopKernel`; `r < rows = a.len() + 1` and
        // `c < cols = b.len() + 1`; when `r > 0 && c > 0`, `a[r - 1]`, `b[c - 1]`, and
        // `g[(r-1)*cols + c]`, `g[r*cols + c - 1]`, `g[(r-1)*cols + c - 1]` are all in bounds
        // and completed in strictly earlier wavefronts.
        let v = unsafe {
            cell_fn(
                a.as_ptr(),
                b.as_ptr(),
                g.as_ptr(),
                cols as i64,
                r as i64,
                c as i64,
            )
        };
        CellOutcome::Ok(v)
    })?;
    Ok(grid[a.len() * cols + b.len()])
}

/// Executes a compiled `ParallelPatchUpdate` Cranelift JIT kernel in parallel
/// over `sched` and commits the resulting values atomically into an [`RtHeap`]-backed
/// `PVec` via [`par_patch_pvec_owned`], guaranteeing `heap.live_objects() == 0`
/// on both normal completion and mid-wave failure-atom abort.
pub fn exec_parallel_patch_jit(
    kernel: &CompiledLoopKernel,
    heap: &mut RtHeap,
    sched: Option<&HeartbeatScheduler>,
    input: &[i64],
) -> Result<Vec<i64>, LoopGenError> {
    let CompiledEntry::ParallelPatch(patch_fn) = kernel.entry() else {
        return Err(LoopGenError::InvalidSpec {
            reason: "kernel is not ParallelPatchUpdate",
        });
    };
    let owned_in: Vec<OwnedWord> = input.iter().copied().map(OwnedWord::int).collect();
    let refs: Vec<&OwnedWord> = owned_in.iter().collect();
    let base_vec = heap.alloc_pvec_owned(&refs).map_err(WavefrontError::from)?;
    let indices: Vec<i64> = (0..input.len()).map(|i| i as i64).collect();

    let patched_res = par_patch_pvec_owned(heap, sched, &base_vec, &indices, 0, &|pos, _| {
        let mut one_out = [0i64];
        let mut fail_idx = -1i64;
        #[expect(
            unsafe_code,
            reason = "invoking finalized Cranelift PatchRangeFn on single in-bounds index"
        )]
        // SAFETY: `patch_fn` is owned by `&CompiledLoopKernel`; `pos < input.len()` so
        // `input[pos]` is in bounds for read; `start = pos, end = pos + 1` writes strictly to
        // `one_out[idx - start] == one_out[0]`; `fail_idx` is a valid stack `i64`.
        let atom = unsafe {
            patch_fn(
                input.as_ptr(),
                one_out.as_mut_ptr(),
                pos as i64,
                (pos + 1) as i64,
                &raw mut fail_idx,
            )
        };
        if atom >= 0 {
            CellOutcome::FailAtom(atom as u32)
        } else {
            CellOutcome::Ok(one_out[0])
        }
    });
    let applied = match (
        patched_res.map_err(LoopGenError::from),
        release_owned(heap, base_vec),
    ) {
        (Ok(a), Ok(())) => a,
        (Err(e), _) | (_, Err(e)) => return Err(e),
    };
    let RankPatchOutcome::Applied(patched_vec) = applied else {
        return Err(bad_spec("parallel patch returned out-of-bounds outcome"));
    };
    match (
        read_patched_pvec_ints(heap, &patched_vec),
        release_owned(heap, patched_vec),
    ) {
        (Ok(out), Ok(())) => Ok(out),
        (Err(e), _) | (_, Err(e)) => Err(e),
    }
}

fn bad_spec(reason: &'static str) -> LoopGenError {
    LoopGenError::InvalidSpec { reason }
}

fn release_owned(heap: &mut RtHeap, word: OwnedWord) -> Result<(), LoopGenError> {
    match heap.release(word) {
        Ok(()) => Ok(()),
        Err(e) => Err(LoopGenError::Codegen(CodegenError::Runtime(e.to_string()))),
    }
}

fn read_patched_pvec_ints(
    heap: &RtHeap,
    patched_vec: &OwnedWord,
) -> Result<Vec<i64>, LoopGenError> {
    let vref = patched_vec.as_ref(heap).map_err(WavefrontError::from)?;
    let items = heap
        .inspect_pvec_items(vref)
        .map_err(WavefrontError::from)?;
    items
        .into_iter()
        .map(|w| {
            w.as_int().ok_or(LoopGenError::InvalidSpec {
                reason: "parallel patch output cell is not an integer Word",
            })
        })
        .collect()
}

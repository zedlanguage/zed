//! Safe multi-worker Cranelift JIT execution drivers binding
//! [`CompiledLoopKernel`] to [`HeartbeatScheduler`], [`FrameRing`],
//! [`StencilRing1D`], [`wavefront_grid_step`], [`wavefront_stencil_2d_step`],
//! and [`par_patch_pvec_owned`] (`0` `unsafe`, `R4-01b/par-seq-upd`).

use zed_rt::{
    CellOutcome, FrameRetention, FrameRing, HeartbeatScheduler, OwnedWord, RankPatchOutcome,
    RtHeap, Stencil2DConfig, StencilRing1D, UnswitchedRegions1D, WavefrontError, Word,
    par_patch_pvec_owned, par_stencil_1d_step_unswitched, tile_middle_unswitch_boundaries,
    wavefront_grid_step, wavefront_stencil_2d_step,
};

use crate::loop_gen::{LoopExecPlan, LoopGenError};
use crate::loop_gen_emit::{
    CompiledEntry, CompiledLoopKernel, DirectRingFn, StencilBoundaryFn, StencilInteriorFn,
};
use crate::loop_gen_ref::{check_stencil_threshold, combine_stencil_2d_vertical};

fn run_direct_ring_steps(
    ring: &mut FrameRing,
    heap: &mut RtHeap,
    jit_fn: DirectRingFn,
    sentinels: &[Vec<i64>],
    max_lookback: u32,
    var_count: usize,
    n_steps: usize,
) -> Result<Vec<i64>, WavefrontError> {
    let mut word_buf = vec![Word::int(0); var_count];
    for row in sentinels {
        for (dst, &v) in word_buf.iter_mut().zip(row.iter()) {
            *dst = Word::int(v);
        }
        ring.push_sentinel_scalars(heap, &word_buf)?;
    }
    let mut p1_buf = vec![0i64; var_count];
    let mut pk_buf = vec![0i64; var_count];
    let mut out_buf = vec![0i64; var_count];
    for step in 0..n_steps {
        let p1_words = ring.get_lookback_with_sentinels(1)?;
        let pk_words = ring.get_lookback_with_sentinels(u64::from(max_lookback))?;
        for v in 0..var_count {
            p1_buf[v] = p1_words[v].as_int().unwrap_or(0);
            pk_buf[v] = pk_words[v].as_int().unwrap_or(0);
        }
        let _ = jit_fn(
            p1_buf.as_ptr(),
            pk_buf.as_ptr(),
            out_buf.as_mut_ptr(),
            step as i64,
            var_count as i64,
        );
        for v in 0..var_count {
            word_buf[v] = Word::int(out_buf[v]);
        }
        ring.push_scalars(heap, &word_buf)?;
    }
    Ok(if n_steps == 0 {
        sentinels[sentinels.len() - 1].clone()
    } else {
        out_buf
    })
}

/// Executes a compiled `DirectRingBuffer` Cranelift JIT kernel backed by
/// [`FrameRing`] (`FixedRing(k)`) and preloaded negative boundary sentinels
/// (`frames[-1]`, `frames[-2]`, ...), guaranteeing `heap.live_objects() == 0`
/// on both normal completion and error paths.
pub fn exec_direct_ring_jit(
    kernel: &CompiledLoopKernel,
    heap: &mut RtHeap,
    sentinels: &[Vec<i64>],
    n_steps: usize,
) -> Result<Vec<i64>, LoopGenError> {
    let (
        CompiledEntry::DirectRing(jit_fn),
        LoopExecPlan::DirectRingBuffer {
            var_count,
            max_lookback,
            ..
        },
    ) = (kernel.entry(), kernel.plan().exec_plan)
    else {
        return Err(LoopGenError::InvalidSpec {
            reason: "kernel is not DirectRingBuffer",
        });
    };
    let k = max_lookback as usize;
    if sentinels.len() < k || sentinels.iter().any(|r| r.len() != var_count) {
        return Err(LoopGenError::InvalidSpec {
            reason: "sentinel rows do not match DirectRingBuffer lookback/var_count",
        });
    }
    let mut ring = FrameRing::new(FrameRetention::FixedRing(max_lookback), var_count)
        .map_err(WavefrontError::from)?;
    let res = run_direct_ring_steps(
        &mut ring,
        heap,
        jit_fn,
        sentinels,
        max_lookback,
        var_count,
        n_steps,
    );
    let rel = ring.release_into(heap).map_err(WavefrontError::from);
    let out = res?;
    rel?;
    Ok(out)
}

fn eval_boundary_range_serial(
    boundary: StencilBoundaryFn,
    range: std::ops::Range<usize>,
    wave: usize,
    fail_threshold: Option<(i64, u32)>,
    prev_ro: &[i64],
    next_i64: &mut [i64],
) -> Result<(), LoopGenError> {
    let width = prev_ro.len() as i64;
    for i in range {
        let val = boundary(prev_ro.as_ptr(), width, i as i64);
        match check_stencil_threshold(val, fail_threshold) {
            CellOutcome::Ok(v) => next_i64[i] = v,
            CellOutcome::FailAtom(atom_id) => {
                return Err(LoopGenError::Wavefront(WavefrontError::FailureAtom {
                    wave,
                    cell_idx: i,
                    atom_id,
                }));
            }
        }
    }
    Ok(())
}

fn run_stencil_1d_serial_step(
    interior: StencilInteriorFn,
    boundary: StencilBoundaryFn,
    regs: &UnswitchedRegions1D,
    wave: usize,
    fail_threshold: Option<(i64, u32)>,
    prev_ro: &[i64],
    next_i64: &mut [i64],
) -> Result<(), LoopGenError> {
    eval_boundary_range_serial(
        boundary,
        regs.left.clone(),
        wave,
        fail_threshold,
        prev_ro,
        next_i64,
    )?;
    if !regs.middle.is_empty() {
        let mut fail_idx: i64 = -1;
        let atom = interior(
            prev_ro.as_ptr(),
            next_i64.as_mut_ptr(),
            regs.middle.start as i64,
            regs.middle.end as i64,
            &raw mut fail_idx,
        );
        if atom >= 0 {
            return Err(LoopGenError::Wavefront(WavefrontError::FailureAtom {
                wave,
                cell_idx: fail_idx.max(0) as usize,
                atom_id: atom as u32,
            }));
        }
    }
    eval_boundary_range_serial(
        boundary,
        regs.right.clone(),
        wave,
        fail_threshold,
        prev_ro,
        next_i64,
    )
}

/// Executes ONE steady-state generation of a compiled `Unswitched1DStencil`
/// Cranelift JIT kernel directly into `ring` + pre-allocated `prev_i64`/`next_i64`
/// buffers with **zero heap allocations (`0 -> 0` B `ExpectZero`)**!
pub fn exec_stencil_1d_step_in_ring(
    kernel: &CompiledLoopKernel,
    ring: &mut StencilRing1D,
    heap: &mut RtHeap,
    sched: Option<&HeartbeatScheduler>,
    prev_i64: &mut [i64],
    next_i64: &mut [i64],
) -> Result<(), LoopGenError> {
    let (
        CompiledEntry::Stencil1D { interior, boundary },
        LoopExecPlan::Unswitched1DStencil {
            width,
            halo,
            fail_threshold,
            ..
        },
    ) = (kernel.entry(), kernel.plan().exec_plan)
    else {
        return Err(LoopGenError::InvalidSpec {
            reason: "kernel is not Unswitched1DStencil",
        });
    };
    if prev_i64.len() != width || next_i64.len() != width || ring.width() != width {
        return Err(LoopGenError::InvalidSpec {
            reason: "1D stencil buffer width mismatch",
        });
    }
    let latest = ring.ring().latest_frame().map_err(WavefrontError::from)?;
    for (dst, &w) in prev_i64.iter_mut().zip(latest.iter()) {
        *dst = w.as_int().unwrap_or(0);
    }
    let prev_ro: &[i64] = prev_i64;
    let wave = ring.ring().total_committed().saturating_sub(1) as usize;
    let eff_left = halo.left_halo.max(1);
    let eff_right = halo.right_halo.max(1);
    let eff_halo = zed_rt::StencilHalo1D {
        max_lookback: halo.max_lookback,
        left_halo: eff_left,
        right_halo: eff_right,
    };
    let regs = tile_middle_unswitch_boundaries(width, eff_left, eff_right);

    if sched.is_none() || regs.middle.len() < zed_rt::PAR_CELL_THRESHOLD {
        run_stencil_1d_serial_step(
            interior,
            boundary,
            &regs,
            wave,
            fail_threshold,
            prev_ro,
            next_i64,
        )?;
    } else {
        par_stencil_1d_step_unswitched(
            sched,
            next_i64,
            eff_halo,
            wave,
            &|i| {
                let val = boundary(prev_ro.as_ptr(), width as i64, i as i64);
                check_stencil_threshold(val, fail_threshold)
            },
            &|i| eval_interior_cell_via_jit(interior, prev_ro, i),
        )?;
    }

    let next_ro: &[i64] = next_i64;
    ring.step_unswitched(
        heap,
        None,
        &|i, _| CellOutcome::Ok(Word::int(next_ro[i])),
        &|i, _| CellOutcome::Ok(Word::int(next_ro[i])),
    )?;
    Ok(())
}

fn eval_interior_cell_via_jit(
    interior: StencilInteriorFn,
    prev_ro: &[i64],
    i: usize,
) -> CellOutcome<i64> {
    let win_in = [prev_ro[i - 1], prev_ro[i], prev_ro[i + 1]];
    let mut win_out = [0i64; 3];
    let mut fail_idx = -1i64;
    let atom = interior(
        win_in.as_ptr(),
        win_out.as_mut_ptr(),
        1,
        2,
        &raw mut fail_idx,
    );
    if atom >= 0 {
        CellOutcome::FailAtom(atom as u32)
    } else {
        CellOutcome::Ok(win_out[1])
    }
}

/// Executes `steps` generations of Corpus `#26` 1D heat-diffusion stencil using
/// a compiled Cranelift JIT kernel + [`StencilRing1D`] over `sched` (`1, 2, 4, 8` workers),
/// guaranteeing `heap.live_objects() == 0` on both normal completion and failure abort.
pub fn exec_stencil_1d_jit(
    kernel: &CompiledLoopKernel,
    heap: &mut RtHeap,
    sched: Option<&HeartbeatScheduler>,
    init: &[i64],
    steps: usize,
) -> Result<Vec<i64>, LoopGenError> {
    let LoopExecPlan::Unswitched1DStencil { width, halo, .. } = kernel.plan().exec_plan else {
        return Err(LoopGenError::InvalidSpec {
            reason: "kernel is not Unswitched1DStencil",
        });
    };
    if init.len() != width {
        return Err(LoopGenError::InvalidSpec {
            reason: "init row length does not match Unswitched1DStencil width",
        });
    }
    let mut ring = StencilRing1D::new(width, halo.max_lookback.max(2), halo)?;
    let init_words: Vec<Word> = init.iter().copied().map(Word::int).collect();
    ring.push_initial_scalars(heap, &init_words)?;
    let mut prev_i64 = vec![0i64; width];
    let mut next_i64 = vec![0i64; width];
    for _ in 0..steps {
        if let Err(err) = exec_stencil_1d_step_in_ring(
            kernel,
            &mut ring,
            heap,
            sched,
            &mut prev_i64,
            &mut next_i64,
        ) {
            ring.release_into(heap)?;
            return Err(err);
        }
    }
    let out = if steps == 0 { init.to_vec() } else { next_i64 };
    ring.release_into(heap)?;
    Ok(out)
}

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
            weights,
            divisor,
            fail_threshold,
            ..
        },
    ) = (kernel.entry(), kernel.plan().exec_plan)
    else {
        return Err(LoopGenError::InvalidSpec {
            reason: "exec_stencil_2d_jit requires Unswitched1DStencil kernel",
        });
    };
    if weights != [1, 2, 1] || divisor != 1 {
        return Err(LoopGenError::InvalidSpec {
            reason: "exec_stencil_2d_jit requires horizontal kernel weights=[1, 2, 1] and divisor=1",
        });
    }
    let Some(total) = rows.checked_mul(cols) else {
        return Err(LoopGenError::InvalidSpec {
            reason: "2D stencil dimensions overflow usize",
        });
    };
    if rows == 0 || cols == 0 || init.len() != total {
        return Err(LoopGenError::InvalidSpec {
            reason: "2D stencil dimensions do not match init buffer",
        });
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
                let raw = boundary(row_slice.as_ptr(), cols as i64, c as i64);
                match check_stencil_threshold(raw, fail_threshold) {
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

/// Executes Corpus `#3` Levenshtein edit distance via skewed anti-diagonal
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
    let rows = a.len() + 1;
    let cols = b.len() + 1;
    let mut grid = vec![0i64; rows * cols];
    wavefront_grid_step(sched, rows, cols, schedule, &mut grid, &|r, c, g| {
        let v = cell_fn(
            a.as_ptr(),
            b.as_ptr(),
            g.as_ptr(),
            cols as i64,
            r as i64,
            c as i64,
        );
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
        let one_in = [input[pos]];
        let mut one_out = [0i64];
        let mut fail_idx = -1i64;
        let atom = patch_fn(
            one_in.as_ptr(),
            one_out.as_mut_ptr(),
            0,
            1,
            &raw mut fail_idx,
        );
        if atom >= 0 {
            CellOutcome::FailAtom(atom as u32)
        } else {
            CellOutcome::Ok(one_out[0])
        }
    });
    let _ = heap.release(base_vec);

    let RankPatchOutcome::Applied(patched_vec) = patched_res? else {
        return Err(LoopGenError::InvalidSpec {
            reason: "parallel patch returned out-of-bounds outcome",
        });
    };
    let out_res: Result<Vec<i64>, WavefrontError> = (|| {
        let vref = patched_vec.as_ref(heap)?;
        let items = heap.inspect_pvec_items(vref)?;
        Ok(items.into_iter().map(|w| w.as_int().unwrap_or(0)).collect())
    })();
    let _ = heap.release(patched_vec);
    Ok(out_res?)
}

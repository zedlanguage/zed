//! Cranelift JIT execution drivers for `DirectRingBuffer` and 1D stencil
//! kernels (`R4-01b/par-seq-upd`).
//!
//! Every `unsafe extern "C" fn` call into finalized Cranelift machine code is
//! guarded by explicit slice-bounds, non-aliasing, and lifetime proofs.

use zed_rt::{
    CellOutcome, FrameRetention, FrameRing, HeartbeatScheduler, RtHeap, StencilRing1D,
    UnswitchedRegions1D, WavefrontError, Word, par_stencil_1d_step_unswitched,
    tile_middle_unswitch_boundaries,
};

use crate::loop_gen::{LoopExecPlan, LoopGenError};
use crate::loop_gen_emit::{
    CompiledEntry, CompiledLoopKernel, DirectRingFn, StencilBoundaryFn, StencilInteriorFn,
};

#[inline]
pub(crate) fn word_to_i64(word: Word, wave: usize, cell_idx: usize) -> Result<i64, LoopGenError> {
    if let Some(n) = word.as_int() {
        return Ok(n);
    }
    if let Some(atom_id) = word.as_atom() {
        return Err(LoopGenError::Wavefront(WavefrontError::FailureAtom {
            wave,
            cell_idx,
            atom_id,
        }));
    }
    Err(LoopGenError::InvalidSpec {
        reason: "expected scalar int word in loop_gen kernel buffer",
    })
}

pub(crate) fn eval_boundary_cell(
    boundary: StencilBoundaryFn,
    prev_ro: &[i64],
    idx: usize,
) -> CellOutcome<i64> {
    let mut fail_atom: i64 = -1;
    #[expect(
        unsafe_code,
        reason = "invoking finalized Cranelift StencilBoundaryFn on bounds-checked slice"
    )]
    // SAFETY: `boundary` is owned by the live `&CompiledLoopKernel`; `prev_ro` is readable for
    // `prev_ro.len()` `i64` elements with `idx < prev_ro.len()`; `fail_atom` is a valid stack `i64`.
    let val = unsafe {
        boundary(
            prev_ro.as_ptr(),
            prev_ro.len() as i64,
            idx as i64,
            &raw mut fail_atom,
        )
    };
    if fail_atom >= 0 {
        CellOutcome::FailAtom(fail_atom as u32)
    } else {
        CellOutcome::Ok(val)
    }
}

fn run_direct_ring_steps(
    ring: &mut FrameRing,
    heap: &mut RtHeap,
    jit_fn: DirectRingFn,
    sentinels: &[Vec<i64>],
    max_lookback: u32,
    var_count: usize,
    n_steps: usize,
) -> Result<Vec<i64>, LoopGenError> {
    let mut word_buf = vec![Word::int(0); var_count];
    for row in sentinels {
        for (dst, &v) in word_buf.iter_mut().zip(row.iter()) {
            *dst = Word::int(v);
        }
        ring.push_sentinel_scalars(heap, &word_buf)
            .map_err(WavefrontError::from)?;
    }
    let mut p1_buf = vec![0i64; var_count];
    let mut pk_buf = vec![0i64; var_count];
    let mut out_buf = vec![0i64; var_count];
    for step in 0..n_steps {
        let p1_words = ring
            .get_lookback_with_sentinels(1)
            .map_err(WavefrontError::from)?;
        let pk_words = ring
            .get_lookback_with_sentinels(u64::from(max_lookback))
            .map_err(WavefrontError::from)?;
        for v in 0..var_count {
            p1_buf[v] = word_to_i64(p1_words[v], step, v)?;
            pk_buf[v] = word_to_i64(pk_words[v], step, v)?;
        }
        #[expect(
            unsafe_code,
            reason = "invoking finalized Cranelift DirectRingFn on distinct bounds-checked buffers"
        )]
        // SAFETY: `jit_fn` is owned by the live `&CompiledLoopKernel`; `p1_buf`, `pk_buf`, and
        // `out_buf` are distinct allocations each of length `var_count` `i64` elements.
        let _ = unsafe {
            jit_fn(
                p1_buf.as_ptr(),
                pk_buf.as_ptr(),
                out_buf.as_mut_ptr(),
                step as i64,
                var_count as i64,
            )
        };
        for v in 0..var_count {
            word_buf[v] = Word::int(out_buf[v]);
        }
        ring.push_scalars(heap, &word_buf)
            .map_err(WavefrontError::from)?;
    }
    Ok(if n_steps == 0 {
        sentinels[sentinels.len() - 1].clone()
    } else {
        out_buf
    })
}

/// Executes a compiled `DirectRingBuffer` Cranelift JIT kernel backed by
/// [`FrameRing`] (`FixedRing(k)`) and preloaded negative boundary sentinels,
/// guaranteeing `heap.live_objects() == 0` on both normal completion and error paths.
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
    prev_ro: &[i64],
    next_i64: &mut [i64],
) -> Result<(), LoopGenError> {
    for i in range {
        match eval_boundary_cell(boundary, prev_ro, i) {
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
    prev_ro: &[i64],
    next_i64: &mut [i64],
) -> Result<(), LoopGenError> {
    eval_boundary_range_serial(boundary, regs.left.clone(), wave, prev_ro, next_i64)?;
    if !regs.middle.is_empty() {
        let mut fail_idx: i64 = -1;
        #[expect(
            unsafe_code,
            reason = "invoking finalized Cranelift StencilInteriorFn on non-aliasing bounds-checked slices"
        )]
        // SAFETY: `interior` is owned by the live `&CompiledLoopKernel`; `prev_ro` and `next_i64`
        // are distinct slices of equal length `width`; `regs.middle` satisfies `1 <= start <= end <= width - 1`,
        // so `idx - 1`, `idx`, `idx + 1` stay strictly in `0..width`; `fail_idx` is a valid stack `i64`.
        let atom = unsafe {
            interior(
                prev_ro.as_ptr(),
                next_i64.as_mut_ptr(),
                regs.middle.start as i64,
                regs.middle.end as i64,
                &raw mut fail_idx,
            )
        };
        if atom >= 0 {
            return Err(LoopGenError::Wavefront(WavefrontError::FailureAtom {
                wave,
                cell_idx: fail_idx.max(0) as usize,
                atom_id: atom as u32,
            }));
        }
    }
    eval_boundary_range_serial(boundary, regs.right.clone(), wave, prev_ro, next_i64)
}

/// Executes ONE steady-state generation of a compiled `Unswitched1DStencil`
/// Cranelift JIT kernel directly into `ring` + pre-allocated `prev_i64`/`next_i64`
/// buffers with **zero heap allocations (`0 -> 0` B `ExpectZero`)**.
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
        LoopExecPlan::Unswitched1DStencil { width, halo, .. },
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
    let wave = ring.ring().total_committed().saturating_sub(1) as usize;
    let latest = ring.ring().latest_frame().map_err(WavefrontError::from)?;
    for (idx, (dst, &w)) in prev_i64.iter_mut().zip(latest.iter()).enumerate() {
        *dst = word_to_i64(w, wave, idx)?;
    }
    let prev_ro: &[i64] = prev_i64;
    let eff_left = halo.left_halo.max(1);
    let eff_right = halo.right_halo.max(1);
    let eff_halo = zed_rt::StencilHalo1D {
        max_lookback: halo.max_lookback,
        left_halo: eff_left,
        right_halo: eff_right,
    };
    let regs = tile_middle_unswitch_boundaries(width, eff_left, eff_right);

    if sched.is_none() || regs.middle.len() < zed_rt::PAR_CELL_THRESHOLD {
        run_stencil_1d_serial_step(interior, boundary, &regs, wave, prev_ro, next_i64)?;
    } else {
        par_stencil_1d_step_unswitched(
            sched,
            next_i64,
            eff_halo,
            wave,
            &|i| eval_boundary_cell(boundary, prev_ro, i),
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

pub(crate) fn eval_interior_cell_via_jit(
    interior: StencilInteriorFn,
    prev_ro: &[i64],
    i: usize,
) -> CellOutcome<i64> {
    let win_in = [prev_ro[i - 1], prev_ro[i], prev_ro[i + 1]];
    let mut win_out = [0i64; 3];
    let mut fail_idx = -1i64;
    #[expect(
        unsafe_code,
        reason = "invoking finalized Cranelift StencilInteriorFn on local 3-element stack windows"
    )]
    // SAFETY: `interior` is owned by the live `&CompiledLoopKernel`; `win_in` and `win_out` are
    // distinct 3-element stack arrays; range `1..2` accesses `win_in[0..=2]` and `win_out[1]`.
    let atom = unsafe {
        interior(
            win_in.as_ptr(),
            win_out.as_mut_ptr(),
            1,
            2,
            &raw mut fail_idx,
        )
    };
    if atom >= 0 {
        CellOutcome::FailAtom(atom as u32)
    } else {
        CellOutcome::Ok(win_out[1])
    }
}

/// Executes `steps` generations of Corpus `#26` 1D stencil using a compiled
/// Cranelift JIT kernel + [`StencilRing1D`] over `sched` (`1, 2, 4, 8` workers),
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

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
use crate::loop_gen_body::{BodyBinOp, BodyInst, BodyUnOp, is_safe_const_divisor};
use crate::loop_gen_body_ssa::{BodyValType, bin_bounds, bitwise_bounds, div_bounds};
use crate::loop_gen_emit::{
    CompiledEntry, CompiledLoopKernel, DirectRingFn, StencilBoundaryFn, StencilInteriorFn,
};
use crate::proof_opts::NodeOptInfo;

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
        return Err(bad_scalar("kernel is not DirectRingBuffer"));
    };
    if sentinels.len() < max_lookback as usize || sentinels.iter().any(|r| r.len() != var_count) {
        return Err(bad_scalar("sentinel rows mismatch DirectRingBuffer"));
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
        return Err(bad_scalar("kernel is not Unswitched1DStencil"));
    };
    if init.len() != width {
        return Err(bad_scalar("init row length mismatch"));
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

const MIN64: i128 = i64::MIN as i128;
const MAX64: i128 = i64::MAX as i128;

pub(crate) const fn fits_i64_bounds(lo: i128, hi: i128) -> bool {
    lo >= MIN64 && hi <= MAX64 && lo <= hi
}

const fn bad_scalar(reason: &'static str) -> LoopGenError {
    LoopGenError::InvalidSpec { reason }
}

pub(crate) fn check_scalar_un_op(
    uop: BodyUnOp,
    ta: BodyValType,
    ba: Option<(i128, i128)>,
    elide_ovf: bool,
) -> Result<(BodyValType, Option<(i128, i128)>), LoopGenError> {
    match uop {
        BodyUnOp::Not if ta == BodyValType::Bool => Ok((BodyValType::Bool, None)),
        BodyUnOp::Not => Err(bad_scalar("Not requires Bool")),
        BodyUnOp::BitNot if ta == BodyValType::Int => ba
            .map(|(l, h)| (-h - 1, -l - 1))
            .filter(|&(l, h)| fits_i64_bounds(l, h))
            .map(|b| (BodyValType::Int, Some(b)))
            .ok_or(bad_scalar("BitNot lacks i64 bounds")),
        BodyUnOp::Neg if ta == BodyValType::Int => {
            let nb = ba
                .and_then(|(l, h)| h.checked_neg().zip(l.checked_neg()))
                .filter(|&(l, h)| fits_i64_bounds(l, h));
            (nb.is_some() || elide_ovf)
                .then_some((BodyValType::Int, nb))
                .ok_or(bad_scalar("Neg may overflow i64"))
        }
        BodyUnOp::Abs if ta == BodyValType::Int => {
            let nb = ba
                .filter(|&(l, h)| l > MIN64 && h <= MAX64)
                .map(|(l, h)| (0, l.abs().max(h.abs())));
            (nb.is_some() || elide_ovf)
                .then_some((BodyValType::Int, nb))
                .ok_or(bad_scalar("Abs may overflow i64"))
        }
        _ => Err(bad_scalar("unary op requires Int")),
    }
}

pub(crate) type ScalarOpOut = (BodyValType, Option<(i128, i128)>, bool);

#[expect(
    clippy::too_many_arguments,
    reason = "validates binary op types, bounds, and fail guards"
)]
pub(crate) fn check_scalar_bin_op(
    insts: &[BodyInst],
    bop: BodyBinOp,
    b_slot: u32,
    ta: BodyValType,
    tb: BodyValType,
    ba: Option<(i128, i128)>,
    bb: Option<(i128, i128)>,
    nopt: NodeOptInfo,
    can_fail: bool,
) -> Result<ScalarOpOut, LoopGenError> {
    let both_int = ta == BodyValType::Int && tb == BodyValType::Int;
    match bop {
        BodyBinOp::Add | BodyBinOp::Sub | BodyBinOp::Mul if both_int => {
            let nb = ba
                .zip(bb)
                .and_then(|((al, ah), (bl, bh))| bin_bounds(bop, al, ah, bl, bh))
                .filter(|&(l, h)| fits_i64_bounds(l, h));
            (nb.is_some() || nopt.elide_overflow)
                .then_some((BodyValType::Int, nb, false))
                .ok_or(bad_scalar("i64 overflow unproved"))
        }
        BodyBinOp::Div if both_int => {
            let sc = is_safe_const_divisor(insts, BodyBinOp::Div, b_slot);
            let nz = sc || nopt.elide_div_zero || bb.is_some_and(|(l, h)| l > 0 || h < 0);
            if !nz && !can_fail {
                return Err(bad_scalar("non-fallible div requires safe const"));
            }
            let ok = nopt.elide_overflow
                || sc
                || ba.is_some_and(|(al, _)| al > MIN64)
                || bb.is_some_and(|(bl, bh)| bl > -1 || bh < -1);
            ok.then(|| (BodyValType::Int, div_bounds(ba, bb), !nz))
                .ok_or(bad_scalar("Div i64::MIN/-1 unproved"))
        }
        BodyBinOp::Mod if both_int => {
            let safe = is_safe_const_divisor(insts, BodyBinOp::Mod, b_slot)
                || nopt.elide_div_zero
                || bb.is_some_and(|(bl, _)| bl >= 1);
            if !safe && !can_fail {
                return Err(bad_scalar("non-fallible mod requires safe const"));
            }
            let hi = bb.map_or(MAX64 - 1, |(_, bh)| (bh - 1).clamp(0, MAX64 - 1));
            Ok((BodyValType::Int, Some((0, hi)), !safe))
        }
        BodyBinOp::BitAnd | BodyBinOp::BitOr | BodyBinOp::BitXor if both_int => {
            Ok((BodyValType::Int, bitwise_bounds(bop, ba, bb), false))
        }
        BodyBinOp::Shl | BodyBinOp::Shr if both_int => check_scalar_shift(bop, ba, bb),
        BodyBinOp::Eq | BodyBinOp::Ne => (ta == tb)
            .then_some((BodyValType::Bool, None, false))
            .ok_or(bad_scalar("Eq/Ne type mismatch")),
        BodyBinOp::Lt | BodyBinOp::Le | BodyBinOp::Gt | BodyBinOp::Ge if both_int => {
            Ok((BodyValType::Bool, None, false))
        }
        BodyBinOp::And | BodyBinOp::Or | BodyBinOp::Xor => (ta == BodyValType::Bool
            && tb == BodyValType::Bool)
            .then_some((BodyValType::Bool, None, false))
            .ok_or(bad_scalar("logical op requires Bool")),
        _ => Err(bad_scalar("binary op requires Int")),
    }
}

fn check_scalar_shift(
    bop: BodyBinOp,
    ba: Option<(i128, i128)>,
    bb: Option<(i128, i128)>,
) -> Result<ScalarOpOut, LoopGenError> {
    let (Some((alo, ahi)), Some((blo, bhi))) = (ba, bb) else {
        return Err(bad_scalar("shift lacks i64 bounds"));
    };
    if bop == BodyBinOp::Shl {
        if !(0..=62).contains(&blo) || !(0..=62).contains(&bhi) {
            return Err(bad_scalar("Shl shift outside [0, 62]"));
        }
        let (s_lo, s_hi) = (1i128 << (blo as u32), 1i128 << (bhi as u32));
        let lo = alo.checked_mul(if alo < 0 { s_hi } else { s_lo });
        let hi = ahi.checked_mul(if ahi >= 0 { s_hi } else { s_lo });
        lo.zip(hi)
            .filter(|&(l, h)| fits_i64_bounds(l, h))
            .map(|b| (BodyValType::Int, Some(b), false))
            .ok_or(bad_scalar("Shl may overflow i64"))
    } else {
        if !(0..=63).contains(&blo) || !(0..=63).contains(&bhi) {
            return Err(bad_scalar("Shr shift outside [0, 63]"));
        }
        let rlo = alo >> if alo < 0 { blo as u32 } else { bhi as u32 };
        let rhi = ahi >> if ahi >= 0 { blo as u32 } else { bhi as u32 };
        Ok((BodyValType::Int, Some((rlo, rhi)), false))
    }
}

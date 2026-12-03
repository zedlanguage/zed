//! Stencil, wavefront-skewed DP, ring-buffer, and parallel-patch loop codegen
//! classification and validation over ZIR `ThetaLoopPlan`, `FrameWindowPlan`,
//! `PatchPlan`, and `SplicePlan` (`design/03-04`, `design/05-03 §6.4`,
//! `R4-01b/par-seq-upd`).

use thiserror::Error;
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_rt::{
    DpDep2D, SkewSchedule2D, StencilDep1D, StencilHalo1D, WavefrontError, plan_wavefront_skew_2d,
    validate_stencil_deps_1d,
};
use zed_zir::{
    FramePlanError, FrameWindowPlan, PatchPlan, PatchPlanError, PatchTargetKind, SplicePlan,
    ThetaError, ThetaLoopPlan, validate_frame_window_plan, validate_patch_plan,
    validate_splice_plan, validate_theta_plan,
};

use crate::CodegenError;

pub use crate::loop_gen_emit::{
    CompiledLoopKernel, compile_loop_kernel_jit, dump_loop_kernel_clif, emit_loop_kernel_object,
};
pub use crate::loop_gen_exec::{
    exec_direct_ring_jit, exec_edit_distance_jit, exec_parallel_patch_jit, exec_stencil_1d_jit,
    exec_stencil_1d_step_in_ring, exec_stencil_2d_jit,
};
pub use crate::loop_gen_ref::{
    eval_direct_ring_ref, eval_edit_distance_ref, eval_parallel_patch_ref, eval_stencil_1d_ref,
    eval_stencil_2d_ref,
};

/// Domain-separation version tag for [`LoopGenPlan`] α-invariant BLAKE3 digests.
pub const LOOP_GEN_HASH_TAG: &str = "zed.codegen.loop_gen_plan.v1";

/// Errors returned by loop classification, Cranelift kernel compilation, and execution.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum LoopGenError {
    /// Underlying [`ThetaLoopPlan`] failed validation.
    #[error("theta loop plan error: {0}")]
    Theta(#[from] ThetaError),
    /// Underlying [`FrameWindowPlan`] failed validation.
    #[error("frame window plan error: {0}")]
    Frame(#[from] FramePlanError),
    /// Underlying [`PatchPlan`] or [`SplicePlan`] failed validation.
    #[error("patch/splice plan error: {0}")]
    Patch(#[from] PatchPlanError),
    /// Dependence-vector, skewing, halo, or runtime wavefront error.
    #[error("wavefront error: {0}")]
    Wavefront(#[from] WavefrontError),
    /// Cranelift backend compilation error.
    #[error("codegen error: {0}")]
    Codegen(#[from] CodegenError),
    /// Loop codegen specification violated structural or soundness constraints.
    #[error("invalid loop codegen spec: {reason}")]
    InvalidSpec {
        /// Human-readable soundness rejection reason.
        reason: &'static str,
    },
    /// Plan BLAKE3 digest did not match recomputed α-invariant hash.
    #[error("loop codegen plan BLAKE3 digest mismatch")]
    DigestMismatch,
}

/// Dependence & lowering hint accompanying a validated ZIR loop bundle.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LoopDependenceSpec {
    /// Guarded `k`-frame temporal recurrence with optional peeled negative sentinels.
    DirectRing {
        /// Temporal lookback depth (`>= 1`).
        lookback: u32,
    },
    /// 1D temporal stencil `(t, i) <- (t - dt, i + dx)` lowered with 3-region
    /// boundary-unswitched tiling (`design/05-03 §6.4(2)`).
    Stencil1D {
        /// Spatial grid width (`>= 1`).
        width: usize,
        /// Temporal/spatial dependence vectors (every `dt` must be `>= 1`).
        deps: Vec<StencilDep1D>,
        /// Three-point linear stencil weights `[left, center, right]`.
        weights: [i64; 3],
        /// Positive exact integer divisor (`>= 1`).
        divisor: i64,
        /// Optional failure threshold `(limit, atom_id)` raising `#atom` if `val > limit`.
        fail_threshold: Option<(i64, u32)>,
    },
    /// 2D DP / edit-distance recurrence `(i, j) <- (i - di, j - dj)` lowered via
    /// anti-diagonal hyperplane skewing (`w = a * i + b * j`).
    Wavefront2D {
        /// Grid row count (`>= 1`).
        rows: usize,
        /// Grid column count (`>= 1`).
        cols: usize,
        /// 2D dependence vectors (every `(di, dj)` must satisfy positive skew).
        deps: Vec<DpDep2D>,
        /// Wavefront tile height (`>= 1`).
        tile_rows: usize,
        /// Wavefront tile width (`>= 1`).
        tile_cols: usize,
    },
    /// Batched independent per-cell sequence update paired with `PatchPlan`/`SplicePlan`.
    ParallelPatch {
        /// Number of elements in the updated sequence (`>= 1`).
        len: usize,
        /// Affine element transform multiplier.
        scale: i64,
        /// Affine element transform offset.
        bias: i64,
        /// Optional trigger `(bad_input, atom_id)` raising `#atom` on `in[i] == bad_input`.
        fail_on_val: Option<(i64, u32)>,
    },
}

/// Selected native execution lowering strategy for a ZIR generation loop.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LoopExecPlan {
    /// Guarded `k`-frame circular [`zed_rt::FrameRing`] with peeled initial steps
    /// and zero steady-state allocations.
    DirectRingBuffer {
        /// Number of carried generation variables.
        var_count: usize,
        /// Maximum lookback distance (`>= 1`).
        max_lookback: u32,
        /// Maximum negative sentinel depth across variables.
        sentinel_depth: u32,
        /// Number of peeled boundary steps (`sentinel_depth`).
        peeled_steps: u32,
    },
    /// Three-region boundary-unswitched 1D stencil (`left | interior | right`)
    /// compiled to a branchless Cranelift interior kernel + boundary kernel.
    Unswitched1DStencil {
        /// Spatial grid width.
        width: usize,
        /// Validated temporal lookback & left/right halos.
        halo: StencilHalo1D,
        /// Three-point linear stencil weights `[left, center, right]`.
        weights: [i64; 3],
        /// Positive divisor (`>= 1`).
        divisor: i64,
        /// Optional failure threshold `(limit, atom_id)`.
        fail_threshold: Option<(i64, u32)>,
    },
    /// Anti-diagonal wavefront-skewed 2D DP / edit-distance grid compiled to a
    /// native Cranelift cell kernel driven wave-by-wave over `HeartbeatScheduler`.
    Skewed2DWavefront {
        /// Grid row count.
        rows: usize,
        /// Grid column count.
        cols: usize,
        /// Proven positive skew hyperplane `w = a * i + b * j`.
        schedule: SkewSchedule2D,
    },
    /// Batched parallel independent sequence update compiled to a native
    /// Cranelift range kernel and committed via `patch_pvec_owned`.
    ParallelPatchUpdate {
        /// Number of updated cells.
        len: usize,
        /// Target collection family verified from `PatchPlan`/`SplicePlan`.
        target: PatchTargetKind,
        /// Affine transform multiplier.
        scale: i64,
        /// Affine transform offset.
        bias: i64,
        /// Optional trigger `(bad_input, atom_id)`.
        fail_on_val: Option<(i64, u32)>,
    },
}

/// Validated, content-addressed loop codegen plan ready for Cranelift JIT or AOT lowering.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoopGenPlan {
    /// Selected execution strategy.
    pub exec_plan: LoopExecPlan,
    /// Verified α-invariant digest of the source [`ThetaLoopPlan`].
    pub theta_digest: Digest,
    /// Verified α-invariant digest of the source [`FrameWindowPlan`].
    pub frame_digest: Digest,
    /// Optional verified α-invariant digest of the source [`PatchPlan`] or [`SplicePlan`].
    pub patch_digest: Option<Digest>,
    /// Framed `Domain::Zir` BLAKE3-256 digest of this plan.
    pub digest: Digest,
}

impl LoopGenPlan {
    /// Returns `true` iff `self.digest` matches [`compute_loop_gen_digest`].
    #[must_use]
    pub fn verify_digest(&self) -> bool {
        self.digest
            == compute_loop_gen_digest(
                self.exec_plan,
                self.theta_digest,
                self.frame_digest,
                self.patch_digest,
            )
    }
}

/// Validates `theta`, `frames`, optional `patch`/`splice`, and `dep_spec` fail-closed
/// and synthesizes the canonical [`LoopGenPlan`].
pub fn classify_loop_exec_plan(
    theta: &ThetaLoopPlan,
    frames: &FrameWindowPlan,
    patch: Option<&PatchPlan>,
    splice: Option<&SplicePlan>,
    dep_spec: &LoopDependenceSpec,
    interner: &Interner,
) -> Result<LoopGenPlan, LoopGenError> {
    validate_theta_plan(theta)?;
    validate_frame_window_plan(frames, interner)?;
    if theta.gen_vars.len() != frames.vars.len() {
        return Err(LoopGenError::InvalidSpec {
            reason: "theta gen_vars count does not match frame window vars count",
        });
    }
    let patch_digest = validate_optional_patch(patch, splice)?;
    let exec_plan = classify_dep_spec(frames, patch, splice, dep_spec)?;
    let digest = compute_loop_gen_digest(exec_plan, theta.digest, frames.digest, patch_digest);
    Ok(LoopGenPlan {
        exec_plan,
        theta_digest: theta.digest,
        frame_digest: frames.digest,
        patch_digest,
        digest,
    })
}

fn validate_optional_patch(
    patch: Option<&PatchPlan>,
    splice: Option<&SplicePlan>,
) -> Result<Option<Digest>, LoopGenError> {
    if patch.is_some() && splice.is_some() {
        return Err(LoopGenError::InvalidSpec {
            reason: "cannot attach both PatchPlan and SplicePlan simultaneously",
        });
    }
    if let Some(p) = patch {
        validate_patch_plan(p)?;
        return Ok(Some(p.digest));
    }
    if let Some(s) = splice {
        validate_splice_plan(s)?;
        return Ok(Some(s.inner.digest));
    }
    Ok(None)
}

fn classify_dep_spec(
    frames: &FrameWindowPlan,
    patch: Option<&PatchPlan>,
    splice: Option<&SplicePlan>,
    dep_spec: &LoopDependenceSpec,
) -> Result<LoopExecPlan, LoopGenError> {
    match dep_spec {
        LoopDependenceSpec::DirectRing { lookback } => classify_direct_ring(frames, *lookback),
        LoopDependenceSpec::Stencil1D {
            width,
            deps,
            weights,
            divisor,
            fail_threshold,
        } => classify_stencil_1d(frames, *width, deps, *weights, *divisor, *fail_threshold),
        LoopDependenceSpec::Wavefront2D {
            rows,
            cols,
            deps,
            tile_rows,
            tile_cols,
        } => classify_wavefront_2d(*rows, *cols, deps, *tile_rows, *tile_cols),
        LoopDependenceSpec::ParallelPatch {
            len,
            scale,
            bias,
            fail_on_val,
        } => classify_parallel_patch(patch, splice, *len, *scale, *bias, *fail_on_val),
    }
}

fn classify_direct_ring(
    frames: &FrameWindowPlan,
    lookback: u32,
) -> Result<LoopExecPlan, LoopGenError> {
    if frames.vars.is_empty() || lookback == 0 {
        return Err(LoopGenError::InvalidSpec {
            reason: "DirectRing requires >= 1 variable and lookback >= 1",
        });
    }
    let mut max_sent = 0u32;
    for v in &frames.vars {
        if !v.retention.covers_lookback(lookback) {
            return Err(LoopGenError::InvalidSpec {
                reason: "frame window retention does not cover DirectRing lookback",
            });
        }
        max_sent = max_sent.max(v.sentinel_depth);
    }
    Ok(LoopExecPlan::DirectRingBuffer {
        var_count: frames.vars.len(),
        max_lookback: lookback,
        sentinel_depth: max_sent,
        peeled_steps: max_sent,
    })
}

fn classify_stencil_1d(
    frames: &FrameWindowPlan,
    width: usize,
    deps: &[StencilDep1D],
    weights: [i64; 3],
    divisor: i64,
    fail_threshold: Option<(i64, u32)>,
) -> Result<LoopExecPlan, LoopGenError> {
    if width == 0 || divisor <= 0 {
        return Err(LoopGenError::InvalidSpec {
            reason: "Stencil1D requires width >= 1 and divisor >= 1",
        });
    }
    let halo = validate_stencil_deps_1d(deps)?;
    if halo.max_lookback != 1 || halo.left_halo > 1 || halo.right_halo > 1 {
        return Err(LoopGenError::InvalidSpec {
            reason: "Stencil1D 3-point kernel requires dt == 1 and |dx| <= 1",
        });
    }
    for v in &frames.vars {
        if !v.retention.covers_lookback(halo.max_lookback) {
            return Err(LoopGenError::InvalidSpec {
                reason: "frame window retention does not cover Stencil1D max_lookback",
            });
        }
    }
    Ok(LoopExecPlan::Unswitched1DStencil {
        width,
        halo,
        weights,
        divisor,
        fail_threshold,
    })
}

fn classify_wavefront_2d(
    rows: usize,
    cols: usize,
    deps: &[DpDep2D],
    tile_rows: usize,
    tile_cols: usize,
) -> Result<LoopExecPlan, LoopGenError> {
    if rows == 0 || cols == 0 {
        return Err(LoopGenError::InvalidSpec {
            reason: "Wavefront2D requires rows >= 1 and cols >= 1",
        });
    }
    let schedule = plan_wavefront_skew_2d(deps, tile_rows, tile_cols)?;
    Ok(LoopExecPlan::Skewed2DWavefront {
        rows,
        cols,
        schedule,
    })
}

fn classify_parallel_patch(
    patch: Option<&PatchPlan>,
    splice: Option<&SplicePlan>,
    len: usize,
    scale: i64,
    bias: i64,
    fail_on_val: Option<(i64, u32)>,
) -> Result<LoopExecPlan, LoopGenError> {
    if len == 0 {
        return Err(LoopGenError::InvalidSpec {
            reason: "ParallelPatch requires len >= 1",
        });
    }
    let target = match (patch, splice) {
        (Some(p), None) => p.target_kind,
        (None, Some(s)) => s.inner.target_kind,
        _ => {
            return Err(LoopGenError::InvalidSpec {
                reason: "ParallelPatch requires a validated PatchPlan or SplicePlan",
            });
        }
    };
    Ok(LoopExecPlan::ParallelPatchUpdate {
        len,
        target,
        scale,
        bias,
        fail_on_val,
    })
}

/// Computes the deterministic framed `Domain::Zir` BLAKE3-256 digest of a [`LoopGenPlan`].
#[must_use]
pub fn compute_loop_gen_digest(
    exec_plan: LoopExecPlan,
    theta_digest: Digest,
    frame_digest: Digest,
    patch_digest: Option<Digest>,
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(LOOP_GEN_HASH_TAG);
    h.write_bytes(theta_digest.as_bytes());
    h.write_bytes(frame_digest.as_bytes());
    h.write_option(patch_digest.as_ref(), |h, d| h.write_bytes(d.as_bytes()));
    match exec_plan {
        LoopExecPlan::DirectRingBuffer {
            var_count,
            max_lookback,
            sentinel_depth,
            peeled_steps,
        } => {
            h.write_u8(1);
            h.write_u64(var_count as u64);
            h.write_u32(max_lookback);
            h.write_u32(sentinel_depth);
            h.write_u32(peeled_steps);
        }
        LoopExecPlan::Unswitched1DStencil {
            width,
            halo,
            weights,
            divisor,
            fail_threshold,
        } => {
            h.write_u8(2);
            h.write_u64(width as u64);
            h.write_u32(halo.max_lookback);
            h.write_u64(halo.left_halo as u64);
            h.write_u64(halo.right_halo as u64);
            for w in weights {
                h.write_u64(w as u64);
            }
            h.write_u64(divisor as u64);
            h.write_option(fail_threshold.as_ref(), |h, &(lim, atom)| {
                h.write_u64(lim as u64);
                h.write_u32(atom);
            });
        }
        LoopExecPlan::Skewed2DWavefront {
            rows,
            cols,
            schedule,
        } => {
            h.write_u8(3);
            h.write_u64(rows as u64);
            h.write_u64(cols as u64);
            h.write_u64(schedule.a as u64);
            h.write_u64(schedule.b as u64);
            h.write_u64(schedule.min_wave_step as u64);
            h.write_u64(schedule.tile_rows as u64);
            h.write_u64(schedule.tile_cols as u64);
        }
        LoopExecPlan::ParallelPatchUpdate {
            len,
            target,
            scale,
            bias,
            fail_on_val,
        } => {
            h.write_u8(4);
            h.write_u64(len as u64);
            h.write_u8(target_tag(target));
            h.write_u64(scale as u64);
            h.write_u64(bias as u64);
            h.write_option(fail_on_val.as_ref(), |h, &(bad, atom)| {
                h.write_u64(bad as u64);
                h.write_u32(atom);
            });
        }
    }
    h.finish()
}

const fn target_tag(target: PatchTargetKind) -> u8 {
    match target {
        PatchTargetKind::Map => 1,
        PatchTargetKind::RankArray => 2,
        PatchTargetKind::Seq => 3,
        PatchTargetKind::FunctionOverride => 4,
    }
}

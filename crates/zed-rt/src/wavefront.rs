//! Wavefront skewing, dependence-vector validation, three-region boundary-unswitched
//! tiling (`design/05-03 §6.4(2)`), and deterministic parallel sequence update
//! primitives over [`crate::HeartbeatScheduler`], [`crate::FrameRing`], and
//! [`crate::patch_pvec_owned`] (`R4-01b/par-seq-upd`).
//!
//! All code in this module and its submodules is 100% safe Rust (`0` `unsafe`),
//! strictly iterative, and guarantees bit-identical results and lexicographically
//! first failure-atom precedence across `1, 2, 4, 8` workers.

use std::ops::Range;

use thiserror::Error;

use crate::frame_ring::{FrameRingError, FrameRingReleaseError};
use crate::heap::RtError;
use crate::patch::PatchError;

mod hyperplane;
mod hyperplane_sort;

pub use crate::wavefront_affine::{
    AFFINE_MAX_SIMD_LANES, AFFINE_MAX_TILE_CELLS, AffineCellKernel, AffineDispatchMode,
    AffineExecMode, AffineGridView, AffineRingOutput, AffineRunOutput, AffineSimdTarget,
    AffineStrip, AffineTilePlan, AffineTilePolicy, AffineWavefrontSpec, SimdStepVec,
    UnimodularSkew, WavefrontSimdStripPlan, deps_nonnegative, eval_strip_by_cells,
    linear_stride_of, plan_affine_wavefront, plan_unimodular_skew, solve_simd_step,
    verify_step_in_kernel,
};
pub(crate) use crate::wavefront_grid::geom::{merge_first_fail, par_indexed_slice_mut};
pub use crate::wavefront_grid::{
    Stencil2DConfig, edit_distance_memo_pull, edit_distance_wavefront, wavefront_grid_step,
    wavefront_grid_step_general, wavefront_stencil_2d_step,
};
pub use crate::wavefront_stencil::{
    StencilRing1D, par_patch_pvec_owned, par_seq_update, par_stencil_1d_step_unswitched,
};
pub use crate::wavefront_tile::{
    DEFAULT_TILE_COLS, DEFAULT_TILE_ROWS, TileBounds, TileGridLayout, TileSpec,
    TiledWavefrontResult, WAVEFRONT_DEFAULT_MAX_WORKERS, WAVEFRONT_MIN_WORK_QUANTUM,
    edit_distance_serial_omin, edit_distance_serial_omin_i64, edit_distance_tiled,
    edit_distance_tiled_boundaries, edit_distance_tiled_i64, edit_distance_tiled_i64_boundaries,
    edit_distance_tiled_with_sched, resolve_wavefront_workers, wavefront_tiled_2d_run,
};
pub use hyperplane::{
    HyperplanePlan, HyperplaneSchedule, HyperplaneWorkspace, plan_wavefront_hyperplane,
    wavefront_hyperplane_step,
};

/// Internal crossover below which an independent wave runs sequentially inline
/// instead of entering the heartbeat work-stealing bisection loop.
///
/// # Mathematical Equivalence Proof (`RUST_STANDARDS.md §4`)
/// Let `W = [0..n)` be one data-independent wave (either a temporal stencil step
/// where every dependence satisfies `dt >= 1`, or a skewed 2D hyperplane
/// `w = a*i + b*j` where every dependence satisfies `a*di + b*dj >= 1`).
/// For every `i in W`, cell `i` reads exclusively from strictly earlier waves
/// (`< t` or `< w`) and writes exclusively to its disjoint slot `out[i]`.
/// Each cell yields `CellOutcome::Ok(v_i)` or `CellOutcome::FailAtom(a_i)`.
/// Failure reduction forms the monoid `(Option<(usize, u32)>, first_fail, None)`
/// where `first_fail(L, R) = L.or(R)` on contiguous index partitions `L < R`,
/// which is strictly associative and selects the unique minimum failing `cell_idx`.
/// Therefore sequential evaluation for `n < PAR_CELL_THRESHOLD` and heartbeat
/// work-stealing bisection for `n >= PAR_CELL_THRESHOLD` produce bit-for-bit
/// identical `out` arrays and identical `WavefrontError::FailureAtom` values
/// for every `n >= 0` and every worker count `1..=MAX_HEARTBEAT_WORKERS`.
pub const PAR_CELL_THRESHOLD: usize = 64;

/// Errors returned by wavefront skewing, tiling, stencil, and parallel update APIs.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum WavefrontError {
    /// Dependence vector slice was empty.
    #[error("wavefront dependence set must not be empty")]
    EmptyDependenceSet,
    /// 1D temporal stencil dependence `(dt, dx)` has `dt <= 0` (cyclic or forward-reading).
    #[error("illegal 1D stencil dependence (dt={dt}, dx={dx}): requires dt >= 1")]
    NonPositiveTimeDependence {
        /// Temporal lookback distance `dt` (`<= 0` is illegal).
        dt: i32,
        /// Spatial offset `dx`.
        dx: i32,
    },
    /// 2D DP dependence `(di, dj)` is cyclic or violates positive lexicographic wavefront order.
    #[error(
        "illegal 2D DP dependence (di={di}, dj={dj}): requires lexicographically positive order"
    )]
    IllegalDpDependence {
        /// Row lookback offset `di`.
        di: i32,
        /// Column lookback offset `dj`.
        dj: i32,
    },
    /// Tile dimension was zero.
    #[error("wavefront tile size must be >= 1, got {tile_size}")]
    InvalidTileSize {
        /// Supplied zero tile dimension.
        tile_size: usize,
    },
    /// Supplied 2D skew schedule violated `a >= 1`, `b >= 1`, or `min_wave_step >= 1`.
    #[error("invalid 2D skew schedule (a={a}, b={b}, min_wave_step={min_wave_step})")]
    InvalidSchedule {
        /// Row hyperplane weight.
        a: i64,
        /// Column hyperplane weight.
        b: i64,
        /// Minimum hyperplane step.
        min_wave_step: i64,
    },
    /// Grid dimensions or buffer length were invalid for the requested operation.
    #[error("invalid grid dimensions ({rows}x{cols}) or mismatched buffer length")]
    InvalidGridDims {
        /// Row count.
        rows: usize,
        /// Column count.
        cols: usize,
    },
    /// Configured ring lookback capacity does not cover stencil's required `max_lookback`.
    #[error("stencil lookback {max_lookback} exceeds ring capacity {retained}")]
    InsufficientLookback {
        /// Required temporal lookback depth.
        max_lookback: u32,
        /// Configured ring capacity.
        retained: u32,
    },
    /// Deterministic lexicographically first loose failure atom raised during a wave.
    #[error("wavefront failure atom #{atom_id} at wave {wave}, cell {cell_idx}")]
    FailureAtom {
        /// Zero-based wave / generation step index.
        wave: usize,
        /// Zero-based cell index within the wave (`i` in 1D, `r * cols + c` in 2D).
        cell_idx: usize,
        /// Bare failure atom ID.
        atom_id: u32,
    },
    /// Generalized `d`-D hyperplane configuration or box extent was invalid.
    #[error("invalid hyperplane schedule or box: {reason}")]
    InvalidHyperplane {
        /// Human-readable reason for rejection.
        reason: &'static str,
    },
    /// Dependence vector or coordinate dimension did not match hyperplane normal dimension.
    #[error("hyperplane dimension mismatch: expected {expected}, got {got}")]
    DimensionMismatch {
        /// Expected lattice dimension `d`.
        expected: usize,
        /// Supplied vector length.
        got: usize,
    },
    /// Hyperplane dot product `n . d_k <= 0` violated strict wavefront acyclicity (`>= 1`).
    #[error("non-positive hyperplane step {dot} on dependence #{dep_index}: requires n . d >= 1")]
    NonPositiveHyperplaneStep {
        /// Zero-based index of the violating dependence vector.
        dep_index: usize,
        /// Computed exact inner product `n . d_k <= 0`.
        dot: i128,
    },
    /// Exact `i128` hyperplane dot product, wave bound, or box volume overflowed.
    #[error("hyperplane wave or volume arithmetic overflowed")]
    HyperplaneOverflow,
    /// Underlying [`crate::FrameRing`] error.
    #[error("frame ring error: {0}")]
    FrameRing(#[from] FrameRingError),
    /// Underlying [`crate::patch_pvec_owned`] error.
    #[error("patch error: {0}")]
    Patch(#[from] PatchError),
    /// Underlying [`crate::RtHeap`] error.
    #[error("runtime heap error: {0}")]
    Rt(#[from] RtError),
}

impl From<FrameRingReleaseError> for WavefrontError {
    fn from(err: FrameRingReleaseError) -> Self {
        Self::FrameRing(err.error)
    }
}

/// Outcome of computing one independent cell inside a wave.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CellOutcome<T> {
    /// Cell succeeded with value `T`.
    Ok(T),
    /// Cell yielded bare failure atom `atom_id`.
    FailAtom(u32),
}

/// 1D temporal stencil dependence `(t, i) <- (t - dt, i + dx)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct StencilDep1D {
    /// Positive temporal lookback (`dt >= 1`).
    pub dt: i32,
    /// Relative spatial neighbor offset (`dx < 0` left, `dx > 0` right).
    pub dx: i32,
}

/// Validated halo & temporal lookback summary for a 1D stencil.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct StencilHalo1D {
    /// Maximum required temporal lookback (`>= 1`).
    pub max_lookback: u32,
    /// Left boundary halo width (`max(0, -dx)`).
    pub left_halo: usize,
    /// Right boundary halo width (`max(0, dx)`).
    pub right_halo: usize,
}

/// 2D DP dependence `(i, j) <- (i - di, j - dj)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DpDep2D {
    /// Row dependence offset (`i - di`).
    pub di: i32,
    /// Column dependence offset (`j - dj`).
    pub dj: i32,
}

/// Validated 2D hyperplane skewing schedule `w(i, j) = a * i + b * j`.
///
/// Guarantees `a >= 1`, `b >= 1`, and `a * di + b * dj >= 1` for every dependence
/// vector `(di, dj)`, so all cells sharing a hyperplane `w` are strictly independent.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SkewSchedule2D {
    /// Row hyperplane weight `a >= 1`.
    pub a: i64,
    /// Column hyperplane weight `b >= 1`.
    pub b: i64,
    /// Minimum positive hyperplane step `min(a * di + b * dj) >= 1`.
    pub min_wave_step: i64,
    /// Tiling height (`>= 1`).
    pub tile_rows: usize,
    /// Tiling width (`>= 1`).
    pub tile_cols: usize,
}

impl SkewSchedule2D {
    /// Evaluates the hyperplane wave index `w(r, c) = a * r + b * c`, saturating
    /// cleanly to `i64::MIN..=i64::MAX` via checked/saturating `i128` without overflow panic
    /// or release wraparound.
    #[inline]
    #[must_use]
    pub const fn wave_of(self, row: usize, col: usize) -> i64 {
        let p1 = (self.a as i128).saturating_mul(row as i128);
        let p2 = (self.b as i128).saturating_mul(col as i128);
        let w = p1.saturating_add(p2);
        if w > i64::MAX as i128 {
            i64::MAX
        } else if w < i64::MIN as i128 {
            i64::MIN
        } else {
            w as i64
        }
    }

    /// Returns the total number of hyperplanes (`w in 0..total_waves`) for `rows x cols`,
    /// returning `0` on empty grids or non-positive weights and saturating to `usize::MAX`
    /// via saturating `u128` without overflow panic or release wraparound.
    #[inline]
    #[must_use]
    pub const fn total_waves(self, rows: usize, cols: usize) -> usize {
        if rows == 0 || cols == 0 || self.a < 1 || self.b < 1 {
            return 0;
        }
        let p1 = (self.a as u128).saturating_mul((rows - 1) as u128);
        let p2 = (self.b as u128).saturating_mul((cols - 1) as u128);
        let w_max = p1.saturating_add(p2).saturating_add(1);
        if w_max > usize::MAX as u128 {
            usize::MAX
        } else {
            w_max as usize
        }
    }

    /// Validates all public schedule invariants fail-closed (`a >= 1`, `b >= 1`,
    /// `min_wave_step >= 1`, `tile_rows >= 1`, `tile_cols >= 1`).
    pub const fn validate(self) -> Result<(), WavefrontError> {
        if self.tile_rows == 0 || self.tile_cols == 0 {
            return Err(WavefrontError::InvalidTileSize { tile_size: 0 });
        }
        if self.a < 1 || self.b < 1 || self.min_wave_step < 1 {
            return Err(WavefrontError::InvalidSchedule {
                a: self.a,
                b: self.b,
                min_wave_step: self.min_wave_step,
            });
        }
        Ok(())
    }

    /// Validates `self` and computes the exact non-overflowing hyperplane count for
    /// `rows x cols`, failing closed if `a * (rows - 1) + b * (cols - 1) + 1`
    /// exceeds `i64::MAX` or `usize::MAX` (zero debug panic and zero release wraparound).
    pub fn checked_total_waves(self, rows: usize, cols: usize) -> Result<usize, WavefrontError> {
        self.validate()?;
        if rows == 0 || cols == 0 {
            return Ok(0);
        }
        let limit = (i64::MAX as u128).min(usize::MAX as u128);
        let Some(p1) = (self.a as u128).checked_mul((rows - 1) as u128) else {
            return Err(WavefrontError::InvalidGridDims { rows, cols });
        };
        let Some(p2) = (self.b as u128).checked_mul((cols - 1) as u128) else {
            return Err(WavefrontError::InvalidGridDims { rows, cols });
        };
        let Some(w_max) = p1.checked_add(p2) else {
            return Err(WavefrontError::InvalidGridDims { rows, cols });
        };
        if w_max >= limit {
            return Err(WavefrontError::InvalidGridDims { rows, cols });
        }
        Ok((w_max + 1) as usize)
    }

    /// Lifts a validated 2D skew schedule into a general [`HyperplaneSchedule`].
    pub fn to_hyperplane(self) -> Result<HyperplaneSchedule, WavefrontError> {
        self.validate()?;
        Ok(HyperplaneSchedule::from_verified_parts(
            vec![self.a, self.b],
            self.min_wave_step,
        ))
    }
}

/// Three disjoint intervals partitioning `0..len` for boundary-unswitched tiling
/// (`design/05-03 §6.4(2)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnswitchedRegions1D {
    /// Left boundary interval `0..left_end` (requires boundary guard/clamping).
    pub left: Range<usize>,
    /// Branchless interior interval `left_end..right_start` (`i >= left_halo` and `i + right_halo < len`).
    pub middle: Range<usize>,
    /// Right boundary interval `right_start..len` (requires boundary guard/clamping).
    pub right: Range<usize>,
    /// Total domain length.
    pub len: usize,
    /// Left halo radius.
    pub left_halo: usize,
    /// Right halo radius.
    pub right_halo: usize,
}

/// 2D separable boundary-unswitched region partition over `(rows, cols)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnswitchedRegions2D {
    /// Row boundary/interior split.
    pub rows: UnswitchedRegions1D,
    /// Column boundary/interior split.
    pub cols: UnswitchedRegions1D,
}

/// Validates 1D temporal stencil dependence vectors fail-closed (`dt >= 1` required
/// for every dependence; rejects empty, cyclic `dt == 0`, and forward-reading `dt < 0`).
pub fn validate_stencil_deps_1d(deps: &[StencilDep1D]) -> Result<StencilHalo1D, WavefrontError> {
    if deps.is_empty() {
        return Err(WavefrontError::EmptyDependenceSet);
    }
    let mut max_lookback = 0u32;
    let mut left_halo = 0usize;
    let mut right_halo = 0usize;
    for &dep in deps {
        if dep.dt <= 0 {
            return Err(WavefrontError::NonPositiveTimeDependence {
                dt: dep.dt,
                dx: dep.dx,
            });
        }
        max_lookback = max_lookback.max(dep.dt as u32);
        if dep.dx < 0 {
            left_halo = left_halo.max(dep.dx.unsigned_abs() as usize);
        } else {
            right_halo = right_halo.max(dep.dx as usize);
        }
    }
    Ok(StencilHalo1D {
        max_lookback,
        left_halo,
        right_halo,
    })
}

/// Validates 2D DP dependence vectors fail-closed and computes the minimal positive
/// skew hyperplane `w(i, j) = a * i + b * j` (`a >= 1, b = 1`) satisfying
/// `a * di + b * dj >= 1` for every `(di, dj) in deps`.
pub fn plan_wavefront_skew_2d(
    deps: &[DpDep2D],
    tile_rows: usize,
    tile_cols: usize,
) -> Result<SkewSchedule2D, WavefrontError> {
    if deps.is_empty() {
        return Err(WavefrontError::EmptyDependenceSet);
    }
    if tile_rows == 0 {
        return Err(WavefrontError::InvalidTileSize { tile_size: 0 });
    }
    if tile_cols == 0 {
        return Err(WavefrontError::InvalidTileSize { tile_size: 0 });
    }
    let b = 1i128;
    let mut a = 1i128;
    for &dep in deps {
        if dep.di < 0 || (dep.di == 0 && dep.dj <= 0) {
            return Err(WavefrontError::IllegalDpDependence {
                di: dep.di,
                dj: dep.dj,
            });
        }
        if dep.di > 0 && dep.dj < 1 {
            let di128 = i128::from(dep.di);
            let need = 1i128 - i128::from(dep.dj);
            let min_a = (need + di128 - 1) / di128;
            a = a.max(min_a);
        }
    }
    let normal = [a as i64, b as i64];
    let mut min_wave_step = i128::MAX;
    for &dep in deps {
        let step = hyperplane::checked_hyperplane_dot(&normal, &[dep.di, dep.dj])?;
        min_wave_step = min_wave_step.min(step);
    }
    // For all `i32` inputs, `1 <= a <= 2^31 + 1` and `1 <= min_wave_step <= 2^62 + 2^31 - 2 < i64::MAX`.
    Ok(SkewSchedule2D {
        a: a as i64,
        b: b as i64,
        min_wave_step: min_wave_step as i64,
        tile_rows,
        tile_cols,
    })
}

/// Splits `0..len` into three disjoint intervals `(left, middle, right)` so every
/// index `i` in `middle` satisfies `i >= left_halo` and `i + right_halo < len`
/// without any boundary check (`design/05-03 §6.4(2)`).
#[must_use]
pub fn tile_middle_unswitch_boundaries(
    len: usize,
    left_halo: usize,
    right_halo: usize,
) -> UnswitchedRegions1D {
    let left_end = left_halo.min(len);
    let right_start = len.saturating_sub(right_halo).max(left_end);
    UnswitchedRegions1D {
        left: 0..left_end,
        middle: left_end..right_start,
        right: right_start..len,
        len,
        left_halo,
        right_halo,
    }
}

/// Splits a 2D `rows x cols` grid into separable row and column boundary-unswitched
/// intervals `(top/middle/bottom, left/middle/right)`.
#[must_use]
pub fn tile_middle_unswitch_boundaries_2d(
    rows: usize,
    cols: usize,
    top_halo: usize,
    bottom_halo: usize,
    left_halo: usize,
    right_halo: usize,
) -> UnswitchedRegions2D {
    UnswitchedRegions2D {
        rows: tile_middle_unswitch_boundaries(rows, top_halo, bottom_halo),
        cols: tile_middle_unswitch_boundaries(cols, left_halo, right_halo),
    }
}

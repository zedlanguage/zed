//! Threading / tiling / SIMD policy types and the certified intra-hyperplane SIMD strip
//! plan (`n . v == 0`, width `W in {1, 2, 4, 8}`) for the affine wavefront engine.

#![forbid(unsafe_code)]

use super::{AFFINE_MAX_TILE_CELLS, linear_stride_of, solve_simd_step, verify_step_in_kernel};
use crate::wavefront::{WAVEFRONT_MIN_WORK_QUANTUM, WavefrontError};

/// Target SIMD register shape selecting the strip width `W = vector_bits / elem_bits`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AffineSimdTarget {
    /// Native vector register width in bits (`64` for scalar-only).
    pub vector_bits: u16,
    /// DP cell element width in bits (`32` or `64`).
    pub elem_bits: u16,
}

impl AffineSimdTarget {
    /// Scalar-only target (`W = 1`).
    pub const SCALAR: Self = Self::new(64, 64);
    /// 128-bit SSE2 / NEON `i64x2` (`W = 2`).
    pub const I64X2: Self = Self::new(128, 64);
    /// 128-bit SSE2 / NEON `i32x4` (`W = 4`).
    pub const I32X4: Self = Self::new(128, 32);
    /// 256-bit AVX2 `i64x4` (`W = 4`).
    pub const AVX2_I64X4: Self = Self::new(256, 64);
    /// 256-bit AVX2 `i32x8` (`W = 8`).
    pub const AVX2_I32X8: Self = Self::new(256, 32);

    /// Constructs a target from register and element widths.
    #[must_use]
    pub const fn new(vector_bits: u16, elem_bits: u16) -> Self {
        Self {
            vector_bits,
            elem_bits,
        }
    }

    /// Returns the strip width `W in {1, 2, 4, 8}` (`1` for unsupported shapes).
    #[must_use]
    pub const fn lanes(self) -> usize {
        if self.elem_bits == 0 {
            return 1;
        }
        match self.vector_bits / self.elem_bits {
            2 => 2,
            4 => 4,
            8 => 8,
            _ => 1,
        }
    }
}

/// Intra-tile cell evaluation mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AffineExecMode {
    /// One [`super::AffineCellKernel::eval_cell`] call per cell.
    Scalar,
    /// `W`-wide [`super::AffineCellKernel::eval_strip`] batches plus scalar tails.
    SimdStrip,
}

/// Execution strategy selected by [`super::AffineTilePlan::build`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AffineDispatchMode {
    /// Sequential tile waves on the calling thread (zero thread-pool dispatch).
    Serial,
    /// Tile waves in order, all tiles of one wave in parallel over the scheduler.
    ParallelTiled,
}

/// Threading, tiling, and SIMD policy for [`super::AffineTilePlan::build`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AffineTilePolicy {
    /// Requested workers (`0` resolves `ZED_THREADS`, `ZED_RT_WORKERS`, then host cores).
    pub threads: usize,
    /// Explicit `--no-threads` / single-core S0 PE override (forces serial dispatch).
    pub no_threads: bool,
    /// Minimum volume `V` required before parallel tiled dispatch.
    pub min_work_quantum: usize,
    /// Maximum cells per tile box (`>= 1`).
    pub max_tile_cells: usize,
    /// SIMD register shape selecting the strip width `W`.
    pub simd: AffineSimdTarget,
    /// Scalar or SIMD-strip cell evaluation.
    pub exec: AffineExecMode,
}

impl AffineTilePolicy {
    /// Default SIMD-strip (`i32x4`) policy for `threads` workers (`0` = auto).
    #[must_use]
    pub const fn for_threads(threads: usize) -> Self {
        Self {
            threads,
            no_threads: false,
            min_work_quantum: WAVEFRONT_MIN_WORK_QUANTUM,
            max_tile_cells: AFFINE_MAX_TILE_CELLS,
            simd: AffineSimdTarget::I32X4,
            exec: AffineExecMode::SimdStrip,
        }
    }

    /// Single-core `--no-threads` policy (S0 PE serial SIMD wavefront).
    #[must_use]
    pub const fn single_core() -> Self {
        let mut p = Self::for_threads(1);
        p.no_threads = true;
        p
    }

    /// Returns `self` with evaluation mode `exec`.
    #[must_use]
    pub const fn with_exec(mut self, exec: AffineExecMode) -> Self {
        self.exec = exec;
        self
    }

    /// Returns `self` with SIMD target `simd`.
    #[must_use]
    pub const fn with_simd(mut self, simd: AffineSimdTarget) -> Self {
        self.simd = simd;
        self
    }

    /// Returns `self` with parallel work quantum `min_work_quantum`.
    #[must_use]
    pub const fn with_min_work_quantum(mut self, min_work_quantum: usize) -> Self {
        self.min_work_quantum = min_work_quantum;
        self
    }
}

impl Default for AffineTilePolicy {
    fn default() -> Self {
        Self::for_threads(0)
    }
}

/// Certified intra-hyperplane SIMD strip plan (`n . v == 0`, width `W`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct WavefrontSimdStripPlan {
    step: Vec<i64>,
    linear_stride: i64,
    lanes: usize,
}

impl WavefrontSimdStripPlan {
    /// Validates a caller-chosen `step` (`n . step == 0`, non-zero) and `lanes in
    /// {1, 2, 4, 8}`, computing the exact linear stride against `strides`.
    pub fn new(
        normal: &[i64],
        strides: &[usize],
        step: &[i64],
        lanes: usize,
    ) -> Result<Self, WavefrontError> {
        if !matches!(lanes, 1 | 2 | 4 | 8) {
            return Err(WavefrontError::InvalidTileSize { tile_size: lanes });
        }
        verify_step_in_kernel(normal, step)?;
        Ok(Self {
            step: step.to_vec(),
            linear_stride: linear_stride_of(step, strides)?,
            lanes,
        })
    }

    /// Solves the minimal-stride step `v in ker(n)` (`None` when `d == 1`).
    pub fn solve(
        normal: &[i64],
        strides: &[usize],
        lanes: usize,
    ) -> Result<Option<Self>, WavefrontError> {
        match solve_simd_step(normal, strides)? {
            Some(v) => Self::new(normal, strides, &v.step, lanes).map(Some),
            None => Ok(None),
        }
    }

    /// Borrows the SIMD step vector `v`.
    #[must_use]
    pub fn step(&self) -> &[i64] {
        &self.step
    }

    /// Returns the exact signed linear stride between adjacent lanes.
    #[must_use]
    pub const fn linear_stride(&self) -> i64 {
        self.linear_stride
    }

    /// Returns the strip width `W`.
    #[must_use]
    pub const fn lanes(&self) -> usize {
        self.lanes
    }

    /// Splits a contiguous line of `len` cells into `(full W-wide strips, scalar tail)`.
    #[must_use]
    pub const fn partition_line(&self, len: usize) -> (usize, usize) {
        (len / self.lanes, len % self.lanes)
    }
}

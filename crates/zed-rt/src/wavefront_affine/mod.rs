//! General `d`-dimensional tiled integer-affine hyperplane wavefront engine with
//! auto-vectorization across the wavefront (`Wave O22B`).
//!
//! # Architecture
//! - [`AffineWavefrontSpec`]: validated shape `(dims, n, D)` with `n . d_k >= 1`,
//!   exact hyperplane lag `L = max_k (n . d_k)` and live frontier ring width `L + 1`.
//! - [`UnimodularSkew`]: exact `U in GL_d(Z)` with `U d_k >= 0` (identity when all
//!   `d_{k,r} >= 0`) plus verified integer inverse `U^{-1}`.
//! - [`WavefrontSimdStripPlan`]: primitive SIMD step `v in ker(n) ∩ Z^d` of minimal
//!   row-major linear stride, partitioning every intra-tile hyperplane into `W`-wide
//!   strips `[p, p + v, ..., p + (W - 1) v]` plus scalar tails.
//! - [`AffineTilePlan`]: cache-aware skewed `d`-D tile boxes (`prod B_r <= 65_536`),
//!   tile waves `W = sum_r T_r` executed in parallel over [`HeartbeatScheduler`] (or
//!   serially with zero thread-pool dispatch), and an `O(frontier)` ring mode.
//!
//! # Tiling Legality Proof
//! For skewed dependences `U d_k >= 0`, the tile of `p - d_k` is component-wise `<=`
//! the tile of `p`, so either both share a tile (ordered by `w = n . p` inside the
//! tile because `n . d_k >= 1`) or the source tile has a strictly smaller tile wave.
//! Tiles on one tile wave are therefore mutually independent and every cell observes
//! the same inputs as point-level hyperplane execution, giving bit-identical results
//! for `1..=MAX_HEARTBEAT_WORKERS` workers and for scalar versus SIMD-strip kernels.

#![forbid(unsafe_code)]

mod exec;
mod kernel;
mod policy;
mod ring;
mod skew;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_exec;
mod tiles;

use crate::heartbeat::HeartbeatScheduler;
use crate::wavefront::{HyperplaneSchedule, WavefrontError, resolve_wavefront_workers};

pub use exec::AffineRunOutput;
pub use kernel::{AffineCellKernel, AffineGridView, AffineStrip, eval_strip_by_cells};
pub use policy::{
    AffineDispatchMode, AffineExecMode, AffineSimdTarget, AffineTilePolicy, WavefrontSimdStripPlan,
};
pub use ring::AffineRingOutput;
pub use skew::{
    SimdStepVec, UnimodularSkew, deps_nonnegative, linear_stride_of, plan_unimodular_skew,
    solve_simd_step, verify_step_in_kernel,
};

/// Maximum cells per `d`-D tile box (`prod_r B_r <= 65_536`, L1/L2 resident).
pub const AFFINE_MAX_TILE_CELLS: usize = 65_536;

/// Maximum SIMD lanes per wavefront strip (`W <= 8`, AVX2 `i32x8`).
pub const AFFINE_MAX_SIMD_LANES: usize = 8;

/// Validated `d`-D integer-affine hyperplane wavefront shape `w(p) = n . p`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct AffineWavefrontSpec {
    dims: Vec<usize>,
    normal: Vec<i64>,
    deps: Vec<Vec<i32>>,
    strides: Vec<usize>,
    volume: usize,
    min_step: i64,
    lag: i64,
    w_min: i64,
    w_max: i64,
}

impl AffineWavefrontSpec {
    /// Validates fail-closed (`i128` overflow-free): `d >= 1`, `dims.len() == d`,
    /// every extent `>= 1`, `!deps.is_empty()`, every `d_k.len() == d`, and
    /// `n . d_k >= 1`, then computes the exact lag `L = max_k (n . d_k)`.
    pub fn new(dims: &[usize], normal: &[i64], deps: &[&[i32]]) -> Result<Self, WavefrontError> {
        let schedule = HyperplaneSchedule::plan(normal, deps)?;
        if dims.len() != normal.len() {
            return Err(WavefrontError::DimensionMismatch {
                expected: normal.len(),
                got: dims.len(),
            });
        }
        let (w_min, w_max) = schedule.checked_wave_bounds(dims)?;
        let mut lag = 0i128;
        for dep in deps {
            let dot: i128 = normal
                .iter()
                .zip(dep.iter())
                .map(|(&a, &b)| i128::from(a) * i128::from(b))
                .sum();
            lag = lag.max(dot);
        }
        let lag = i64::try_from(lag).map_err(|_| WavefrontError::HyperplaneOverflow)?;
        let mut strides = vec![0usize; dims.len()];
        let mut volume = 1usize;
        for (slot, &extent) in strides.iter_mut().zip(dims).rev() {
            *slot = volume;
            volume = volume
                .checked_mul(extent)
                .filter(|&v| v <= isize::MAX as usize)
                .ok_or(WavefrontError::HyperplaneOverflow)?;
        }
        Ok(Self {
            dims: dims.to_vec(),
            normal: normal.to_vec(),
            deps: deps.iter().map(|d| d.to_vec()).collect(),
            strides,
            volume,
            min_step: schedule.min_wave_step(),
            lag,
            w_min,
            w_max,
        })
    }

    /// Borrows the domain extents `[N_0, ..., N_{d-1}]`.
    #[must_use]
    pub fn dims(&self) -> &[usize] {
        &self.dims
    }

    /// Borrows the integer hyperplane normal `n in Z^d`.
    #[must_use]
    pub fn normal(&self) -> &[i64] {
        &self.normal
    }

    /// Borrows the validated dependence vectors `d_k in Z^d`.
    #[must_use]
    pub fn deps(&self) -> &[Vec<i32>] {
        &self.deps
    }

    /// Borrows row-major linear strides (last axis stride `1`).
    #[must_use]
    pub fn strides(&self) -> &[usize] {
        &self.strides
    }

    /// Returns the total cell count `V = prod_r N_r`.
    #[must_use]
    pub const fn volume(&self) -> usize {
        self.volume
    }

    /// Returns the certified minimum step `min_k (n . d_k) >= 1`.
    #[must_use]
    pub const fn min_step(&self) -> i64 {
        self.min_step
    }

    /// Returns the exact hyperplane lag `L = max_k (n . d_k)`.
    #[must_use]
    pub const fn lag(&self) -> i64 {
        self.lag
    }

    /// Returns the certified live frontier ring width `L + 1` waves.
    #[must_use]
    pub const fn frontier_ring_width(&self) -> usize {
        self.lag as usize + 1
    }

    /// Returns the exact inclusive wave bounds `(w_min, w_max)` over the domain.
    #[must_use]
    pub const fn wave_bounds(&self) -> (i64, i64) {
        (self.w_min, self.w_max)
    }

    /// Returns `w(p) = n . p` for in-domain `coords`, or `None` otherwise.
    #[must_use]
    pub fn wave_of(&self, coords: &[usize]) -> Option<i64> {
        self.flat_index(coords)?;
        Some(self.wave_in_domain(coords))
    }

    /// Returns the row-major flat index of in-domain `coords`, or `None` otherwise.
    #[must_use]
    pub fn flat_index(&self, coords: &[usize]) -> Option<usize> {
        if coords.len() != self.dims.len() {
            return None;
        }
        let mut flat = 0usize;
        for ((&c, &n), &s) in coords.iter().zip(&self.dims).zip(&self.strides) {
            if c >= n {
                return None;
            }
            flat += c * s;
        }
        Some(flat)
    }

    /// `w(p)` for coordinates already proven in-domain (bounded by `wave_bounds`).
    pub(crate) fn wave_in_domain(&self, coords: &[usize]) -> i64 {
        let w: i128 = self
            .normal
            .iter()
            .zip(coords)
            .map(|(&n, &c)| i128::from(n) * c as i128)
            .sum();
        w as i64
    }
}

/// Fully planned `d`-D tiled affine wavefront (skew, SIMD strips, tiles, dispatch).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AffineTilePlan {
    spec: AffineWavefrontSpec,
    skew: UnimodularSkew,
    strip: Option<WavefrontSimdStripPlan>,
    exec: AffineExecMode,
    grid: tiles::TileGrid,
    template: tiles::TileTemplate,
    mode: AffineDispatchMode,
    workers: usize,
}

impl AffineTilePlan {
    /// Plans skew `U`, SIMD step `v`, tile extents `B`, tile waves, and dispatch mode.
    pub fn build(
        spec: &AffineWavefrontSpec,
        policy: &AffineTilePolicy,
    ) -> Result<Self, WavefrontError> {
        let skew = plan_unimodular_skew(spec.normal(), spec.deps())?;
        let lanes = policy.simd.lanes();
        let strip = WavefrontSimdStripPlan::solve(spec.normal(), spec.strides(), lanes)?;
        let workers = if policy.no_threads {
            1
        } else {
            resolve_wavefront_workers(policy.threads)?
        };
        let (grid, mode) = tiles::choose_tile_grid(spec, &skew, policy, workers)?;
        let step = strip.as_ref().map(WavefrontSimdStripPlan::step);
        let template = tiles::TileTemplate::build(spec, &skew, step, &grid.extents)?;
        Ok(Self {
            spec: spec.clone(),
            skew,
            strip,
            exec: policy.exec,
            grid,
            template,
            mode,
            workers,
        })
    }

    /// Borrows the validated wavefront shape.
    #[must_use]
    pub const fn spec(&self) -> &AffineWavefrontSpec {
        &self.spec
    }

    /// Borrows the verified unimodular skew `(U, U^{-1})`.
    #[must_use]
    pub const fn skew(&self) -> &UnimodularSkew {
        &self.skew
    }

    /// Borrows the SIMD strip plan (`None` when `d == 1`).
    #[must_use]
    pub const fn strip_plan(&self) -> Option<&WavefrontSimdStripPlan> {
        self.strip.as_ref()
    }

    /// Returns the effective strip width (`1` in scalar mode or when `d == 1`).
    #[must_use]
    pub fn lanes(&self) -> usize {
        match (&self.strip, self.exec) {
            (Some(s), AffineExecMode::SimdStrip) => s.lanes(),
            _ => 1,
        }
    }

    /// Returns the evaluation mode.
    #[must_use]
    pub const fn exec_mode(&self) -> AffineExecMode {
        self.exec
    }

    /// Returns the selected dispatch mode.
    #[must_use]
    pub const fn mode(&self) -> AffineDispatchMode {
        self.mode
    }

    /// Returns the resolved worker count.
    #[must_use]
    pub const fn workers(&self) -> usize {
        self.workers
    }

    /// Borrows the skewed tile extents `B = [B_0, ..., B_{d-1}]`.
    #[must_use]
    pub fn tile_extents(&self) -> &[usize] {
        &self.grid.extents
    }

    /// Borrows per-axis tile counts in skewed space.
    #[must_use]
    pub fn tile_counts(&self) -> &[usize] {
        &self.grid.counts
    }

    /// Returns the maximum number of non-empty tiles on any tile wave (`P_max`).
    #[must_use]
    pub const fn p_max(&self) -> usize {
        self.grid.p_max
    }

    /// Returns the number of non-empty tile waves.
    #[must_use]
    pub fn tile_wave_count(&self) -> usize {
        self.grid.wave_count()
    }

    /// Returns the number of non-empty tiles.
    #[must_use]
    pub fn tile_count(&self) -> usize {
        self.grid.tile_ids.len()
    }

    /// Returns the number of SIMD lines in the translation-invariant tile template.
    #[must_use]
    pub fn template_lines(&self) -> usize {
        self.template.lens.len()
    }

    /// Executes every cell into a full row-major grid (parallel when planned and
    /// `sched` has `> 1` workers; serial with zero dispatch otherwise).
    pub fn run<K: AffineCellKernel + ?Sized>(
        &self,
        sched: Option<&HeartbeatScheduler>,
        kernel: &K,
    ) -> Result<AffineRunOutput, WavefrontError> {
        exec::run_full(self, sched, kernel)
    }

    /// Executes point-level waves over an `O(frontier)` ring of `L + 1` waves.
    pub fn run_ring<K: AffineCellKernel + ?Sized>(
        &self,
        sched: Option<&HeartbeatScheduler>,
        kernel: &K,
    ) -> Result<AffineRingOutput, WavefrontError> {
        ring::run_ring(self, sched, kernel)
    }
}

/// One-shot planner: validates `(dims, normal, deps)` and builds an [`AffineTilePlan`].
pub fn plan_affine_wavefront(
    dims: &[usize],
    normal: &[i64],
    deps: &[&[i32]],
    policy: &AffineTilePolicy,
) -> Result<AffineTilePlan, WavefrontError> {
    AffineTilePlan::build(&AffineWavefrontSpec::new(dims, normal, deps)?, policy)
}

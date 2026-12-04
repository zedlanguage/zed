//! Generalized `d`-dimensional hyperplane wavefront scheduler (`design/03-04 §4.2`,
//! `R5-03/ddg-rt-wave`).
//!
//! Validates an arbitrary integer hyperplane normal `n in Z^d` proving
//! `n . d_k >= 1` for every declared dependence vector `d_k in Z^d` (including
//! negative components along skewed or anti-diagonal axes), builds occupied-only
//! wavefront slices `n . p = w` in `O(volume)` time with zero empty-hyperplane
//! scans, and executes each slice deterministically sequentially or over
//! [`HeartbeatScheduler`] with zero per-step heap allocation on a reusable
//! [`HyperplaneWorkspace`].

#![forbid(unsafe_code)]

use std::ops::Range;

use crate::heartbeat::HeartbeatScheduler;
use crate::wavefront::hyperplane_sort::{
    build_occupied_waves, compute_volume_and_strides, decode_with_strides,
};
use crate::wavefront::{CellOutcome, WavefrontError, par_indexed_slice_mut};

/// Stack-allocated coordinate buffer capacity for zero-allocation `d`-D decoding.
const INLINE_COORD_DIMS: usize = 8;

type FlatEvalFn<'a, T> = &'a (dyn Fn(usize, &[T]) -> CellOutcome<T> + Sync);
type CoordsEvalFn<'a, T> = &'a (dyn Fn(&[usize], usize, &[T]) -> CellOutcome<T> + Sync);

/// Computes the exact `i128` dot product `normal . dep` (`d >= 1`), failing
/// closed on dimension mismatch.
///
/// Each `i64 * i32` product satisfies `|term| <= 2^94`, so accumulation in `i128`
/// cannot overflow for any representable slice length (`d < 2^33`).
pub(crate) fn checked_hyperplane_dot(normal: &[i64], dep: &[i32]) -> Result<i128, WavefrontError> {
    if normal.len() != dep.len() {
        return Err(WavefrontError::DimensionMismatch {
            expected: normal.len(),
            got: dep.len(),
        });
    }
    let mut acc = 0i128;
    for (&n_i, &d_i) in normal.iter().zip(dep.iter()) {
        acc += i128::from(n_i) * i128::from(d_i);
    }
    Ok(acc)
}

/// Validated `d`-dimensional hyperplane wavefront schedule `w(p) = n . p` (`d >= 1`).
///
/// Guarantees `n . d_k >= min_wave_step >= 1` for every declared dependence vector
/// `d_k`, so all lattice points sharing a hyperplane `w` are mutually independent.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct HyperplaneSchedule {
    normal: Vec<i64>,
    min_wave_step: i64,
}

impl HyperplaneSchedule {
    /// Validates `normal` against `deps` fail-closed: requires `normal.len() >= 1`,
    /// `!deps.is_empty()`, matching dimension on every `dep`, no `i128`/`i64`
    /// overflow, and `normal . dep >= 1` for every dependence vector.
    pub fn plan(normal: &[i64], deps: &[&[i32]]) -> Result<Self, WavefrontError> {
        if normal.is_empty() {
            return Err(WavefrontError::InvalidHyperplane {
                reason: "hyperplane normal vector must have dimension >= 1",
            });
        }
        if deps.is_empty() {
            return Err(WavefrontError::EmptyDependenceSet);
        }
        let mut min_step = i128::MAX;
        for (dep_index, dep) in deps.iter().enumerate() {
            let dot = checked_hyperplane_dot(normal, dep)?;
            if dot <= 0 {
                return Err(WavefrontError::NonPositiveHyperplaneStep { dep_index, dot });
            }
            min_step = min_step.min(dot);
        }
        let min_wave_step =
            i64::try_from(min_step).map_err(|_| WavefrontError::HyperplaneOverflow)?;
        Ok(Self {
            normal: normal.to_vec(),
            min_wave_step,
        })
    }

    /// Constructs a validated schedule directly from pre-verified parts
    /// (caller guarantees `!normal.is_empty()` and `min_wave_step >= 1`).
    pub(crate) const fn from_verified_parts(normal: Vec<i64>, min_wave_step: i64) -> Self {
        Self {
            normal,
            min_wave_step,
        }
    }

    /// Returns the lattice dimension `d >= 1`.
    #[inline]
    #[must_use]
    pub fn dims(&self) -> usize {
        self.normal.len()
    }

    /// Borrows the integer hyperplane normal vector `n in Z^d`.
    #[inline]
    #[must_use]
    pub fn normal(&self) -> &[i64] {
        &self.normal
    }

    /// Returns the certified minimum positive hyperplane step `min_k (n . d_k) >= 1`.
    #[inline]
    #[must_use]
    pub const fn min_wave_step(&self) -> i64 {
        self.min_wave_step
    }

    /// Evaluates the exact checked hyperplane wave index `w(coords) = n . coords`,
    /// failing closed on dimension mismatch or `i64` overflow.
    pub fn checked_wave_of(&self, coords: &[usize]) -> Result<i64, WavefrontError> {
        if coords.len() != self.normal.len() {
            return Err(WavefrontError::DimensionMismatch {
                expected: self.normal.len(),
                got: coords.len(),
            });
        }
        let mut acc = 0i128;
        for (&n_i, &c_i) in self.normal.iter().zip(coords.iter()) {
            // `i64 * usize` fits strictly inside `(i128::MIN, i128::MAX]`.
            let term = i128::from(n_i) * (c_i as i128);
            acc = acc
                .checked_add(term)
                .ok_or(WavefrontError::HyperplaneOverflow)?;
        }
        i64::try_from(acc).map_err(|_| WavefrontError::HyperplaneOverflow)
    }

    /// Computes exact `(w_min, w_max)` over the bounded lattice box `dims`,
    /// failing closed on dimension mismatch, zero axis extent, or `i64` overflow.
    pub fn checked_wave_bounds(&self, dims: &[usize]) -> Result<(i64, i64), WavefrontError> {
        if dims.len() != self.normal.len() {
            return Err(WavefrontError::DimensionMismatch {
                expected: self.normal.len(),
                got: dims.len(),
            });
        }
        let mut w_min = 0i128;
        let mut w_max = 0i128;
        for (&n_i, &len) in self.normal.iter().zip(dims.iter()) {
            if len == 0 {
                return Err(WavefrontError::InvalidHyperplane {
                    reason: "hyperplane box axis extent must be >= 1",
                });
            }
            let prod = i128::from(n_i) * ((len - 1) as i128);
            if prod >= 0 {
                w_max = w_max
                    .checked_add(prod)
                    .ok_or(WavefrontError::HyperplaneOverflow)?;
            } else {
                w_min = w_min
                    .checked_add(prod)
                    .ok_or(WavefrontError::HyperplaneOverflow)?;
            }
        }
        let lo = i64::try_from(w_min).map_err(|_| WavefrontError::HyperplaneOverflow)?;
        let hi = i64::try_from(w_max).map_err(|_| WavefrontError::HyperplaneOverflow)?;
        Ok((lo, hi))
    }
}

/// Validates a `d`-dimensional hyperplane normal against `deps` (`n . d_k >= 1`).
pub fn plan_wavefront_hyperplane(
    normal: &[i64],
    deps: &[&[i32]],
) -> Result<HyperplaneSchedule, WavefrontError> {
    HyperplaneSchedule::plan(normal, deps)
}

/// Reusable scratch workspace enabling `0 B` heap allocation during repeated
/// [`HyperplanePlan::execute_with_workspace`] calls.
#[derive(Clone, Debug)]
pub struct HyperplaneWorkspace<T> {
    wave_vals: Vec<T>,
}

impl<T: Copy + Default> HyperplaneWorkspace<T> {
    /// Allocates a workspace capable of executing any hyperplane slice up to `max_wave_len`.
    #[must_use]
    pub fn new(max_wave_len: usize) -> Self {
        Self {
            wave_vals: vec![T::default(); max_wave_len],
        }
    }

    /// Allocates a workspace sized exactly to `plan.max_wave_len()`.
    #[must_use]
    pub fn for_plan(plan: &HyperplanePlan) -> Self {
        Self::new(plan.max_wave_len())
    }

    /// Returns the number of pre-allocated wave value slots.
    #[inline]
    #[must_use]
    pub fn capacity_cells(&self) -> usize {
        self.wave_vals.len()
    }
}

/// Precomputed `O(volume)` occupied-only hyperplane schedule for a `d`-D lattice box.
///
/// Stores only non-empty wavefront slices `(w, range)` in ascending `w = n . p`
/// order, with cell flat indices in ascending row-major order inside every slice.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HyperplanePlan {
    dims: Vec<usize>,
    strides: Vec<usize>,
    normal: Vec<i64>,
    min_wave_step: i64,
    volume: usize,
    max_wave_len: usize,
    waves: Vec<(i64, Range<usize>)>,
    order: Vec<usize>,
}

impl HyperplanePlan {
    /// Builds an occupied-only `O(volume)` hyperplane schedule for bounded lattice
    /// box `dims` under validated `schedule`, scanning zero empty hyperplanes.
    pub fn build(dims: &[usize], schedule: &HyperplaneSchedule) -> Result<Self, WavefrontError> {
        let (w_min, w_max) = schedule.checked_wave_bounds(dims)?;
        let (volume, strides) = compute_volume_and_strides(dims)?;
        let w_span = (i128::from(w_max) - i128::from(w_min)) as u64;
        let normal = schedule.normal();
        let (waves, order) = build_occupied_waves(dims, normal, volume, w_min, w_span);
        let max_wave_len = waves.iter().map(|(_, r)| r.len()).max().unwrap_or(0);
        Ok(Self {
            dims: dims.to_vec(),
            strides,
            normal: normal.to_vec(),
            min_wave_step: schedule.min_wave_step(),
            volume,
            max_wave_len,
            waves,
            order,
        })
    }

    /// Borrows the lattice box axis extents.
    #[inline]
    #[must_use]
    pub fn dims(&self) -> &[usize] {
        &self.dims
    }

    /// Borrows row-major linear strides for each axis.
    #[inline]
    #[must_use]
    pub fn strides(&self) -> &[usize] {
        &self.strides
    }

    /// Borrows the hyperplane normal vector `n`.
    #[inline]
    #[must_use]
    pub fn normal(&self) -> &[i64] {
        &self.normal
    }

    /// Returns the certified minimum positive hyperplane step `>= 1`.
    #[inline]
    #[must_use]
    pub const fn min_wave_step(&self) -> i64 {
        self.min_wave_step
    }

    /// Returns the total lattice point count `volume = prod(dims)`.
    #[inline]
    #[must_use]
    pub const fn volume(&self) -> usize {
        self.volume
    }

    /// Returns the number of occupied (non-empty) hyperplanes.
    #[inline]
    #[must_use]
    pub fn wave_count(&self) -> usize {
        self.waves.len()
    }

    /// Returns the size of the largest occupied hyperplane slice.
    #[inline]
    #[must_use]
    pub const fn max_wave_len(&self) -> usize {
        self.max_wave_len
    }

    /// Returns `(wave_value, flat_cell_indices)` for occupied hyperplane `wave_idx`.
    #[inline]
    #[must_use]
    pub fn wave_slice(&self, wave_idx: usize) -> Option<(i64, &[usize])> {
        let (w, range) = self.waves.get(wave_idx)?;
        Some((*w, &self.order[range.clone()]))
    }

    /// Computes the flat row-major index of `coords`, returning `None` if out of bounds
    /// or mismatched in dimension.
    #[must_use]
    pub fn flat_index(&self, coords: &[usize]) -> Option<usize> {
        if coords.len() != self.dims.len() {
            return None;
        }
        let mut idx = 0usize;
        for ((&c, &dim), &stride) in coords.iter().zip(&self.dims).zip(&self.strides) {
            if c >= dim {
                return None;
            }
            idx += c * stride;
        }
        Some(idx)
    }

    /// Decodes `flat_idx` into `out` (`out.len() == self.dims().len()`).
    pub fn decode_coords(&self, flat_idx: usize, out: &mut [usize]) -> Result<(), WavefrontError> {
        if out.len() != self.dims.len() {
            return Err(WavefrontError::DimensionMismatch {
                expected: self.dims.len(),
                got: out.len(),
            });
        }
        if flat_idx >= self.volume {
            return Err(WavefrontError::InvalidHyperplane {
                reason: "flat index out of bounds for hyperplane box",
            });
        }
        decode_with_strides(flat_idx, &self.strides, out);
        Ok(())
    }

    /// Executes every occupied hyperplane in ascending `w = n . p` order over `grid`
    /// using reusable `workspace` (`0 B` heap allocation when pre-sized via
    /// [`HyperplaneWorkspace::for_plan`]), guaranteeing bit-identical outputs and
    /// lexicographically first failure precedence across `1..=MAX_HEARTBEAT_WORKERS`.
    pub fn execute_with_workspace<T, F>(
        &self,
        sched: Option<&HeartbeatScheduler>,
        grid: &mut [T],
        workspace: &mut HyperplaneWorkspace<T>,
        eval_cell: &F,
    ) -> Result<(), WavefrontError>
    where
        T: Copy + Default + Send + Sync,
        F: Fn(usize, &[T]) -> CellOutcome<T> + Sync,
    {
        self.execute_with_workspace_dyn(sched, grid, workspace, eval_cell)
    }

    fn execute_with_workspace_dyn<T>(
        &self,
        sched: Option<&HeartbeatScheduler>,
        grid: &mut [T],
        workspace: &mut HyperplaneWorkspace<T>,
        eval_cell: FlatEvalFn<'_, T>,
    ) -> Result<(), WavefrontError>
    where
        T: Copy + Default + Send + Sync,
    {
        if grid.len() != self.volume {
            return Err(WavefrontError::InvalidHyperplane {
                reason: "grid buffer length does not match hyperplane box volume",
            });
        }
        if workspace.wave_vals.len() < self.max_wave_len {
            workspace.wave_vals.resize(self.max_wave_len, T::default());
        }
        for (wave_idx, (_, range)) in self.waves.iter().enumerate() {
            let cells = &self.order[range.clone()];
            let vals = &mut workspace.wave_vals[..cells.len()];
            let fail = par_indexed_slice_mut(sched, 0, vals, &|pos, slot| {
                let flat_idx = cells[pos];
                match eval_cell(flat_idx, grid) {
                    CellOutcome::Ok(v) => {
                        *slot = v;
                        None
                    }
                    CellOutcome::FailAtom(atom) => Some(atom),
                }
            });
            if let Some((pos, atom_id)) = fail {
                return Err(WavefrontError::FailureAtom {
                    wave: wave_idx,
                    cell_idx: cells[pos],
                    atom_id,
                });
            }
            for (pos, &flat_idx) in cells.iter().enumerate() {
                grid[flat_idx] = vals[pos];
            }
        }
        Ok(())
    }

    /// Executes every occupied hyperplane passing decoded `d`-D coordinates
    /// `(&[usize], flat_idx, grid)` to `eval_cell` (stack-buffered for `d <= 8`).
    pub fn execute_coords_with_workspace<T, F>(
        &self,
        sched: Option<&HeartbeatScheduler>,
        grid: &mut [T],
        workspace: &mut HyperplaneWorkspace<T>,
        eval_cell: &F,
    ) -> Result<(), WavefrontError>
    where
        T: Copy + Default + Send + Sync,
        F: Fn(&[usize], usize, &[T]) -> CellOutcome<T> + Sync,
    {
        self.execute_coords_with_workspace_dyn(sched, grid, workspace, eval_cell)
    }

    fn execute_coords_with_workspace_dyn<T>(
        &self,
        sched: Option<&HeartbeatScheduler>,
        grid: &mut [T],
        workspace: &mut HyperplaneWorkspace<T>,
        eval_cell: CoordsEvalFn<'_, T>,
    ) -> Result<(), WavefrontError>
    where
        T: Copy + Default + Send + Sync,
    {
        let d = self.dims.len();
        let strides = &self.strides;
        self.execute_with_workspace_dyn(sched, grid, workspace, &|flat_idx, g| {
            if d <= INLINE_COORD_DIMS {
                let mut buf = [0usize; INLINE_COORD_DIMS];
                decode_with_strides(flat_idx, strides, &mut buf[..d]);
                eval_cell(&buf[..d], flat_idx, g)
            } else {
                let mut buf = vec![0usize; d];
                decode_with_strides(flat_idx, strides, &mut buf);
                eval_cell(&buf, flat_idx, g)
            }
        })
    }
}

/// One-shot convenience driver building a [`HyperplanePlan`] and executing every
/// occupied hyperplane wave-by-wave over `grid`.
pub fn wavefront_hyperplane_step<T, F>(
    sched: Option<&HeartbeatScheduler>,
    dims: &[usize],
    schedule: &HyperplaneSchedule,
    grid: &mut [T],
    eval_cell: &F,
) -> Result<(), WavefrontError>
where
    T: Copy + Default + Send + Sync,
    F: Fn(&[usize], usize, &[T]) -> CellOutcome<T> + Sync,
{
    wavefront_hyperplane_step_dyn(sched, dims, schedule, grid, eval_cell)
}

fn wavefront_hyperplane_step_dyn<T>(
    sched: Option<&HeartbeatScheduler>,
    dims: &[usize],
    schedule: &HyperplaneSchedule,
    grid: &mut [T],
    eval_cell: CoordsEvalFn<'_, T>,
) -> Result<(), WavefrontError>
where
    T: Copy + Default + Send + Sync,
{
    let plan = HyperplanePlan::build(dims, schedule)?;
    let mut ws = HyperplaneWorkspace::for_plan(&plan);
    plan.execute_coords_with_workspace_dyn(sched, grid, &mut ws, eval_cell)
}

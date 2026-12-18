//! Skewed 2D anti-diagonal wavefront DP scheduler, 2D boundary-unswitched stencil
//! execution, and Corpus `#3` Levenshtein edit-distance parity drivers
//! (`R4-01b/par-seq-upd`).

pub(crate) mod geom;

use crate::heartbeat::HeartbeatScheduler;
use crate::wavefront::{
    CellOutcome, DpDep2D, HyperplanePlan, HyperplaneSchedule, HyperplaneWorkspace, SkewSchedule2D,
    WavefrontError, merge_first_fail, par_indexed_slice_mut, plan_wavefront_skew_2d,
    tile_middle_unswitch_boundaries_2d,
};
use geom::WaveGeom;

/// Executes a 2D `rows x cols` DP grid wave-by-wave along validated skewed
/// hyperplanes `w(r, c) = a * r + b * c` (`a >= 1, b >= 1`), jumping directly
/// between occupied hyperplanes (`0` empty-wave scans) and partitioning each
/// occupied hyperplane into `(schedule.tile_rows, schedule.tile_cols)` tile
/// blocks for cache locality while preserving bit-identical results and
/// lexicographically first `(wave, r * cols + c, atom_id)` failure precedence
/// across `1, 2, 4, 8` workers.
pub fn wavefront_grid_step<T, F>(
    sched: Option<&HeartbeatScheduler>,
    rows: usize,
    cols: usize,
    schedule: SkewSchedule2D,
    grid: &mut [T],
    eval_cell: &F,
) -> Result<(), WavefrontError>
where
    T: Copy + Default + Send + Sync,
    F: Fn(usize, usize, &[T]) -> CellOutcome<T> + Sync,
{
    let Some(expected) = rows.checked_mul(cols) else {
        return Err(WavefrontError::InvalidGridDims { rows, cols });
    };
    if rows == 0 || cols == 0 || grid.len() != expected {
        return Err(WavefrontError::InvalidGridDims { rows, cols });
    }
    let _total_waves = schedule.checked_total_waves(rows, cols)?;
    let geom = WaveGeom::new(rows, cols, schedule);
    let max_wave_len = rows.min(cols);
    let mut coords: Vec<(usize, usize)> = Vec::with_capacity(max_wave_len);
    let mut wave_vals: Vec<T> = Vec::with_capacity(max_wave_len);
    let mut tile_spans: Vec<(usize, usize)> = Vec::with_capacity(max_wave_len.min(64));

    let mut w_prime = 0u128;
    while let Some(occ_prime) = geom.next_occupied_wave(w_prime) {
        let wave = (occ_prime * geom.g) as usize;
        coords.clear();
        geom.collect_wave_coords(occ_prime, &mut coords);
        wave_vals.clear();
        wave_vals.resize(coords.len(), T::default());
        partition_wave_tiles(
            &coords,
            schedule.tile_rows,
            schedule.tile_cols,
            &mut tile_spans,
        );

        let fail = eval_tiled_wave(sched, grid, &coords, &tile_spans, &mut wave_vals, eval_cell);
        if let Some((pos, atom_id)) = fail {
            let (r, c) = coords[pos];
            return Err(WavefrontError::FailureAtom {
                wave,
                cell_idx: r * cols + c,
                atom_id,
            });
        }
        for (&(r, c), &val) in coords.iter().zip(wave_vals.iter()) {
            grid[r * cols + c] = val;
        }
        w_prime = occ_prime + 1;
    }
    Ok(())
}

/// Executes a 2D `rows x cols` DP grid along any validated 2D [`HyperplaneSchedule`]
/// `w(r, c) = n[0] * r + n[1] * c` (supporting negative normal weights such as
/// interval/CYK DP `n = [-1, 1]` and skewed Gauss-Seidel cones), jumping strictly
/// over occupied hyperplanes with deterministic failure precedence.
pub fn wavefront_grid_step_general<T, F>(
    sched: Option<&HeartbeatScheduler>,
    rows: usize,
    cols: usize,
    schedule: &HyperplaneSchedule,
    grid: &mut [T],
    eval_cell: &F,
) -> Result<(), WavefrontError>
where
    T: Copy + Default + Send + Sync,
    F: Fn(usize, usize, &[T]) -> CellOutcome<T> + Sync,
{
    wavefront_grid_step_general_dyn(sched, rows, cols, schedule, grid, eval_cell)
}

type Grid2DEvalFn<'a, T> = &'a (dyn Fn(usize, usize, &[T]) -> CellOutcome<T> + Sync);

fn wavefront_grid_step_general_dyn<T>(
    sched: Option<&HeartbeatScheduler>,
    rows: usize,
    cols: usize,
    schedule: &HyperplaneSchedule,
    grid: &mut [T],
    eval_cell: Grid2DEvalFn<'_, T>,
) -> Result<(), WavefrontError>
where
    T: Copy + Default + Send + Sync,
{
    let plan = build_general_2d_plan(rows, cols, grid.len(), schedule)?;
    let mut ws = HyperplaneWorkspace::for_plan(&plan);
    plan.execute_with_workspace(sched, grid, &mut ws, &|flat_idx, g| {
        eval_cell(flat_idx / cols, flat_idx % cols, g)
    })
}

fn build_general_2d_plan(
    rows: usize,
    cols: usize,
    grid_len: usize,
    schedule: &HyperplaneSchedule,
) -> Result<HyperplanePlan, WavefrontError> {
    if schedule.dims() != 2 {
        return Err(WavefrontError::DimensionMismatch {
            expected: 2,
            got: schedule.dims(),
        });
    }
    let Some(expected) = rows.checked_mul(cols) else {
        return Err(WavefrontError::InvalidGridDims { rows, cols });
    };
    if rows == 0 || cols == 0 || grid_len != expected {
        return Err(WavefrontError::InvalidGridDims { rows, cols });
    }
    HyperplanePlan::build(&[rows, cols], schedule)
}

fn partition_wave_tiles(
    coords: &[(usize, usize)],
    tile_rows: usize,
    tile_cols: usize,
    spans: &mut Vec<(usize, usize)>,
) {
    spans.clear();
    if coords.is_empty() {
        return;
    }
    let mut start = 0usize;
    let mut cur_tile = (coords[0].0 / tile_rows, coords[0].1 / tile_cols);
    for (idx, &(r, c)) in coords.iter().enumerate().skip(1) {
        let tile = (r / tile_rows, c / tile_cols);
        if tile != cur_tile {
            spans.push((start, idx));
            start = idx;
            cur_tile = tile;
        }
    }
    spans.push((start, coords.len()));
}

fn eval_tiled_wave<T, F>(
    sched: Option<&HeartbeatScheduler>,
    grid: &[T],
    coords: &[(usize, usize)],
    tile_spans: &[(usize, usize)],
    wave_vals: &mut [T],
    eval_cell: &F,
) -> Option<(usize, u32)>
where
    T: Copy + Send + Sync,
    F: Fn(usize, usize, &[T]) -> CellOutcome<T> + Sync,
{
    if sched.is_some() && coords.len() >= crate::wavefront::PAR_CELL_THRESHOLD {
        return par_indexed_slice_mut(sched, 0, wave_vals, &|pos, slot| {
            let (r, c) = coords[pos];
            match eval_cell(r, c, grid) {
                CellOutcome::Ok(v) => {
                    *slot = v;
                    None
                }
                CellOutcome::FailAtom(atom) => Some(atom),
            }
        });
    }
    let mut first_fail: Option<(usize, u32)> = None;
    for &(start, end) in tile_spans {
        for (off, (&(r, c), slot)) in coords[start..end]
            .iter()
            .zip(wave_vals[start..end].iter_mut())
            .enumerate()
        {
            match eval_cell(r, c, grid) {
                CellOutcome::Ok(v) => *slot = v,
                CellOutcome::FailAtom(atom) => {
                    first_fail = merge_first_fail(first_fail, Some((start + off, atom)));
                }
            }
        }
    }
    first_fail
}

/// Grid dimensions and boundary halo widths for [`wavefront_stencil_2d_step`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Stencil2DConfig {
    /// Number of grid rows.
    pub rows: usize,
    /// Number of grid columns.
    pub cols: usize,
    /// Top boundary halo rows.
    pub top_halo: usize,
    /// Bottom boundary halo rows.
    pub bottom_halo: usize,
    /// Left boundary halo columns.
    pub left_halo: usize,
    /// Right boundary halo columns.
    pub right_halo: usize,
}

/// Executes one 2D stencil generation over `cfg` using three-region
/// boundary-unswitched tiling (`design/05-03 §6.4(2)`), reading `prev` and
/// writing `next` with zero boundary checks in the interior box.
pub fn wavefront_stencil_2d_step<T, FB, FI>(
    sched: Option<&HeartbeatScheduler>,
    cfg: Stencil2DConfig,
    wave: usize,
    prev: &[T],
    next: &mut [T],
    boundary_fn: &FB,
    interior_fn: &FI,
) -> Result<(), WavefrontError>
where
    T: Copy + Send + Sync,
    FB: Fn(usize, usize, &[T]) -> CellOutcome<T>,
    FI: Fn(usize, usize, &[T]) -> CellOutcome<T> + Sync,
{
    let rows = cfg.rows;
    let cols = cfg.cols;
    let Some(total) = rows.checked_mul(cols) else {
        return Err(WavefrontError::InvalidGridDims { rows, cols });
    };
    if rows == 0 || cols == 0 || prev.len() != total || next.len() != total {
        return Err(WavefrontError::InvalidGridDims { rows, cols });
    }
    let regs = tile_middle_unswitch_boundaries_2d(
        rows,
        cols,
        cfg.top_halo,
        cfg.bottom_halo,
        cfg.left_halo,
        cfg.right_halo,
    );
    let mut first_fail: Option<(usize, u32)> = None;

    for r in regs.rows.left.clone() {
        eval_boundary_row(r, cols, prev, next, boundary_fn, &mut first_fail);
    }

    let row_ctx = InteriorRowCtx {
        sched,
        cols,
        col_regs: &regs.cols,
        prev,
        boundary_fn,
        interior_fn,
    };
    for r in regs.rows.middle.clone() {
        eval_interior_row(&row_ctx, r, next, &mut first_fail);
    }

    for r in regs.rows.right.clone() {
        eval_boundary_row(r, cols, prev, next, boundary_fn, &mut first_fail);
    }

    if let Some((cell_idx, atom_id)) = first_fail {
        return Err(WavefrontError::FailureAtom {
            wave,
            cell_idx,
            atom_id,
        });
    }
    Ok(())
}

struct InteriorRowCtx<'a, T, FB, FI> {
    sched: Option<&'a HeartbeatScheduler>,
    cols: usize,
    col_regs: &'a crate::wavefront::UnswitchedRegions1D,
    prev: &'a [T],
    boundary_fn: &'a FB,
    interior_fn: &'a FI,
}

fn eval_interior_row<T, FB, FI>(
    ctx: &InteriorRowCtx<'_, T, FB, FI>,
    r: usize,
    next: &mut [T],
    first_fail: &mut Option<(usize, u32)>,
) where
    T: Copy + Send + Sync,
    FB: Fn(usize, usize, &[T]) -> CellOutcome<T>,
    FI: Fn(usize, usize, &[T]) -> CellOutcome<T> + Sync,
{
    let cols = ctx.cols;
    let row_base = r * cols;
    eval_boundary_cols(
        r,
        cols,
        ctx.col_regs.left.clone(),
        ctx.prev,
        next,
        ctx.boundary_fn,
        first_fail,
    );
    let mid_start = ctx.col_regs.middle.start;
    let mid_end = ctx.col_regs.middle.end;
    let mid_fail = par_indexed_slice_mut(
        ctx.sched,
        row_base + mid_start,
        &mut next[row_base + mid_start..row_base + mid_end],
        &|cell_idx, slot| {
            let c = cell_idx - row_base;
            match (ctx.interior_fn)(r, c, ctx.prev) {
                CellOutcome::Ok(v) => {
                    *slot = v;
                    None
                }
                CellOutcome::FailAtom(a) => Some(a),
            }
        },
    );
    *first_fail = merge_first_fail(*first_fail, mid_fail);
    eval_boundary_cols(
        r,
        cols,
        ctx.col_regs.right.clone(),
        ctx.prev,
        next,
        ctx.boundary_fn,
        first_fail,
    );
}

fn eval_boundary_cols<T, FB>(
    r: usize,
    cols: usize,
    col_range: std::ops::Range<usize>,
    prev: &[T],
    next: &mut [T],
    boundary_fn: &FB,
    first_fail: &mut Option<(usize, u32)>,
) where
    FB: Fn(usize, usize, &[T]) -> CellOutcome<T>,
{
    let row_base = r * cols;
    for c in col_range {
        match boundary_fn(r, c, prev) {
            CellOutcome::Ok(v) => next[row_base + c] = v,
            CellOutcome::FailAtom(a) => {
                *first_fail = merge_first_fail(*first_fail, Some((row_base + c, a)));
            }
        }
    }
}

fn eval_boundary_row<T, FB>(
    r: usize,
    cols: usize,
    prev: &[T],
    next: &mut [T],
    boundary_fn: &FB,
    first_fail: &mut Option<(usize, u32)>,
) where
    FB: Fn(usize, usize, &[T]) -> CellOutcome<T>,
{
    eval_boundary_cols(r, cols, 0..cols, prev, next, boundary_fn, first_fail);
}

/// Iterative top-down memoized pull DP for Corpus `#3` Levenshtein edit distance
/// (zero native recursion stack overflow).
#[must_use]
pub fn edit_distance_memo_pull(a: &[u8], b: &[u8]) -> i64 {
    let rows = a.len() + 1;
    let cols = b.len() + 1;
    let mut memo = vec![-1i64; rows * cols];
    let mut stack: Vec<(usize, usize, bool)> = Vec::with_capacity(rows + cols);
    stack.push((a.len(), b.len(), false));

    while let Some((i, j, expanded)) = stack.pop() {
        let idx = i * cols + j;
        if memo[idx] >= 0 {
            continue;
        }
        if i == 0 {
            memo[idx] = j as i64;
            continue;
        }
        if j == 0 {
            memo[idx] = i as i64;
            continue;
        }
        if !expanded {
            stack.push((i, j, true));
            if memo[(i - 1) * cols + j] < 0 {
                stack.push((i - 1, j, false));
            }
            if memo[i * cols + (j - 1)] < 0 {
                stack.push((i, j - 1, false));
            }
            if memo[(i - 1) * cols + (j - 1)] < 0 {
                stack.push((i - 1, j - 1, false));
            }
        } else {
            let del = memo[(i - 1) * cols + j] + 1;
            let ins = memo[i * cols + (j - 1)] + 1;
            let cost = i64::from(a[i - 1] != b[j - 1]);
            let sub = memo[(i - 1) * cols + (j - 1)] + cost;
            memo[idx] = del.min(ins).min(sub);
        }
    }
    memo[a.len() * cols + b.len()]
}

fn checked_edit_grid_dims(
    a_len: usize,
    b_len: usize,
) -> Result<(usize, usize, usize), WavefrontError> {
    let rows = a_len
        .checked_add(1)
        .ok_or(WavefrontError::HyperplaneOverflow)?;
    let cols = b_len
        .checked_add(1)
        .ok_or(WavefrontError::HyperplaneOverflow)?;
    let cells = rows
        .checked_mul(cols)
        .ok_or(WavefrontError::HyperplaneOverflow)?;
    Ok((rows, cols, cells))
}

/// Bottom-up anti-diagonal wavefront-skewed Corpus `#3` Levenshtein edit distance
/// executed over `sched`, guaranteed bit-identical to [`edit_distance_memo_pull`].
pub fn edit_distance_wavefront(
    a: &[u8],
    b: &[u8],
    sched: Option<&HeartbeatScheduler>,
) -> Result<i64, WavefrontError> {
    let (rows, cols, cells) = checked_edit_grid_dims(a.len(), b.len())?;
    let deps = [
        DpDep2D { di: 1, dj: 0 },
        DpDep2D { di: 0, dj: 1 },
        DpDep2D { di: 1, dj: 1 },
    ];
    let schedule = plan_wavefront_skew_2d(&deps, 16, 16)?;
    let mut grid = vec![0i64; cells];
    wavefront_grid_step(sched, rows, cols, schedule, &mut grid, &|r, c, g| {
        let val = if r == 0 {
            c as i64
        } else if c == 0 {
            r as i64
        } else {
            let del = g[(r - 1) * cols + c] + 1;
            let ins = g[r * cols + (c - 1)] + 1;
            let sub = g[(r - 1) * cols + (c - 1)] + i64::from(a[r - 1] != b[c - 1]);
            del.min(ins).min(sub)
        };
        CellOutcome::Ok(val)
    })?;
    Ok(grid[a.len() * cols + b.len()])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checked_edit_grid_dims_rejects_overflow() {
        assert_eq!(checked_edit_grid_dims(3, 4), Ok((4, 5, 20)));
        assert_eq!(
            checked_edit_grid_dims(usize::MAX, 0),
            Err(WavefrontError::HyperplaneOverflow)
        );
        assert_eq!(
            checked_edit_grid_dims(0, usize::MAX),
            Err(WavefrontError::HyperplaneOverflow)
        );
        assert_eq!(
            checked_edit_grid_dims(usize::MAX / 2, 4),
            Err(WavefrontError::HyperplaneOverflow)
        );
    }
}

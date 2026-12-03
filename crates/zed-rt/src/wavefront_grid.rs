//! Skewed 2D anti-diagonal wavefront DP scheduler, 2D boundary-unswitched stencil
//! execution, and Corpus `#3` Levenshtein edit-distance parity drivers
//! (`R4-01b/par-seq-upd`).

use crate::heartbeat::HeartbeatScheduler;
use crate::wavefront::{
    CellOutcome, DpDep2D, SkewSchedule2D, WavefrontError, merge_first_fail, par_indexed_slice_mut,
    plan_wavefront_skew_2d, tile_middle_unswitch_boundaries_2d,
};

/// Executes a 2D `rows x cols` DP grid wave-by-wave along validated skewed
/// hyperplanes `w(r, c) = a * r + b * c` (`a >= 1, b >= 1`).
///
/// Every cell `(r, c)` on hyperplane `w` reads exclusively from strictly earlier
/// hyperplanes (`< w`), so cells within each hyperplane execute independently over
/// `sched`. On any [`CellOutcome::FailAtom`], wave `w` is NOT committed to `grid`
/// and the lexicographically smallest `(wave, r * cols + c, atom_id)` is returned.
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
    let total_waves = schedule.checked_total_waves(rows, cols)?;
    let max_wave_len = rows.min(cols);
    let mut coords: Vec<(usize, usize)> = Vec::with_capacity(max_wave_len);
    let mut wave_vals: Vec<T> = Vec::with_capacity(max_wave_len);

    for wave in 0..total_waves {
        coords.clear();
        collect_wave_coords(rows, cols, schedule, wave as i64, &mut coords);
        if coords.is_empty() {
            continue;
        }
        wave_vals.clear();
        wave_vals.resize(coords.len(), T::default());

        let grid_ro: &[T] = grid;
        let coords_ro: &[(usize, usize)] = &coords;
        let fail = par_indexed_slice_mut(sched, 0, &mut wave_vals, &|pos, slot| {
            let (r, c) = coords_ro[pos];
            match eval_cell(r, c, grid_ro) {
                CellOutcome::Ok(v) => {
                    *slot = v;
                    None
                }
                CellOutcome::FailAtom(atom) => Some(atom),
            }
        });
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
    }
    Ok(())
}

/// Collects all `(r, c)` on hyperplane `a * r + b * c == w` in strictly increasing `r` order.
fn collect_wave_coords(
    rows: usize,
    cols: usize,
    schedule: SkewSchedule2D,
    w: i64,
    out: &mut Vec<(usize, usize)>,
) {
    let a = i128::from(schedule.a);
    let b = i128::from(schedule.b);
    let w128 = i128::from(w);
    let max_col_contrib = b * ((cols - 1) as i128);
    let r_min = if w128 > max_col_contrib {
        ((w128 - max_col_contrib + a - 1) / a) as usize
    } else {
        0
    };
    let r_max = ((w128 / a) as usize).min(rows - 1);
    for r in r_min..=r_max {
        let rem = w128 - a * (r as i128);
        if rem >= 0 && rem % b == 0 {
            let c = (rem / b) as usize;
            if c < cols {
                out.push((r, c));
            }
        }
    }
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

/// Bottom-up anti-diagonal wavefront-skewed Corpus `#3` Levenshtein edit distance
/// executed over `sched`, guaranteed bit-identical to [`edit_distance_memo_pull`].
pub fn edit_distance_wavefront(
    a: &[u8],
    b: &[u8],
    sched: Option<&HeartbeatScheduler>,
) -> Result<i64, WavefrontError> {
    let rows = a.len() + 1;
    let cols = b.len() + 1;
    let deps = [
        DpDep2D { di: 1, dj: 0 },
        DpDep2D { di: 0, dj: 1 },
        DpDep2D { di: 1, dj: 1 },
    ];
    let schedule = plan_wavefront_skew_2d(&deps, 16, 16)?;
    let mut grid = vec![0i64; rows * cols];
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

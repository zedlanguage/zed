//! Cache-resident `R x C` anti-diagonal tiled 2D hyperplane wavefront planner,
//! `O(m + n)` active-frontier boundary layout (`<= O((m/R)n + (n/C)m)`), and
//! `ZED_THREADS`-aware worker resolution (`W7`).
//!
//! # Mathematical Equivalence Proof (`RUST_STANDARDS.md §4`)
//! Let `D[0..=m][0..=n]` be any 2D DP recurrence whose interior cells `(i, j)`
//! (`1 <= i <= m, 1 <= j <= n`) depend exclusively on `(i-1, j)`, `(i, j-1)`,
//! and `(i-1, j-1)` (dependence set `{(1,0), (0,1), (1,1)}`, certified normal
//! `n = (1, 1)`). Partitioning `1..=m` into `ti_count = ceil(m/R)` strips and
//! `1..=n` into `tj_count = ceil(n/C)` strips yields a tile DAG in which tile
//! `(I, J)` depends strictly on `(I-1, J)`, `(I, J-1)` (diagonal `w - 1`) and
//! `(I-1, J-1)` (diagonal `w - 2`). Executing tile anti-diagonals `w = I + J`
//! sequentially across `w` and concurrently across all tiles sharing `w` visits
//! every interior cell `(i, j)` once with the identical boundary and neighbor
//! values as row-major serial execution. Therefore `D[m][n]`, `D[m][0..=n]`,
//! and `D[0..=m][n]` are bit-identical for all `m, n >= 0`, all `R, C >= 1`,
//! and all worker counts `1..=MAX_HEARTBEAT_WORKERS`.

#![forbid(unsafe_code)]

mod edit;
mod exec;

use std::num::NonZeroUsize;

use crate::heartbeat::{MAX_HEARTBEAT_WORKERS, resolve_env_workers};
use crate::wavefront::WavefrontError;

pub use edit::{
    edit_distance_serial_omin, edit_distance_serial_omin_i64, edit_distance_tiled,
    edit_distance_tiled_boundaries, edit_distance_tiled_i64, edit_distance_tiled_i64_boundaries,
    edit_distance_tiled_with_sched,
};
pub use exec::wavefront_tiled_2d_run;

/// Default tile row height `R` (`256` rows fit one scalar row buffer in L1d).
pub const DEFAULT_TILE_ROWS: usize = 256;

/// Default tile column width `C` (`256` columns = `2_056` bytes per `i64` row buffer).
pub const DEFAULT_TILE_COLS: usize = 256;

/// Minimum grid cell count (`m * n >= 65_536`) required before spawning parallel
/// anti-diagonal tiled wavefront execution (`W7`).
pub const WAVEFRONT_MIN_WORK_QUANTUM: usize = 65_536;

/// Default maximum automatic worker count for tiled 2D wavefronts when neither
/// `ZED_THREADS` nor `ZED_RT_WORKERS` is set (`1..=16` CPU cores).
pub const WAVEFRONT_DEFAULT_MAX_WORKERS: usize = 16;

pub(crate) const STACK_ROW_CAP: usize = 256;

/// Tile dimensions `(tile_r, tile_c)` for `R x C` anti-diagonal wavefront tiling.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TileSpec {
    /// Tile height `R >= 1`.
    pub tile_r: usize,
    /// Tile width `C >= 1`.
    pub tile_c: usize,
}

impl TileSpec {
    /// Default cache-resident `256 x 256` tile specification.
    pub const DEFAULT: Self = Self {
        tile_r: DEFAULT_TILE_ROWS,
        tile_c: DEFAULT_TILE_COLS,
    };

    /// Validates and constructs a [`TileSpec`], rejecting zero dimensions fail-closed.
    pub const fn new(tile_r: usize, tile_c: usize) -> Result<Self, WavefrontError> {
        if tile_r == 0 || tile_c == 0 {
            return Err(WavefrontError::InvalidTileSize { tile_size: 0 });
        }
        Ok(Self { tile_r, tile_c })
    }

    /// Constructs a [`TileSpec`], substituting [`DEFAULT_TILE_ROWS`] / [`DEFAULT_TILE_COLS`]
    /// whenever an argument is `0`.
    #[must_use]
    pub const fn or_default(tile_r: usize, tile_c: usize) -> Self {
        Self {
            tile_r: if tile_r == 0 {
                DEFAULT_TILE_ROWS
            } else {
                tile_r
            },
            tile_c: if tile_c == 0 {
                DEFAULT_TILE_COLS
            } else {
                tile_c
            },
        }
    }

    /// Validates that both tile dimensions are `>= 1`.
    pub const fn validate(self) -> Result<(), WavefrontError> {
        if self.tile_r == 0 || self.tile_c == 0 {
            return Err(WavefrontError::InvalidTileSize { tile_size: 0 });
        }
        Ok(())
    }
}

impl Default for TileSpec {
    fn default() -> Self {
        Self::DEFAULT
    }
}

/// Exclusive 0-based interior bounds `(r0..r1, c0..c1)` and tile coordinates `(ti, tj)`
/// passed to a tile-level wavefront kernel (covering 1-based DP cells `r0+1..=r1`, `c0+1..=c1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TileBounds {
    /// Start row offset (`0 <= r0 < r1 <= m`).
    pub r0: usize,
    /// Exclusive end row offset (`r1 <= m`).
    pub r1: usize,
    /// Start column offset (`0 <= c0 < c1 <= n`).
    pub c0: usize,
    /// Exclusive end column offset (`c1 <= n`).
    pub c1: usize,
    /// Tile row coordinate `I = r0 / R`.
    pub ti: usize,
    /// Tile column coordinate `J = c0 / C`.
    pub tj: usize,
}

impl TileBounds {
    /// Number of interior rows in this tile (`r1 - r0`).
    #[inline]
    #[must_use]
    pub const fn rows(self) -> usize {
        self.r1 - self.r0
    }

    /// Number of interior columns in this tile (`c1 - c0`).
    #[inline]
    #[must_use]
    pub const fn cols(self) -> usize {
        self.c1 - self.c0
    }
}

/// Validated `R x C` tile-grid decomposition and boundary-storage accounting for an `m x n` DP.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TileGridLayout {
    /// Interior row count `m` (`D` has `m + 1` rows).
    pub m: usize,
    /// Interior column count `n` (`D` has `n + 1` columns).
    pub n: usize,
    /// Tile row height `R`.
    pub tile_r: usize,
    /// Tile column width `C`.
    pub tile_c: usize,
    /// Number of tile rows `ceil(m / R)`.
    pub ti_count: usize,
    /// Number of tile columns `ceil(n / C)`.
    pub tj_count: usize,
    /// Total tile anti-diagonals `ti_count + tj_count - 1` (`0` if `m == 0 || n == 0`).
    pub diagonals: usize,
}

impl TileGridLayout {
    /// Validates `(m, n, spec)` and computes the exact tile-grid layout (`O(1)`, zero alloc).
    pub const fn plan(m: usize, n: usize, spec: TileSpec) -> Result<Self, WavefrontError> {
        if let Err(e) = spec.validate() {
            return Err(e);
        }
        if m.checked_add(1).is_none() || n.checked_add(1).is_none() {
            return Err(WavefrontError::InvalidGridDims { rows: m, cols: n });
        }
        if m == 0 || n == 0 {
            return Ok(Self {
                m,
                n,
                tile_r: spec.tile_r,
                tile_c: spec.tile_c,
                ti_count: 0,
                tj_count: 0,
                diagonals: 0,
            });
        }
        let ti_count = m.div_ceil(spec.tile_r);
        let tj_count = n.div_ceil(spec.tile_c);
        let Some(diagonals) = ti_count.checked_add(tj_count - 1) else {
            return Err(WavefrontError::InvalidGridDims { rows: m, cols: n });
        };
        Ok(Self {
            m,
            n,
            tile_r: spec.tile_r,
            tile_c: spec.tile_c,
            ti_count,
            tj_count,
            diagonals,
        })
    }

    /// Full tile-boundary cell count `(ceil(m/R) + 1) * (n + 1) + (ceil(n/C) + 1) * (m + 1)`.
    #[must_use]
    pub fn full_boundary_cells(self) -> Option<usize> {
        let hb = self.ti_count.checked_add(1)?.checked_mul(self.n + 1)?;
        let vb = self.tj_count.checked_add(1)?.checked_mul(self.m + 1)?;
        hb.checked_add(vb)
    }

    /// Active anti-diagonal frontier cell count `2 * m + 2 * n + ceil(n/C) + 2`
    /// (`O(m + n) <= O((m/R)n + (n/C)m)`).
    #[must_use]
    pub fn frontier_boundary_cells(self) -> Option<usize> {
        (self.n + 1)
            .checked_add(self.m + 1)?
            .checked_add(self.n)?
            .checked_add(self.m)?
            .checked_add(self.tj_count)
    }

    /// Equivalent dense table cell count `(m + 1) * (n + 1)`.
    #[must_use]
    pub const fn dense_grid_cells(self) -> Option<usize> {
        (self.m + 1).checked_mul(self.n + 1)
    }

    /// Returns `true` iff `workers > 1` and `m * n >= WAVEFRONT_MIN_WORK_QUANTUM`.
    #[inline]
    #[must_use]
    pub const fn should_parallelize(self, workers: usize) -> bool {
        if workers <= 1 || self.m == 0 || self.n == 0 {
            return false;
        }
        match self.m.checked_mul(self.n) {
            Some(cells) => cells >= WAVEFRONT_MIN_WORK_QUANTUM,
            None => true,
        }
    }

    /// Inclusive tile-row range `(ti_lo, ti_hi)` active on anti-diagonal `diag`.
    #[inline]
    #[must_use]
    pub const fn diag_tile_row_range(self, diag: usize) -> (usize, usize) {
        if self.ti_count == 0 || self.tj_count == 0 {
            return (1, 0);
        }
        let ti_lo = diag.saturating_sub(self.tj_count - 1);
        let ti_hi = if diag < self.ti_count - 1 {
            diag
        } else {
            self.ti_count - 1
        };
        (ti_lo, ti_hi)
    }
}

/// Complete output of a tiled 2D edit-distance execution including both final boundaries.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TiledWavefrontResult {
    /// Bottom-right cell `D[m][n]`.
    pub corner: i64,
    /// Complete bottom row `D[m][0..=n]`.
    pub last_row: Vec<i64>,
    /// Complete right column `D[0..=m][n]`.
    pub last_col: Vec<i64>,
    /// `true` iff execution crossed the parallel work quantum with `workers > 1`.
    pub used_parallel: bool,
    /// Effective worker count used (`1` on serial path).
    pub workers_used: usize,
    /// Tile anti-diagonals executed (`0` on serial/degenerate path).
    pub diagonals_executed: usize,
}

/// Resolves worker count for wavefront executors: explicit `requested` (`1..=256`),
/// or when `requested == 0`, checks `ZED_THREADS`, then `ZED_RT_WORKERS`, then host
/// `available_parallelism` clamped to `1..=WAVEFRONT_DEFAULT_MAX_WORKERS`.
pub fn resolve_wavefront_workers(requested: usize) -> Result<usize, WavefrontError> {
    if requested > MAX_HEARTBEAT_WORKERS {
        return Err(WavefrontError::InvalidHyperplane {
            reason: "wavefront worker count exceeds MAX_HEARTBEAT_WORKERS",
        });
    }
    if requested > 0 {
        return Ok(requested);
    }
    if let Some(env_w) = resolve_env_workers() {
        return Ok(env_w);
    }
    let avail = std::thread::available_parallelism()
        .map(NonZeroUsize::get)
        .unwrap_or(1);
    Ok(avail.clamp(1, WAVEFRONT_DEFAULT_MAX_WORKERS))
}

pub(crate) fn run_serial_antidiag_failure<F>(
    layout: TileGridLayout,
    top_row: &[i64],
    left_col: &[i64],
    eval_tile: &F,
    fallback: (usize, u32),
) -> WavefrontError
where
    F: Fn(TileBounds, &mut [i64], &[i64], &mut [i64]) -> Result<(), (usize, u32)>,
{
    let mut hb = top_row.to_vec();
    let mut vb = left_col.to_vec();
    let mut diag_h = vec![0i64; layout.n];
    let mut diag_v = vec![0i64; layout.m];
    let mut corners = vec![0i64; layout.tj_count];
    let mut row_buf = vec![0i64; layout.tile_c + 1];
    let mut left_in = vec![0i64; layout.tile_r];
    let mut right_out = vec![0i64; layout.tile_r];
    for diag in 0..layout.diagonals {
        let (ti_lo, ti_hi) = layout.diag_tile_row_range(diag);
        for ti in ti_lo..=ti_hi {
            let tj = diag - ti;
            let r0 = ti * layout.tile_r;
            let r1 = (r0 + layout.tile_r).min(layout.m);
            let c0 = tj * layout.tile_c;
            let c1 = (c0 + layout.tile_c).min(layout.n);
            let (w, h) = (c1 - c0, r1 - r0);
            row_buf[0] = if tj == 0 { left_col[r0] } else { corners[tj] };
            row_buf[1..=w].copy_from_slice(&hb[c0 + 1..=c1]);
            left_in[..h].copy_from_slice(&vb[r0 + 1..=r1]);
            let bounds = TileBounds {
                r0,
                r1,
                c0,
                c1,
                ti,
                tj,
            };
            if let Err((cell_idx, atom_id)) = eval_tile(
                bounds,
                &mut row_buf[..=w],
                &left_in[..h],
                &mut right_out[..h],
            ) {
                return WavefrontError::FailureAtom {
                    wave: diag,
                    cell_idx,
                    atom_id,
                };
            }
            diag_h[c0..c1].copy_from_slice(&row_buf[1..=w]);
            diag_v[r0..r1].copy_from_slice(&right_out[..h]);
        }
        for ti in ti_lo..=ti_hi {
            let tj = diag - ti;
            let r0 = ti * layout.tile_r;
            let r1 = (r0 + layout.tile_r).min(layout.m);
            let c0 = tj * layout.tile_c;
            let c1 = (c0 + layout.tile_c).min(layout.n);
            if tj + 1 < layout.tj_count {
                corners[tj + 1] = hb[c1];
            }
            hb[c0 + 1..=c1].copy_from_slice(&diag_h[c0..c1]);
            vb[r0 + 1..=r1].copy_from_slice(&diag_v[r0..r1]);
        }
    }
    WavefrontError::FailureAtom {
        wave: 0,
        cell_idx: fallback.0,
        atom_id: fallback.1,
    }
}

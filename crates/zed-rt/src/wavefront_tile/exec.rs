//! Safe `R x C` anti-diagonal parallel tiled wavefront executor and L1D-tiled
//! zero-scheduler serial strip fast path (`#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use std::sync::Mutex;
use std::sync::atomic::{AtomicI64, AtomicU64, AtomicUsize, Ordering};

use crate::cancel_group::TaskPriority;
use crate::heartbeat::HeartbeatScheduler;
use crate::wavefront::WavefrontError;
use crate::wavefront_tile::{
    STACK_ROW_CAP, TileBounds, TileGridLayout, TileSpec, run_serial_antidiag_failure,
};

const SPIN_BEFORE_YIELD: usize = 2048;

/// Executes an `m x n` 2D `(1, 1)` hyperplane wavefront DP via `R x C` anti-diagonal
/// parallel tiling over `sched` or L1D-tiled serial strips (`0` B extra heap for small `n`).
/// Guarantees deterministic lexicographically smallest `(wave, cell_idx, atom_id)` failure.
#[expect(
    clippy::too_many_arguments,
    reason = "tiled 2D wavefront driver takes scheduler, dims, tile spec, boundaries, and kernel"
)]
pub fn wavefront_tiled_2d_run<F>(
    sched: Option<&HeartbeatScheduler>,
    m: usize,
    n: usize,
    tile: TileSpec,
    top_row: &[i64],
    left_col: &[i64],
    last_row_out: Option<&mut [i64]>,
    last_col_out: Option<&mut [i64]>,
    eval_tile: &F,
) -> Result<i64, WavefrontError>
where
    F: Fn(TileBounds, &mut [i64], &[i64], &mut [i64]) -> Result<(), (usize, u32)> + Sync,
{
    let layout = TileGridLayout::plan(m, n, tile)?;
    validate_boundary_slices(m, n, top_row, left_col, &last_row_out, &last_col_out)?;
    if m == 0 {
        if let Some(lr) = last_row_out {
            lr.copy_from_slice(top_row);
        }
        if let Some(lc) = last_col_out {
            lc[0] = top_row[n];
        }
        return Ok(top_row[n]);
    }
    if n == 0 {
        if let Some(lr) = last_row_out {
            lr[0] = left_col[m];
        }
        if let Some(lc) = last_col_out {
            lc.copy_from_slice(left_col);
        }
        return Ok(left_col[m]);
    }
    match sched {
        Some(s)
            if layout.should_parallelize(s.worker_count())
                && layout.diagonals < (u32::MAX as usize) =>
        {
            run_parallel_antidiag(
                s,
                layout,
                top_row,
                left_col,
                last_row_out,
                last_col_out,
                eval_tile,
            )
        }
        _ => run_serial_strips(
            layout,
            top_row,
            left_col,
            last_row_out,
            last_col_out,
            eval_tile,
        ),
    }
}

fn validate_boundary_slices(
    m: usize,
    n: usize,
    top_row: &[i64],
    left_col: &[i64],
    last_row_out: &Option<&mut [i64]>,
    last_col_out: &Option<&mut [i64]>,
) -> Result<(), WavefrontError> {
    let (rows, cols) = (m + 1, n + 1);
    if top_row.len() != cols
        || left_col.len() != rows
        || last_row_out.as_ref().is_some_and(|lr| lr.len() != cols)
        || last_col_out.as_ref().is_some_and(|lc| lc.len() != rows)
    {
        return Err(WavefrontError::InvalidGridDims { rows, cols });
    }
    Ok(())
}

fn run_serial_strip_tiled<F>(
    layout: TileGridLayout,
    strip: (usize, usize, usize),
    row_buf: &mut [i64],
    left_slice: &[i64],
    mut last_col_strip: Option<&mut [i64]>,
    eval_tile: &F,
) -> Result<(), (usize, u32)>
where
    F: Fn(TileBounds, &mut [i64], &[i64], &mut [i64]) -> Result<(), (usize, u32)>,
{
    let (r0, r1, ti) = strip;
    let (h, n, col_step) = (r1 - r0, layout.n, layout.tile_c.max(1));
    let (mut left_buf, mut right_buf) = ([0i64; STACK_ROW_CAP], [0i64; STACK_ROW_CAP]);
    let (mut c0, mut tj, mut saved_top) = (0usize, 0usize, row_buf[0]);
    while c0 < n {
        let c1 = (c0 + col_step).min(n);
        let next_saved = row_buf[c1];
        row_buf[c0] = saved_top;
        let bounds = TileBounds {
            r0,
            r1,
            c0,
            c1,
            ti,
            tj,
        };
        let left_in = if tj == 0 { left_slice } else { &left_buf[..h] };
        let right_out: &mut [i64] = if c1 == n {
            last_col_strip.as_deref_mut().unwrap_or(&mut right_buf[..h])
        } else {
            &mut right_buf[..h]
        };
        eval_tile(bounds, &mut row_buf[c0..=c1], left_in, right_out)?;
        if c1 < n {
            core::mem::swap(&mut left_buf, &mut right_buf);
        }
        (saved_top, c0, tj) = (next_saved, c1, tj + 1);
    }
    Ok(())
}

fn run_serial_strips<F>(
    layout: TileGridLayout,
    top_row: &[i64],
    left_col: &[i64],
    last_row_out: Option<&mut [i64]>,
    mut last_col_out: Option<&mut [i64]>,
    eval_tile: &F,
) -> Result<i64, WavefrontError>
where
    F: Fn(TileBounds, &mut [i64], &[i64], &mut [i64]) -> Result<(), (usize, u32)>,
{
    let (m, n) = (layout.m, layout.n);
    if let Some(lc) = last_col_out.as_deref_mut() {
        lc[0] = top_row[n];
    }
    let mut stack_row = [0i64; STACK_ROW_CAP + 1];
    let mut heap_row: Vec<i64>;
    let row_buf: &mut [i64] = if let Some(lr) = last_row_out {
        lr.copy_from_slice(top_row);
        lr
    } else if n <= STACK_ROW_CAP {
        stack_row[..=n].copy_from_slice(top_row);
        &mut stack_row[..=n]
    } else {
        heap_row = top_row.to_vec();
        &mut heap_row
    };
    let use_col_tiling = n > layout.tile_c && m > 1;
    let strip_h = if use_col_tiling {
        layout.tile_r.min(STACK_ROW_CAP)
    } else {
        STACK_ROW_CAP
    };
    let mut stack_right = [0i64; STACK_ROW_CAP];
    let (mut r0, mut strip) = (0usize, 0usize);
    while r0 < m {
        let r1 = (r0 + strip_h).min(m);
        let h = r1 - r0;
        let res = if use_col_tiling {
            let lc_strip = last_col_out.as_deref_mut().map(|lc| &mut lc[r0 + 1..=r1]);
            run_serial_strip_tiled(
                layout,
                (r0, r1, strip),
                row_buf,
                &left_col[r0 + 1..=r1],
                lc_strip,
                eval_tile,
            )
        } else {
            let bounds = TileBounds {
                r0,
                r1,
                c0: 0,
                c1: n,
                ti: strip,
                tj: 0,
            };
            let right_slice: &mut [i64] = match last_col_out.as_deref_mut() {
                Some(lc) => &mut lc[r0 + 1..=r1],
                None => &mut stack_right[..h],
            };
            eval_tile(bounds, row_buf, &left_col[r0 + 1..=r1], right_slice)
        };
        if let Err(err) = res {
            return Err(if layout.ti_count > 1 || layout.tj_count > 1 {
                run_serial_antidiag_failure(layout, top_row, left_col, eval_tile, err)
            } else {
                WavefrontError::FailureAtom {
                    wave: 0,
                    cell_idx: err.0,
                    atom_id: err.1,
                }
            });
        }
        r0 = r1;
        strip += 1;
    }
    Ok(row_buf[n])
}

/// Active-frontier shared state for the persistent anti-diagonal swarm.
///
/// Memory footprint is `O(m + n)` (`<= O((m/R)n + (n/C)m)`). Every interior tile
/// executes exclusively on stack-local non-atomic slices (`0` atomics inside tiles).
struct SwarmFrontier<'a> {
    layout: TileGridLayout,
    left_col: &'a [i64],
    hb: Vec<AtomicI64>,
    vb: Vec<AtomicI64>,
    diag_h_out: Vec<AtomicI64>,
    diag_v_out: Vec<AtomicI64>,
    corners: Vec<AtomicI64>,
    diag_state: AtomicU64,
    done_in_diag: AtomicUsize,
    first_fail: Mutex<Option<(usize, usize, usize, u32)>>,
}

impl<'a> SwarmFrontier<'a> {
    fn new(layout: TileGridLayout, top_row: &[i64], left_col: &'a [i64]) -> Self {
        Self {
            layout,
            left_col,
            hb: top_row.iter().copied().map(AtomicI64::new).collect(),
            vb: left_col.iter().copied().map(AtomicI64::new).collect(),
            diag_h_out: (0..layout.n).map(|_| AtomicI64::new(0)).collect(),
            diag_v_out: (0..layout.m).map(|_| AtomicI64::new(0)).collect(),
            corners: (0..layout.tj_count).map(|_| AtomicI64::new(0)).collect(),
            diag_state: AtomicU64::new(0),
            done_in_diag: AtomicUsize::new(0),
            first_fail: Mutex::new(None),
        }
    }

    fn record_failure(&self, diag: usize, ti: usize, cell_idx: usize, atom_id: u32) {
        let mut guard = self
            .first_fail
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let replace = match *guard {
            None => true,
            Some((_, prev_ti, prev_cell, prev_atom)) => {
                (ti, cell_idx, atom_id) < (prev_ti, prev_cell, prev_atom)
            }
        };
        if replace {
            *guard = Some((diag, ti, cell_idx, atom_id));
        }
    }

    fn finish_diagonal(&self, diag: usize) {
        let has_fail = self
            .first_fail
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .is_some();
        if has_fail {
            self.diag_state
                .store((self.layout.diagonals as u64) << 32, Ordering::Release);
            return;
        }
        let (ti_lo, ti_hi) = self.layout.diag_tile_row_range(diag);
        for ti in ti_lo..=ti_hi {
            let tj = diag - ti;
            let (r0, c0) = (ti * self.layout.tile_r, tj * self.layout.tile_c);
            let (r1, c1) = (
                (r0 + self.layout.tile_r).min(self.layout.m),
                (c0 + self.layout.tile_c).min(self.layout.n),
            );
            if tj + 1 < self.layout.tj_count {
                self.corners[tj + 1].store(self.hb[c1].load(Ordering::Relaxed), Ordering::Relaxed);
            }
            for c in c0..c1 {
                self.hb[c + 1].store(
                    self.diag_h_out[c].load(Ordering::Relaxed),
                    Ordering::Relaxed,
                );
            }
            for r in r0..r1 {
                self.vb[r + 1].store(
                    self.diag_v_out[r].load(Ordering::Relaxed),
                    Ordering::Relaxed,
                );
            }
        }
        self.done_in_diag.store(0, Ordering::Relaxed);
        self.diag_state
            .store(((diag + 1) as u64) << 32, Ordering::Release);
    }

    fn run_tile_with_scratch<F>(
        &self,
        diag: usize,
        ti: usize,
        tj: usize,
        scratch: &mut TileScratch<'_>,
        eval_tile: &F,
    ) where
        F: Fn(TileBounds, &mut [i64], &[i64], &mut [i64]) -> Result<(), (usize, u32)>,
    {
        let (r0, c0) = (ti * self.layout.tile_r, tj * self.layout.tile_c);
        let (r1, c1) = (
            (r0 + self.layout.tile_r).min(self.layout.m),
            (c0 + self.layout.tile_c).min(self.layout.n),
        );
        let (w, h) = (c1 - c0, r1 - r0);
        let row_buf = &mut scratch.row[..=w];
        let left_in = &mut scratch.left[..h];
        let right_out = &mut scratch.right[..h];

        row_buf[0] = if tj == 0 {
            self.left_col[r0]
        } else {
            self.corners[tj].load(Ordering::Relaxed)
        };
        for (dst, src) in row_buf[1..=w].iter_mut().zip(&self.hb[c0 + 1..=c1]) {
            *dst = src.load(Ordering::Relaxed);
        }
        for (dst, src) in left_in.iter_mut().zip(&self.vb[r0 + 1..=r1]) {
            *dst = src.load(Ordering::Relaxed);
        }
        let bounds = TileBounds {
            r0,
            r1,
            c0,
            c1,
            ti,
            tj,
        };
        match eval_tile(bounds, row_buf, left_in, right_out) {
            Ok(()) => {
                for (dst, &val) in self.diag_h_out[c0..c1].iter().zip(&row_buf[1..=w]) {
                    dst.store(val, Ordering::Relaxed);
                }
                for (dst, &val) in self.diag_v_out[r0..r1].iter().zip(right_out.iter()) {
                    dst.store(val, Ordering::Relaxed);
                }
            }
            Err((cell_idx, atom_id)) => self.record_failure(diag, ti, cell_idx, atom_id),
        }
    }

    fn worker_loop<F>(&self, eval_tile: &F)
    where
        F: Fn(TileBounds, &mut [i64], &[i64], &mut [i64]) -> Result<(), (usize, u32)>,
    {
        let mut stack_row = [0i64; STACK_ROW_CAP + 1];
        let mut heap_row: Vec<i64>;
        let row_scratch: &mut [i64] = if self.layout.tile_c <= STACK_ROW_CAP {
            &mut stack_row
        } else {
            heap_row = vec![0i64; self.layout.tile_c + 1];
            &mut heap_row
        };
        let mut stack_left = [0i64; STACK_ROW_CAP];
        let mut stack_right = [0i64; STACK_ROW_CAP];
        let mut heap_left: Vec<i64>;
        let mut heap_right: Vec<i64>;
        let (left_scratch, right_scratch): (&mut [i64], &mut [i64]) =
            if self.layout.tile_r <= STACK_ROW_CAP {
                (&mut stack_left, &mut stack_right)
            } else {
                heap_left = vec![0i64; self.layout.tile_r];
                heap_right = vec![0i64; self.layout.tile_r];
                (&mut heap_left, &mut heap_right)
            };

        let mut scratch = TileScratch {
            row: row_scratch,
            left: left_scratch,
            right: right_scratch,
        };
        let mut spins = 0usize;
        loop {
            let state = self.diag_state.load(Ordering::Acquire);
            let diag = (state >> 32) as usize;
            if diag >= self.layout.diagonals {
                return;
            }
            let k = (state & 0xFFFF_FFFF) as usize;
            let (ti_lo, ti_hi) = self.layout.diag_tile_row_range(diag);
            let k_count = ti_hi - ti_lo + 1;
            if k >= k_count {
                spins += 1;
                if spins < SPIN_BEFORE_YIELD {
                    std::hint::spin_loop();
                } else {
                    std::thread::yield_now();
                    spins = 0;
                }
                continue;
            }
            let next = ((diag as u64) << 32) | ((k + 1) as u64);
            if self
                .diag_state
                .compare_exchange_weak(state, next, Ordering::Acquire, Ordering::Relaxed)
                .is_err()
            {
                continue;
            }
            spins = 0;
            let ti = ti_lo + k;
            let tj = diag - ti;
            self.run_tile_with_scratch(diag, ti, tj, &mut scratch, eval_tile);
            let prev_done = self.done_in_diag.fetch_add(1, Ordering::AcqRel);
            if prev_done + 1 == k_count {
                self.finish_diagonal(diag);
            }
        }
    }
}

struct TileScratch<'a> {
    row: &'a mut [i64],
    left: &'a mut [i64],
    right: &'a mut [i64],
}

fn run_parallel_antidiag<F>(
    sched: &HeartbeatScheduler,
    layout: TileGridLayout,
    top_row: &[i64],
    left_col: &[i64],
    last_row_out: Option<&mut [i64]>,
    last_col_out: Option<&mut [i64]>,
    eval_tile: &F,
) -> Result<i64, WavefrontError>
where
    F: Fn(TileBounds, &mut [i64], &[i64], &mut [i64]) -> Result<(), (usize, u32)> + Sync,
{
    let frontier = SwarmFrontier::new(layout, top_row, left_col);
    let max_active = layout.ti_count.min(layout.tj_count).max(1);
    let active_workers = sched.worker_count().min(max_active);
    sched.scope(|ctx| {
        ctx.run_driver_swarm(active_workers, TaskPriority::Mandatory, &|_| {
            frontier.worker_loop(eval_tile);
        });
    });

    if let Some((wave, _, cell_idx, atom_id)) = *frontier
        .first_fail
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
    {
        return Err(WavefrontError::FailureAtom {
            wave,
            cell_idx,
            atom_id,
        });
    }

    frontier.hb[0].store(left_col[layout.m], Ordering::Relaxed);
    frontier.vb[0].store(top_row[layout.n], Ordering::Relaxed);
    if let Some(lr) = last_row_out {
        for (dst, src) in lr.iter_mut().zip(frontier.hb.iter()) {
            *dst = src.load(Ordering::Relaxed);
        }
    }
    if let Some(lc) = last_col_out {
        for (dst, src) in lc.iter_mut().zip(frontier.vb.iter()) {
            *dst = src.load(Ordering::Relaxed);
        }
    }
    Ok(frontier.hb[layout.n].load(Ordering::Relaxed))
}

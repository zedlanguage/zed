//! Parallel `d`-D tiled affine wavefront execution over [`HeartbeatScheduler`],
//! `W`-wide SIMD-strip batches across every intra-tile hyperplane, and deterministic
//! minimum-`(w, flat)` fail-closed error ordering.
//!
//! # Deterministic Failure Theorem
//! Workers skip every line whose wave exceeds the shared failure horizon `w_f` (the
//! smallest failing wave recorded so far). Any evaluated cell `p` has `w(p) <= w_f`, so
//! each input `p - d_k` has `w < w_f`, was evaluated earlier (tile-wave barrier or
//! program order inside one tile), and succeeded. The unique minimum failing
//! `(w, flat)` cell is therefore always evaluated and reported, identically to
//! point-level hyperplane execution, for every worker count.

#![forbid(unsafe_code)]

use std::sync::atomic::{AtomicI64, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Mutex, PoisonError};

use super::tiles::decode_mixed;
use super::{
    AFFINE_MAX_SIMD_LANES, AffineCellKernel, AffineDispatchMode, AffineGridView, AffineStrip,
    AffineTilePlan,
};
use crate::cancel_group::TaskPriority;
use crate::heartbeat::HeartbeatScheduler;
use crate::wavefront::{CellOutcome, WavefrontError};

const SPIN_BEFORE_YIELD: usize = 2048;

/// Output of a full-grid affine wavefront execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AffineRunOutput {
    /// Row-major grid of every computed cell (`len == volume`).
    pub grid: Vec<i64>,
    /// `true` iff tile waves ran in parallel over the scheduler.
    pub used_parallel: bool,
    /// Workers that participated (`1` on the serial path).
    pub workers_used: usize,
    /// Non-empty tile waves executed.
    pub tile_waves: usize,
    /// Non-empty tiles executed.
    pub tiles: usize,
}

/// Shared deterministic minimum-`(w, flat)` failure tracker.
pub(crate) struct FailState {
    horizon: AtomicI64,
    first: Mutex<Option<(i64, usize, u32)>>,
}

impl FailState {
    pub(crate) const fn new() -> Self {
        Self {
            horizon: AtomicI64::new(i64::MAX),
            first: Mutex::new(None),
        }
    }

    /// Smallest failing wave recorded so far (`i64::MAX` when none).
    pub(crate) fn horizon(&self) -> i64 {
        self.horizon.load(Ordering::Relaxed)
    }

    /// Records a failing cell, keeping the lexicographically smallest `(w, flat)`.
    pub(crate) fn record(&self, wave: i64, flat: usize, atom_id: u32) {
        let mut guard = self.first.lock().unwrap_or_else(PoisonError::into_inner);
        if (*guard).is_none_or(|(w, f, _)| (wave, flat) < (w, f)) {
            *guard = Some((wave, flat, atom_id));
        }
        self.horizon.fetch_min(wave, Ordering::Relaxed);
    }

    /// Converts the recorded failure into `WavefrontError::FailureAtom`.
    pub(crate) fn into_result(self, w_min: i64) -> Result<(), WavefrontError> {
        match self
            .first
            .into_inner()
            .unwrap_or_else(PoisonError::into_inner)
        {
            None => Ok(()),
            Some((w, cell_idx, atom_id)) => Err(WavefrontError::FailureAtom {
                wave: usize::try_from(w.abs_diff(w_min)).unwrap_or(usize::MAX),
                cell_idx,
                atom_id,
            }),
        }
    }
}

/// Shared read-only state for evaluating `v`-lines as SIMD strips.
pub(crate) struct LineCtx<'a, K: ?Sized> {
    pub(crate) plan: &'a AffineTilePlan,
    pub(crate) kernel: &'a K,
    pub(crate) view: AffineGridView<'a>,
    pub(crate) cells: &'a [AtomicI64],
    pub(crate) fail: &'a FailState,
    pub(crate) step: &'a [i64],
    pub(crate) lane_stride: i64,
    pub(crate) slot_stride: i64,
    pub(crate) lanes: usize,
}

const fn floor_div(a: i64, b: i64) -> i64 {
    a.div_euclid(b)
}

const fn ceil_div(a: i64, b: i64) -> i64 {
    -((-a).div_euclid(b))
}

/// Inclusive `t`-range with `0 <= t < len` and `0 <= p + t v < N` (contiguous by convexity).
pub(crate) fn clip_line(p: &[i64], v: &[i64], dims: &[usize], len: usize) -> Option<(i64, i64)> {
    let (mut lo, mut hi) = (0i64, len as i64 - 1);
    for ((&pb, &vb), &n) in p.iter().zip(v).zip(dims) {
        let top = n as i64 - 1;
        if vb > 0 {
            lo = lo.max(ceil_div(-pb, vb));
            hi = hi.min(floor_div(top - pb, vb));
        } else if vb < 0 {
            lo = lo.max(ceil_div(pb - top, -vb));
            hi = hi.min(floor_div(pb, -vb));
        } else if !(0..=top).contains(&pb) {
            return None;
        }
    }
    (lo <= hi).then_some((lo, hi))
}

impl<K: AffineCellKernel + ?Sized> LineCtx<'_, K> {
    fn commit(&self, wave: i64, flat0: usize, slot0: usize, out: &[CellOutcome<i64>]) {
        for (j, outcome) in out.iter().enumerate() {
            let jj = j as i64;
            match *outcome {
                CellOutcome::Ok(v) => {
                    let slot = (slot0 as i64 + jj * self.slot_stride) as usize;
                    if let Some(c) = self.cells.get(slot) {
                        c.store(v, Ordering::Relaxed);
                    }
                }
                CellOutcome::FailAtom(atom) => {
                    let flat = (flat0 as i64 + jj * self.lane_stride) as usize;
                    self.fail.record(wave, flat, atom);
                }
            }
        }
    }

    /// Evaluates cells `p + t v` for `t in [t_lo, t_hi]`: `W`-wide strips while at
    /// least `W` cells remain, then scalar tail cells.
    pub(crate) fn run_line(&self, wave: i64, p: &[i64], t_lo: i64, t_hi: i64, base: &mut [usize]) {
        let strides = self.plan.spec().strides();
        let w_lanes = self.lanes as i64;
        let mut out = [CellOutcome::Ok(0i64); AFFINE_MAX_SIMD_LANES];
        let mut t = t_lo;
        while t <= t_hi {
            let lanes = if w_lanes > 1 && t_hi - t + 1 >= w_lanes {
                self.lanes
            } else {
                1
            };
            let mut flat = 0usize;
            for (((b, &pb), &vb), &s) in base.iter_mut().zip(p).zip(self.step).zip(strides) {
                *b = (pb + t * vb) as usize;
                flat += *b * s;
            }
            let slot0 = match self.view.ring {
                None => flat,
                Some(r) => r.slot(self.plan.spec(), base),
            };
            if lanes == 1 {
                out[0] = self.kernel.eval_cell(base, flat, &self.view);
            } else {
                let strip = AffineStrip {
                    wave,
                    base,
                    step: self.step,
                    base_flat: flat,
                    lane_stride: self.lane_stride,
                    lanes,
                };
                self.kernel
                    .eval_strip(&strip, &self.view, &mut out[..lanes]);
            }
            self.commit(wave, flat, slot0, &out[..lanes]);
            t += lanes as i64;
        }
    }
}

/// Per-worker reusable coordinate buffers (allocated once per worker).
pub(crate) struct Scratch {
    tile: Vec<usize>,
    p0: Vec<i64>,
    p: Vec<i64>,
    base: Vec<usize>,
}

impl Scratch {
    pub(crate) fn new(d: usize) -> Self {
        Self {
            tile: vec![0; d],
            p0: vec![0; d],
            p: vec![0; d],
            base: vec![0; d],
        }
    }
}

/// Executes every template line of tile `tile_id` in ascending wave order.
fn run_tile<K: AffineCellKernel + ?Sized>(ctx: &LineCtx<'_, K>, tile_id: usize, s: &mut Scratch) {
    let plan = ctx.plan;
    let (grid, tpl, spec) = (&plan.grid, &plan.template, plan.spec());
    let d = s.tile.len();
    decode_mixed(tile_id, &grid.counts, &mut s.tile);
    for (row, p0) in plan.skew.inverse().chunks_exact(d).zip(s.p0.iter_mut()) {
        let mut acc = 0i128;
        for (((&a, &l), &t), &b) in row.iter().zip(&grid.lo).zip(&s.tile).zip(&grid.extents) {
            acc += i128::from(a) * (i128::from(l) + (t as i128) * (b as i128));
        }
        *p0 = acc as i64;
    }
    let w0: i128 = spec
        .normal()
        .iter()
        .zip(&s.p0)
        .map(|(&n, &x)| i128::from(n) * i128::from(x))
        .sum();
    for (i, (&w_rel, &len)) in tpl.w_rel.iter().zip(&tpl.lens).enumerate() {
        let wave = (w0 + i128::from(w_rel)) as i64;
        if wave > ctx.fail.horizon() {
            break;
        }
        for ((p, &a), &b) in s.p.iter_mut().zip(&s.p0).zip(tpl.start(i)) {
            *p = a + b;
        }
        if let Some((lo, hi)) = clip_line(&s.p, ctx.step, spec.dims(), len) {
            ctx.run_line(wave, &s.p, lo, hi, &mut s.base);
        }
    }
}

/// Persistent tile-wave swarm with a packed `(wave << 32) | next_k` claim word.
struct Swarm<'a, 'c, K: ?Sized> {
    ctx: &'c LineCtx<'a, K>,
    state: AtomicU64,
    done: AtomicUsize,
}

impl<K: AffineCellKernel + ?Sized> Swarm<'_, '_, K> {
    fn worker_loop(&self) {
        let grid = &self.ctx.plan.grid;
        let waves = grid.wave_count();
        let mut scratch = Scratch::new(grid.counts.len());
        let mut spins = 0usize;
        loop {
            let state = self.state.load(Ordering::Acquire);
            let wave = (state >> 32) as usize;
            if wave >= waves {
                return;
            }
            let k = (state & 0xFFFF_FFFF) as usize;
            let tiles = grid.wave_tiles(wave);
            if k >= tiles.len() {
                spins += 1;
                if spins < SPIN_BEFORE_YIELD {
                    std::hint::spin_loop();
                } else {
                    std::thread::yield_now();
                    spins = 0;
                }
                continue;
            }
            let next = ((wave as u64) << 32) | (k as u64 + 1);
            if self
                .state
                .compare_exchange_weak(state, next, Ordering::Acquire, Ordering::Relaxed)
                .is_err()
            {
                continue;
            }
            spins = 0;
            run_tile(self.ctx, tiles[k], &mut scratch);
            if self.done.fetch_add(1, Ordering::AcqRel) + 1 == tiles.len() {
                self.done.store(0, Ordering::Relaxed);
                self.state
                    .store(((wave + 1) as u64) << 32, Ordering::Release);
            }
        }
    }
}

fn run_swarm<K: AffineCellKernel + ?Sized>(
    sched: &HeartbeatScheduler,
    ctx: &LineCtx<'_, K>,
) -> usize {
    let swarm = Swarm {
        ctx,
        state: AtomicU64::new(0),
        done: AtomicUsize::new(0),
    };
    let active = sched.worker_count().min(ctx.plan.p_max()).max(1);
    sched.scope(|wc| {
        wc.run_driver_swarm(active, TaskPriority::Mandatory, &|_| swarm.worker_loop());
    });
    active
}

/// Resolves `(step, lane_stride)`, substituting the zero step when `d == 1`.
pub(crate) fn strip_geometry<'a>(plan: &'a AffineTilePlan, zero: &'a [i64]) -> (&'a [i64], i64) {
    match plan.strip_plan() {
        Some(s) => (s.step(), s.linear_stride()),
        None => (zero, 0),
    }
}

/// Executes `plan` into a full row-major grid (see [`AffineTilePlan::run`]).
pub(crate) fn run_full<K: AffineCellKernel + ?Sized>(
    plan: &AffineTilePlan,
    sched: Option<&HeartbeatScheduler>,
    kernel: &K,
) -> Result<AffineRunOutput, WavefrontError> {
    let spec = plan.spec();
    let d = spec.dims().len();
    let cells: Vec<AtomicI64> = (0..spec.volume()).map(|_| AtomicI64::new(0)).collect();
    let fail = FailState::new();
    let zero = vec![0i64; d];
    let (step, lane_stride) = strip_geometry(plan, &zero);
    let ctx = LineCtx {
        plan,
        kernel,
        view: AffineGridView {
            cells: &cells,
            spec,
            ring: None,
        },
        cells: &cells,
        fail: &fail,
        step,
        lane_stride,
        slot_stride: lane_stride,
        lanes: plan.lanes(),
    };
    let waves = plan.grid.wave_count();
    let fits = waves < u32::MAX as usize && plan.p_max() < u32::MAX as usize;
    let par = sched.filter(|s| {
        plan.mode() == AffineDispatchMode::ParallelTiled && s.worker_count() > 1 && fits
    });
    let workers_used = match par {
        Some(s) => run_swarm(s, &ctx),
        None => {
            let mut scratch = Scratch::new(d);
            for wave in 0..waves {
                for &id in plan.grid.wave_tiles(wave) {
                    run_tile(&ctx, id, &mut scratch);
                }
            }
            1
        }
    };
    fail.into_result(spec.wave_bounds().0)?;
    Ok(AffineRunOutput {
        grid: cells.into_iter().map(AtomicI64::into_inner).collect(),
        used_parallel: par.is_some(),
        workers_used,
        tile_waves: waves,
        tiles: plan.tile_count(),
    })
}

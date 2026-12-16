//! `O(frontier)` ring-memory point-level hyperplane execution: waves `w_min..=w_max`
//! run in order over `L + 1` live wave slabs, each wave split into global `v`-lines
//! evaluated as `W`-wide SIMD strips (optionally in parallel across lines).
//!
//! # Ring Slot Theorem
//! Pick an axis `a` with `n_a != 0` and map cell `p` to slot
//! `((w(p) - w_min) mod (L + 1)) * S + flat_{-a}(p)` with `S = prod_{b != a} N_b`.
//! Two distinct cells sharing a slot share `p_{-a}`, hence differ in `w` by a non-zero
//! multiple of `L + 1`; the later one is written only after every reader of the earlier
//! one (waves `<= w + L`) has finished, so each read observes the correct value.

#![forbid(unsafe_code)]

use std::sync::atomic::AtomicI64;

use super::exec::{FailState, LineCtx, strip_geometry};
use super::tiles::decode_mixed;
use super::{AffineCellKernel, AffineGridView, AffineTilePlan, AffineWavefrontSpec};
use crate::heartbeat::{HeartbeatScheduler, WorkerCtx};
use crate::wavefront::WavefrontError;

/// Minimum cells on one wave before splitting its lines across workers.
const RING_PAR_CELLS: usize = 4096;

/// Maximum lines per sequential leaf of the parallel line bisection.
const RING_LEAF_LINES: usize = 8;

/// Output of an `O(frontier)` ring-memory execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AffineRingOutput {
    /// Value of the far corner cell `(N_0 - 1, ..., N_{d-1} - 1)`.
    pub corner: i64,
    /// Live ring storage in cells (`(L + 1) * prod_{b != a} N_b`).
    pub ring_cells: usize,
    /// Non-empty point-level waves executed.
    pub waves: usize,
    /// `true` iff at least one wave split its lines across workers.
    pub used_parallel: bool,
}

/// Ring slot layout `((w - w_min) mod depth) * slab + flat_{-a}(p)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct RingLayout {
    depth: usize,
    slab: usize,
    sub_strides: Vec<usize>,
    w_min: i64,
}

impl RingLayout {
    /// Chooses the projected axis `a` (`n_a != 0`, maximal `N_a`) minimizing `S`.
    pub(crate) fn new(spec: &AffineWavefrontSpec) -> Result<Self, WavefrontError> {
        let dims = spec.dims();
        let axis = dims
            .iter()
            .zip(spec.normal())
            .enumerate()
            .filter(|&(_, (_, &n))| n != 0)
            .max_by_key(|&(i, (&extent, _))| (extent, usize::MAX - i))
            .map(|(i, _)| i)
            .ok_or(WavefrontError::InvalidHyperplane {
                reason: "hyperplane normal must be non-zero",
            })?;
        let mut sub_strides = vec![0usize; dims.len()];
        let mut slab = 1usize;
        for (i, (slot, &extent)) in sub_strides.iter_mut().zip(dims).enumerate().rev() {
            if i != axis {
                *slot = slab;
                slab = slab
                    .checked_mul(extent)
                    .ok_or(WavefrontError::HyperplaneOverflow)?;
            }
        }
        let depth = spec.frontier_ring_width();
        if depth.checked_mul(slab).is_none() {
            return Err(WavefrontError::HyperplaneOverflow);
        }
        Ok(Self {
            depth,
            slab,
            sub_strides,
            w_min: spec.wave_bounds().0,
        })
    }

    /// Total ring cells `depth * slab`.
    pub(crate) const fn cells(&self) -> usize {
        self.depth * self.slab
    }

    /// Ring slot of in-domain `coords`.
    pub(crate) fn slot(&self, spec: &AffineWavefrontSpec, coords: &[usize]) -> usize {
        let k = (spec.wave_in_domain(coords).abs_diff(self.w_min) % self.depth as u64) as usize;
        let sub: usize = coords
            .iter()
            .zip(&self.sub_strides)
            .map(|(&c, &s)| c * s)
            .sum();
        k * self.slab + sub
    }

    /// Signed ring-slot distance between adjacent strip lanes.
    pub(crate) fn lane_stride(&self, step: &[i64]) -> i64 {
        step.iter()
            .zip(&self.sub_strides)
            .map(|(&v, &s)| v * s as i64)
            .sum()
    }
}

/// Every maximal `v`-line of the whole domain sorted by `(w, flat)` (`O(N^{d-1})`).
struct GlobalLines {
    dim: usize,
    w: Vec<i64>,
    starts: Vec<i64>,
    lens: Vec<usize>,
}

/// Entry slab `[lo, hi)` of axis `c` (cells with `p_c - v_c` outside `[0, N_c)`).
fn entry_slab(n: usize, v: i64) -> (usize, usize) {
    let m = usize::try_from(v.unsigned_abs())
        .unwrap_or(usize::MAX)
        .min(n);
    if v > 0 { (0, m) } else { (n - m, n) }
}

fn line_len(p: &[usize], v: &[i64], dims: &[usize]) -> usize {
    let mut len = usize::MAX;
    for ((&pc, &vc), &n) in p.iter().zip(v).zip(dims) {
        let room = match vc.signum() {
            1 => (n - 1 - pc) / vc as usize,
            -1 => pc / vc.unsigned_abs() as usize,
            _ => continue,
        };
        len = len.min(room + 1);
    }
    if len == usize::MAX { 1 } else { len }
}

fn push_box_starts(
    spec: &AffineWavefrontSpec,
    v: &[i64],
    ranges: &[(usize, usize)],
    raw: &mut Vec<(i64, usize, usize)>,
    starts: &mut Vec<i64>,
) {
    let widths: Vec<usize> = ranges.iter().map(|&(lo, hi)| hi - lo).collect();
    let total: usize = widths.iter().product();
    let mut p = vec![0usize; widths.len()];
    for id in 0..total {
        decode_mixed(id, &widths, &mut p);
        for (x, &(lo, _)) in p.iter_mut().zip(ranges) {
            *x += lo;
        }
        let flat = spec.flat_index(&p).unwrap_or(0);
        raw.push((spec.wave_in_domain(&p), flat, line_len(&p, v, spec.dims())));
        starts.extend(p.iter().map(|&x| x as i64));
    }
}

impl GlobalLines {
    fn build(spec: &AffineWavefrontSpec, step: &[i64]) -> Self {
        let dims = spec.dims();
        let d = dims.len();
        let mut raw = Vec::new();
        let mut raw_starts = Vec::new();
        let full: Vec<(usize, usize)> = dims.iter().map(|&n| (0, n)).collect();
        if step.iter().all(|&x| x == 0) {
            push_box_starts(spec, step, &full, &mut raw, &mut raw_starts);
        }
        for (b, &vb) in step.iter().enumerate().filter(|&(_, &vb)| vb != 0) {
            let mut ranges = full.clone();
            for (c, &vc) in step.iter().enumerate().take(b).filter(|&(_, &vc)| vc != 0) {
                let (lo, hi) = entry_slab(dims[c], vc);
                ranges[c] = if lo == 0 { (hi, dims[c]) } else { (0, lo) };
            }
            ranges[b] = entry_slab(dims[b], vb);
            push_box_starts(spec, step, &ranges, &mut raw, &mut raw_starts);
        }
        let mut order: Vec<usize> = (0..raw.len()).collect();
        order.sort_by_key(|&i| (raw[i].0, raw[i].1));
        let mut out = Self {
            dim: d,
            w: Vec::with_capacity(raw.len()),
            starts: Vec::with_capacity(raw_starts.len()),
            lens: Vec::with_capacity(raw.len()),
        };
        for i in order {
            out.w.push(raw[i].0);
            out.lens.push(raw[i].2);
            out.starts
                .extend_from_slice(&raw_starts[i * d..(i + 1) * d]);
        }
        out
    }

    fn start(&self, i: usize) -> &[i64] {
        &self.starts[i * self.dim..(i + 1) * self.dim]
    }

    fn run_range<K: AffineCellKernel + ?Sized>(&self, ctx: &LineCtx<'_, K>, lo: usize, hi: usize) {
        let mut base = vec![0usize; self.dim];
        for i in lo..hi {
            let len = self.lens.get(i).copied().unwrap_or(0);
            let wave = self.w.get(i).copied().unwrap_or(0);
            ctx.run_line(wave, self.start(i), 0, len as i64 - 1, &mut base);
        }
    }

    fn run_par<K: AffineCellKernel + ?Sized>(
        &self,
        wc: &WorkerCtx<'_>,
        ctx: &LineCtx<'_, K>,
        lo: usize,
        hi: usize,
    ) {
        if hi - lo <= RING_LEAF_LINES {
            self.run_range(ctx, lo, hi);
            return;
        }
        let mid = lo + (hi - lo) / 2;
        wc.join(
            |c| self.run_par(c, ctx, lo, mid),
            |c| self.run_par(c, ctx, mid, hi),
        );
    }
}

/// Executes `plan` over the `O(frontier)` ring (see [`AffineTilePlan::run_ring`]).
pub(crate) fn run_ring<K: AffineCellKernel + ?Sized>(
    plan: &AffineTilePlan,
    sched: Option<&HeartbeatScheduler>,
    kernel: &K,
) -> Result<AffineRingOutput, WavefrontError> {
    let spec = plan.spec();
    let layout = RingLayout::new(spec)?;
    let cells: Vec<AtomicI64> = (0..layout.cells()).map(|_| AtomicI64::new(0)).collect();
    let zero = vec![0i64; spec.dims().len()];
    let (step, lane_stride) = strip_geometry(plan, &zero);
    let lines = GlobalLines::build(spec, step);
    let fail = FailState::new();
    let view = AffineGridView {
        cells: &cells,
        spec,
        ring: Some(&layout),
    };
    let ctx = LineCtx {
        plan,
        kernel,
        view,
        cells: &cells,
        fail: &fail,
        step,
        lane_stride,
        slot_stride: layout.lane_stride(step),
        lanes: plan.lanes(),
    };
    let corner_pt: Vec<usize> = spec.dims().iter().map(|&n| n - 1).collect();
    let corner_w = spec.wave_in_domain(&corner_pt);
    let par = sched.filter(|s| !plan_is_serial(plan) && s.worker_count() > 1);
    let (mut corner, mut waves, mut used_parallel) = (0i64, 0usize, false);
    let mut lo = 0usize;
    while lo < lines.w.len() {
        let w = lines.w[lo];
        let hi = lo + lines.w[lo..].iter().take_while(|&&x| x == w).count();
        let wave_cells: usize = lines.lens[lo..hi].iter().sum();
        match par {
            Some(s) if wave_cells >= RING_PAR_CELLS => {
                used_parallel = true;
                s.scope(|wc| lines.run_par(wc, &ctx, lo, hi));
            }
            _ => lines.run_range(&ctx, lo, hi),
        }
        waves += 1;
        if fail.horizon() != i64::MAX {
            break;
        }
        if w == corner_w {
            corner = view.get(&corner_pt).unwrap_or(0);
        }
        lo = hi;
    }
    fail.into_result(spec.wave_bounds().0)?;
    Ok(AffineRingOutput {
        corner,
        ring_cells: layout.cells(),
        waves,
        used_parallel,
    })
}

const fn plan_is_serial(plan: &AffineTilePlan) -> bool {
    matches!(plan.mode(), super::AffineDispatchMode::Serial) && plan.workers() <= 1
}

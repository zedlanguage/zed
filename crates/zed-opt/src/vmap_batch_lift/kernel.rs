//! Executable semantics of [`BatchLiftPlan`] and [`ScanCheckpointPlan`]:
//! per-example vs L1-tiled batch-lifted contractions, zero-allocation tiled
//! batched matrix multiplication, and full-tape vs Revolve checkpointed
//! reverse sweeps over a linear state-space (`scan`) recurrence.

#![forbid(unsafe_code)]

use zed_zir::ml_kernel::{BatchLiftPlan, LiftDecision};

use crate::ad_opt::{RevolveAction, RevolvePlan};

/// L1-cache-resident batch tile width (`64 * 8 B = 512 B` accumulator footprint).
pub const BATCH_TILE_LANES: usize = 64;

/// L1-cache output tile edge for [`batched_matmul_tiled_into`] (`32 * 32 * 8 B = 8 KiB`).
const MATMUL_TILE_MN: usize = 32;

/// Per-example reference over a batch-minor `[d, batch]` input:
/// `y[b] = sum_j f(x[j * batch + b]) * w[j]` (strided per-example traversal).
#[must_use]
pub fn batched_contract_reference(
    x: &[f64],
    w: &[f64],
    batch: usize,
    f: &dyn Fn(f64) -> f64,
) -> Vec<f64> {
    (0..batch)
        .map(|b| {
            w.iter().enumerate().fold(0.0, |acc, (j, &wj)| {
                acc + f(x.get(j * batch + b).copied().unwrap_or(0.0)) * wj
            })
        })
        .collect()
}

/// Zero-allocation L1-tiled batch-lifted execution writing into caller-provided `acc` (`[batch]`).
/// With [`LiftDecision::LiftInward`] the batch loop runs innermost over contiguous L1 tiles
/// (`BATCH_TILE_LANES` wide) of `x[j * batch .. (j + 1) * batch]`, each lane keeping its exact
/// left-to-right per-example `j` accumulation order (bit-identical IEEE-754).
pub(crate) fn batched_contract_lifted_into(
    plan: &BatchLiftPlan,
    x: &[f64],
    w: &[f64],
    batch: usize,
    f: &dyn Fn(f64) -> f64,
    acc: &mut [f64],
) {
    let out_len = batch.min(acc.len());
    let (out, _) = acc.split_at_mut(out_len);
    if plan.decision == LiftDecision::KeepContiguous {
        for (b, slot) in out.iter_mut().enumerate() {
            *slot = w.iter().enumerate().fold(0.0, |sum, (j, &wj)| {
                sum + f(x.get(j * batch + b).copied().unwrap_or(0.0)) * wj
            });
        }
        return;
    }
    out.fill(0.0);
    for (tile_idx, out_tile) in out.chunks_mut(BATCH_TILE_LANES).enumerate() {
        let b0 = tile_idx.saturating_mul(BATCH_TILE_LANES);
        let tile_len = out_tile.len();
        for (j, &wj) in w.iter().enumerate() {
            let base = j.saturating_mul(batch).saturating_add(b0);
            if let Some(lanes) = x.get(base..base.saturating_add(tile_len)) {
                for (a, &xv) in out_tile.iter_mut().zip(lanes) {
                    *a += f(xv) * wj;
                }
            } else {
                for (off, a) in out_tile.iter_mut().enumerate() {
                    *a += f(x.get(base.saturating_add(off)).copied().unwrap_or(0.0)) * wj;
                }
            }
        }
    }
}

/// Batch-lifted execution: with [`LiftDecision::LiftInward`] the batch loop
/// runs innermost over contiguous L1-tiled lanes (`x[j * batch .. (j + 1) * batch]`),
/// each lane keeping its exact per-example `j` order (bit-identical).
#[must_use]
pub fn batched_contract_lifted(
    plan: &BatchLiftPlan,
    x: &[f64],
    w: &[f64],
    batch: usize,
    f: &dyn Fn(f64) -> f64,
) -> Vec<f64> {
    let mut acc = vec![0.0; batch];
    batched_contract_lifted_into(plan, x, w, batch, f, &mut acc);
    acc
}

/// Zero-allocation L1-tiled 3D batched matrix multiplication writing into caller-provided `out`.
///
/// Computes `out[bi, i, j] = sum_{p=0..k} a[bi, i, p] * b[bi, p, j]` for row-major buffers
/// `a: [batch, m, k]`, `b: [batch, k, n]`, and `out: [batch, m, n]`. Tiles `(m, n)` into
/// `32 x 32` L1-resident blocks while advancing `p` strictly in ascending `0..k` order inside
/// each tile so every output element is bit-identical to the naive `bi -> i -> j -> p` sum.
pub fn batched_matmul_tiled_into(
    a: &[f64],
    b: &[f64],
    out: &mut [f64],
    batch: usize,
    m: usize,
    k: usize,
    n: usize,
) {
    let (mk, kn, mn) = (
        m.saturating_mul(k),
        k.saturating_mul(n),
        m.saturating_mul(n),
    );
    let total = batch.saturating_mul(mn).min(out.len());
    out[..total].fill(0.0);
    if batch == 0 || m == 0 || k == 0 || n == 0 || total == 0 {
        return;
    }
    for bi in 0..batch {
        let (a_base, b_base, c_base) = (bi * mk, bi * kn, bi * mn);
        if c_base >= total {
            break;
        }
        for i0 in (0..m).step_by(MATMUL_TILE_MN) {
            let i_end = (i0 + MATMUL_TILE_MN).min(m);
            for j0 in (0..n).step_by(MATMUL_TILE_MN) {
                let j_end = (j0 + MATMUL_TILE_MN).min(n);
                for p in 0..k {
                    let b_row = b_base + p * n;
                    let b_slice = b.get(b_row + j0..b_row + j_end);
                    for i in i0..i_end {
                        let a_val = a.get(a_base + i * k + p).copied().unwrap_or(0.0);
                        let c_row = c_base + i * n;
                        let Some(c_tile) = out.get_mut(c_row + j0..c_row + j_end) else {
                            continue;
                        };
                        if let Some(b_tile) = b_slice {
                            for (c_slot, &bv) in c_tile.iter_mut().zip(b_tile) {
                                *c_slot += a_val * bv;
                            }
                        } else {
                            for (off, c_slot) in c_tile.iter_mut().enumerate() {
                                let bv = b.get(b_row + j0 + off).copied().unwrap_or(0.0);
                                *c_slot += a_val * bv;
                            }
                        }
                    }
                }
            }
        }
    }
}

/// Linear state-space recurrence `h_{t+1} = a * h_t + b * x_t` with objective
/// `L = sum_t c * h_{t+1}`; returns `(dL/da, dL/db)`.
#[derive(Clone, Copy)]
struct Ssm<'a> {
    a: f64,
    b: f64,
    c: f64,
    xs: &'a [f64],
}

impl Ssm<'_> {
    fn step(&self, t: usize, h: f64) -> f64 {
        self.a * h + self.b * self.xs.get(t).copied().unwrap_or(0.0)
    }
}

/// Reverse-sweep adjoint state `(dh carried into h_t, dL/da, dL/db)`.
#[derive(Clone, Copy, Default)]
struct Adjoint {
    carry: f64,
    ga: f64,
    gb: f64,
}

impl Adjoint {
    fn turn(self, ssm: &Ssm<'_>, t: usize, h_t: f64) -> Self {
        let dh = ssm.c + self.carry;
        Self {
            carry: dh * ssm.a,
            ga: self.ga + dh * h_t,
            gb: self.gb + dh * ssm.xs.get(t).copied().unwrap_or(0.0),
        }
    }
}

/// Full-tape reverse sweep (`O(T)` stored states).
#[must_use]
pub fn scan_vjp_full_tape(a: f64, b: f64, c: f64, h0: f64, xs: &[f64]) -> (f64, f64) {
    let ssm = Ssm { a, b, c, xs };
    let mut tape = Vec::with_capacity(xs.len());
    let mut h = h0;
    for t in 0..xs.len() {
        tape.push(h);
        h = ssm.step(t, h);
    }
    let adj = tape
        .iter()
        .enumerate()
        .rev()
        .fold(Adjoint::default(), |adj, (t, &ht)| adj.turn(&ssm, t, ht));
    (adj.ga, adj.gb)
}

/// Zero-allocation Revolve-checkpointed reverse sweep using caller-provided
/// `slots` (`slots.len() >= plan.max_slots`). Bit-identical to [`scan_vjp_full_tape`].
#[must_use]
pub(crate) fn scan_vjp_checkpointed_with_slots(
    plan: &RevolvePlan,
    a: f64,
    b: f64,
    c: f64,
    h0: f64,
    xs: &[f64],
    slots: &mut [(usize, f64)],
) -> Option<(f64, f64)> {
    if plan.steps != xs.len() || slots.len() < plan.max_slots {
        return None;
    }
    let active = slots.get_mut(..plan.max_slots)?;
    active.fill((usize::MAX, 0.0));
    let ssm = Ssm { a, b, c, xs };
    let mut cur: Option<(usize, f64)> = Some((0, h0));
    let mut adj = Adjoint::default();
    for &act in &plan.actions {
        match act {
            RevolveAction::TakeCheckpoint { slot, step } => {
                let state = cur.filter(|s| s.0 == step)?;
                *active.get_mut(slot)? = state;
            }
            RevolveAction::Advance { from, to } => {
                let (s, mut h) = cur.filter(|s| s.0 == from)?;
                for t in s..to {
                    h = ssm.step(t, h);
                }
                cur = Some((to, h));
            }
            RevolveAction::FirstTurn { step } | RevolveAction::YouTurn { step } => {
                let (_, h) = cur.filter(|s| s.0 == step)?;
                adj = adj.turn(&ssm, step, h);
                cur = None;
            }
            RevolveAction::Restore { slot, step } => {
                cur = active.get(slot).copied().filter(|s| s.0 == step);
            }
        }
    }
    Some((adj.ga, adj.gb))
}

/// Revolve-checkpointed reverse sweep following `plan` (`O(max_slots)` stored
/// states); bit-identical to [`scan_vjp_full_tape`] because every primal step
/// is recomputed deterministically. Returns `None` on an inconsistent plan.
#[must_use]
pub fn scan_vjp_checkpointed(
    plan: &RevolvePlan,
    a: f64,
    b: f64,
    c: f64,
    h0: f64,
    xs: &[f64],
) -> Option<(f64, f64)> {
    if plan.steps != xs.len() {
        return None;
    }
    let mut slots: Vec<(usize, f64)> = vec![(usize::MAX, 0.0); plan.max_slots];
    scan_vjp_checkpointed_with_slots(plan, a, b, c, h0, xs, &mut slots)
}

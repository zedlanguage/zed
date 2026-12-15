//! Executable semantics of [`BatchLiftPlan`] and [`ScanCheckpointPlan`]:
//! per-example vs batch-lifted contractions, and full-tape vs Revolve
//! checkpointed reverse sweeps over a linear state-space (`scan`) recurrence.

use zed_zir::ml_kernel::{BatchLiftPlan, LiftDecision};

use crate::ad_opt::{RevolveAction, RevolvePlan};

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

/// Batch-lifted execution: with [`LiftDecision::LiftInward`] the batch loop
/// runs innermost over contiguous lanes (`x[j * batch .. (j + 1) * batch]`),
/// each lane keeping its per-example `j` order (bit-identical).
#[must_use]
pub fn batched_contract_lifted(
    plan: &BatchLiftPlan,
    x: &[f64],
    w: &[f64],
    batch: usize,
    f: &dyn Fn(f64) -> f64,
) -> Vec<f64> {
    if plan.decision == LiftDecision::KeepContiguous {
        return batched_contract_reference(x, w, batch, f);
    }
    let mut acc = vec![0.0; batch];
    for (j, &wj) in w.iter().enumerate() {
        let base = j.saturating_mul(batch);
        if let Some(lanes) = x.get(base..base.saturating_add(batch)) {
            for (a, &xv) in acc.iter_mut().zip(lanes) {
                *a += f(xv) * wj;
            }
        } else {
            for (b, a) in acc.iter_mut().enumerate() {
                *a += f(x.get(base.saturating_add(b)).copied().unwrap_or(0.0)) * wj;
            }
        }
    }
    acc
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
    let ssm = Ssm { a, b, c, xs };
    let mut slots: Vec<(usize, f64)> = vec![(usize::MAX, 0.0); plan.max_slots];
    let mut cur: Option<(usize, f64)> = Some((0, h0));
    let mut adj = Adjoint::default();
    for &act in &plan.actions {
        match act {
            RevolveAction::TakeCheckpoint { slot, step } => {
                let state = cur.filter(|s| s.0 == step)?;
                *slots.get_mut(slot)? = state;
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
                cur = slots.get(slot).copied().filter(|s| s.0 == step);
            }
        }
    }
    Some((adj.ga, adj.gb))
}

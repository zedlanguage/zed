//! Executable semantics of [`ReduceFusionPlan`] schedules for the two
//! canonical chains: softmax-weighted attention and matmul + bias +
//! activation + layer normalization. Each fused executor is compared against
//! an unfused scalar reference that materializes every intermediate buffer
//! (the `n x n` score and probability matrices for attention).

#![forbid(unsafe_code)]

use zed_zir::ml_kernel::{ReduceFusionPlan, ReduceSchedule};

/// Row-major attention operands: queries `[nq, d]`, keys/values `[n, d]`.
#[derive(Clone, Copy, Debug)]
pub struct AttnOperands<'a> {
    /// Queries `[nq, d]`.
    pub q: &'a [f64],
    /// Keys `[n, d]`.
    pub k: &'a [f64],
    /// Values `[n, d]`.
    pub v: &'a [f64],
    /// Query rows (`n` for prefill, `1` for single-token decode).
    pub nq: usize,
    /// Key/value rows.
    pub n: usize,
    /// Head dimension.
    pub d: usize,
}

impl AttnOperands<'_> {
    fn row(xs: &[f64], i: usize, d: usize) -> &[f64] {
        xs.get(i * d..(i + 1) * d).unwrap_or(&[])
    }

    /// Score `s_ij = sum_t q[i,t] * k[j,t]` in left-to-right order.
    fn score(&self, i: usize, j: usize) -> f64 {
        Self::row(self.q, i, self.d)
            .iter()
            .zip(Self::row(self.k, j, self.d))
            .fold(0.0, |acc, (a, b)| acc + a * b)
    }
}

const fn max_select(s: f64, m: f64) -> f64 {
    if s > m { s } else { m }
}

/// Unfused reference: materializes `S` and `P = exp(S - m)` (`2 nq n` floats,
/// the `O(n^2)` score matrices for prefill), then
/// `o_i = (sum_j P_ij v_j) / (sum_j P_ij)`.
#[must_use]
pub fn attention_reference(op: &AttnOperands<'_>, exp: &dyn Fn(f64) -> f64) -> Vec<f64> {
    let (nq, n, d) = (op.nq, op.n, op.d);
    let s: Vec<f64> = (0..nq * n)
        .map(|ij| op.score(ij / n.max(1), ij % n.max(1)))
        .collect();
    let mut p = vec![0.0; nq * n];
    let mut out = vec![0.0; nq * d];
    for i in 0..nq {
        let srow = s.get(i * n..(i + 1) * n).unwrap_or(&[]);
        let m = srow
            .iter()
            .fold(f64::NEG_INFINITY, |m, &x| max_select(x, m));
        for (pj, &sj) in p.iter_mut().skip(i * n).take(n).zip(srow) {
            *pj = exp(sj - m);
        }
        let prow = p.get(i * n..(i + 1) * n).unwrap_or(&[]);
        let l = prow.iter().fold(0.0, |a, &x| a + x);
        for t in 0..d {
            let acc = prow.iter().enumerate().fold(0.0, |a, (j, &pj)| {
                a + pj * op.v.get(j * d + t).copied().unwrap_or(0.0)
            });
            if let Some(o) = out.get_mut(i * d + t) {
                *o = acc / l;
            }
        }
    }
    out
}

/// Zero-allocation fused attention writing into caller-provided `out` (`[nq, d]`)
/// and scratch buffers `acc` (`[d]`) and `row` (`[n]` for `LeveledBuffered`,
/// empty otherwise). Bit-identical to [`attention_fused`].
pub(crate) fn attention_fused_into(
    plan: &ReduceFusionPlan,
    op: &AttnOperands<'_>,
    exp: &dyn Fn(f64) -> f64,
    acc: &mut [f64],
    row: &mut [f64],
    out: &mut [f64],
) {
    let d = op.d;
    let acc_len = d.min(acc.len());
    let (acc_slice, _) = acc.split_at_mut(acc_len);
    for i in 0..op.nq {
        acc_slice.fill(0.0);
        let l = match plan.schedule {
            ReduceSchedule::LeveledRemat => leveled(op, acc_slice, exp, |j| op.score(i, j)),
            ReduceSchedule::LeveledBuffered => {
                for (j, slot) in row.iter_mut().take(op.n).enumerate() {
                    *slot = op.score(i, j);
                }
                leveled(op, acc_slice, exp, |j| row.get(j).copied().unwrap_or(0.0))
            }
            ReduceSchedule::OnlineRescale => online(op, i, acc_slice, exp),
        };
        if let Some(out_row) = out.get_mut(i * d..(i + 1) * d) {
            for (o, a) in out_row.iter_mut().zip(acc_slice.iter()) {
                *o = a / l;
            }
        }
    }
}

/// Fused attention following `plan.schedule`: leveled remat (max pass, then
/// one fused sum/weighted pass recomputing scores; bit-identical to
/// [`attention_reference`]), leveled buffered (one `O(n)` score row), or the
/// single online-rescaled pass (`@approx`). Memory is `O(n d)` in all cases.
#[must_use]
pub fn attention_fused(
    plan: &ReduceFusionPlan,
    op: &AttnOperands<'_>,
    exp: &dyn Fn(f64) -> f64,
) -> Vec<f64> {
    let mut out = vec![0.0; op.nq * op.d];
    let mut acc = vec![0.0; op.d];
    let mut row = if plan.schedule == ReduceSchedule::LeveledBuffered {
        vec![0.0; op.n]
    } else {
        Vec::new()
    };
    attention_fused_into(plan, op, exp, &mut acc, &mut row, &mut out);
    out
}

/// Two dependency levels: `m = max_j s_j`, then the fused level computing
/// `l = sum_j e_j` and `acc[t] = sum_j e_j v[j,t]` with `e_j = exp(s_j - m)`.
fn leveled(
    op: &AttnOperands<'_>,
    acc: &mut [f64],
    exp: &dyn Fn(f64) -> f64,
    score: impl Fn(usize) -> f64,
) -> f64 {
    let m = (0..op.n).fold(f64::NEG_INFINITY, |m, j| max_select(score(j), m));
    let mut l = 0.0;
    for j in 0..op.n {
        let e = exp(score(j) - m);
        l += e;
        let vrow = AttnOperands::row(op.v, j, op.d);
        for (a, &vt) in acc.iter_mut().zip(vrow) {
            *a += e * vt;
        }
    }
    l
}

/// Single online pass with running max rescaling (FlashAttention-style).
fn online(op: &AttnOperands<'_>, i: usize, acc: &mut [f64], exp: &dyn Fn(f64) -> f64) -> f64 {
    let mut m = f64::NEG_INFINITY;
    let mut l = 0.0;
    for j in 0..op.n {
        let s = op.score(i, j);
        let m_new = max_select(s, m);
        let scale = if m == f64::NEG_INFINITY {
            0.0
        } else {
            exp(m - m_new)
        };
        let e = exp(s - m_new);
        l = l * scale + e;
        let vrow = AttnOperands::row(op.v, j, op.d);
        for (a, &vt) in acc.iter_mut().zip(vrow) {
            *a = *a * scale + e * vt;
        }
        m = m_new;
    }
    l
}

/// Dense `[rows, cols]` linear layer operands for the normalization epilogue.
#[derive(Clone, Copy, Debug)]
pub struct EpilogueOperands<'a> {
    /// Weights `[rows, cols]`.
    pub w: &'a [f64],
    /// Bias `[rows]`.
    pub b: &'a [f64],
    /// Input `[cols]`.
    pub x: &'a [f64],
    /// Output features.
    pub rows: usize,
    /// Input features.
    pub cols: usize,
    /// Variance epsilon.
    pub eps: f64,
}

impl EpilogueOperands<'_> {
    fn dot(&self, r: usize) -> f64 {
        let row = self
            .w
            .get(r * self.cols..(r + 1) * self.cols)
            .unwrap_or(&[]);
        row.iter().zip(self.x).fold(0.0, |a, (w, x)| a + w * x)
    }
}

fn normalize_into(h: &[f64], mean: f64, var: f64, eps: f64, out: &mut [f64]) {
    let denom = (var + eps).sqrt();
    for (o, &x) in out.iter_mut().zip(h) {
        *o = (x - mean) / denom;
    }
}

/// Unfused reference: `z = W x`, `h = act(z + b)`, `mean`, `var`, normalize —
/// five separate passes materializing both `z` and `h`.
#[must_use]
pub fn epilogue_norm_reference(op: &EpilogueOperands<'_>, act: &dyn Fn(f64) -> f64) -> Vec<f64> {
    let z: Vec<f64> = (0..op.rows).map(|r| op.dot(r)).collect();
    let h: Vec<f64> = z
        .iter()
        .enumerate()
        .map(|(r, &zr)| act(zr + op.b.get(r).copied().unwrap_or(0.0)))
        .collect();
    let n = op.rows as f64;
    let mean = h.iter().fold(0.0, |a, &x| a + x) / n;
    let var = h.iter().fold(0.0, |a, &x| a + (x - mean) * (x - mean)) / n;
    let mut out = vec![0.0; op.rows];
    normalize_into(&h, mean, var, op.eps, &mut out);
    out
}

/// Zero-allocation fused epilogue writing into caller-provided `h` (`[rows]`)
/// and `out` (`[rows]`). Bit-identical to [`epilogue_norm_fused`].
pub(crate) fn epilogue_norm_fused_into(
    op: &EpilogueOperands<'_>,
    act: &dyn Fn(f64) -> f64,
    h: &mut [f64],
    out: &mut [f64],
) {
    let mut sum = 0.0;
    for (r, slot) in h.iter_mut().take(op.rows).enumerate() {
        let hr = act(op.dot(r) + op.b.get(r).copied().unwrap_or(0.0));
        sum += hr;
        *slot = hr;
    }
    let h_slice = h.get(..op.rows).unwrap_or(h);
    let n = op.rows as f64;
    let mean = sum / n;
    let var = h_slice
        .iter()
        .fold(0.0, |a, &x| a + (x - mean) * (x - mean))
        / n;
    normalize_into(h_slice, mean, var, op.eps, out);
}

/// Fused epilogue: bias + activation fused into the matmul pass together with
/// the level-0 `sum(h)` reduction, then the variance level, then normalize
/// (bit-identical to [`epilogue_norm_reference`], one intermediate fewer).
#[must_use]
pub fn epilogue_norm_fused(op: &EpilogueOperands<'_>, act: &dyn Fn(f64) -> f64) -> Vec<f64> {
    let mut h = vec![0.0; op.rows];
    let mut out = vec![0.0; op.rows];
    epilogue_norm_fused_into(op, act, &mut h, &mut out);
    out
}

/// Horizontal-fanout streaming summary (`sum`, `min`, `max`, `count`).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct StreamingStats {
    /// Strict left-to-right IEEE-754 sum (`0.0` when empty).
    pub sum: f64,
    /// Strict left-to-right minimum (`+Inf` when empty).
    pub min: f64,
    /// Strict left-to-right maximum (`-Inf` when empty).
    pub max: f64,
    /// Element count.
    pub count: u64,
}

const fn min_select(x: f64, m: f64) -> f64 {
    if x < m { x } else { m }
}

/// Unfused 4-pass reference computing `(sum, min, max, count)` over `xs`.
#[must_use]
pub fn streaming_stats_reference(xs: &[f64]) -> StreamingStats {
    let sum = xs.iter().fold(0.0, |a, &x| a + x);
    let min = xs.iter().fold(f64::INFINITY, |m, &x| min_select(x, m));
    let max = xs.iter().fold(f64::NEG_INFINITY, |m, &x| max_select(x, m));
    let count = xs.len() as u64;
    StreamingStats {
        sum,
        min,
        max,
        count,
    }
}

/// Single-pass zero-allocation horizontal-fanout reduction computing
/// `(sum, min, max, count)` in exact left-to-right order (bit-identical to
/// [`streaming_stats_reference`]).
#[must_use]
pub fn streaming_stats_fused(xs: &[f64]) -> StreamingStats {
    let mut sum = 0.0;
    let mut min = f64::INFINITY;
    let mut max = f64::NEG_INFINITY;
    let mut count = 0_u64;
    for &x in xs {
        sum += x;
        min = min_select(x, min);
        max = max_select(x, max);
        count += 1;
    }
    StreamingStats {
        sum,
        min,
        max,
        count,
    }
}

/// Single-pass Welford online statistics summary.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct WelfordStats {
    /// Sample count.
    pub count: u64,
    /// Online running mean (`0.0` when empty).
    pub mean: f64,
    /// Sum of squared deviations from the running mean (`M2`).
    pub m2: f64,
    /// Population variance (`m2 / count`, `0.0` when empty).
    pub variance: f64,
}

/// Single-pass zero-allocation Welford online mean/variance reduction.
#[must_use]
pub fn welford_stats_fused(xs: &[f64]) -> WelfordStats {
    let mut count = 0_u64;
    let mut mean = 0.0;
    let mut m2 = 0.0;
    for &x in xs {
        count += 1;
        let delta = x - mean;
        mean += delta / (count as f64);
        let delta2 = x - mean;
        m2 += delta * delta2;
    }
    let variance = if count == 0 { 0.0 } else { m2 / (count as f64) };
    WelfordStats {
        count,
        mean,
        m2,
        variance,
    }
}

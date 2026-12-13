//! Executable semantics of [`ReduceFusionPlan`] schedules for the two
//! canonical chains: softmax-weighted attention and matmul + bias +
//! activation + layer normalization. Each fused executor is compared against
//! an unfused scalar reference that materializes every intermediate buffer
//! (the `n x n` score and probability matrices for attention).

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
    let (n, d) = (op.n, op.d);
    let mut out = vec![0.0; op.nq * d];
    let mut acc = vec![0.0; d];
    let mut row = if plan.schedule == ReduceSchedule::LeveledBuffered {
        vec![0.0; n]
    } else {
        Vec::new()
    };
    for i in 0..op.nq {
        acc.iter_mut().for_each(|a| *a = 0.0);
        let l = match plan.schedule {
            ReduceSchedule::LeveledRemat => leveled(op, &mut acc, exp, |j| op.score(i, j)),
            ReduceSchedule::LeveledBuffered => {
                for (j, slot) in row.iter_mut().enumerate() {
                    *slot = op.score(i, j);
                }
                leveled(op, &mut acc, exp, |j| row.get(j).copied().unwrap_or(0.0))
            }
            ReduceSchedule::OnlineRescale => online(op, i, &mut acc, exp),
        };
        for (o, a) in out.iter_mut().skip(i * d).take(d).zip(&acc) {
            *o = a / l;
        }
    }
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

fn normalize(h: &[f64], mean: f64, var: f64, eps: f64) -> Vec<f64> {
    let denom = (var + eps).sqrt();
    h.iter().map(|&x| (x - mean) / denom).collect()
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
    normalize(&h, mean, var, op.eps)
}

/// Fused epilogue: bias + activation fused into the matmul pass together with
/// the level-0 `sum(h)` reduction, then the variance level, then normalize
/// (bit-identical to [`epilogue_norm_reference`], one intermediate fewer).
#[must_use]
pub fn epilogue_norm_fused(op: &EpilogueOperands<'_>, act: &dyn Fn(f64) -> f64) -> Vec<f64> {
    let mut h = Vec::with_capacity(op.rows);
    let mut sum = 0.0;
    for r in 0..op.rows {
        let hr = act(op.dot(r) + op.b.get(r).copied().unwrap_or(0.0));
        sum += hr;
        h.push(hr);
    }
    let n = op.rows as f64;
    let mean = sum / n;
    let var = h.iter().fold(0.0, |a, &x| a + (x - mean) * (x - mean)) / n;
    normalize(&h, mean, var, op.eps)
}

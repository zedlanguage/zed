//! Extended zero-buffer fused quantized GEMM (`Q4_0`/`Q8_0`/`f32`) and
//! on-the-fly IEEE-754 `f16` (`u16`) GEMV/GEMM micro-kernels.
//!
//! All `_into` entry points perform strictly zero heap allocation
//! (`BytesExpectation::ExpectZero`), decoding quantized weights or `f16`
//! half-precision elements directly in registers without materializing
//! intermediate `f32`/`f64` arrays.

#![forbid(unsafe_code)]

use zed_zir::ml_kernel::QuantKernelPlan;

use super::kernel::{QuantOperand, fused_row};

/// Decodes an IEEE-754 binary16 (`f16`) bit pattern into an exact `f32`
/// entirely in registers (zero lookup tables, zero heap allocation).
#[inline]
#[must_use]
pub const fn f16_to_f32(bits: u16) -> f32 {
    let sign = ((bits & 0x8000) as u32) << 16;
    let exp = ((bits >> 10) & 0x1F) as u32;
    let frac = (bits & 0x03FF) as u32;
    let out_bits = if exp == 0 {
        if frac == 0 {
            sign
        } else {
            let shift = frac.leading_zeros() - 21;
            let norm_frac = (frac << shift) & 0x03FF;
            let norm_exp = (127 - 14 - shift) << 23;
            sign | norm_exp | (norm_frac << 13)
        }
    } else if exp == 0x1F {
        if frac == 0 {
            sign | 0x7F80_0000
        } else {
            sign | 0x7FC0_0000 | (frac << 13)
        }
    } else {
        sign | ((exp + (127 - 15)) << 23) | (frac << 13)
    };
    f32::from_bits(out_bits)
}

/// Decodes an IEEE-754 binary16 (`f16`) bit pattern into an exact `f64`.
#[inline]
#[must_use]
pub const fn f16_to_f64(bits: u16) -> f64 {
    f16_to_f32(bits) as f64
}

/// Encodes an `f32` into IEEE-754 binary16 (`f16`) with round-to-nearest-even.
#[inline]
#[must_use]
pub const fn f32_to_f16(v: f32) -> u16 {
    let bits = v.to_bits();
    let sign = ((bits >> 16) & 0x8000) as u16;
    let exp = ((bits >> 23) & 0xFF) as i32;
    let frac = bits & 0x007F_FFFF;
    if exp == 0xFF {
        return if frac == 0 {
            sign | 0x7C00
        } else {
            sign | 0x7E00 | ((frac >> 13) as u16)
        };
    }
    let half_exp = exp - 127 + 15;
    if half_exp >= 0x1F {
        return sign | 0x7C00;
    }
    if half_exp <= 0 {
        if half_exp < -10 {
            return sign;
        }
        let mant = frac | 0x0080_0000;
        let shift = (14 - half_exp) as u32;
        let half = 1u32 << (shift - 1);
        let rounded = mant + half - 1 + ((mant >> shift) & 1);
        return sign | ((rounded >> shift) as u16);
    }
    let round_bit = (frac & 0x1FFF) + ((frac >> 13) & 1);
    let rounded = (frac >> 13) + if round_bit > 0x1000 { 1 } else { 0 };
    let out_exp = (half_exp as u32) + (rounded >> 10);
    if out_exp >= 0x1F {
        sign | 0x7C00
    } else {
        sign | ((out_exp << 10) as u16) | ((rounded & 0x03FF) as u16)
    }
}

/// Zero-allocation fused quantized GEMM (`C[m x n] = W_quant[m x k] * B_col_major[n x k]^T`).
///
/// `b_cols` stores `n` contiguous activation columns of length `op.cols` (`k`).
/// Writes row-major `out[r * n + c]` with zero heap allocation and exact
/// per-row parity with [`super::quant_gemv_fused_into`].
pub fn quant_gemm_fused_nt_into(
    plan: &QuantKernelPlan,
    op: &QuantOperand<'_>,
    b_cols: &[f64],
    n: usize,
    out: &mut [f64],
) {
    for r in 0..op.rows {
        let out_row = r * n;
        for c in 0..n {
            let x_lo = c * op.cols;
            let x_slice = b_cols.get(x_lo..x_lo + op.cols).unwrap_or(&[]);
            if let Some(slot) = out.get_mut(out_row + c) {
                *slot = fused_row(plan, op, x_slice, r);
            }
        }
    }
}

/// Zero-allocation fused quantized GEMM (`C[m x n] = W_quant[m x k] * B[k x n]`),
/// where `b` is row-major `k x n`, decoding each quantized weight once per
/// `(row, col)` and accumulating across all `n` output columns in registers.
pub fn quant_gemm_fused_into(
    plan: &QuantKernelPlan,
    op: &QuantOperand<'_>,
    b: &[f64],
    n: usize,
    out: &mut [f64],
) {
    let total_out = op.rows.saturating_mul(n);
    for slot in out.iter_mut().take(total_out) {
        *slot = 0.0;
    }
    let block = if plan.block == 0 {
        op.cols.max(1)
    } else {
        plan.block as usize
    };
    let blocks = op.cols.div_ceil(block);
    for r in 0..op.rows {
        let base = r * op.cols;
        let out_base = r * n;
        for blk_idx in 0..blocks {
            let col_lo = blk_idx * block;
            let col_hi = (col_lo + block).min(op.cols);
            let hoisted = (plan.block == 0
                || (base.is_multiple_of(block)
                    && (plan.super_block == 0
                        || (base.is_multiple_of(plan.super_block as usize)
                            && (plan.super_block as usize).is_multiple_of(block)))))
            .then(|| op.scale(plan, base + col_lo));
            for k in col_lo..col_hi {
                let s = hoisted.unwrap_or_else(|| op.scale(plan, base + k));
                let w = s * op.decode(plan, base + k);
                let b_base = k * n;
                if let (Some(b_row), Some(c_row)) = (
                    b.get(b_base..b_base + n),
                    out.get_mut(out_base..out_base + n),
                ) {
                    for (acc, &bv) in c_row.iter_mut().zip(b_row) {
                        *acc += w * bv;
                    }
                }
            }
        }
    }
}

/// Unfused scalar GEMM reference (`C[m x n] = W_quant[m x k] * B[k x n]`):
/// materializes the full `O(m * k)` dense `f64` matrix before multiplying.
#[must_use]
pub fn quant_gemm_reference(
    plan: &QuantKernelPlan,
    op: &QuantOperand<'_>,
    b: &[f64],
    n: usize,
) -> Vec<f64> {
    let dense: Vec<f64> = (0..op.rows * op.cols)
        .map(|g| op.scale(plan, g) * op.decode(plan, g))
        .collect();
    let mut out = vec![0.0; op.rows * n];
    for r in 0..op.rows {
        for k in 0..op.cols {
            let w = dense.get(r * op.cols + k).copied().unwrap_or(0.0);
            let b_base = k * n;
            let out_base = r * n;
            if let (Some(b_row), Some(c_row)) = (
                b.get(b_base..b_base + n),
                out.get_mut(out_base..out_base + n),
            ) {
                for (acc, &bv) in c_row.iter_mut().zip(b_row) {
                    *acc += w * bv;
                }
            }
        }
    }
    out
}

/// Zero-allocation fused quantized `f32` GEMV writing directly into `out` (`[rows]`).
pub fn quant_gemv_f32_fused_into(
    plan: &QuantKernelPlan,
    op: &QuantOperand<'_>,
    x: &[f32],
    out: &mut [f32],
) {
    let cpw = plan.codec.codes_per_word.max(1) as usize;
    let bits = plan.codec.code_bits().min(63);
    let mask = plan.codec.mask_i64();
    let zp = plan.codec.zero_point;
    let block = if plan.block == 0 {
        op.cols.max(1)
    } else {
        plan.block as usize
    };
    let blocks = op.cols.div_ceil(block);
    for (r, slot) in out.iter_mut().take(op.rows).enumerate() {
        let base = r * op.cols;
        let mut acc = 0.0f32;
        for blk_idx in 0..blocks {
            let col_lo = blk_idx * block;
            let col_len = op.cols.saturating_sub(col_lo).min(block);
            let start = base + col_lo;
            let s = op.scale(plan, start) as f32;
            if !plan.codec.lut
                && start.is_multiple_of(cpw)
                && col_len.is_multiple_of(cpw)
                && let Some(x_blk) = x.get(col_lo..col_lo + col_len)
            {
                let first_word = start / cpw;
                for w_off in 0..(col_len / cpw) {
                    let word = op.words.get(first_word + w_off).copied().unwrap_or(0);
                    let x_base = w_off * cpw;
                    for lane in 0..cpw {
                        let shift = u32::try_from(lane)
                            .unwrap_or(0)
                            .saturating_mul(bits)
                            .min(63);
                        let d = ((word >> shift) & mask).wrapping_sub(zp) as f32;
                        let xv = x_blk.get(x_base + lane).copied().unwrap_or(0.0);
                        acc += (s * d) * xv;
                    }
                }
            } else {
                for l in 0..col_len {
                    let sl = op.scale(plan, start + l) as f32;
                    let dl = op.decode(plan, start + l) as f32;
                    let xv = x.get(col_lo + l).copied().unwrap_or(0.0);
                    acc += (sl * dl) * xv;
                }
            }
        }
        *slot = acc;
    }
}

/// Unfused `f32` quantized GEMV reference (materializes full `O(rows * cols)` `f32` buffer).
#[must_use]
pub fn quant_gemv_f32_reference(
    plan: &QuantKernelPlan,
    op: &QuantOperand<'_>,
    x: &[f32],
) -> Vec<f32> {
    let dense: Vec<f32> = (0..op.rows * op.cols)
        .map(|g| (op.scale(plan, g) as f32) * (op.decode(plan, g) as f32))
        .collect();
    (0..op.rows)
        .map(|r| {
            let row = dense.get(r * op.cols..(r + 1) * op.cols).unwrap_or(&[]);
            row.iter()
                .zip(x)
                .fold(0.0f32, |acc, (&w, &xv)| acc + w * xv)
        })
        .collect()
}

/// Zero-allocation on-the-fly `f16` (`u16`) GEMV: decodes each `f16` weight in
/// registers and accumulates into `f32` without materializing an `f32` buffer.
pub fn f16_gemv_fused_into(w_f16: &[u16], rows: usize, cols: usize, x: &[f32], out: &mut [f32]) {
    for (r, slot) in out.iter_mut().take(rows).enumerate() {
        let lo = r * cols;
        let row = w_f16.get(lo..lo + cols).unwrap_or(&[]);
        let mut acc = 0.0f32;
        for (&wb, &xv) in row.iter().zip(x) {
            acc += f16_to_f32(wb) * xv;
        }
        *slot = acc;
    }
}

/// Unfused `f16` GEMV reference: materializes full `O(rows * cols)` `f32` matrix.
#[must_use]
pub fn f16_gemv_reference(w_f16: &[u16], rows: usize, cols: usize, x: &[f32]) -> Vec<f32> {
    let dense: Vec<f32> = w_f16
        .iter()
        .take(rows * cols)
        .map(|&wb| f16_to_f32(wb))
        .collect();
    (0..rows)
        .map(|r| {
            let row = dense.get(r * cols..(r + 1) * cols).unwrap_or(&[]);
            row.iter()
                .zip(x)
                .fold(0.0f32, |acc, (&w, &xv)| acc + w * xv)
        })
        .collect()
}

/// Zero-allocation on-the-fly `f16` (`u16`) GEMM (`C[m x n] = W_f16[m x k] * B[k x n]`)
/// accumulating directly into `f32` without intermediate dequantization buffers.
pub fn f16_gemm_fused_into(
    w_f16: &[u16],
    b: &[f32],
    m: usize,
    n: usize,
    k: usize,
    out: &mut [f32],
) {
    let total = m.saturating_mul(n);
    for slot in out.iter_mut().take(total) {
        *slot = 0.0;
    }
    for r in 0..m {
        let w_base = r * k;
        let c_base = r * n;
        for kk in 0..k {
            let wf = w_f16.get(w_base + kk).copied().map_or(0.0, f16_to_f32);
            let b_base = kk * n;
            if let (Some(b_row), Some(c_row)) =
                (b.get(b_base..b_base + n), out.get_mut(c_base..c_base + n))
            {
                for (acc, &bv) in c_row.iter_mut().zip(b_row) {
                    *acc += wf * bv;
                }
            }
        }
    }
}

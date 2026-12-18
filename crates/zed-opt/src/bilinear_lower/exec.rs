//! Zero-allocation in-register bilinear contraction executors for `f64`, `f32`,
//! and on-the-fly IEEE-754 `f16` (`u16`) matrices.
//!
//! Provides 7-multiplication Strassen–Winograd 2x2 block contractions and
//! tiled `m x n x k` matrix multiplication without allocating intermediate
//! scratch or dequantization buffers (`BytesExpectation::ExpectZero`).

#![forbid(unsafe_code)]

use crate::quant_gemm_fuse::f16_to_f32;

/// Zero-allocation 2x2 Strassen–Winograd multiplication in `f64` registers
/// (`7` multiplications, `15` additions/subtractions, `0` heap bytes).
#[inline]
pub fn strassen_winograd_2x2_f64_into(a: &[f64; 4], b: &[f64; 4], out: &mut [f64; 4]) {
    let [a00, a01, a10, a11] = *a;
    let [b00, b01, b10, b11] = *b;
    let s1 = a10 + a11;
    let s2 = s1 - a00;
    let s3 = a00 - a10;
    let s4 = a01 - s2;
    let t1 = b01 - b00;
    let t2 = b11 - t1;
    let t3 = b11 - b01;
    let t4 = t2 - b10;
    let m1 = a00 * b00;
    let m2 = a01 * b10;
    let m3 = s4 * b11;
    let m4 = a11 * t4;
    let m5 = s1 * t1;
    let m6 = s2 * t2;
    let m7 = s3 * t3;
    let u1 = m1 + m2;
    let u2 = m1 + m6;
    let u3 = u2 + m7;
    let u4 = u2 + m5;
    let u5 = u4 + m3;
    let u6 = u3 - m4;
    let u7 = u3 + m5;
    out[0] = u1;
    out[1] = u5;
    out[2] = u6;
    out[3] = u7;
}

/// Zero-allocation 2x2 Strassen–Winograd multiplication in `f32` registers
/// (`7` multiplications, `0` heap bytes).
#[inline]
pub fn strassen_winograd_2x2_f32_into(a: &[f32; 4], b: &[f32; 4], out: &mut [f32; 4]) {
    let [a00, a01, a10, a11] = *a;
    let [b00, b01, b10, b11] = *b;
    let s1 = a10 + a11;
    let s2 = s1 - a00;
    let s3 = a00 - a10;
    let s4 = a01 - s2;
    let t1 = b01 - b00;
    let t2 = b11 - t1;
    let t3 = b11 - b01;
    let t4 = t2 - b10;
    let m1 = a00 * b00;
    let m2 = a01 * b10;
    let m3 = s4 * b11;
    let m4 = a11 * t4;
    let m5 = s1 * t1;
    let m6 = s2 * t2;
    let m7 = s3 * t3;
    let u1 = m1 + m2;
    let u2 = m1 + m6;
    let u3 = u2 + m7;
    let u4 = u2 + m5;
    let u5 = u4 + m3;
    let u6 = u3 - m4;
    let u7 = u3 + m5;
    out[0] = u1;
    out[1] = u5;
    out[2] = u6;
    out[3] = u7;
}

/// Zero-allocation 2x2 Strassen–Winograd multiplication on IEEE-754 `f16` (`u16`)
/// inputs, decoding all 8 half-precision scalars on the fly in registers into
/// `f32` without materializing any intermediate `f32` buffer.
#[inline]
pub fn strassen_winograd_2x2_f16_into(a_f16: &[u16; 4], b_f16: &[u16; 4], out: &mut [f32; 4]) {
    let a = [
        f16_to_f32(a_f16[0]),
        f16_to_f32(a_f16[1]),
        f16_to_f32(a_f16[2]),
        f16_to_f32(a_f16[3]),
    ];
    let b = [
        f16_to_f32(b_f16[0]),
        f16_to_f32(b_f16[1]),
        f16_to_f32(b_f16[2]),
        f16_to_f32(b_f16[3]),
    ];
    strassen_winograd_2x2_f32_into(&a, &b, out);
}

/// Zero-allocation 2x2 Strassen–Winograd tiled GEMM (`C[m x n] = A[m x k] * B[k x n]`)
/// in `f64` with scalar tail handling for odd dimensions (`0` heap bytes).
pub fn bilinear_gemm_2x2_tiled_f64_into(
    m: usize,
    n: usize,
    k: usize,
    a: &[f64],
    b: &[f64],
    out: &mut [f64],
) {
    let total = m.saturating_mul(n);
    for slot in out.iter_mut().take(total) {
        *slot = 0.0;
    }
    let m2 = m & !1;
    let n2 = n & !1;
    let k2 = k & !1;
    let mut tile = [0.0f64; 4];
    for i in (0..m2).step_by(2) {
        for j in (0..n2).step_by(2) {
            let mut c00 = 0.0;
            let mut c01 = 0.0;
            let mut c10 = 0.0;
            let mut c11 = 0.0;
            for p in (0..k2).step_by(2) {
                let ab = [
                    a.get(i * k + p).copied().unwrap_or(0.0),
                    a.get(i * k + p + 1).copied().unwrap_or(0.0),
                    a.get((i + 1) * k + p).copied().unwrap_or(0.0),
                    a.get((i + 1) * k + p + 1).copied().unwrap_or(0.0),
                ];
                let bb = [
                    b.get(p * n + j).copied().unwrap_or(0.0),
                    b.get(p * n + j + 1).copied().unwrap_or(0.0),
                    b.get((p + 1) * n + j).copied().unwrap_or(0.0),
                    b.get((p + 1) * n + j + 1).copied().unwrap_or(0.0),
                ];
                strassen_winograd_2x2_f64_into(&ab, &bb, &mut tile);
                c00 += tile[0];
                c01 += tile[1];
                c10 += tile[2];
                c11 += tile[3];
            }
            if k2 < k {
                let a0 = a.get(i * k + k2).copied().unwrap_or(0.0);
                let a1 = a.get((i + 1) * k + k2).copied().unwrap_or(0.0);
                let b0 = b.get(k2 * n + j).copied().unwrap_or(0.0);
                let b1 = b.get(k2 * n + j + 1).copied().unwrap_or(0.0);
                c00 += a0 * b0;
                c01 += a0 * b1;
                c10 += a1 * b0;
                c11 += a1 * b1;
            }
            if let Some(s) = out.get_mut(i * n + j) {
                *s = c00;
            }
            if let Some(s) = out.get_mut(i * n + j + 1) {
                *s = c01;
            }
            if let Some(s) = out.get_mut((i + 1) * n + j) {
                *s = c10;
            }
            if let Some(s) = out.get_mut((i + 1) * n + j + 1) {
                *s = c11;
            }
        }
    }
    accumulate_odd_tails_f64((m, n, k), (m2, n2), a, b, out);
}

fn accumulate_odd_tails_f64(
    (m, n, k): (usize, usize, usize),
    (m2, n2): (usize, usize),
    a: &[f64],
    b: &[f64],
    out: &mut [f64],
) {
    if n2 < n {
        for i in 0..m2 {
            let mut acc = 0.0;
            for p in 0..k {
                acc += a.get(i * k + p).copied().unwrap_or(0.0)
                    * b.get(p * n + n2).copied().unwrap_or(0.0);
            }
            if let Some(s) = out.get_mut(i * n + n2) {
                *s = acc;
            }
        }
    }
    if m2 < m {
        for j in 0..n {
            let mut acc = 0.0;
            for p in 0..k {
                acc += a.get(m2 * k + p).copied().unwrap_or(0.0)
                    * b.get(p * n + j).copied().unwrap_or(0.0);
            }
            if let Some(s) = out.get_mut(m2 * n + j) {
                *s = acc;
            }
        }
    }
}

/// Zero-allocation 2x2 Strassen–Winograd tiled GEMM on IEEE-754 `f16` (`u16`)
/// inputs accumulating directly into `f32` with zero intermediate `f32` buffer.
pub fn bilinear_gemm_2x2_tiled_f16_into(
    m: usize,
    n: usize,
    k: usize,
    a_f16: &[u16],
    b_f16: &[u16],
    out: &mut [f32],
) {
    let total = m.saturating_mul(n);
    for slot in out.iter_mut().take(total) {
        *slot = 0.0;
    }
    let m2 = m & !1;
    let n2 = n & !1;
    let k2 = k & !1;
    let mut tile = [0.0f32; 4];
    for i in (0..m2).step_by(2) {
        for j in (0..n2).step_by(2) {
            let mut c00 = 0.0f32;
            let mut c01 = 0.0f32;
            let mut c10 = 0.0f32;
            let mut c11 = 0.0f32;
            for p in (0..k2).step_by(2) {
                let ab = [
                    a_f16.get(i * k + p).copied().unwrap_or(0),
                    a_f16.get(i * k + p + 1).copied().unwrap_or(0),
                    a_f16.get((i + 1) * k + p).copied().unwrap_or(0),
                    a_f16.get((i + 1) * k + p + 1).copied().unwrap_or(0),
                ];
                let bb = [
                    b_f16.get(p * n + j).copied().unwrap_or(0),
                    b_f16.get(p * n + j + 1).copied().unwrap_or(0),
                    b_f16.get((p + 1) * n + j).copied().unwrap_or(0),
                    b_f16.get((p + 1) * n + j + 1).copied().unwrap_or(0),
                ];
                strassen_winograd_2x2_f16_into(&ab, &bb, &mut tile);
                c00 += tile[0];
                c01 += tile[1];
                c10 += tile[2];
                c11 += tile[3];
            }
            if k2 < k {
                let a0 = a_f16.get(i * k + k2).copied().map_or(0.0, f16_to_f32);
                let a1 = a_f16.get((i + 1) * k + k2).copied().map_or(0.0, f16_to_f32);
                let b0 = b_f16.get(k2 * n + j).copied().map_or(0.0, f16_to_f32);
                let b1 = b_f16.get(k2 * n + j + 1).copied().map_or(0.0, f16_to_f32);
                c00 += a0 * b0;
                c01 += a0 * b1;
                c10 += a1 * b0;
                c11 += a1 * b1;
            }
            if let Some(s) = out.get_mut(i * n + j) {
                *s = c00;
            }
            if let Some(s) = out.get_mut(i * n + j + 1) {
                *s = c01;
            }
            if let Some(s) = out.get_mut((i + 1) * n + j) {
                *s = c10;
            }
            if let Some(s) = out.get_mut((i + 1) * n + j + 1) {
                *s = c11;
            }
        }
    }
    accumulate_odd_tails_f16((m, n, k), (m2, n2), a_f16, b_f16, out);
}

fn accumulate_odd_tails_f16(
    (m, n, k): (usize, usize, usize),
    (m2, n2): (usize, usize),
    a_f16: &[u16],
    b_f16: &[u16],
    out: &mut [f32],
) {
    if n2 < n {
        for i in 0..m2 {
            let mut acc = 0.0f32;
            for p in 0..k {
                let av = a_f16.get(i * k + p).copied().map_or(0.0, f16_to_f32);
                let bv = b_f16.get(p * n + n2).copied().map_or(0.0, f16_to_f32);
                acc += av * bv;
            }
            if let Some(s) = out.get_mut(i * n + n2) {
                *s = acc;
            }
        }
    }
    if m2 < m {
        for j in 0..n {
            let mut acc = 0.0f32;
            for p in 0..k {
                let av = a_f16.get(m2 * k + p).copied().map_or(0.0, f16_to_f32);
                let bv = b_f16.get(p * n + j).copied().map_or(0.0, f16_to_f32);
                acc += av * bv;
            }
            if let Some(s) = out.get_mut(m2 * n + j) {
                *s = acc;
            }
        }
    }
}

/// Zero-allocation strict-IEEE schoolbook `f64` GEMM reference (`C = A * B`).
pub fn bilinear_contract_schoolbook_f64_into(
    m: usize,
    n: usize,
    k: usize,
    a: &[f64],
    b: &[f64],
    out: &mut [f64],
) {
    for i in 0..m {
        for j in 0..n {
            let mut acc = 0.0;
            for p in 0..k {
                acc += a.get(i * k + p).copied().unwrap_or(0.0)
                    * b.get(p * n + j).copied().unwrap_or(0.0);
            }
            if let Some(s) = out.get_mut(i * n + j) {
                *s = acc;
            }
        }
    }
}

/// Zero-allocation strict-IEEE schoolbook `f16` GEMM reference (`C_f32 = A_f16 * B_f16`).
pub fn bilinear_contract_schoolbook_f16_into(
    m: usize,
    n: usize,
    k: usize,
    a_f16: &[u16],
    b_f16: &[u16],
    out: &mut [f32],
) {
    for i in 0..m {
        for j in 0..n {
            let mut acc = 0.0f32;
            for p in 0..k {
                let av = a_f16.get(i * k + p).copied().map_or(0.0, f16_to_f32);
                let bv = b_f16.get(p * n + j).copied().map_or(0.0, f16_to_f32);
                acc += av * bv;
            }
            if let Some(s) = out.get_mut(i * n + j) {
                *s = acc;
            }
        }
    }
}

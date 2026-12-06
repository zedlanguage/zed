//! Bit-exact scalar reference oracles for all native Cranelift SIMD and
//! transform kernels (`R7-02b/simd-vec`, `100% #![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use super::types::SimdVecBinOp;

/// Scalar reference oracle for `MapAffine` on `f64` (`scale * src[i] + bias`).
pub fn eval_map_affine_ref_f64(src: &[f64], scale: f64, bias: f64, dst: &mut [f64]) {
    for (d, &s) in dst.iter_mut().zip(src.iter()) {
        *d = s * scale + bias;
    }
}

/// Scalar reference oracle for `MapAffine` on `f32`.
pub fn eval_map_affine_ref_f32(src: &[f32], scale: f32, bias: f32, dst: &mut [f32]) {
    for (d, &s) in dst.iter_mut().zip(src.iter()) {
        *d = s * scale + bias;
    }
}

/// Scalar reference oracle for `MapAffine` on wrapping `i64`.
pub fn eval_map_affine_ref_i64(src: &[i64], scale: i64, bias: i64, dst: &mut [i64]) {
    for (d, &s) in dst.iter_mut().zip(src.iter()) {
        *d = s.wrapping_mul(scale).wrapping_add(bias);
    }
}

/// Scalar reference oracle for `MapAffine` on wrapping `i32`.
pub fn eval_map_affine_ref_i32(src: &[i32], scale: i32, bias: i32, dst: &mut [i32]) {
    for (d, &s) in dst.iter_mut().zip(src.iter()) {
        *d = s.wrapping_mul(scale).wrapping_add(bias);
    }
}

/// Scalar reference oracle for `Axpy` on `f64` (`a * x[i] + y[i]`).
pub fn eval_axpy_ref_f64(a: f64, x: &[f64], y: &[f64], out: &mut [f64]) {
    for ((o, &xi), &yi) in out.iter_mut().zip(x.iter()).zip(y.iter()) {
        *o = a * xi + yi;
    }
}

/// Scalar reference oracle for `Axpy` on `f32`.
pub fn eval_axpy_ref_f32(a: f32, x: &[f32], y: &[f32], out: &mut [f32]) {
    for ((o, &xi), &yi) in out.iter_mut().zip(x.iter()).zip(y.iter()) {
        *o = a * xi + yi;
    }
}

/// Scalar reference oracle for `Axpy` on wrapping `i64`.
pub fn eval_axpy_ref_i64(a: i64, x: &[i64], y: &[i64], out: &mut [i64]) {
    for ((o, &xi), &yi) in out.iter_mut().zip(x.iter()).zip(y.iter()) {
        *o = a.wrapping_mul(xi).wrapping_add(yi);
    }
}

/// Scalar reference oracle for `Axpy` on wrapping `i32`.
pub fn eval_axpy_ref_i32(a: i32, x: &[i32], y: &[i32], out: &mut [i32]) {
    for ((o, &xi), &yi) in out.iter_mut().zip(x.iter()).zip(y.iter()) {
        *o = a.wrapping_mul(xi).wrapping_add(yi);
    }
}

/// Scalar reference oracle for 3-point clamped 1D stencil on `f64`.
pub fn eval_stencil_1d_ref_f64(src: &[f64], wl: f64, wc: f64, wr: f64, dst: &mut [f64]) {
    let n = src.len().min(dst.len());
    for i in 0..n {
        let l = src[i.saturating_sub(1)];
        let c = src[i];
        let r = src[(i + 1).min(n - 1)];
        dst[i] = (wl * l + wc * c) + wr * r;
    }
}

/// Scalar reference oracle for 3-point clamped 1D stencil on `f32`.
pub fn eval_stencil_1d_ref_f32(src: &[f32], wl: f32, wc: f32, wr: f32, dst: &mut [f32]) {
    let n = src.len().min(dst.len());
    for i in 0..n {
        let l = src[i.saturating_sub(1)];
        let c = src[i];
        let r = src[(i + 1).min(n - 1)];
        dst[i] = (wl * l + wc * c) + wr * r;
    }
}

/// Scalar reference oracle for 3-point clamped 1D stencil on wrapping `i64`.
pub fn eval_stencil_1d_ref_i64(src: &[i64], wl: i64, wc: i64, wr: i64, dst: &mut [i64]) {
    let n = src.len().min(dst.len());
    for i in 0..n {
        let l = src[i.saturating_sub(1)];
        let c = src[i];
        let r = src[(i + 1).min(n - 1)];
        dst[i] = wl
            .wrapping_mul(l)
            .wrapping_add(wc.wrapping_mul(c))
            .wrapping_add(wr.wrapping_mul(r));
    }
}

/// Scalar reference oracle for 3-point clamped 1D stencil on wrapping `i32`.
pub fn eval_stencil_1d_ref_i32(src: &[i32], wl: i32, wc: i32, wr: i32, dst: &mut [i32]) {
    let n = src.len().min(dst.len());
    for i in 0..n {
        let l = src[i.saturating_sub(1)];
        let c = src[i];
        let r = src[(i + 1).min(n - 1)];
        dst[i] = wl
            .wrapping_mul(l)
            .wrapping_add(wc.wrapping_mul(c))
            .wrapping_add(wr.wrapping_mul(r));
    }
}

fn eval_binary_tree_generic<T: Copy>(src: &[T], zero: T, add: fn(T, T) -> T) -> T {
    let mut slots = [zero; 64];
    let mut mask = 0u64;
    for &x in src {
        let mut cur = x;
        let mut lvl = 0usize;
        while ((mask >> lvl) & 1) != 0 {
            cur = add(slots[lvl], cur);
            mask ^= 1u64 << lvl;
            lvl += 1;
        }
        slots[lvl] = cur;
        mask |= 1u64 << lvl;
    }
    let mut acc = zero;
    let mut has = false;
    for (lvl, &s) in slots.iter().enumerate() {
        if ((mask >> lvl) & 1) != 0 {
            acc = if has { add(s, acc) } else { s };
            has = true;
        }
    }
    acc
}

/// Scalar canonical binary-tree sum oracle on strict IEEE `f64`.
#[must_use]
pub fn eval_canonical_tree_reduce_ref_f64(src: &[f64]) -> f64 {
    eval_binary_tree_generic(src, 0.0, |a, b| a + b)
}

/// Scalar canonical binary-tree sum oracle on strict IEEE `f32`.
#[must_use]
pub fn eval_canonical_tree_reduce_ref_f32(src: &[f32]) -> f32 {
    eval_binary_tree_generic(src, 0.0, |a, b| a + b)
}

/// Scalar canonical binary-tree sum oracle on wrapping `i64`.
#[must_use]
pub fn eval_canonical_tree_reduce_ref_i64(src: &[i64]) -> i64 {
    eval_binary_tree_generic(src, 0, i64::wrapping_add)
}

/// Scalar canonical binary-tree sum oracle on wrapping `i32`.
#[must_use]
pub fn eval_canonical_tree_reduce_ref_i32(src: &[i32]) -> i32 {
    eval_binary_tree_generic(src, 0, i32::wrapping_add)
}

/// Scalar reference oracle for `SlpPackedBinOp` on `f64`.
pub fn eval_slp_ref_f64(op: SimdVecBinOp, lhs: &[f64], rhs: &[f64], out: &mut [f64]) {
    for ((o, &a), &b) in out.iter_mut().zip(lhs.iter()).zip(rhs.iter()) {
        *o = match op {
            SimdVecBinOp::Add => a + b,
            SimdVecBinOp::Sub => a - b,
            SimdVecBinOp::Mul => a * b,
        };
    }
}

/// Scalar reference oracle for `SlpPackedBinOp` on `f32`.
pub fn eval_slp_ref_f32(op: SimdVecBinOp, lhs: &[f32], rhs: &[f32], out: &mut [f32]) {
    for ((o, &a), &b) in out.iter_mut().zip(lhs.iter()).zip(rhs.iter()) {
        *o = match op {
            SimdVecBinOp::Add => a + b,
            SimdVecBinOp::Sub => a - b,
            SimdVecBinOp::Mul => a * b,
        };
    }
}

/// Scalar reference oracle for `SlpPackedBinOp` on wrapping `i64`.
pub fn eval_slp_ref_i64(op: SimdVecBinOp, lhs: &[i64], rhs: &[i64], out: &mut [i64]) {
    for ((o, &a), &b) in out.iter_mut().zip(lhs.iter()).zip(rhs.iter()) {
        *o = match op {
            SimdVecBinOp::Add => a.wrapping_add(b),
            SimdVecBinOp::Sub => a.wrapping_sub(b),
            SimdVecBinOp::Mul => a.wrapping_mul(b),
        };
    }
}

/// Scalar reference oracle for `SlpPackedBinOp` on wrapping `i32`.
pub fn eval_slp_ref_i32(op: SimdVecBinOp, lhs: &[i32], rhs: &[i32], out: &mut [i32]) {
    for ((o, &a), &b) in out.iter_mut().zip(lhs.iter()).zip(rhs.iter()) {
        *o = match op {
            SimdVecBinOp::Add => a.wrapping_add(b),
            SimdVecBinOp::Sub => a.wrapping_sub(b),
            SimdVecBinOp::Mul => a.wrapping_mul(b),
        };
    }
}

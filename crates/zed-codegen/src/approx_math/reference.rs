//! Exact scalar mathematical reference oracles for Remez/PWL elementary
//! functions, Newton–Raphson functions, and exact/float bilinear schemes
//! (`R7-02b/approx-math`, `100% #![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use super::types::{NewtonFuncKind, RemezFuncKind};

fn erf_exact_f64(x: f64) -> f64 {
    let sign = if x.is_sign_negative() { -1.0 } else { 1.0 };
    let ax = x.abs();
    if ax >= 6.0 {
        return sign;
    }
    let two_over_sqrt_pi = core::f64::consts::FRAC_2_SQRT_PI;
    if ax <= 2.0 {
        let x2 = ax * ax;
        let mut term = ax;
        let mut acc = ax;
        for n in 1u32..40 {
            term *= -x2 / f64::from(n);
            acc += term / f64::from(2 * n + 1);
        }
        return sign * two_over_sqrt_pi * acc;
    }
    let mut cf = ax;
    for k in (1u32..=40).rev() {
        cf = ax + (0.5 * f64::from(k)) / cf;
    }
    let erfc = (-ax * ax).exp() / (core::f64::consts::PI.sqrt() * cf);
    sign * (1.0 - erfc)
}

/// Evaluates the exact IEEE `f64` reference value for `func(x)` including all
/// IEEE special values (`±0`, `±∞`, `NaN`).
#[must_use]
pub fn eval_approx_func_exact(func: RemezFuncKind, x: f64) -> f64 {
    match func {
        RemezFuncKind::Exp => x.exp(),
        RemezFuncKind::Sin => x.sin(),
        RemezFuncKind::Cos => x.cos(),
        RemezFuncKind::Tanh => x.tanh(),
        RemezFuncKind::Sigmoid => {
            if x.is_nan() {
                f64::NAN
            } else if x >= 0.0 {
                1.0 / (1.0 + (-x).exp())
            } else {
                let e = x.exp();
                e / (1.0 + e)
            }
        }
        RemezFuncKind::Gelu => {
            if x.is_nan() {
                f64::NAN
            } else if x == 0.0 {
                x
            } else if x == f64::INFINITY {
                f64::INFINITY
            } else if x == f64::NEG_INFINITY {
                0.0
            } else {
                0.5 * x * (1.0 + erf_exact_f64(x * core::f64::consts::FRAC_1_SQRT_2))
            }
        }
    }
}

/// Evaluates the exact IEEE `f64` reference value for `Rcp`, `Rsqrt`, or `Sqrt`.
#[must_use]
pub fn eval_newton_func_exact(func: NewtonFuncKind, x: f64) -> f64 {
    match func {
        NewtonFuncKind::Rcp => 1.0 / x,
        NewtonFuncKind::Rsqrt => 1.0 / x.sqrt(),
        NewtonFuncKind::Sqrt => x.sqrt(),
    }
}

/// Exact schoolbook complex multiplication `(a0 + i*a1)(b0 + i*b1)`.
#[must_use]
pub const fn eval_gauss_complex_i64_ref(a: [i64; 2], b: [i64; 2]) -> [i64; 2] {
    [
        a[0].wrapping_mul(b[0])
            .wrapping_sub(a[1].wrapping_mul(b[1])),
        a[0].wrapping_mul(b[1])
            .wrapping_add(a[1].wrapping_mul(b[0])),
    ]
}

/// Exact schoolbook Hamilton quaternion multiplication.
#[must_use]
pub const fn eval_de_groote_quat_i64_ref(a: [i64; 4], b: [i64; 4]) -> [i64; 4] {
    [
        a[0].wrapping_mul(b[0])
            .wrapping_sub(a[1].wrapping_mul(b[1]))
            .wrapping_sub(a[2].wrapping_mul(b[2]))
            .wrapping_sub(a[3].wrapping_mul(b[3])),
        a[0].wrapping_mul(b[1])
            .wrapping_add(a[1].wrapping_mul(b[0]))
            .wrapping_add(a[2].wrapping_mul(b[3]))
            .wrapping_sub(a[3].wrapping_mul(b[2])),
        a[0].wrapping_mul(b[2])
            .wrapping_sub(a[1].wrapping_mul(b[3]))
            .wrapping_add(a[2].wrapping_mul(b[0]))
            .wrapping_add(a[3].wrapping_mul(b[1])),
        a[0].wrapping_mul(b[3])
            .wrapping_add(a[1].wrapping_mul(b[2]))
            .wrapping_sub(a[2].wrapping_mul(b[1]))
            .wrapping_add(a[3].wrapping_mul(b[0])),
    ]
}

/// Exact schoolbook 2-limb polynomial multiplication `(a0 + a1*x)(b0 + b1*x)`.
#[must_use]
pub const fn eval_karatsuba_2limb_i64_ref(a: [i64; 2], b: [i64; 2]) -> [i64; 3] {
    [
        a[0].wrapping_mul(b[0]),
        a[0].wrapping_mul(b[1])
            .wrapping_add(a[1].wrapping_mul(b[0])),
        a[1].wrapping_mul(b[1]),
    ]
}

/// Exact schoolbook 2x2 integer matrix multiplication in row-major order.
#[must_use]
pub const fn eval_strassen_2x2_i64_ref(a: [i64; 4], b: [i64; 4]) -> [i64; 4] {
    [
        a[0].wrapping_mul(b[0])
            .wrapping_add(a[1].wrapping_mul(b[2])),
        a[0].wrapping_mul(b[1])
            .wrapping_add(a[1].wrapping_mul(b[3])),
        a[2].wrapping_mul(b[0])
            .wrapping_add(a[3].wrapping_mul(b[2])),
        a[2].wrapping_mul(b[1])
            .wrapping_add(a[3].wrapping_mul(b[3])),
    ]
}

/// Exact schoolbook 2x2 `f64` matrix multiplication in row-major order.
#[must_use]
pub fn eval_strassen_2x2_f64_ref(a: [f64; 4], b: [f64; 4]) -> [f64; 4] {
    [
        a[0] * b[0] + a[1] * b[2],
        a[0] * b[1] + a[1] * b[3],
        a[2] * b[0] + a[3] * b[2],
        a[2] * b[1] + a[3] * b[3],
    ]
}

/// Exact schoolbook 2x2 `f32` matrix multiplication in row-major order.
#[must_use]
pub fn eval_strassen_2x2_f32_ref(a: [f32; 4], b: [f32; 4]) -> [f32; 4] {
    [
        a[0] * b[0] + a[1] * b[2],
        a[0] * b[1] + a[1] * b[3],
        a[2] * b[0] + a[3] * b[2],
        a[2] * b[1] + a[3] * b[3],
    ]
}

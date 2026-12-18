//! Unit tests for zero-allocation in-register bilinear contraction executors
//! (`f64`, `f32`, and on-the-fly IEEE-754 `f16`).

#![forbid(unsafe_code)]

use super::{
    bilinear_contract_schoolbook_f16_into, bilinear_contract_schoolbook_f64_into,
    bilinear_gemm_2x2_tiled_f16_into, bilinear_gemm_2x2_tiled_f64_into,
    strassen_winograd_2x2_f16_into, strassen_winograd_2x2_f32_into, strassen_winograd_2x2_f64_into,
};
use crate::quant_gemm_fuse::f32_to_f16;

#[test]
fn strassen_winograd_2x2_exact_integer_valued_f64_f32_f16() {
    let a64 = [3.0, -2.0, 5.0, 7.0];
    let b64 = [4.0, 1.0, -6.0, 2.0];
    let expected = [24.0, -1.0, -22.0, 19.0];
    let mut out64 = [0.0f64; 4];
    strassen_winograd_2x2_f64_into(&a64, &b64, &mut out64);
    assert_eq!(out64, expected);

    let a32 = [3.0f32, -2.0, 5.0, 7.0];
    let b32 = [4.0f32, 1.0, -6.0, 2.0];
    let mut out32 = [0.0f32; 4];
    strassen_winograd_2x2_f32_into(&a32, &b32, &mut out32);
    assert_eq!(out32, [24.0f32, -1.0, -22.0, 19.0]);

    let a16 = a32.map(f32_to_f16);
    let b16 = b32.map(f32_to_f16);
    let mut out16 = [0.0f32; 4];
    strassen_winograd_2x2_f16_into(&a16, &b16, &mut out16);
    assert_eq!(out16, out32);
}

#[test]
fn bilinear_tiled_f64_matches_schoolbook_even_and_odd_dims() {
    for (m, n, k) in [(0, 0, 0), (1, 1, 1), (4, 4, 4), (5, 7, 9), (8, 6, 10)] {
        let a: Vec<f64> = (0..m * k).map(|i| ((i % 7) as i32 - 3) as f64).collect();
        let b: Vec<f64> = (0..k * n).map(|i| ((i % 5) as i32 - 2) as f64).collect();
        let mut tiled = vec![0.0f64; m * n];
        let mut school = vec![0.0f64; m * n];
        bilinear_gemm_2x2_tiled_f64_into(m, n, k, &a, &b, &mut tiled);
        bilinear_contract_schoolbook_f64_into(m, n, k, &a, &b, &mut school);
        assert_eq!(tiled, school, "exact mismatch for ({m}, {n}, {k})");
    }
}

#[test]
fn bilinear_tiled_f16_matches_schoolbook_within_approx_budget() {
    for (m, n, k) in [(2, 2, 2), (4, 6, 8), (5, 5, 7)] {
        let a_f16: Vec<u16> = (0..m * k)
            .map(|i| f32_to_f16(((i % 9) as f32 - 4.0) * 0.25))
            .collect();
        let b_f16: Vec<u16> = (0..k * n)
            .map(|i| f32_to_f16(((i % 7) as f32 - 3.0) * 0.25))
            .collect();
        let mut tiled = vec![0.0f32; m * n];
        let mut school = vec![0.0f32; m * n];
        bilinear_gemm_2x2_tiled_f16_into(m, n, k, &a_f16, &b_f16, &mut tiled);
        bilinear_contract_schoolbook_f16_into(m, n, k, &a_f16, &b_f16, &mut school);
        for (idx, (&t, &s)) in tiled.iter().zip(&school).enumerate() {
            assert!(
                (t - s).abs() <= 1e-4,
                "f16 tiled vs schoolbook diff at {idx} ({m},{n},{k}): {t} vs {s}"
            );
        }
    }
}

//! Regression tests for Rust Parity Repair Wave 1 (`RPR-4`).

#![forbid(unsafe_code)]

use zed_opt::newton_fix::{TropicalI64, kleene_star_matrix};

#[test]
fn kleene_star_matrix_lifts_tropical_i64_to_exact_i128() {
    // 0-dim control
    let mut empty: Vec<TropicalI64> = Vec::new();
    kleene_star_matrix(&mut empty, 0).unwrap();

    // 3x3 path 0 -> 1 (weight i64::MAX - 2) -> 2 (weight +10) -> 0 (wait: keep acyclic 0->1->2
    // with +10 then -20 so intermediate sum overflows i64::MAX without Trop128 lifting, while
    // true shortest path 0 -> 2 is (i64::MAX - 2) + 10 - 20 = i64::MAX - 12!).
    // Nodes: 0 -> 1 (+i64::MAX - 2), 1 -> 2 (+10), 2 -> 3 (-20) => 0 -> 3 = i64::MAX - 12!
    let inf = TropicalI64::Inf;
    let idx = |r: usize, c: usize| r * 4 + c;
    let mut mat = vec![inf; 16];
    mat[idx(0, 1)] = TropicalI64::Finite(i64::MAX - 2);
    mat[idx(1, 2)] = TropicalI64::Finite(10);
    mat[idx(2, 3)] = TropicalI64::Finite(-20);
    kleene_star_matrix(&mut mat, 4).unwrap();
    assert_eq!(mat[idx(0, 3)], TropicalI64::Finite(i64::MAX - 12));
}

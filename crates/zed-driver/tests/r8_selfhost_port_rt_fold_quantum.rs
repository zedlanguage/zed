//! Rust-vs-Zed 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`) for the GitHub Issue #6 fold-executor selection mirror
//! `zed/selfhost/rt/par_fold_exec.zed` against `zed_rt::resolve_par_fold_workers` and the
//! zero-scheduler `zed_rt::fold_canonical_serial` reference reducer.

#![forbid(unsafe_code)]

#[path = "r8_selfhost_port_rt_support.rs"]
pub mod support;

use support::{Case, TestRes, case, four_way};
use zed_rt::{F64ReduceOp, fold_canonical_serial, resolve_par_fold_workers};

/// Catastrophic-cancellation inputs whose sum depends on association order.
const VALUES: [f64; 7] = [1.0e16, -1.0e16, 1.5, 0.25, 1.0e16, -1.0e16, 3.0];

/// Zed source spelling of [`VALUES`].
const VALUES_SRC: &str = "[10000000000000000.0, -10000000000000000.0, 1.5, 0.25, \
                          10000000000000000.0, -10000000000000000.0, 3.0]";

/// `(len, requested_workers)` shapes straddling the `16_384`-element quantum.
const SHAPES: [(usize, u32); 8] = [
    (1, 0),
    (4_096, 0),
    (16_383, 0),
    (16_384, 0),
    (100_000, 0),
    (100_000, 1),
    (100_000, 8),
    (5, 3),
];

fn fold_quantum_cases() -> Vec<Case> {
    let reference = fold_canonical_serial(&VALUES, -0.0, &|a, b| F64ReduceOp::Add.apply(a, b));
    let bits = i128::from(reference.to_bits());
    SHAPES
        .iter()
        .map(|&(len, req)| {
            let pooled_serial = i128::from(resolve_par_fold_workers(None, req, len) <= 1);
            case(
                format!("probe_fold_quantum({len}, {req}, {VALUES_SRC})"),
                vec![pooled_serial, 1, bits, bits],
            )
        })
        .collect()
}

#[test]
fn four_way_fold_quantum_executor_selection() -> TestRes {
    let cases = fold_quantum_cases();
    assert_eq!(cases.len(), SHAPES.len());
    assert!(cases.iter().any(|c| c.want[0] == 0) && cases.iter().any(|c| c.want[0] == 1));
    four_way("four_way_fold_quantum", &cases)
}

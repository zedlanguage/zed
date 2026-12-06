//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `zed-types::quant` (`R6-01b/fixed-quant`):
//! 1. `O(n)` bulk `FixedSpec`/`QuantSpec` construction, BLAKE3 content hashing,
//!    and effective-bit metadata (`<= 9.0x`, `MustAllocate`).
//! 2. `O(n)` bulk Q-format ties-to-even shift-rounding and widening multiply
//!    (`<= 9.0x`, `MustAllocate`).
//! 3. `O(1)` steady-state `storageOnly`, CDNA3 non-aliasing, and deterministic
//!    coordinate-keyed PRNG queries (`<= 1.5x`, `ExpectZero` `0 -> 0 B`).
//! 4. Quadratic work negative control AND `ExpectZero` allocation negative control.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_num::Int;
use zed_types::quant::{
    FixedSpec, QuantElem, QuantRounding, QuantScale, QuantSpec, ScaleCarrier, StochasticSeed,
    ZeroPointMode, fixed_mul_round_ties_to_even, shift_round_ties_to_even, stochastic_prng_u64,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(bytes_exp)?;
    if rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{} work ratio {:.2}x exceeded preferred {:.1}x",
            rep.name, rep.work_ratio, PREFERRED_RATIO
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > PREFERRED_RATIO
    {
        return Err(format!(
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            rep.name, br, PREFERRED_RATIO
        )
        .into());
    }
    Ok(())
}

#[test]
fn r6_quant_types_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. Bulk FixedSpec + QuantSpec validation, BLAKE3 hashing, and layout queries (512 -> 4096).
    let spec_rep = check_scaling(
        "r6_quant_spec_validate_hash_512_to_4096",
        512,
        3,
        |n| {
            (0..n)
                .map(|i| {
                    let elem = QuantElem::ALL[i % QuantElem::ALL.len()];
                    let m = u16::try_from((i % 16) + 1).unwrap_or(1);
                    let f = u16::try_from((i % 16) + 1).unwrap_or(1);
                    (elem, m, f, i as u64)
                })
                .collect::<Vec<_>>()
        },
        |items| {
            let mut digests = Vec::with_capacity(items.len() * 2);
            for &(elem, m, f, seed) in items {
                if let Ok(fs) = FixedSpec::signed(m, f) {
                    digests.push(fs.content_hash());
                }
                let scale = if elem == QuantElem::E8M0 {
                    QuantScale::None
                } else if elem.is_ocp_mx_elem() {
                    QuantScale::Mx {
                        block_size: 32,
                        scale_type: ScaleCarrier::E8M0,
                    }
                } else {
                    QuantScale::Group {
                        size: 128,
                        scale_type: ScaleCarrier::F16,
                        zero_point: ZeroPointMode::Symmetric,
                    }
                };
                if let Ok(qs) = QuantSpec::new(
                    elem,
                    scale,
                    QuantRounding::Stochastic {
                        seed: StochasticSeed::Const(seed),
                    },
                ) {
                    digests.push(qs.content_hash());
                    let _ = black_box(qs.packed_storage_bytes(1024));
                }
            }
            black_box(digests)
        },
    )?;
    assert_linear(&spec_rep, BytesExpectation::MustAllocate)?;

    // 2. Bulk Q-format ties-to-even shift rounding + widening multiply (512 -> 4096).
    let q1_15 = FixedSpec::signed(1, 15)?;
    let q9_23 = FixedSpec::signed(9, 23)?;
    let arith_rep = check_scaling(
        "r6_fixed_ties_even_arith_512_to_4096",
        512,
        3,
        |n| {
            (0..n)
                .map(|i| {
                    let a = Int::from(((i as i64) * 37 % 30_000) - 15_000);
                    let b = Int::from(((i as i64) * 19 % 30_000) - 15_000);
                    (a, b)
                })
                .collect::<Vec<_>>()
        },
        |pairs| {
            let mut out = Vec::with_capacity(pairs.len());
            for (a, b) in pairs {
                let r = fixed_mul_round_ties_to_even(a, q1_15, b, q1_15, q9_23)
                    .unwrap_or_else(|_| Int::zero());
                let s = shift_round_ties_to_even(&r, 4);
                out.push(s);
            }
            black_box(out)
        },
    )?;
    assert_linear(&arith_rep, BytesExpectation::MustAllocate)?;

    // 3. Steady-state O(1) classifier & deterministic PRNG queries (`ExpectZero` 0 -> 0 B, <= 1.5x).
    let o1_rep = check_scaling(
        "r6_quant_o1_classifier_queries_64_to_512",
        64,
        5,
        |n| {
            let specs: Vec<(QuantElem, FixedSpec)> = (0..n)
                .map(|i| {
                    let e = QuantElem::ALL[i % QuantElem::ALL.len()];
                    let fs = FixedSpec::signed(1, 15).unwrap_or(q1_15);
                    (e, fs)
                })
                .collect();
            specs
        },
        |specs| {
            let mut acc = 0u64;
            for step in 0..256u64 {
                let idx = (step as usize) % specs.len();
                let (e, fs) = specs[idx];
                acc = acc.wrapping_add(u64::from(e.is_storage_only()));
                acc = acc.wrapping_add(u64::from(e.is_aliasing_compatible(QuantElem::Fp8E4M3)));
                acc = acc.wrapping_add(u64::from(fs.storage().bits()));
                acc ^= stochastic_prng_u64(0x1234_5678, &[step, idx as u64]);
            }
            black_box(acc)
        },
    )?;
    o1_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    o1_rep.assert_bytes(BytesExpectation::ExpectZero)?;

    // 4. Negative controls: quadratic work AND unexpected heap allocation must fail loudly.
    let quad = check_scaling(
        "r6_quant_types_neg_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    match quad {
        Err(BenchError::WorkLimitExceeded { .. }) => {}
        other => {
            return Err(format!("expected WorkLimitExceeded, got {other:?}").into());
        }
    }

    let alloc_rep = check_scaling(
        "r6_quant_types_neg_unexpected_alloc",
        32,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    match alloc_rep.assert_bytes(BytesExpectation::ExpectZero) {
        Err(BenchError::UnexpectedAllocation { .. }) => {}
        other => {
            return Err(format!("expected UnexpectedAllocation, got {other:?}").into());
        }
    }
    Ok(())
}

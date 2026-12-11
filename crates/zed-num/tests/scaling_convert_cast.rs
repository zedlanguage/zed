//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks for `convert_cast`
//! (`rat_to_f64_round` zero-alloc `O(1)` exit on huge out-of-range exponents and
//! `O(bit_len)` linear scaling on in-range wide rationals) plus negative controls.

#![forbid(unsafe_code)]

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling, check_scaling_allocating,
};
use zed_num::{Int, Rat, rat_to_f64_round};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn build_huge_out_of_range_rat(bits: usize) -> Rat {
    let den = Int::from(2)
        .pow_checked(&Int::from(bits as u64), 2_000_000)
        .unwrap_or_else(|_| Int::one());
    Rat::new(Int::one(), den).unwrap_or_else(|_| Rat::one())
}

fn build_in_range_coprime_rat(bits: usize) -> Rat {
    let base = Int::from(2)
        .pow_checked(&Int::from(bits as u64), 2_000_000)
        .unwrap_or_else(|_| Int::one());
    let num = base.mul(&Int::from(5)).add(&Int::from(11));
    let den = base.mul(&Int::from(3)).add(&Int::from(7));
    Rat::new(num, den).unwrap_or_else(|_| Rat::one())
}

#[test]
fn convert_cast_rat_to_f64_pmu_scaling_and_negative_controls()
-> Result<(), Box<dyn std::error::Error>> {
    // 1. Out-of-range huge exponent (1 / 2^bits): O(1) work & 0 -> 0 B allocations.
    let o1_rep = check_scaling(
        "rat_to_f64_round_huge_exp_o1_65536_to_524288",
        65_536,
        5,
        build_huge_out_of_range_rat,
        |r| {
            let mut bits_sum = 0u64;
            for _ in 0..4096 {
                bits_sum ^= rat_to_f64_round(black_box(r)).to_bits();
            }
            black_box(bits_sum)
        },
    )?;
    o1_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    o1_rep.assert_bytes(BytesExpectation::ExpectZero)?;

    // 2. In-range wide coprime ratio: strictly linear O(bit_len) work & bytes.
    let lin_rep = check_scaling_allocating(
        "rat_to_f64_round_in_range_65536_to_524288",
        65_536,
        3,
        build_in_range_coprime_rat,
        |r| {
            let v = rat_to_f64_round(black_box(r));
            assert!((v - (5.0 / 3.0)).abs() < 1e-12);
            black_box(v)
        },
    )?;
    lin_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    lin_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(lin_rep.work_ratio <= PREFERRED_RATIO);
    if let Some(br) = lin_rep.bytes_ratio {
        assert!(br <= PREFERRED_RATIO);
    }

    // 3. Negative control: O(n^2) loop fails closed with WorkLimitExceeded.
    let quad = check_scaling(
        "convert_cast_quadratic_neg",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    // 4. Negative control: ExpectZero rejects allocating closure.
    let alloc_rep = check_scaling(
        "convert_cast_expect_zero_neg",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

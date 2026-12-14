//! Hardware-PMU (`ZED_BENCH_REQUIRE_PMU=1`) `1x -> 8x` scaling benchmarks for
//! 15-float format rounding and GPU software sub-byte float/integer emulation codecs.
//!
//! Proves `O(n)` (`~8.0x`) retired-instruction scaling with `BytesExpectation::ExpectZero`
//! (zero heap allocations in the hot loop), plus negative controls proving the harness
//! rejects quadratic loops and unexpected allocations.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_codegen::low_float_emit::{
    eval_gpu_sw_decode_f32_bits, eval_gpu_sw_encode_f32_bits, eval_gpu_sw_pack_sub_byte,
    eval_gpu_sw_unpack_sub_byte,
};
use zed_num::{FloatFormat, IntWidth, OverflowMode, encode_format_tag, round_f64_by_format_tag};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn assert_linear_zero_alloc(report: &ScalingReport) -> Result<(), BenchError> {
    eprintln!(
        "[scaling] {}: {:?} n={}..{} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.small_n,
        report.large_n,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        report.work_ratio < HARD_LIMIT_RATIO && !report.above_preferred,
        "{} work {:.2}x exceeded preferred {:.1}x ({:?})",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
        report.metric
    );
    Ok(())
}

#[test]
fn float15_and_gpu_sw_emul_1x_to_8x_linear_zero_alloc() -> BenchRes {
    let emul_fmts = [
        FloatFormat::F16,
        FloatFormat::Bf16,
        FloatFormat::Tf32,
        FloatFormat::F8E4M3,
        FloatFormat::F8E4M3Fn,
        FloatFormat::F8E4M3Fnuz,
        FloatFormat::F8E5M2,
        FloatFormat::F8E5M2Fnuz,
        FloatFormat::F6E2M3,
        FloatFormat::F6E3M2,
        FloatFormat::F4E2M1,
        FloatFormat::E8M0,
    ];
    let tags: [u8; 15] =
        std::array::from_fn(|i| encode_format_tag(FloatFormat::ALL[i], OverflowMode::Saturate));

    let rep_f15 = check_scaling(
        "float15_round_f64_tag",
        4096,
        32768,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                let x = ((i as f64) * 0.031_25) - 16.0;
                let tag = tags[i % tags.len()];
                let r = round_f64_by_format_tag(black_box(x), black_box(tag)).unwrap_or(0.0);
                acc = acc.wrapping_add(r.to_bits());
            }
            black_box(acc);
        },
    )?;
    assert_linear_zero_alloc(&rep_f15)?;

    let rep_sw = check_scaling(
        "gpu_sw_emul_12_floats",
        4096,
        32768,
        |n| n,
        |&n| {
            let mut acc = 0u32;
            for i in 0..n {
                let fmt = emul_fmts[i % emul_fmts.len()];
                let x = (((i & 255) as f32) * 0.125) - 16.0;
                let enc = eval_gpu_sw_encode_f32_bits(fmt, black_box(x.to_bits()), (i & 1) != 0)
                    .unwrap_or(0);
                let dec = eval_gpu_sw_decode_f32_bits(fmt, black_box(enc)).unwrap_or(0);
                acc = acc.wrapping_add(dec);
            }
            black_box(acc);
        },
    )?;
    assert_linear_zero_alloc(&rep_sw)?;
    Ok(())
}

#[test]
fn sub_byte_int_emul_1x_to_8x_linear_zero_alloc() -> BenchRes {
    let widths = [
        IntWidth::Signed(1),
        IntWidth::Unsigned(1),
        IntWidth::Signed(2),
        IntWidth::Unsigned(2),
        IntWidth::Signed(4),
        IntWidth::Unsigned(4),
        IntWidth::TernaryT158,
    ];
    let rep = check_scaling(
        "gpu_sw_sub_byte_7_widths",
        4096,
        32768,
        |n| n,
        |&n| {
            let mut acc = 0i32;
            for i in 0..n {
                let w = widths[i % widths.len()];
                let lane = (i as u32) & 31;
                let val = ((i as i32) % 31) - 15;
                let packed = eval_gpu_sw_pack_sub_byte(w, black_box(val), lane).unwrap_or(0);
                let unpacked = eval_gpu_sw_unpack_sub_byte(w, black_box(packed), lane).unwrap_or(0);
                acc = acc.wrapping_add(unpacked);
            }
            black_box(acc);
        },
    )?;
    assert_linear_zero_alloc(&rep)?;
    Ok(())
}

#[test]
fn negative_controls_reject_quadratic_work_and_unexpected_heap_alloc() -> BenchRes {
    let quad = check_scaling(
        "neg_quadratic_emul",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(acc);
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic loop must be rejected by check_scaling, got {quad:?}"
    );

    let alloc_rep = check_scaling(
        "neg_unexpected_alloc",
        256,
        2048,
        |n| n,
        |&n| {
            let mut v: Vec<u32> = Vec::with_capacity(n);
            for i in 0..n {
                v.push(black_box(i as u32));
            }
            black_box(v.len());
        },
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "allocating closure must fail BytesExpectation::ExpectZero"
    );
    Ok(())
}

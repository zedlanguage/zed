//! Pinned hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`RetiredInstructions`
//! and `CountingAllocator`) and negative controls for post-link `MOp` verification,
//! verified bitvector/domain transfers, and Lemire x86-64 tiers:
//!
//! 1. Pure-Zed `zed/backend/mop_verify/` post-link pipeline (`live_objects() == 0`,
//!    zero setup/teardown inside measured closures):
//!    - AArch64 `.text` decode + `lower_exact` + `mop_check` (`128 -> 1024`, `O(n log n)`)
//!    - x86-64 `.text` decode + `lower_exact` + `ct_infer_hints` + `ct_check` (`64 -> 512` blocks, `O(n log n)`)
//!    - Canonical `MOp` binary certificate `cert_encode` + `cert_decode` (`128 -> 1024`, `O(n)`)
//! 2. Rust `zed-opt::bv_peephole` selection/eval (`1024 -> 8192`, `ExpectZero`) and
//!    Lemire `O(1)` tier/swizzle capability dispatch (`<= 1.5x`, `ExpectZero`).
//! 3. Rust `zed-domains` bitwise interval transfers & Euclidean congruence (`256 -> 2048`,
//!    `MustAllocate`).
//! 4. Explicit negative controls proving `WorkLimitExceeded`, `UnexpectedAllocation`, and
//!    `SublinearLimitExceeded` fail closed.

#![forbid(unsafe_code)]

#[path = "r10_mop_verify_scaling/jit_fixture.rs"]
mod jit_fixture;

use std::error::Error;

use jit_fixture::{MopVerifyJit, PrebuiltFixture, invoke_prebuilt};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, keep,
};
use zed_codegen::quant_simd::{LutQuantFormat, QuantKernelOp};
use zed_codegen::ssa_vec_backends::{active_x86_isa_tier, quant_isa_gate_ok};
use zed_domains::{Congruence, IntDomain, Interval};
use zed_num::Int;
use zed_opt::bv_peephole::{
    BvDivKind, BvOperands, BvPeepholeRule, select_div_const, select_mul_const, select_rem_const,
};
use zed_opt::simd_target_for_tier;
use zed_zir::intrinsics::{IntrinsicId, cpu_feat};
use zed_zir::intrinsics_tiers::{CpuTierSpec, TargetArch, required_feature_mask};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const O1_CAP: f64 = 1.5;
const OLOGN_CAP: f64 = 2.0;
const WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

fn check_linear_report(
    rep: &ScalingReport,
    bytes: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> BenchRes {
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    eprintln!(
        "[r10_mop_verify_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(bytes)?;
    assert!(
        rep.work_ratio <= max_work,
        "{}: work {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{}: bytes {br:.2}x > {max_bytes:.2}x",
            rep.name
        );
    }
    Ok(())
}

#[test]
fn b1_pure_zed_mop_verify_a64_x64_and_cert_scale_1x_to_8x() -> BenchRes {
    let mv = MopVerifyJit::build()?;

    let a64_build = mv.sym("b_a64_build")?;
    let a64_run = mv.sym("b_a64_run")?;
    let a64_s = PrebuiltFixture::build(&mv.jit, a64_build, 128)?;
    let a64_l = PrebuiltFixture::build(&mv.jit, a64_build, 1024)?;
    let rep_a64 = check_scaling(
        "mop_verify_a64_decode_lower_check_128_to_1024",
        128,
        5,
        |n| if n == 128 { &a64_s } else { &a64_l },
        |fx| invoke_prebuilt(&mv.jit, a64_run, fx, 12_700_127),
    )?;
    check_linear_report(&rep_a64, BytesExpectation::MustAllocate, WORK_CAP, WORK_CAP)?;
    a64_s.release_and_assert_zero_leaks()?;
    a64_l.release_and_assert_zero_leaks()?;

    let x64_build = mv.sym("b_x64_build")?;
    let x64_run = mv.sym("b_x64_run")?;
    let x64_s = PrebuiltFixture::build(&mv.jit, x64_build, 64)?;
    let x64_l = PrebuiltFixture::build(&mv.jit, x64_build, 512)?;
    let rep_x64 = check_scaling(
        "mop_verify_x64_decode_lower_ct_64_to_512_blocks",
        64,
        5,
        |n| if n == 64 { &x64_s } else { &x64_l },
        |fx| invoke_prebuilt(&mv.jit, x64_run, fx, 2_570_064),
    )?;
    check_linear_report(&rep_x64, BytesExpectation::MustAllocate, WORK_CAP, WORK_CAP)?;
    x64_s.release_and_assert_zero_leaks()?;
    x64_l.release_and_assert_zero_leaks()?;

    let cert_build = mv.sym("b_cert_build")?;
    let cert_run = mv.sym("b_cert_run")?;
    let cert_s = PrebuiltFixture::build(&mv.jit, cert_build, 128)?;
    let cert_l = PrebuiltFixture::build(&mv.jit, cert_build, 1024)?;
    let rep_cert = check_scaling(
        "mop_verify_cert_encode_decode_128_to_1024",
        128,
        5,
        |n| if n == 128 { &cert_s } else { &cert_l },
        |fx| invoke_prebuilt(&mv.jit, cert_run, fx, 1_000),
    )?;
    check_linear_report(
        &rep_cert,
        BytesExpectation::MustAllocate,
        WORK_CAP,
        WORK_CAP,
    )?;
    cert_s.release_and_assert_zero_leaks()?;
    cert_l.release_and_assert_zero_leaks()?;
    Ok(())
}

#[test]
fn b2a_rust_bv_peephole_zero_alloc_1x_to_8x() -> BenchRes {
    let mk = |n: i64| -> Vec<(i64, i64)> {
        (0..n)
            .map(|i| {
                (
                    i.wrapping_mul(17) - 512,
                    [3, 5, 9, 16, -1, 8][(i as usize) % 6],
                )
            })
            .collect()
    };
    let (consts_s, consts_l) = (mk(1024), mk(8192));
    let rep_peep = check_scaling(
        "rust_bv_peephole_select_eval_1024_to_8192",
        1024,
        7,
        |n| {
            if n == 1024 {
                consts_s.as_slice()
            } else {
                consts_l.as_slice()
            }
        },
        |items| {
            keep(items);
            let mut acc = 0_i64;
            for &(x, c) in *items {
                let ops = BvOperands {
                    x: black_box(x),
                    y: 42,
                    cond: (x & 1) != 0,
                };
                if let Some(r) = select_mul_const(c) {
                    acc = acc.wrapping_add(r.rhs_eval(ops).unwrap_or(0));
                }
                if let Some(r) = select_div_const(BvDivKind::Euclid, c, x >= 0) {
                    acc = acc.wrapping_add(r.rhs_eval(ops).unwrap_or(0));
                }
                if let Some(r) = select_rem_const(BvDivKind::Unsigned, c) {
                    acc = acc.wrapping_add(r.rhs_eval(ops).unwrap_or(0));
                }
                acc = acc.wrapping_add(BvPeepholeRule::CtSelectMask.rhs_eval(ops).unwrap_or(0));
                acc = acc.wrapping_add(BvPeepholeRule::AbsBranchless.rhs_eval(ops).unwrap_or(0));
            }
            black_box(acc)
        },
    )?;
    check_linear_report(&rep_peep, BytesExpectation::ExpectZero, WORK_CAP, 1.0)
}

#[test]
fn b2b_rust_lemire_tier_gates_o1_zero_alloc() -> BenchRes {
    let v4 = CpuTierSpec::from_name("v4", TargetArch::X86_64)?;
    let v4p = CpuTierSpec::from_name("v4+", TargetArch::X86_64)?;
    let lut = QuantKernelOp::QuantLutDot {
        format: LutQuantFormat::I4,
    };
    let rep_o1 = check_scaling(
        "rust_lemire_tier_and_swizzle_gate_o1",
        64,
        7,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..2048_u64 {
                let mask = black_box(if (i & 1) == 0 {
                    cpu_feat::X86_V4_PLUS
                } else {
                    cpu_feat::X86_V4
                });
                let tier = active_x86_isa_tier(mask);
                let ok = quant_isa_gate_ok(lut, mask);
                let req = required_feature_mask(TargetArch::X86_64, IntrinsicId::SimdSwizzleU8x16);
                let bits = simd_target_for_tier(if (i & 1) == 0 { &v4p } else { &v4 }).vector_bits;
                acc = acc.wrapping_add(
                    u64::from(tier.vector_width_bits()) ^ u64::from(ok) ^ req ^ u64::from(bits),
                );
            }
            black_box(acc.wrapping_add(n as u64))
        },
    )?;
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(rep_o1.metric, WorkMetric::RetiredInstructions);
    }
    eprintln!(
        "[r10_mop_verify_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={}->{} B",
        rep_o1.name,
        rep_o1.metric,
        rep_o1.work_ratio,
        rep_o1.work_small,
        rep_o1.work_large,
        rep_o1.bytes_small,
        rep_o1.bytes_large,
    );
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP })?;
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn b3_rust_domains_bitwise_and_congruence_1x_to_8x() -> BenchRes {
    let build = |n: usize| -> Vec<(Interval, Interval, IntDomain, IntDomain)> {
        (0..n as i64)
            .map(|i| {
                let a = Interval::from_i64(-16 + (i % 9), 12 + (i % 13));
                let b = Interval::from_i64(-8 + (i % 7), 15 + (i % 11));
                let x = IntDomain::reduce(
                    Interval::top(),
                    Congruence::new(Int::from(12), Int::from((i % 12) + 1)),
                    None,
                )
                .unwrap_or_else(IntDomain::top);
                let d = IntDomain::singleton(Int::from(if i % 2 == 0 { 3 } else { -4 }));
                (a, b, x, d)
            })
            .collect()
    };
    let (small, large) = (build(256), build(2048));
    let rep = check_scaling(
        "rust_domains_bitwise_and_euclid_cong_256_to_2048",
        256,
        5,
        |n| {
            if n == 256 {
                small.as_slice()
            } else {
                large.as_slice()
            }
        },
        |items| {
            keep(items);
            let mut acc = 0_usize;
            for (a, b, x, d) in *items {
                acc += usize::from(!a.bit_not().is_empty())
                    + usize::from(!a.shl(3).is_empty())
                    + usize::from(!b.shr(2).is_empty())
                    + usize::from(!a.bit_and(b).is_empty())
                    + usize::from(!a.bit_or(b).is_empty())
                    + usize::from(!a.bit_xor(b).is_empty())
                    + usize::from(x.div_euclid(d).is_some())
                    + usize::from(x.rem_euclid(d).is_some());
            }
            black_box(acc)
        },
    )?;
    check_linear_report(&rep, BytesExpectation::MustAllocate, WORK_CAP, WORK_CAP)
}

#[test]
fn b4_scaling_negative_controls_prove_every_check_can_fail() -> BenchRes {
    // 1. Quadratic workload must trigger `WorkLimitExceeded`.
    let quad = check_scaling(
        "neg_quadratic_work",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i) ^ black_box(j));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic control did not fail WorkLimitExceeded: {quad:?}"
    );

    // 2. Allocating inside an `ExpectZero` benchmark must trigger `UnexpectedAllocation`.
    let alloc = check_scaling(
        "neg_unexpected_alloc",
        64,
        5,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).map(black_box).collect();
            keep(&v);
            black_box(v.len())
        },
    )?;
    assert!(
        matches!(
            alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating control did not fail UnexpectedAllocation: {}->{} B",
        alloc.bytes_small,
        alloc.bytes_large
    );

    // 3. Linear workload must fail both `O(1)` (`1.5x`) and `O(log n)` (`2.0x`) sublinear caps.
    let lin = check_scaling(
        "neg_linear_under_sublinear_cap",
        256,
        5,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n as u64 {
                acc = acc.wrapping_add(black_box(i).wrapping_mul(3));
            }
            black_box(acc)
        },
    )?;
    for cap in [O1_CAP, OLOGN_CAP] {
        assert!(
            matches!(
                lin.assert_work(WorkExpectation::Sublinear { max_ratio: cap }),
                Err(BenchError::SublinearLimitExceeded { .. })
            ),
            "linear control did not fail Sublinear({cap}x): ratio={:.2}x",
            lin.work_ratio
        );
    }
    Ok(())
}

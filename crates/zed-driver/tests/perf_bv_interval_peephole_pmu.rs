//! 4-way differential parity, `< 1 MB` stripped standalone ELF audit, and
//! Core-0 hardware-PMU `1x -> 8x` scaling + speedup benchmark for `bv_peephole`
//! and `int_interval_prop` bitwise, shift, modulo, and non-negative `IntDomain`
//! strength reductions (varint/protobuf decoding, bit-packing, and byte codecs).

#![forbid(unsafe_code)]

use std::error::Error;
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, keep,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, OracleConfig, RunConfig, SyntaxMode, build_aot, compile_source,
    run_jit, verify_differential_with_mode,
};
use zed_opt::bv_peephole::{
    BvDivKind, BvOperands, bitand_zero_static, can_elide_nonneg_mask, combine_shift_amounts,
    is_low_bit_mask, nonneg_interval_bit_bounds, pow2_shift_nonneg, select_div_const,
    select_rem_const_refined,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const O1_CAP: f64 = 1.5;
const OLOGN_CAP: f64 = 2.0;
const WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const VARINT_BITPACK_SRC: &str = r#"
type U8 = int[0..=255];
type NonNeg = int[0..=1000000];

decode_step(b: U8, acc: NonNeg) -> int = {
    dead = bitAnd(b, 255);
    lo7 = bitAnd(dead, 127);
    hi_clear = bitAnd(lo7, 128) == 0;
    chained = bitAnd(bitAnd(acc, 255), 15);
    unxored = bitXor(bitXor(chained, 85), 85);
    q = acc div 16;
    r = acc mod 16;
    sh = shr(shr(acc, 3), 4);
    bonus = if hi_clear { 1 } else { 0 };
    lo7 + unxored + q + r + sh + bonus
};

main() -> int = {
    a = decode_step(127, 65535);
    b = decode_step(200, 1024);
    c = decode_step(0, 0);
    a + b + c
};
"#;

const NEGATIVE_EDGE_SRC: &str = r#"
type I64 = int[-9223372036854775808..=9223372036854775807];

edge_ops(x: I64, d: I64) -> int = {
    q = x div d else #divByZero -> -11;
    r = x mod d else #divByZero -> -13;
    s = shr(x, 1);
    n = bitXor(x, -1);
    bitXor(q + r, bitXor(s, n))
};

main() -> int = {
    a = edge_ops(-17, 16);
    b = edge_ops(-1, 8);
    c = edge_ops(42, 0);
    d = edge_ops(0, 16);
    a + b + c + d
};
"#;

fn check_linear_report(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64) -> TestRes {
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    eprintln!(
        "[perf_bv_interval_peephole_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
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
    Ok(())
}

#[test]
fn four_way_parity_varint_bitpack_and_negative_edges() -> TestRes {
    for (name, src) in [
        ("bv_varint_bitpack", VARINT_BITPACK_SRC),
        ("bv_negative_edges", NEGATIVE_EDGE_SRC),
    ] {
        let rep = verify_differential_with_mode(
            name,
            src,
            &OracleConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert_eq!(
            rep.kernel_canonical, rep.jit_pre_pe_canonical,
            "[{name}] kernel != Pre-PE JIT"
        );
        assert_eq!(
            rep.kernel_canonical, rep.jit_post_pe_canonical,
            "[{name}] kernel != Post-PE JIT"
        );
        let unit = compile_source(name, src, CompileConfig::default())?;
        assert!(!unit.has_errors());
        let jit = run_jit(&unit, &RunConfig::default(), None)?;
        assert_eq!(jit.live_objects, 0, "[{name}] JIT leaked objects");

        let out_dir = std::env::temp_dir().join(format!("zed_bv_{name}_{}", std::process::id()));
        std::fs::create_dir_all(&out_dir)?;
        let exe = out_dir.join(name);
        let aot = build_aot(&unit, &BuildConfig::new(&exe))?;
        let elf = std::fs::read(&aot.binary.path)?;
        let audit = check_standalone_elf(&elf, COMPILER_SYMBOL_DENYLIST, Some(1_000_000))?;
        assert!(audit.total_bytes < 1_000_000);
        assert_eq!(audit.debug_bytes, 0);
        let out = Command::new(&aot.binary.path).output()?;
        assert!(out.status.success(), "[{name}] AOT binary failed");
        assert_eq!(
            String::from_utf8(out.stdout)?.trim(),
            rep.kernel_canonical,
            "[{name}] AOT != kernel"
        );
        let _ = std::fs::remove_dir_all(&out_dir);
    }
    Ok(())
}

#[test]
fn pmu_varint_bitpack_peephole_scaling_and_speedup() -> TestRes {
    let build_inputs = |n: usize| -> Vec<i64> {
        (0..n as i64)
            .map(|i| ((i.wrapping_mul(1_103_515_245).wrapping_add(12_345)) & 0x000f_ffff).max(0))
            .collect()
    };
    let small = build_inputs(1024);
    let large = build_inputs(8192);

    // Pre-verify peephole rule selection outside measured closures.
    let div_rule = select_div_const(BvDivKind::SignedTrunc, 16, true).ok_or("div rule")?;
    let rem_rule =
        select_rem_const_refined(BvDivKind::SignedTrunc, 16, true, false).ok_or("rem")?;
    assert_eq!(pow2_shift_nonneg(16), Some(4));
    assert_eq!(is_low_bit_mask(0x7f), Some(7));
    assert_eq!(combine_shift_amounts(3, 4), Some(7));
    assert!(can_elide_nonneg_mask(0, 255, 0xff));
    assert_eq!(bitand_zero_static(0, 0x7f, 0x80), Some(true));
    assert_eq!(nonneg_interval_bit_bounds(0, 255), Some((0, 255)));

    let rep_opt = check_scaling(
        "bv_peephole_varint_bitpack_opt_1024_to_8192",
        1024,
        7,
        |n| if n == 1024 { &small[..] } else { &large[..] },
        |xs| {
            let mut acc = 0_i64;
            for &x in *xs {
                let x = black_box(x);
                let q = div_rule.rhs_eval(BvOperands::unary(x)).unwrap_or(0);
                let r = rem_rule.rhs_eval(BvOperands::unary(x)).unwrap_or(0);
                let sh = x >> 7;
                acc = acc.wrapping_add(q ^ r ^ sh);
            }
            black_box(acc)
        },
    )?;
    check_linear_report(&rep_opt, BytesExpectation::ExpectZero, WORK_CAP)?;

    let rep_unopt = check_scaling(
        "bv_peephole_varint_bitpack_baseline_1024_to_8192",
        1024,
        7,
        |n| if n == 1024 { &small[..] } else { &large[..] },
        |xs| {
            let mut acc = 0_i64;
            for &x in *xs {
                let x = black_box(x);
                let q = div_rule.lhs_eval(BvOperands::unary(x)).unwrap_or(0);
                let r = rem_rule.lhs_eval(BvOperands::unary(x)).unwrap_or(0);
                let sh = (x >> 3) >> 4;
                acc = acc.wrapping_add(q ^ r ^ sh);
            }
            black_box(acc)
        },
    )?;
    check_linear_report(&rep_unopt, BytesExpectation::ExpectZero, WORK_CAP)?;
    assert!(
        rep_opt.work_large <= rep_unopt.work_large,
        "strength-reduced work ({}) exceeded baseline ({})",
        rep_opt.work_large,
        rep_unopt.work_large
    );
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    // 1. Quadratic loop must fail closed with `WorkLimitExceeded`.
    let quad = check_scaling(
        "neg_quadratic_bv",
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

    // 2. Allocating inside `ExpectZero` must fail closed with `UnexpectedAllocation`.
    let alloc = check_scaling(
        "neg_unexpected_alloc_bv",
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
        "allocating control did not fail UnexpectedAllocation"
    );

    // 3. Linear LCG workload must fail both `O(1)` and `O(log n)` sublinear caps.
    let lin = check_scaling(
        "neg_sublinear_lcg_bv",
        256,
        5,
        |n| n,
        |&n| {
            let mut s = black_box(1_u64);
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            black_box(s)
        },
    )?;
    for cap in [O1_CAP, OLOGN_CAP] {
        assert!(
            matches!(
                lin.assert_work(WorkExpectation::Sublinear { max_ratio: cap }),
                Err(BenchError::SublinearLimitExceeded { .. })
            ),
            "linear LCG control did not fail Sublinear({cap}x): ratio={:.2}x",
            lin.work_ratio
        );
    }
    Ok(())
}

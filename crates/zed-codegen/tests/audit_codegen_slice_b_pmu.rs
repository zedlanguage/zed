//! Hardware-PMU `1x -> 8x` scaling verification for `crates/zed-codegen` Slice B
//! hot paths (Quant-SIMD `O(1)` `ExpectZero` + `O(n)` `Fixed(16,16)`, SIMD canonical
//! binary-tree reduction `O(n)`, `@approx` Strassen 2x2 batch bilinear kernel `O(n)`,
//! ZIR SLP + TRMC validation JIT lowering `O(n log n)`, plus quadratic + unexpected-
//! allocation fail-closed negative controls).
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 taskset -c 0 cargo test --profile bench-test -p zed-codegen --test audit_codegen_slice_b_pmu --all-features -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_codegen::approx_math::eval_strassen_2x2_f64_ref;
use zed_codegen::quant_simd::{
    FixedBinOp, FixedFormat, FixedOverflowMode, eval_fixed_i32_ref, round_shift_ties_to_even_i64,
};
use zed_codegen::simd::eval_canonical_tree_reduce_ref_f64;
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_num::CanonF64;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirModule, ZirType, plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const RUNS: usize = 5;
const O1_MAX_RATIO: f64 = 1.5;

fn assert_linear_report(label: &str, rep: &ScalingReport) -> BenchRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    if !rep.work_ratio.is_finite() || rep.work_ratio <= 0.0 || rep.work_ratio >= HARD_LIMIT_RATIO {
        return Err(format!(
            "{label}: work_ratio {:.2}x exceeds hard cap {HARD_LIMIT_RATIO:.2}x",
            rep.work_ratio
        )
        .into());
    }
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[bench] note: {label} work_ratio {:.2}x > preferred {PREFERRED_RATIO:.2}x (within hard cap)",
            rep.work_ratio
        );
    }
    if let Some(br) = rep.bytes_ratio
        && (!br.is_finite() || br >= HARD_LIMIT_RATIO)
    {
        return Err(format!(
            "{label}: bytes_ratio {br:.2}x exceeds hard cap {HARD_LIMIT_RATIO:.2}x"
        )
        .into());
    }
    Ok(())
}

/// Builds a ZIR function with `n` independent `(f64 + f64) * f64` pairs
/// exercising SLP pack discovery/scheduling + TRMC zero-hole fast-path + JIT lowering.
fn build_slp_module(n_pairs: usize) -> Result<(ZirModule, AtomTable), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let f64_f = EdgeFact::typed(ZirType::F64);
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        interner.intern("slp_bench"),
        &[ParamSpec::new(f64_f.clone()), ParamSpec::new(f64_f.clone())],
        true,
        sp,
    )?;
    let mut acc = ps[0];
    for i in 0..n_pairs {
        let (_, c0) = b.emit_const(
            rid,
            ConstVal::F64(CanonF64::new(i as f64 + 1.0)),
            f64_f.clone(),
            sp,
        )?;
        let (_, c1) = b.emit_const(
            rid,
            ConstVal::F64(CanonF64::new(i as f64 + 2.0)),
            f64_f.clone(),
            sp,
        )?;
        let (_, a0) = b.emit_prim(rid, PrimOp::Add, &[ps[0], c0], f64_f.clone(), sp)?;
        let (_, a1) = b.emit_prim(rid, PrimOp::Add, &[ps[1], c1], f64_f.clone(), sp)?;
        let (_, m0) = b.emit_prim(rid, PrimOp::Mul, &[a0, a1], f64_f.clone(), sp)?;
        let (_, next) = b.emit_prim(rid, PrimOp::Add, &[acc, m0], f64_f.clone(), sp)?;
        acc = next;
    }
    b.set_region_results(rid, &[acc])?;
    b.set_entry(fid);
    Ok((b.finish(), atoms))
}

#[test]
fn pmu_o1_round_shift_ties_to_even_expect_zero() -> BenchRes {
    // O(1) constant-time arithmetic primitive: work independent of input magnitude `n` -> `8n`.
    let rep = check_scaling(
        "o1_round_shift_ties_to_even_i64",
        1024,
        RUNS,
        |n| (n as i64).wrapping_mul(0x1_0001),
        |&val| {
            let mut acc = val;
            for _ in 0..256 {
                acc = round_shift_ties_to_even_i64(black_box(acc), 16).wrapping_add(val);
            }
            black_box(acc)
        },
    )?;
    rep.assert_work(WorkExpectation::Sublinear {
        max_ratio: O1_MAX_RATIO,
    })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    eprintln!(
        "[bench] o1_round_shift_ties_to_even_i64: {:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    Ok(())
}

#[test]
fn pmu_quant_simd_fixed_i32_linear_4096_to_32768() -> BenchRes {
    let fmt = FixedFormat::new(16, 16)?;
    let rep = check_scaling(
        "quant_simd_fixed_i32_4096_to_32768",
        4096,
        RUNS,
        |n| {
            let a: Vec<i32> = (0..n)
                .map(|i| ((i as i32).wrapping_mul(37)) ^ 0x55AA)
                .collect();
            let b: Vec<i32> = (0..n)
                .map(|i| ((i as i32).wrapping_mul(19)) - 1024)
                .collect();
            let out = vec![0i32; n];
            (a, b, std::cell::RefCell::new(out))
        },
        |(a, b, out)| {
            let mut guard = out.borrow_mut();
            let ok = eval_fixed_i32_ref(
                fmt,
                FixedBinOp::Mul,
                FixedOverflowMode::Saturating,
                a,
                b,
                &mut guard,
            )
            .is_ok();
            black_box((ok, guard.first().copied()))
        },
    )?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("quant_simd_fixed_i32_4096_to_32768", &rep)
}

#[test]
fn pmu_simd_canonical_tree_reduce_f64_linear_4096_to_32768() -> BenchRes {
    let rep = check_scaling(
        "simd_canonical_tree_reduce_f64_4096_to_32768",
        4096,
        RUNS,
        |n| {
            (0..n)
                .map(|i| ((i as f64) * 0.25) - 100.0)
                .collect::<Vec<f64>>()
        },
        |xs| black_box(eval_canonical_tree_reduce_ref_f64(black_box(xs))),
    )?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("simd_canonical_tree_reduce_f64_4096_to_32768", &rep)
}

#[test]
fn pmu_approx_math_strassen_2x2_f64_linear_512_to_4096() -> BenchRes {
    let rep = check_scaling(
        "approx_math_strassen_2x2_f64_512_to_4096",
        512,
        RUNS,
        |n| {
            let a: Vec<[f64; 4]> = (0..n)
                .map(|i| {
                    let v = (i as f64) * 0.125 + 1.0;
                    [v, v + 0.5, v - 0.25, v + 1.0]
                })
                .collect();
            let b: Vec<[f64; 4]> = (0..n)
                .map(|i| {
                    let v = (i as f64) * 0.0625 - 0.5;
                    [v, v + 0.25, v - 0.75, v + 0.5]
                })
                .collect();
            (a, b)
        },
        |(a, b)| {
            let mut acc = 0.0f64;
            for (&x, &y) in a.iter().zip(b.iter()) {
                let c = eval_strassen_2x2_f64_ref(x, y);
                acc += c[0] + c[3];
            }
            black_box(acc)
        },
    )?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("approx_math_strassen_2x2_f64_512_to_4096", &rep)
}

#[test]
fn pmu_slp_and_trmc_jit_compile_linear_16_to_128() -> BenchRes {
    let (zir_s, atoms_s) = build_slp_module(16)?;
    let rc_s = plan_module_rc(&zir_s)?;
    let (zir_l, atoms_l) = build_slp_module(128)?;
    let rc_l = plan_module_rc(&zir_l)?;
    let rep = check_scaling(
        "slp_trmc_jit_compile_16_to_128",
        16,
        RUNS,
        |n| {
            if n == 16 {
                (&zir_s, &rc_s, atoms_s)
            } else {
                (&zir_l, &rc_l, atoms_l)
            }
        },
        |(zir, rc, atoms)| {
            let jit = JitModule::compile(
                zir,
                rc,
                JitConfig {
                    opt_level: OptLevel::Speed,
                    enable_proof_opts: true,
                    atoms: *atoms,
                },
            );
            black_box(jit.is_ok())
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("slp_trmc_jit_compile_16_to_128", &rep)
}

#[test]
fn pmu_negative_controls_fail_closed() -> BenchRes {
    // Negative control 1: deliberate O(n^2) loop must fail with WorkLimitExceeded.
    let quad_res = check_scaling(
        "neg_ctrl_quadratic_fails_linear",
        64,
        RUNS,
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
    assert!(
        matches!(quad_res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected quadratic negative control to fail with WorkLimitExceeded, got {quad_res:?}"
    );

    // Negative control 2: unexpected heap allocation must fail BytesExpectation::ExpectZero.
    let alloc_rep = check_scaling(
        "neg_ctrl_alloc_fails_expect_zero",
        64,
        RUNS,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v)
        },
    )?;
    let alloc_check = alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_check, Err(BenchError::UnexpectedAllocation { .. })),
        "expected allocation negative control to fail with UnexpectedAllocation, got {alloc_check:?}"
    );
    Ok(())
}

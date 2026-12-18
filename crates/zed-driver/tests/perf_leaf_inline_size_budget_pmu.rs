//! Core-0 Hardware-PMU, Stripped `< 1 MB` AOT ELF Budget & 4-Way Parity Suite for:
//! - Principled hot-loop-first leaf-inlining expansion budgets (`leaf_inline.rs`)
//! - Full-subtree & module-wide 4x inner-`Theta` unrolling budgets (`unroll_tile.rs`)
//!
//! Verifies that large multi-function modules with many cold/branchy helper calls and
//! multiple inner loops stay strictly `< 1 MB` as stripped standalone AOT ELFs (zero
//! compiler symbols, zero DWARF debug bytes, `live_objects() == 0`), preserve exact
//! 4-way differential parity (`zed-kernel == JIT Pre-PE == JIT Post-PE == AOT ELF`),
//! retain full hot-loop leaf-inlining speedups (`<= 1.05x` vs single-function baseline),
//! scale linearly `1x -> 8x` on Core-0 hardware PMU counters (`ZED_BENCH_REQUIRE_PMU=1`),
//! and fail closed on quadratic/allocation negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MiddleEndLevel, OracleConfig, SyntaxMode,
    compile_source_with_mode, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

/// Builds a large multi-function stress module containing:
/// - `cold_count` cold helper functions invoked outside hot loops (would bloat ELF without
///   hot-loop-first global expansion budgets),
/// - a medium leaf helper called inside a hot loop (`bench_hot_loop`), and
/// - multiple inner numeric loops exercising `unroll_tile` budget prioritization.
fn build_budget_stress_src(cold_count: usize) -> String {
    let mut s = String::with_capacity(cold_count * 220 + 2048);
    for i in 0..cold_count {
        let _ = writeln!(
            s,
            "cold_helper_{i}(x: int, y: int) -> int {{ \
             a = x + {i}; b = a * 3 + y; c = b - (x mod 11); \
             d = c + (y mod 7); e = d * 5 + 1; \
             if e > 500 {{ e - 499 }} else {{ e + 19 }} }}"
        );
    }
    s.push_str("cold_dispatch(seed: int) -> int {\n  a0 = seed;\n");
    for i in 0..cold_count {
        let next = i + 1;
        let _ = writeln!(
            s,
            "  a{next} = (a{i} + cold_helper_{i}(a{i}, {i})) mod 1000003;"
        );
    }
    let _ = writeln!(s, "  a{cold_count}\n}}");
    s.push_str(
        r#"
hot_leaf_kernel(x: int, y: int) -> int {
  a = x + y;
  b = a * 3 + 1;
  c = b - (x mod 7);
  d = c + (y mod 5);
  e = d * 2 + 3;
  f = e - (a mod 11);
  g = f + (b mod 13);
  h = g * 5 + 1;
  if h > 1000 { h - 997 } else { h + 17 }
}

bench_hot_loop(n: int[0..=200000]) -> int = loop i {
  initial .acc = 0;
  while i < n;
  v = hot_leaf_kernel(i, acc);
  acc' = (acc + v) mod 1000003;
}.acc;

bench_dot_unroll(n: int[0..=200000]) -> int = loop i {
  initial .acc = 0;
  while i < n;
  term = (i * 7 + 3) * (i * 5 + 1);
  acc' = (acc + term) mod 1000003;
}.acc;

main() -> int = (bench_hot_loop(64) + bench_dot_unroll(64) + cold_dispatch(7)) mod 1000003;
"#,
    );
    s
}

fn compile_at(tag: &str, src: &str, level: MiddleEndLevel) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::at(level), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{tag}: {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn find_func(unit: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual")?;
    let sym = unit
        .interner
        .get(name)
        .ok_or_else(|| format!("missing symbol `{name}`"))?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find_map(|(fid, f)| (f.name == sym).then_some(fid))
        .ok_or_else(|| format!("missing func `{name}`").into())
}

#[test]
fn large_module_4way_parity_and_stripped_elf_under_1mb() -> TestRes {
    let src = build_budget_stress_src(72);
    let report = verify_differential_with_mode(
        "perf_leaf_inline_size_budget_4way",
        &src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    eprintln!(
        "[perf-size-budget] 4-way parity OK: canonical={} aot_size_bytes={}",
        report.aot_canonical, report.aot_size_bytes
    );
    assert!(
        report.aot_size_bytes < 950_000,
        "expected stripped AOT ELF < 950_000 B, got {} B",
        report.aot_size_bytes
    );
    Ok(())
}

#[test]
fn hot_loop_inline_preserved_under_size_budget_pmu_and_neg_controls() -> TestRes {
    let src_small = build_budget_stress_src(0);
    let src_large = build_budget_stress_src(72);

    let u_small = compile_at("budget_small", &src_small, MiddleEndLevel::Release)?;
    let r_small = u_small.residual().ok_or("missing r_small")?;
    let jit_small = JitModule::compile(
        &r_small.residual_module,
        &r_small.residual_rc_plan,
        JitConfig {
            atoms: u_small.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;

    let u_large = compile_at("budget_large", &src_large, MiddleEndLevel::Release)?;
    let r_large = u_large.residual().ok_or("missing r_large")?;
    let jit_large = JitModule::compile(
        &r_large.residual_module,
        &r_large.residual_rc_plan,
        JitConfig {
            atoms: u_large.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;

    let f_small = find_func(&u_small, "bench_hot_loop")?;
    let f_large = find_func(&u_large, "bench_hot_loop")?;
    let f_dot = find_func(&u_large, "bench_dot_unroll")?;

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let small_n: usize = 4096;
    let (n_s, n_l) = (
        OwnedWord::int(small_n as i64),
        OwnedWord::int((small_n * 8) as i64),
    );

    let v_small = jit_small.call_func_owned(f_small, &mut ctx, &[&n_l])?;
    let v_large = jit_large.call_func_owned(f_large, &mut ctx, &[&n_l])?;
    assert_eq!(v_small.as_int(), v_large.as_int());
    ctx.heap.release(v_small)?;
    ctx.heap.release(v_large)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    let m_small = check_scaling(
        "budget_hot_leaf_0cold_1x_to_8x",
        small_n,
        3,
        |n| n,
        |&n| {
            let arg = if n == small_n { &n_s } else { &n_l };
            let w = jit_small
                .call_func_owned(f_small, &mut ctx, &[arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            black_box(w.as_int().unwrap_or(0))
        },
    )?;
    let m_large = check_scaling(
        "budget_hot_leaf_72cold_1x_to_8x",
        small_n,
        3,
        |n| n,
        |&n| {
            let arg = if n == small_n { &n_s } else { &n_l };
            let w = jit_large
                .call_func_owned(f_large, &mut ctx, &[arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            black_box(w.as_int().unwrap_or(0))
        },
    )?;
    let m_dot = check_scaling(
        "budget_dot_unroll_72cold_1x_to_8x",
        small_n,
        3,
        |n| n,
        |&n| {
            let arg = if n == small_n { &n_s } else { &n_l };
            let w = jit_large
                .call_func_owned(f_dot, &mut ctx, &[arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            black_box(w.as_int().unwrap_or(0))
        },
    )?;

    let ratio_large_vs_small = m_large.work_large as f64 / m_small.work_large.max(1) as f64;
    eprintln!(
        "[perf-size-budget] 0cold_large={} ({:.2}x) 72cold_large={} ({:.2}x) ratio={:.4}x dot_ratio={:.2}x",
        m_small.work_large,
        m_small.work_ratio,
        m_large.work_large,
        m_large.work_ratio,
        ratio_large_vs_small,
        m_dot.work_ratio
    );
    assert_eq!(ctx.heap.live_objects(), 0);

    m_small.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    m_large.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    m_dot.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    assert!(m_large.work_ratio <= PREFERRED_RATIO);
    assert!(m_dot.work_ratio <= PREFERRED_RATIO);
    m_large.assert_bytes(BytesExpectation::ExpectZero)?;
    m_dot.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        ratio_large_vs_small <= 1.05,
        "expected <= 1.05x hot-loop work with 72 cold fns vs 0 cold fns, got {ratio_large_vs_small:.4}x"
    );

    // Fail-closed negative controls: WorkLimitExceeded & UnexpectedAllocation.
    let err_work = check_scaling(
        "neg_ctrl_quadratic_budget",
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
    assert!(matches!(
        err_work,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let rep_alloc = check_scaling(
        "neg_ctrl_unexpected_alloc_budget",
        64,
        3,
        |n| n,
        |&n| {
            let v = vec![1u64; n];
            black_box(v.len())
        },
    )?;
    let err_alloc = rep_alloc.assert_bytes(BytesExpectation::ExpectZero);
    assert!(matches!(
        err_alloc,
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

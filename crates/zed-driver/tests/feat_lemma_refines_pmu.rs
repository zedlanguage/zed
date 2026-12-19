//! End-to-end 4-way `< 1 MB` stripped ELF parity, zero-runtime-overhead `S0`-erasure
//! verification, and Core-0 hardware-PMU `1x -> 8x` scaling + 3 negative controls for
//! inline `lemma(p)` assertions and relational `@refines(spec_fn, by: eps)` specs.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, build_aot,
    compile_source_with_mode, run_jit, verify_differential_with_mode,
};
use zed_rt::{OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LEMMA_ERASED_4WAY_SRC: &str = r#"
local sum_checked(n: int[0..=200]) -> int {
  lemma(n >= 0);
  lemma(n <= 200);
  lemma(n + 0 == n);
  loop i {
    initial acc = 0;
    while i < n;
    lemma(i >= 0);
    lemma((i + 1) * (i + 1) == i * i + 2 * i + 1);
    acc' = acc + i;
    acc'
  }
}
main() -> int = sum_checked(100);
"#;

const REFINES_APPROX_4WAY_SRC: &str = r#"
spec_poly(x: f64[-1.0..=1.0]) -> f64 = x * x + 1.0;

@approx(absErr: 1e-3)
@refines(spec_poly, by: 1e-2)
fast_poly(x: f64[-1.0..=1.0]) -> f64 = x * x + 1.0005;

main() -> int {
  n = 10;
  lemma(n >= 0);
  v = fast_poly(0.5);
  if v > 1.25 && v < 1.26 { 1 } else { 0 }
}
"#;

const BASELINE_HOT_LOOP_SRC: &str = r#"
bench_hot(n: int) -> int = loop i {
  initial acc = 0;
  while i < n;
  acc' = acc + i * 3 + 1;
  acc'
};
main() -> int = bench_hot(16);
"#;

const LEMMA_HOT_LOOP_SRC: &str = r#"
bench_hot(n: int) -> int = loop i {
  initial acc = 0;
  while i < n;
  lemma(i >= 0);
  lemma(acc >= 0);
  lemma((i + 1) * (i + 1) == i * i + 2 * i + 1);
  lemma((i + 2) * (i + 3) == i * i + 5 * i + 6);
  acc' = acc + i * 3 + 1;
  acc'
};
main() -> int = bench_hot(16);
"#;

const REFINES_KERNEL_PMU_SRC: &str = r#"
spec_step(x: f64[-1.0..=1.0]) -> f64 = x * x + 1.0;

@approx(absErr: 1e-3)
@refines(spec_step, by: 1e-2)
fast_step(x: f64[-1.0..=1.0]) -> f64 = x * x + 1.0002;

bench_refines_linear(n: int) -> int {
  lemma(n >= 0);
  s = loop i {
    initial acc = 0.0;
    while i < n;
    lemma(i >= 0);
    acc' = acc + fast_step(0.5);
    acc'
  };
  if s > 0.0 { n } else { 0 }
}

bench_lemma_const(n: int) -> int {
  lemma(n + 0 == n);
  lemma((n + 1) - 1 == n);
  n * 2 + 1
}

main() -> int = bench_refines_linear(16) + bench_lemma_const(4);
"#;

fn run_cfg(use_residual: bool, opt_level: OptLevel, enable_proof_opts: bool) -> RunConfig {
    RunConfig {
        use_residual,
        opt_level,
        enable_proof_opts,
        ..RunConfig::default()
    }
}

fn compile_jit_fn(
    name: &str,
    src: &str,
    fn_name: &str,
) -> Result<(JitModule, zed_zir::FuncId, usize), Box<dyn Error>> {
    let unit = compile_source_with_mode(name, src, CompileConfig::default(), DotAssign)?;
    let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
    let fid = res
        .residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| unit.interner.resolve(f.name) == Some(fn_name))
        .map(|(id, _)| id)
        .ok_or("missing target function")?;
    let zir_nodes = res.residual_module.nodes.len();
    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
    Ok((jit, fid, zir_nodes))
}

#[test]
fn lemma_and_refines_4way_differential_and_stripped_elf_under_1mb() -> TestRes {
    for (name, src, expected) in [
        ("lemma_erased_4way", LEMMA_ERASED_4WAY_SRC, "int:4950"),
        ("refines_approx_4way", REFINES_APPROX_4WAY_SRC, "int:1"),
    ] {
        let unit = compile_source_with_mode(name, src, CompileConfig::default(), DotAssign)?;
        for cfg in [
            run_cfg(false, OptLevel::Fast, false),
            run_cfg(true, OptLevel::Fast, true),
            run_cfg(false, OptLevel::Speed, true),
            run_cfg(true, OptLevel::Speed, true),
        ] {
            let out = run_jit(&unit, &cfg, None)?;
            assert_eq!(out.canonical, expected, "{name} cfg={cfg:?}");
            assert_eq!(out.live_objects, 0, "{name} leak cfg={cfg:?}");
        }

        let diff = verify_differential_with_mode(name, src, &OracleConfig::default(), DotAssign)?;
        assert_eq!(
            [
                diff.kernel_canonical.as_str(),
                diff.jit_pre_pe_canonical.as_str(),
                diff.jit_post_pe_canonical.as_str(),
                diff.aot_canonical.as_str(),
            ],
            [expected; 4]
        );
        assert!(diff.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

        let elf_p = std::env::temp_dir().join(format!("zed_{name}_{}.bin", std::process::id()));
        let _ = fs::remove_file(&elf_p);
        let mut bcfg = BuildConfig::new(elf_p.clone());
        bcfg.strip = true;
        let _ = build_aot(&unit, &bcfg)?;
        let bytes = fs::read(&elf_p)?;
        let _ = fs::remove_file(&elf_p);
        let audit = check_standalone_elf(
            &bytes,
            COMPILER_SYMBOL_DENYLIST,
            Some(MAX_STANDALONE_AOT_BYTES),
        )?;
        assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
        assert!(extract_elf_rpaths(&bytes)?.is_empty());
        eprintln!(
            "[lemma_refines_4way] {name} canonical={} stripped_elf={} B debug_bytes={} live_objects=0",
            diff.aot_canonical, audit.total_bytes, audit.debug_bytes
        );
    }
    Ok(())
}

#[test]
fn lemma_and_refines_compile_time_rejections() -> TestRes {
    let bad_cases = [
        (
            "refuted_lemma",
            "f(x: int[0..=10]) -> int { lemma(x < 0); x }\nmain() -> int = f(5);",
            "E_LEMMA_REFUTED",
        ),
        (
            "refuted_lemma_le",
            "f(x: int[1..=10]) -> int { lemma(x <= 0); x }\nmain() -> int = f(5);",
            "E_LEMMA_REFUTED",
        ),
        (
            "refuted_lemma_gt",
            "f(x: int[0..=5]) -> int { lemma(x > 10); x }\nmain() -> int = f(3);",
            "E_LEMMA_REFUTED",
        ),
        (
            "impure_lemma",
            "main() -> int { lemma(println(\"hi\") == println(\"hi\")); 1 }",
            "E_LEMMA_IMPURE",
        ),
        (
            "refines_violated",
            concat!(
                "spec(x: f64) -> f64 = x + 1.0;\n@refines(spec, by: 1e-4)\n",
                "fast(x: f64) -> f64 = x + 2.0;\n",
                "main() -> int = if fast(0.5) > 0.0 { 1 } else { 0 };"
            ),
            "E_REFINES_BOUND_VIOLATED",
        ),
        (
            "refines_cryptosafe",
            concat!(
                "spec(x: f64) -> f64 = x;\n@cryptosafe\n@refines(spec, by: 1e-3)\n",
                "fast(x: f64) -> f64 = x;\n",
                "main() -> int = if fast(0.5) > 0.0 { 1 } else { 0 };"
            ),
            "E_REFINES_IN_CRYPTOSAFE",
        ),
    ];
    for (name, src, expected_code) in bad_cases {
        let unit = compile_source_with_mode(name, src, CompileConfig::default(), DotAssign)?;
        assert!(
            unit.diagnostics.has_errors(),
            "expected compile-time error for {name}"
        );
        let codes: Vec<&str> = unit
            .diagnostics
            .as_slice()
            .iter()
            .map(|d| d.code.as_str())
            .collect();
        assert!(
            codes.contains(&expected_code),
            "expected {expected_code} for {name}, got {codes:?}"
        );
    }
    Ok(())
}

#[test]
fn lemma_s0_erasure_zero_zir_ops_and_zero_pmu_overhead_in_release() -> TestRes {
    let (base_jit, base_fid, base_nodes) =
        compile_jit_fn("base_loop", BASELINE_HOT_LOOP_SRC, "bench_hot")?;
    let (lemma_jit, lemma_fid, lemma_nodes) =
        compile_jit_fn("lemma_loop", LEMMA_HOT_LOOP_SRC, "bench_hot")?;
    assert_eq!(
        lemma_nodes, base_nodes,
        "S0-erased lemma(p) must emit 0 extra ZIR nodes in release (base={base_nodes}, lemma={lemma_nodes})"
    );

    let mut ctx = RtContext::default();
    let base_rep = check_scaling(
        "baseline_hot_loop",
        1024,
        8192,
        |n| n,
        |&n| {
            let arg = OwnedWord::int(i64::try_from(n).unwrap_or(1024));
            if let Ok(out) = base_jit.call_func_owned(base_fid, &mut ctx, &[&arg]) {
                let _ = (
                    black_box(out.as_ref(&ctx.heap).is_ok()),
                    ctx.heap.release(out),
                );
            }
            let _ = ctx.heap.release(arg);
        },
    )?;
    let lemma_rep = check_scaling(
        "lemma_erased_hot_loop",
        1024,
        8192,
        |n| n,
        |&n| {
            let arg = OwnedWord::int(i64::try_from(n).unwrap_or(1024));
            if let Ok(out) = lemma_jit.call_func_owned(lemma_fid, &mut ctx, &[&arg]) {
                let _ = (
                    black_box(out.as_ref(&ctx.heap).is_ok()),
                    ctx.heap.release(out),
                );
            }
            let _ = ctx.heap.release(arg);
        },
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    base_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    lemma_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    let overhead = lemma_rep.work_large as f64 / (base_rep.work_large.max(1) as f64);
    eprintln!(
        "[lemma_zero_overhead] zir_nodes={}=={} metric={:?} base_large={} lemma_large={} ratio={:.4}x",
        base_nodes,
        lemma_nodes,
        lemma_rep.metric,
        base_rep.work_large,
        lemma_rep.work_large,
        overhead
    );
    assert!(
        overhead <= 1.05,
        "S0-erased lemma(p) incurred non-zero release overhead: {overhead:.4}x"
    );
    Ok(())
}

#[test]
fn lemma_refines_core0_pmu_1x_to_8x_scaling_and_three_negative_controls() -> TestRes {
    let (jit, lin_fid, _) = compile_jit_fn(
        "refines_pmu",
        REFINES_KERNEL_PMU_SRC,
        "bench_refines_linear",
    )?;
    let (const_jit, const_fid, _) = compile_jit_fn(
        "lemma_const_pmu",
        REFINES_KERNEL_PMU_SRC,
        "bench_lemma_const",
    )?;

    let mut ctx = RtContext::default();
    let lin_rep = check_scaling(
        "bench_refines_linear",
        512,
        4096,
        |n| n,
        |&n| {
            let arg = OwnedWord::int(i64::try_from(n).unwrap_or(512));
            if let Ok(out) = jit.call_func_owned(lin_fid, &mut ctx, &[&arg]) {
                let _ = (
                    black_box(out.as_ref(&ctx.heap).is_ok()),
                    ctx.heap.release(out),
                );
            }
            let _ = ctx.heap.release(arg);
        },
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    lin_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    lin_rep.assert_work(WorkExpectation::Linear { min_ratio: 2.0 })?;
    assert!(
        lin_rep.work_ratio <= PREFERRED_RATIO,
        "{} {:.2}x",
        lin_rep.name,
        lin_rep.work_ratio
    );
    eprintln!(
        "[pmu_linear] {} {:?} {:.2}x ({}->{}) b={:?}",
        lin_rep.name,
        lin_rep.metric,
        lin_rep.work_ratio,
        lin_rep.work_small,
        lin_rep.work_large,
        lin_rep.bytes_ratio
    );

    let const_rep = check_scaling(
        "bench_lemma_const",
        512,
        4096,
        |n| n,
        |&n| {
            let arg = OwnedWord::int(i64::try_from(n).unwrap_or(512));
            if let Ok(out) = const_jit.call_func_owned(const_fid, &mut ctx, &[&arg]) {
                let _ = (
                    black_box(out.as_ref(&ctx.heap).is_ok()),
                    ctx.heap.release(out),
                );
            }
            let _ = ctx.heap.release(arg);
        },
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    const_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    const_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    eprintln!(
        "[pmu_const] {} {:?} {:.2}x ({}->{}) b={:?}",
        const_rep.name,
        const_rep.metric,
        const_rep.work_ratio,
        const_rep.work_small,
        const_rep.work_large,
        const_rep.bytes_ratio
    );

    // Negative control 1: O(n^2) quadratic blowup must fail closed.
    let neg_quad = check_scaling(
        "neg_ctrl_quad",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    // Negative control 2: O(n) linear work tested against O(1) Constant must fail closed.
    assert!(matches!(
        lin_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));

    // Negative control 3: Unexpected heap allocation tested against ExpectZero must fail closed.
    let neg_alloc = check_scaling(
        "neg_ctrl_alloc",
        64,
        512,
        |n| n,
        |&n| {
            black_box((0..n as u64).collect::<Vec<u64>>().len());
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    let ho_unit = compile_source_with_mode(
        "ho_closure_param_call",
        concat!(
            "@idempotent\nleft(a: int, b: int) -> int = a;\n",
            "@idempotent\nright(a: int, b: int) -> int = b;\n",
            "@law\nground_any_atom() -> bool = (#e else #_ -> true);\n",
            "inc(a: int) -> int = a + 1;\n",
            "main() -> int {\n",
            "  g = inc;\n",
            "  g(40) + left(1, 2) + right(1, 2)\n",
            "}\n",
        ),
        CompileConfig::default(),
        DotAssign,
    )?;
    assert!(
        !ho_unit.has_errors(),
        "parsed={:?} typed={:?}",
        ho_unit.staged.parsed.errors,
        ho_unit.staged.typed.diags
    );
    Ok(())
}

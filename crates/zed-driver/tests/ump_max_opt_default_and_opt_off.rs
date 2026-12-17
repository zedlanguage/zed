//! End-to-end UMP-8 verification suite:
//! 1. All public compiler/runtime configs default to maximum optimization
//!    (`MiddleEndLevel::Release` + `OptLevel::Speed` + `enable_proof_opts: true`).
//! 2. Real Zed producer-consumer pipelines & loop accumulators achieve 4-way
//!    differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`),
//!    zero compiler symbols, `live_objects() == 0`, and `0 B` intermediate heap under default
//!    max-opt (`BytesExpectation::ExpectZero`), while explicit opt-off (`MiddleEndLevel::Off` +
//!    `OptLevel::Fast` + `enable_proof_opts: false`) cleanly disables allocation elision
//!    (`OptStats::default()` + `BytesExpectation::MustAllocate`) with identical semantics.
//! 3. Core-0 hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed
//!    negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AotConfig, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, OptStats,
    check_standalone_elf,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, PackageConfig, RunConfig, build_aot, compile_source_with_mode, run_jit,
    verify_differential_with_mode,
};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_ump8_{label}_{}_{id}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Real Zed multi-stage producer-consumer pipeline + non-escaping loop accumulator.
/// Under default max-opt (`Release` + `Speed` + `enable_proof_opts: true`), the
/// non-escaping producer array and loop-local empty/1D flat-push buffers elide
/// intermediate heap allocations completely (`0 B` heap). Under explicit opt-off
/// (`MiddleEndLevel::Off` + `OptLevel::Fast` + `enable_proof_opts: false`),
/// allocation elision is disabled (`MustAllocate`) while returning the exact same sum.
const PIPELINE_SOURCE: &str = r#"
produce_seq(n: int) -> [int] = loop i {
  initial .xs: [int] = [];
  while i < n;
  xs' = xs.push(i * 2 + 1);
}.xs;

consume_sum(xs: [int]) -> int = loop i {
  initial .acc = 0;
  while i < xs.len;
  v = xs[i] else #outOfBounds -> 0;
  acc' = acc + v;
}.acc;

pipeline_loop(n: int) -> int {
  ys = produce_seq(n);
  s = consume_sum(ys);
  m = { #a -> 1, #b -> 2, #c -> 3 };
  s + m[#a] + m[#b] + m[#c]
}

main() -> int = pipeline_loop(16);
"#;

/// Expected value of `pipeline_loop(n)`:
/// `sum_{i=0..n-1} (2*i + 1) = n * n`, plus `1 + 2 + 3 = 6`.
fn expected_pipeline(n: i64) -> i64 {
    n * n + 6
}

fn compile_entry_jit(
    label: &str,
    src: &str,
    entry_name: &str,
    compile_cfg: CompileConfig,
    jit_cfg: JitConfig,
) -> Result<(CompiledUnit, JitModule, FuncId), Box<dyn Error>> {
    let unit = compile_source_with_mode(label, src, compile_cfg, DotAssign)?;
    if unit.has_errors() {
        return Err(unit
            .render_diagnostics(zed_driver::DiagFormat::Plain)
            .into());
    }
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let fid = res
        .residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| unit.interner.resolve(f.name) == Some(entry_name))
        .map(|(id, _)| id)
        .ok_or("missing entry function")?;
    let cfg = JitConfig {
        atoms: unit.atoms,
        ..jit_cfg
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, cfg)?;
    Ok((unit, jit, fid))
}

#[test]
fn all_configs_default_to_maximum_optimization() {
    let jit = JitConfig::default();
    assert_eq!(jit.opt_level, OptLevel::Speed);
    assert!(jit.enable_proof_opts);

    let run = RunConfig::default();
    assert_eq!(run.opt_level, OptLevel::Speed);
    assert!(run.enable_proof_opts);

    let comp = CompileConfig::default();
    assert_eq!(comp.middle_end, MiddleEndLevel::Release);

    let pkg = PackageConfig::default();
    assert_eq!(pkg.middle_end, MiddleEndLevel::Release);

    let aot = AotConfig::default();
    assert_eq!(aot.opt_level, OptLevel::Speed);
    assert!(aot.enable_proof_opts);

    let build = BuildConfig::new("ump8_default_out");
    assert_eq!(build.opt_level, OptLevel::Speed);
    assert!(build.enable_proof_opts);

    let oracle = OracleConfig::default();
    assert_eq!(oracle.opt_level, OptLevel::Speed);
    assert!(oracle.enable_proof_opts);
    assert_eq!(oracle.middle_end, MiddleEndLevel::Release);
    assert!(oracle.strip_aot);

    // Exercise pipeline error paths (missing file + replay_jit on empty program with bad unit).
    if let Ok(err_unit) =
        zed_driver::compile_source("bad_parse", "main( = ;", CompileConfig::default())
    {
        assert!(run_jit(&err_unit, &RunConfig::default(), None).is_err());
        assert!(
            zed_driver::replay_jit(
                &err_unit,
                zed_rt::ReplayLog::default(),
                &RunConfig::default()
            )
            .is_err()
        );
    }
    if let Ok(bad_main) = zed_driver::compile_source(
        "bad_main_arity",
        "main(x: int) -> int = x;",
        CompileConfig::default(),
    ) {
        assert!(run_jit(&bad_main, &RunConfig::default(), None).is_err());
    }
}

#[test]
fn max_opt_default_4way_parity_stripped_elf_under_1mb_and_opt_off_equivalence() -> TestRes {
    let expected_val = expected_pipeline(16);
    let expected = format!("int:{expected_val}");

    // 1. Full 4-way differential parity under default OracleConfig (Max-Opt).
    let rep = verify_differential_with_mode(
        "ump8_pipeline_4way",
        PIPELINE_SOURCE,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, expected);
    assert_eq!(rep.jit_pre_pe_canonical, expected);
    assert_eq!(rep.jit_post_pe_canonical, expected);
    assert_eq!(rep.aot_canonical, expected);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    // 2. Standalone stripped AOT ELF audit (< 1 MB, 0 debug bytes, 0 compiler symbols, 0 rpaths).
    let unit_max = compile_source_with_mode(
        "ump8_pipeline_max",
        PIPELINE_SOURCE,
        CompileConfig::default(),
        DotAssign,
    )?;
    assert!(
        unit_max
            .middle_end
            .as_ref()
            .is_some_and(|m| m.level == MiddleEndLevel::Release && m.applied),
        "default CompileConfig must run Release middle end"
    );
    let guard = TempDirGuard::new("elf")?;
    let elf_path = guard.0.join("ump8_pipeline_bin");
    let mut bcfg = BuildConfig::new(elf_path.clone());
    bcfg.strip = true;
    let _ = build_aot(&unit_max, &bcfg)?;
    let bytes = fs::read(&elf_path)?;
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0);
    assert!(extract_elf_rpaths(&bytes)?.is_empty());

    // 3. Default max-opt JIT vs explicit opt-off JIT: identical semantics, zero leaks,
    //    and proof/UMP elision disabled strictly under explicit opt-off.
    let jit_max = run_jit(&unit_max, &RunConfig::default(), None)?;
    assert_eq!(jit_max.canonical, expected);
    assert_eq!(jit_max.live_objects, 0);
    assert_ne!(
        jit_max.opt_stats,
        OptStats::default(),
        "default max-opt must activate proof/UMP optimizations"
    );

    let unit_off = compile_source_with_mode(
        "ump8_pipeline_off",
        PIPELINE_SOURCE,
        CompileConfig::at(MiddleEndLevel::Off),
        DotAssign,
    )?;
    assert!(
        unit_off
            .middle_end
            .as_ref()
            .is_none_or(|m| m.level == MiddleEndLevel::Off && !m.applied),
        "MiddleEndLevel::Off must skip middle-end optimization"
    );
    let off_cfg = RunConfig {
        opt_level: OptLevel::Fast,
        enable_proof_opts: false,
        ..RunConfig::default()
    };
    let jit_off = run_jit(&unit_off, &off_cfg, None)?;
    assert_eq!(jit_off.canonical, expected);
    assert_eq!(jit_off.live_objects, 0);
    assert_eq!(
        jit_off.opt_stats,
        OptStats::default(),
        "explicit opt-off must disable proof/UMP elision counters"
    );

    eprintln!(
        "[ump8] canonical={} stripped_elf={} B max_unboxed={} off_unboxed={} live_objects=0",
        rep.aot_canonical,
        audit.total_bytes,
        jit_max.opt_stats.unboxed_scalars,
        jit_off.opt_stats.unboxed_scalars,
    );
    Ok(())
}

#[test]
fn ump_max_opt_default_zero_alloc_vs_opt_off_alloc_pmu_scaling_and_negative_controls() -> TestRes {
    // Default (Max-Opt): CompileConfig::default() + JitConfig::default()
    let (_u_max, jit_max, fid_max) = compile_entry_jit(
        "ump8_pmu_max.zed",
        PIPELINE_SOURCE,
        "pipeline_loop",
        CompileConfig::default(),
        JitConfig::default(),
    )?;
    // Explicit Opt-Off: MiddleEndLevel::Off + OptLevel::Fast + enable_proof_opts: false
    let (_u_off, jit_off, fid_off) = compile_entry_jit(
        "ump8_pmu_off.zed",
        PIPELINE_SOURCE,
        "pipeline_loop",
        CompileConfig::at(MiddleEndLevel::Off),
        JitConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
            ..JitConfig::default()
        },
    )?;

    // Warm up and verify exact semantic equivalence before PMU measurement.
    for (label, jit, fid) in [
        ("max_opt", &jit_max, fid_max),
        ("opt_off", &jit_off, fid_off),
    ] {
        let mut ctx = RtContext::new(256);
        let arg = OwnedWord::int(32);
        let out = jit.call_func_owned(fid, &mut ctx, &[&arg])?;
        assert_eq!(
            out.as_int(),
            Some(expected_pipeline(32)),
            "{label} mismatch"
        );
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), 0, "{label} leaked objects");
    }

    // 1. Default max-opt: 0 B intermediate heap + linear 1x -> 8x Core-0 PMU scaling.
    let rep_max = check_scaling(
        "ump8_default_max_opt_zero_alloc",
        2048,
        3,
        |n| n as i64,
        |&n| {
            let mut ctx = RtContext::new(256);
            let arg = OwnedWord::int(black_box(n));
            let w = jit_max
                .call_func_owned(fid_max, &mut ctx, &[&arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let v = w.as_int().unwrap_or(0);
            let _ = ctx.heap.release(w);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(v)
        },
    )?;
    rep_max.assert_bytes(BytesExpectation::ExpectZero)?;
    rep_max.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;

    // 2. Explicit opt-off: intermediate allocations MUST occur + linear 1x -> 8x PMU scaling.
    let rep_off = check_scaling(
        "ump8_explicit_opt_off_must_alloc",
        512,
        3,
        |n| n as i64,
        |&n| {
            let mut ctx = RtContext::new(256);
            let arg = OwnedWord::int(black_box(n));
            let w = jit_off
                .call_func_owned(fid_off, &mut ctx, &[&arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let v = w.as_int().unwrap_or(0);
            let _ = ctx.heap.release(w);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(v)
        },
    )?;
    rep_off.assert_bytes(BytesExpectation::MustAllocate)?;
    rep_off.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;

    // 3. Fail-closed negative controls proving every assertion can fail.
    let alloc_rep = check_scaling(
        "ump8_neg_expect_zero_catches_alloc",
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

    let zero_rep = check_scaling(
        "ump8_neg_must_allocate_catches_zero",
        64,
        3,
        |n| n as u64,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                acc = acc.wrapping_add(black_box(i));
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        zero_rep.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));

    let quad_res = check_scaling(
        "ump8_neg_linear_catches_quadratic",
        64,
        3,
        |n| n as u64,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        quad_res,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    Ok(())
}

//! DOCS/TODO §6.1 Pure-Zed Backend Optimization Suite:
//! - `zed/backend/abi/regalloc.zed` + `regalloc_split.zed` + `regalloc_opt.zed` (loop-depth spill
//!   weighting, depth-prioritized call-boundary splitting, SSA move coalescing, const/addr remat)
//! - `zed/backend/x64_full/` `MachBuffer` short-branch relaxation (`mach_relax.zed`,
//!   `branch_relax.zed`, `decode.zed` `rel8` decoding, wired into `lower.zed` / `pipeline.zed`)
//! - `zed/backend/link/` Identical Code Folding / `MergeFunctions` (`icf.zed`, `dispatch.zed`)
//!
//! Enforces 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT
//! ELF < 1 MB`, `debug_bytes == 0`, `0` compiler symbols, `ZED_RT_ASSERT_UNIQUE=1`,
//! `live_objects() == 0`) and Core-0 Hardware-PMU `1x -> 8x` scaling (`<= 9.0x` preferred /
//! `< 10.5x` hard) + all 3 fail-closed negative controls.

#![forbid(unsafe_code)]

mod perf_backend_s61_support;

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use perf_backend_s61_support::{
    ABI_PARITY_DRIVER, ABI_PMU_DRIVER, LINK_PARITY_DRIVER, LINK_PMU_DRIVER, X64_LOWER_DRIVER,
    X64_PARITY_DRIVER, X64_PMU_DRIVER,
};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, build_aot, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_s61_backend_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn backend_pkg_dir(sub: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../zed/backend")
        .join(sub)
}

fn link_pkg_source(pkg_sub: &str, tag: &str, driver_src: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    let src_dir = backend_pkg_dir(pkg_sub);
    for entry in fs::read_dir(&src_dir)? {
        let p = entry?.path();
        if p.is_file()
            && let Some(name) = p.file_name()
        {
            fs::copy(&p, tmp.path().join(name))?;
        }
    }
    let entry_path = tmp.path().join("_s61_driver.zed");
    fs::write(&entry_path, driver_src)?;
    let cfg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry_path, &cfg)?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

fn compile_staged_jit(
    pkg_sub: &str,
    tag: &str,
    driver_src: &str,
    fn_name: &str,
) -> Result<(JitModule, zed_intern::SymId), Box<dyn Error>> {
    let linked = link_pkg_source(pkg_sub, tag, driver_src)?;
    let unit = compile_source_with_mode(tag, &linked, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] compile diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing fn `{fn_name}`"))?;
    Ok((jit, sym))
}

fn verify_four_way(pkg_sub: &str, tag: &str, driver_src: &str, expected: i64) -> TestRes {
    let linked = link_pkg_source(pkg_sub, tag, driver_src)?;
    let rep = verify_differential_with_mode(tag, &linked, &OracleConfig::default(), DotAssign)
        .map_err(|e| format!("[{tag}] verify_differential_with_mode: {e}"))?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, format!("int:{expected}"));
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert_eq!(out.as_ref(&ctx.heap)?.as_word().as_int(), Some(expected));
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] JIT heap leak");

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_bin =
        std::env::temp_dir().join(format!("zed_s61_aot_{tag}_{}_{seq}", std::process::id()));
    let built = build_aot(&unit, &BuildConfig::new(&out_bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "[{tag}] stripped ELF has debug bytes");
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success(), "[{tag}] AOT exited with {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), rep.kernel_canonical);
    let _ = fs::remove_file(&built.binary.path);
    Ok(())
}

fn assert_linear(rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[s61-pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    if rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{} work ratio {:.2}x > preferred {:.1}x",
            rep.name, rep.work_ratio, PREFERRED_RATIO
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > PREFERRED_RATIO
    {
        return Err(format!(
            "{} bytes ratio {:.2}x > preferred {:.1}x",
            rep.name, br, PREFERRED_RATIO
        )
        .into());
    }
    Ok(())
}

fn run_jit_scaling(
    _ctx: &RefCell<RtContext>,
    pkg_sub: &str,
    tag: &str,
    driver_src: &str,
    fn_name: &str,
    bench_name: &str,
    small_n: usize,
) -> TestRes {
    let (jit, sym) = compile_staged_jit(pkg_sub, tag, driver_src, fn_name)?;
    let rep = check_scaling_fresh(
        bench_name,
        small_n,
        3,
        |n| {
            (
                RtContext::new(DEFAULT_STACK_LIMIT),
                OwnedWord::int(n as i64),
            )
        },
        |(mut c, arg)| {
            let out_res = jit.call_by_name_owned(sym, &mut c, &[&arg]);
            assert!(out_res.is_ok(), "staged jit call failed: {out_res:?}");
            let out = out_res.unwrap_or_else(|_| OwnedWord::int(0));
            let v = out.as_ref(&c.heap).ok().and_then(|r| r.as_word().as_int());
            let _ = c.heap.release(out);
            assert_eq!(c.heap.live_objects(), 0);
            black_box(v.unwrap_or(-1))
        },
    )?;
    assert_linear(&rep)
}

fn run_negative_controls() -> TestRes {
    let neg_quad = check_scaling(
        "s61_neg_quadratic_work",
        64,
        2,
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
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {neg_quad:?}"
    );

    let neg_alloc = check_scaling(
        "s61_neg_unexpected_alloc",
        64,
        2,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_zero = check_scaling(
        "s61_neg_unexpected_zero_bytes",
        256,
        2,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                acc = acc.wrapping_add(i.wrapping_mul(3));
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        neg_zero.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}

#[test]
fn perf_backend_four_way_parity_and_reductions() -> TestRes {
    verify_four_way("abi", "regalloc_opt", ABI_PARITY_DRIVER, 1)?;
    verify_four_way("x64_full", "mach_relax", X64_PARITY_DRIVER, 1)?;
    verify_four_way("link", "icf_merge", LINK_PARITY_DRIVER, 1)?;
    let (jit, sym) = compile_staged_jit("x64_full", "lower_relax", X64_LOWER_DRIVER, "main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(sym, &mut ctx, &[])?;
    assert_eq!(out.as_ref(&ctx.heap)?.as_word().as_int(), Some(1));
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "lower_relax JIT heap leak");
    Ok(())
}

#[test]
fn perf_backend_core0_pmu_scaling_and_negative_controls() -> TestRes {
    let ctx = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    run_jit_scaling(
        &ctx,
        "abi",
        "pmu_regalloc",
        ABI_PMU_DRIVER,
        "bench_regalloc_opt",
        "s61_regalloc_opt_1x_to_8x",
        128,
    )?;
    run_jit_scaling(
        &ctx,
        "x64_full",
        "pmu_relax",
        X64_PMU_DRIVER,
        "bench_mach_relax",
        "s61_mach_relax_1x_to_8x",
        64,
    )?;
    run_jit_scaling(
        &ctx,
        "link",
        "pmu_icf",
        LINK_PMU_DRIVER,
        "bench_icf_merge",
        "s61_icf_merge_1x_to_8x",
        32,
    )?;
    run_negative_controls()
}

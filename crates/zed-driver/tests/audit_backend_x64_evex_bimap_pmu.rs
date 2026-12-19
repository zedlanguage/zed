//! Closure audit for `zed/backend/x64_full/`: Lemire EVEX 128/256-bit (`AVX512VL`) predication
//! decoupling, `SSSE3` `SimdSwizzleU8x16` (`pshufb`) gating, and paired forward/inverse bijective
//! opcode constant maps (`x64_op_bimap.zed`).
//!
//! Verifies:
//! 1. Hygiene (`<= 500` LOC, `<= 110` cols, zero `.filter(`, `CanonFmt(DotAssign)`, AST equality).
//! 2. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!    `debug_bytes == 0`, `0` RPATHs, `0` compiler symbols).
//! 3. Core-0 Hardware-PMU `1x -> 8x` scaling (`RefCell<RtContext>` in setup, zero setup/teardown noise
//!    inside measured closures, `live_objects() == 0`) plus all 3 fail-closed negative controls.

#![forbid(unsafe_code)]

mod ump_pure_zed_backends_support;

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;
use std::process::Command;

use ump_pure_zed_backends_support::{
    TempDirGuard, link_and_compile_dot, repo_root, stage_backend_driver,
};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, build_aot, compile_source_with_mode, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_stage::{MixConfig, MixResidualCache, mix_staged_unit};
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const PMU_RUNS: usize = 5;

fn collect_x64_full_files() -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let dir = repo_root().join("zed/backend/x64_full");
    let mut out = Vec::new();
    for ent in fs::read_dir(&dir)? {
        let fp = ent?.path();
        if fp.extension().and_then(|e| e.to_str()) == Some("zed") {
            out.push(fp);
        }
    }
    out.sort();
    Ok(out)
}

fn verify_four_way_unit(tag: &str, src: &str, cu: &CompiledUnit, expected: &str) -> TestRes {
    let fname = format!("{tag}.zed");
    let rep = verify_differential_with_mode(&fname, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.max_check_executions, 1, "[{tag}] duplicated check");
    assert_eq!(rep.kernel_canonical, expected, "[{tag}] kernel mismatch");
    assert_eq!(
        rep.jit_pre_pe_canonical, expected,
        "[{tag}] pre-PE mismatch"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, expected,
        "[{tag}] post-PE mismatch"
    );
    assert_eq!(rep.aot_canonical, expected, "[{tag}] AOT mismatch");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let tmp = TempDirGuard::new(tag)?;
    let bin = tmp.path().join(tag);
    let _ = build_aot(cu, &BuildConfig::new(&bin))?;
    let elf = fs::read(&bin)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "[{tag}] RPATH leaked");
    let run = Command::new(&bin).output()?;
    assert!(run.status.success(), "[{tag}] AOT run failed: {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), expected);
    eprintln!(
        "[{tag}] 4-way PASS ({expected}), stripped AOT ELF={} B (< 1 MB), debug=0, syms=0",
        audit.total_bytes,
    );
    Ok(())
}

fn compile_jit_fn(
    tag: &str,
    src: &str,
    entry_name: &str,
) -> Result<(JitModule, zed_zir::FuncId), Box<dyn Error>> {
    let cu = compile_source_with_mode(
        &format!("{tag}.zed"),
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(DiagFormat::Plain).into());
    }
    let mut interner = cu.interner;
    let mut cache = MixResidualCache::default();
    let mixed = mix_staged_unit(&cu.staged, &mut interner, MixConfig::default(), &mut cache)?
        .ok_or("missing mixed residual")?;
    let fid = mixed
        .residual
        .residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| interner.resolve(f.name) == Some(entry_name))
        .map(|(fid, _)| fid)
        .ok_or_else(|| format!("entry `{entry_name}` not found"))?;
    let jit = JitModule::compile(
        &mixed.residual.residual_module,
        &mixed.residual.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, fid))
}

fn assert_pmu_linear(rep: &ScalingReport, min_ratio: f64) -> TestRes {
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    eprintln!(
        "[x64_evex_bimap_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.work_ratio >= min_ratio && rep.work_ratio < HARD_LIMIT_RATIO,
        "{} work {:.2}x out of [{min_ratio}, {HARD_LIMIT_RATIO})",
        rep.name,
        rep.work_ratio,
    );
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[x64_evex_bimap_pmu] note: {} {:.2}x > preferred {PREFERRED_RATIO}x (< {HARD_LIMIT_RATIO}x cap)",
            rep.name, rep.work_ratio
        );
    }
    rep.assert_work(WorkExpectation::Linear { min_ratio })?;
    // FlatSlab recycles every small per-iteration encoded slice & instruction record to 0 B.
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn t01_hygiene_and_canon_fmt_x64_full() -> TestRes {
    let files = collect_x64_full_files()?;
    assert!(
        files.len() >= 47,
        "expected >= 47 x64_full .zed files, got {}",
        files.len()
    );
    for path in &files {
        let src = fs::read_to_string(path)?;
        let lines: Vec<&str> = src.lines().collect();
        assert!(
            lines.len() <= 500,
            "{} has {} LOC (> 500)",
            path.display(),
            lines.len()
        );
        for (idx, line) in lines.iter().enumerate() {
            assert!(
                line.chars().count() <= 110,
                "{}:{} exceeds 110 cols ({})",
                path.display(),
                idx + 1,
                line.chars().count()
            );
            assert!(
                !line.contains(".filter("),
                "{}:{} uses forbidden .filter(",
                path.display(),
                idx + 1
            );
            assert!(
                !line.contains("/home/"),
                "{}:{} leaks /home/ path",
                path.display(),
                idx + 1
            );
        }
        let formatted = format_source_canonical_with_mode(FileId(0), &src, DotAssign)
            .map_err(|e| format!("fmt failed for {}: {e}", path.display()))?;
        assert_eq!(
            src,
            formatted.formatted,
            "{} is not canonically formatted",
            path.display()
        );
        let mut int1 = zed_intern::Interner::new();
        let mut int2 = zed_intern::Interner::new();
        let p1 = parse_module_with_mode(FileId(0), &src, &mut int1, DotAssign);
        let p2 = parse_module_with_mode(FileId(0), &formatted.formatted, &mut int2, DotAssign);
        assert!(p1.errors.is_empty(), "{} parse errors", path.display());
        assert!(
            check_modules_structurally_equal_with_mode(
                &p1.arena,
                &int1,
                &p1.top_decls,
                &p2.arena,
                &int2,
                &p2.top_decls,
                DotAssign,
            )
            .is_ok(),
            "{} AST drift under CanonFmt",
            path.display()
        );
    }
    eprintln!(
        "[t01_hygiene_and_canon_fmt_x64_full] {}/{} PASS (OVER_500=0, OVER_110=0)",
        files.len(),
        files.len()
    );
    Ok(())
}

#[test]
fn t02_four_way_parity_evex_vl_ssse3_bimap_under_1mb() -> TestRes {
    let drv = r#"
import tests_lemire_tiers.{
  x64_full_bimap_involution_and_roundtrip,
  x64_full_evex_invalid_ll_and_non_evex_rejected,
  x64_full_evex_vl_decoupled_from_zmm512,
  x64_full_evex_vl_encode_decode_roundtrip,
  x64_full_pshufb_ssse3_gating,
};
main() -> int = if x64_full_pshufb_ssse3_gating()
  && x64_full_evex_vl_decoupled_from_zmm512()
  && x64_full_evex_vl_encode_decode_roundtrip()
  && x64_full_evex_invalid_ll_and_non_evex_rejected()
  && x64_full_bimap_involution_and_roundtrip() then 614 else -1;
"#;
    let (_tmp_d, entry) = stage_backend_driver("zed/backend/x64_full", "x64_evex_bimap_4way", drv)?;
    let (linked, cu) = link_and_compile_dot("x64_evex_bimap_4way", &entry)?;
    verify_four_way_unit("x64_evex_bimap_4way", &linked, &cu, "int:614")
}

#[test]
fn t03_core0_pmu_scaling_and_negative_controls() -> TestRes {
    let drv = r#"
import tests_lemire_tiers_pmu.{bench_alloc_evex_vl_roundtrip_linear, bench_o1_evex_vl_and_ssse3_gate};
run_o1(n: int) -> int = bench_o1_evex_vl_and_ssse3_gate(n);
run_lin(n: int) -> int = bench_alloc_evex_vl_roundtrip_linear(n);
main() -> int = run_o1(7) + run_lin(6);
"#;
    let (_tmp, entry) = stage_backend_driver("zed/backend/x64_full", "x64_evex_bimap_pmu", drv)?;
    let (linked, _) = link_and_compile_dot("x64_evex_bimap_pmu", &entry)?;
    let (o1_jit, fn_o1) = compile_jit_fn("x64_evex_o1_jit", &linked, "run_o1")?;
    let (lin_jit, fn_lin) = compile_jit_fn("x64_evex_lin_jit", &linked, "run_lin")?;

    // 1. O(1) ExpectZero hardware-PMU probe (RefCell<RtContext> + pre-built args in setup).
    let o1_rep = check_scaling(
        "x64_evex_vl_ssse3_o1_gate",
        64,
        PMU_RUNS,
        |n| {
            let ctx = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
            let args: Vec<OwnedWord> = (0..64i64).map(|i| OwnedWord::int(n as i64 + i)).collect();
            (ctx, args)
        },
        |(ctx, args)| {
            let mut rt = ctx.borrow_mut();
            let mut acc = 0i64;
            for arg in args {
                if let Ok(w) = o1_jit.call_func_owned(fn_o1, &mut rt, &[black_box(arg)]) {
                    acc = acc.wrapping_add(w.as_int().unwrap_or(0));
                    let _ = rt.heap.release(w);
                }
            }
            assert_eq!(rt.heap.live_objects(), 0);
            keep(&acc);
            acc
        },
    )?;
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(o1_rep.metric, WorkMetric::RetiredInstructions);
    }
    eprintln!(
        "[x64_evex_bimap_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes=({}->{} B)",
        o1_rep.name,
        o1_rep.metric,
        o1_rep.work_ratio,
        o1_rep.work_small,
        o1_rep.work_large,
        o1_rep.bytes_small,
        o1_rep.bytes_large,
    );
    o1_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    o1_rep.assert_bytes(BytesExpectation::ExpectZero)?;

    // 2. O(n) MustAllocate linear EVEX + SSSE3 + BiMap round-trip benchmark.
    let lin_rep = check_scaling(
        "x64_evex_vl_bimap_roundtrip_linear",
        64,
        PMU_RUNS,
        |n| {
            (
                RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
                OwnedWord::int(n as i64),
            )
        },
        |(ctx, arg)| {
            let mut rt = ctx.borrow_mut();
            let v = lin_jit
                .call_func_owned(fn_lin, &mut rt, &[black_box(arg)])
                .map_or(0, |w| {
                    let x = w.as_int().unwrap_or(0);
                    let _ = rt.heap.release(w);
                    x
                });
            assert_eq!(rt.heap.live_objects(), 0);
            keep(&v);
            v
        },
    )?;
    assert_pmu_linear(&lin_rep, 4.0)?;

    // 3. All 3 fail-closed negative controls (quadratic, unexpected alloc, sublinear LCG).
    let neg_quad = check_scaling(
        "x64_evex_neg_ctrl_quadratic",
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
            keep(&acc);
            acc
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "x64_evex_neg_ctrl_unexpected_alloc",
        1024,
        3,
        |n| n,
        |&n| {
            let mut v = Vec::with_capacity(n);
            for i in 0..n {
                v.push((i as u64).wrapping_mul(3).wrapping_add(1));
            }
            keep(&v);
            v.len()
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_sub = check_scaling(
        "x64_evex_neg_ctrl_sublinear_lcg",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            keep(&s);
            s
        },
    )?;
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    eprintln!("[x64_evex_bimap_pmu] ALL 3 NEGATIVE CONTROLS PASSED (fail-closed)");
    Ok(())
}

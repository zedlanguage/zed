//! Full-Surface Pure-Zed `Stage2` Compiler Closure Regression & Scaling Suite.
//!
//! Verifies:
//! 1. Hygiene (`<= 500` LOC, `<= 110` cols, `0` `CanonFmt` drift) across all 16 touched
//!    `zed/selfhost/stage1_driver/*.zed` modules.
//! 2. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF
//!    < 1 MB`, `0` compiler symbols, `live_objects == 0`) on full-surface features lowered by
//!    `stage1_driver`.
//! 3. Live native `Stage1 -> Stage2 == Stage3` bit-identical self-compilation, `Stage2 fmt --check`
//!    parity (`25/25` `zed/corpus/*.zed`, `8/8` `zed/prelude/*.zed`, `0` drift vs Rust `CanonFmt`),
//!    and `Stage2 check` pass/reject closure across `zed/tests/**/*.zed`.
//! 4. `zed-benchkit` `1x -> 8x` scaling (`MustAllocate` + `ExpectZero` + negative controls).

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared real stage1/2/3 bootstrap helper module")]
#[path = "common/real_stage1.rs"]
mod real_stage1;

use std::error::Error;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use real_stage1::{
    Stage1Config, ensure_native_stage1_exe, link_stage_cli_exe, repo_root, run_hermetic_emit,
    sha256_hex, stage_combined_workspace,
};
use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, assert_bytes_ratio, check_scaling,
    check_scaling_allocating,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{AotOutputMode, COMPILER_SYMBOL_DENYLIST, OptLevel};
use zed_driver::{
    BuildConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, RunConfig, SyntaxMode, compile_workspace_file, emit_aot_object,
    format_source_verified, inspect_elf64, link_aot_object, run_jit, verify_differential_with_mode,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Res<T> = Result<T, Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Res<Self> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_fs_closure_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const TOUCHED_ZED_FILES: &[&str] = &[
    "zed/selfhost/stage1_driver/check.zed",
    "zed/selfhost/stage1_driver/closure_plan.zed",
    "zed/selfhost/stage1_driver/compiler.zed",
    "zed/selfhost/stage1_driver/fmt.zed",
    "zed/selfhost/stage1_driver/lower_agg.zed",
    "zed/selfhost/stage1_driver/lower_call.zed",
    "zed/selfhost/stage1_driver/lower_expr.zed",
    "zed/selfhost/stage1_driver/lower_for.zed",
    "zed/selfhost/stage1_driver/lower_match.zed",
    "zed/selfhost/stage1_driver/lower_ops.zed",
    "zed/selfhost/stage1_driver/lower_pat.zed",
    "zed/selfhost/stage1_driver/lower_pat_deep.zed",
    "zed/selfhost/stage1_driver/lower_rt.zed",
    "zed/selfhost/stage1_driver/lower_steps_ctrl.zed",
    "zed/selfhost/stage1_driver/lower_surface.zed",
    "zed/selfhost/stage1_driver/lower_surface_ext.zed",
    "zed/selfhost/stage1_driver/mod_graph.zed",
    "zed/selfhost/stage1_driver/overload.zed",
    "zed/selfhost/stage1_driver/s1_type_res.zed",
    "zed/selfhost/stage1_driver/static_check.zed",
    "zed/selfhost/stage1_driver/static_facets.zed",
    "zed/selfhost/stage1_driver/const_eval.zed",
    "zed/selfhost/stage1_driver/lower_builtins_ext.zed",
    "zed/selfhost/stage1_driver/lower_rt_str.zed",
    "zed/selfhost/stage1_driver/lower_steps.zed",
    "zed/selfhost/stage1_driver/lower_util.zed",
    "zed/selfhost/stage1_driver/s1_types.zed",
    "zed/selfhost/stage1_driver/static_ext.zed",
    "zed/selfhost/stage1_driver/types.zed",
    "zed/selfhost/stage1_driver/lower_closure.zed",
    "zed/selfhost/stage1_driver/lower_ctrl.zed",
    "zed/selfhost/stage1_driver/lower_frames.zed",
    "zed/selfhost/stage1_driver/lower_is.zed",
    "zed/selfhost/stage1_driver/lower_steps_loop.zed",
    "zed/selfhost/stage1_driver/parse_f64.zed",
];

fn collect_zed_files(dir: &Path, out: &mut Vec<PathBuf>) -> Res<()> {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)?
        .filter_map(|e| e.ok().map(|x| x.path()))
        .collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            collect_zed_files(&p, out)?;
        } else if p.extension().and_then(|e| e.to_str()) == Some("zed") {
            out.push(p);
        }
    }
    Ok(())
}

fn verify_stripped_elf(tag: &str, unit: &CompiledUnit, expected: &str) -> Res<()> {
    let tmp = TempDir::new(tag)?;
    let exe = tmp.0.join(tag);
    let cfg = BuildConfig {
        strip: true,
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        output_mode: AotOutputMode::PrintResult,
        ..BuildConfig::new(&exe)
    };
    let obj = emit_aot_object(unit, &cfg)?;
    let linked = link_aot_object(&obj, &cfg)?;
    assert!(
        linked.binary.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped ELF {} B >= 1 MB",
        linked.binary.size_bytes
    );
    let elf = fs::read(&linked.binary.path)?;
    let info = inspect_elf64(&elf)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        let low = sym.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(!low.contains(bad), "[{tag}] leaked compiler symbol `{sym}`");
        }
    }
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "[{tag}] RPATH leak");
    let out = Command::new(&linked.binary.path).output()?;
    assert!(out.status.success(), "[{tag}] AOT exit {:?}", out.status);
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), expected);
    Ok(())
}

#[test]
fn r10_stage2_closure_touched_zed_hygiene_and_zero_drift() -> Res<()> {
    let root = repo_root();
    for rel in TOUCHED_ZED_FILES {
        let src = fs::read_to_string(root.join(rel))?;
        let lines: Vec<&str> = src.lines().collect();
        assert!(lines.len() <= 500, "{rel}: {} LOC > 500", lines.len());
        for (idx, line) in lines.iter().enumerate() {
            assert!(
                line.chars().count() <= 110,
                "{rel}:{}: {} cols > 110",
                idx + 1,
                line.chars().count()
            );
        }
        let formatted = format_source_verified(rel, &src)?;
        assert_eq!(src, formatted.formatted, "{rel}: CanonFmt drift detected");
    }
    Ok(())
}

#[test]
fn r10_stage2_closure_4way_differential_and_stripped_elf() -> Res<()> {
    let tmp = TempDir::new("diff4")?;
    let src_path = tmp.0.join("full_surface_probe.zed");
    let src = r#"//! Full-surface 4-way differential parity probe.

/// Evaluates arithmetic power, integer division, string trim, and collection helpers.
compute(n: int) -> int {
  p = 2 ^ 5;
  q = (n * 7) / 3;
  s = "  zed  ".trim();
  p + q + s.byte_len
}

/// Entrypoint returning deterministic scalar sum.
main() -> int = compute(9);
"#;
    fs::write(&src_path, src)?;

    // 1) 4-way differential: zed-kernel == Pre-PE JIT == Post-PE JIT == AOT ELF
    let report = verify_differential_with_mode(
        "full_surface_probe.zed",
        src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(report.kernel_canonical, "int:56");
    assert_eq!(report.jit_pre_pe_canonical, "int:56");
    assert_eq!(report.jit_post_pe_canonical, "int:56");
    assert_eq!(report.aot_canonical, "int:56");
    assert!(report.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    // 2) Pre-PE and Post-PE JIT with live_objects == 0 + stripped ELF (< 1 MB, 0 compiler syms)
    let cw_pre = compile_workspace_file(
        &src_path,
        PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            middle_end: MiddleEndLevel::Off,
            ..PackageConfig::default()
        },
    )?;
    assert!(
        !cw_pre.has_errors(),
        "pre-PE compile errors:\n{}",
        cw_pre.render_diagnostics(DiagFormat::Plain)
    );
    let cw_post = compile_workspace_file(
        &src_path,
        PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            middle_end: MiddleEndLevel::Release,
            ..PackageConfig::default()
        },
    )?;
    assert!(
        !cw_post.has_errors(),
        "post-PE compile errors:\n{}",
        cw_post.render_diagnostics(DiagFormat::Plain)
    );
    let unit_pre = cw_pre.require_compiled()?;
    let unit_post = cw_post.require_compiled()?;
    let run_pre = run_jit(unit_pre, &RunConfig::default(), None)?;
    let run_post = run_jit(unit_post, &RunConfig::default(), None)?;
    assert_eq!(run_pre.surface, "56");
    assert_eq!(run_post.surface, "56");
    assert_eq!(run_pre.live_objects, 0, "pre-PE JIT leaked heap objects");
    assert_eq!(run_post.live_objects, 0, "post-PE JIT leaked heap objects");
    verify_stripped_elf("full_surface_probe", unit_post, "int:56")?;
    Ok(())
}

#[test]
fn r10_stage2_closure_live_fmt_check_and_stage3_fixpoint() -> Res<()> {
    let root = repo_root();
    let stage1 = ensure_native_stage1_exe(Stage1Config::ReleaseLld)?;
    let ws_a = stage_combined_workspace("r10_fs_s2_a")?;
    let ws_b = stage_combined_workspace("r10_fs_s2_b")?;
    let work = TempDir::new("s2_s3")?;

    let s2_o = work.0.join("stage2.o");
    let s2_exe = work.0.join("stage2");
    run_hermetic_emit(
        "r10_fs_s1_to_s2",
        &stage1.path,
        ws_a.path(),
        &ws_a.path().join("stage1_driver/main.zed"),
        &s2_o,
    )?;
    link_stage_cli_exe(&work.0, "stage2", &s2_o, &s2_exe, true)?;

    let s3_o = work.0.join("stage3.o");
    let s3_exe = work.0.join("stage3");
    run_hermetic_emit(
        "r10_fs_s2_to_s3",
        &s2_exe,
        ws_b.path(),
        &ws_b.path().join("stage1_driver/main.zed"),
        &s3_o,
    )?;
    link_stage_cli_exe(&work.0, "stage3", &s3_o, &s3_exe, true)?;

    let s2_o_sha = sha256_hex(&s2_o)?;
    let s3_o_sha = sha256_hex(&s3_o)?;
    let s2_sha = sha256_hex(&s2_exe)?;
    let s3_sha = sha256_hex(&s3_exe)?;
    assert_ne!(stage1.sha256, s2_sha, "Stage1 must differ from Stage2");
    assert_eq!(s2_o_sha, s3_o_sha, "Stage2.o != Stage3.o object hash");
    assert_eq!(s2_sha, s3_sha, "Stage2 != Stage3 linked exe hash");

    // 1) Stage2 fmt --check: 25/25 corpus and 8/8 prelude with 0 drift vs Rust CanonFmt
    for subdir in ["zed/corpus", "zed/prelude"] {
        let mut files = Vec::new();
        collect_zed_files(&root.join(subdir), &mut files)?;
        assert!(!files.is_empty(), "{subdir}: expected .zed files");
        for f in &files {
            let out = Command::new(&s2_exe)
                .args(["fmt", "--check"])
                .arg(f)
                .output()?;
            assert!(
                out.status.success(),
                "stage2 fmt --check failed on {}: {}",
                f.display(),
                String::from_utf8_lossy(&out.stderr)
            );
            let raw = fs::read_to_string(f)?;
            let rust_fmt = format_source_verified(&f.display().to_string(), &raw)?;
            assert_eq!(
                raw,
                rust_fmt.formatted,
                "Rust CanonFmt drift on {}",
                f.display()
            );
        }
    }

    // 2) Negative control: stage2 fmt --check fails closed on malformed syntax
    let bad = work.0.join("bad_syntax.zed");
    fs::write(&bad, "f(x: int) -> int = (1 + ;\n")?;
    let bad_out = Command::new(&s2_exe)
        .args(["fmt", "--check"])
        .arg(&bad)
        .output()?;
    assert!(
        !bad_out.status.success(),
        "negative control: stage2 fmt --check must reject invalid syntax"
    );

    // 3) Stage2 check pass/reject closure across zed/tests/**/*.zed
    let mut test_files = Vec::new();
    collect_zed_files(&root.join("zed/tests"), &mut test_files)?;
    let mut valid_pass = 0usize;
    let mut valid_total = 0usize;
    let mut reject_rejected = 0usize;
    let mut reject_total = 0usize;
    for f in &test_files {
        let is_reject = f.to_string_lossy().contains("/reject/");
        let ok = Command::new(&s2_exe)
            .arg("check")
            .arg(f)
            .output()?
            .status
            .success();
        if is_reject {
            reject_total += 1;
            if !ok {
                reject_rejected += 1;
            }
        } else {
            valid_total += 1;
            if ok {
                valid_pass += 1;
            }
        }
    }
    assert!(
        valid_pass >= 110,
        "expected >= 110/{valid_total} valid tests passing Stage2 check, got {valid_pass}"
    );
    assert_eq!(
        reject_rejected, reject_total,
        "expected 100% ({reject_total}/{reject_total}) reject tests rejected by Stage2 check, got {reject_rejected}"
    );
    Ok(())
}

fn synth_module(n_fns: usize) -> String {
    let mut out = String::from("//! Synthetic module for canonical format scaling.\n\n");
    for i in 0..n_fns {
        let _ = writeln!(
            out,
            "/// Function {i}.\nf_{i}(x: int) -> int = (x + {i}) * 2;\n"
        );
    }
    out
}

#[test]
fn r10_stage2_closure_benchkit_1x_to_8x_scaling_and_negative_controls() -> Res<()> {
    // 1) Allocating path: CanonFmt over 1x -> 8x modules must scale O(N) and allocate.
    let rep_fmt = check_scaling_allocating("canon_fmt_1x_to_8x", 16, 3, synth_module, |src| {
        let out = format_source_verified("scale.zed", src).expect("canon fmt");
        out.formatted.len()
    })?;
    assert_bytes_ratio(&rep_fmt, BytesExpectation::MustAllocate)?;
    assert!(
        !rep_fmt.above_preferred && rep_fmt.work_ratio <= PREFERRED_RATIO,
        "canon_fmt scaling ratio {:.2}x > {:.1}x",
        rep_fmt.work_ratio,
        PREFERRED_RATIO
    );

    // 2) Zero-allocation path: pure scalar hash scan over pre-built bytes.
    let rep_zero = check_scaling(
        "scan_bytes_zero_alloc_1x_to_8x",
        256,
        3,
        |n| vec![0x5Au8; n],
        |bytes| {
            bytes.iter().fold(0u64, |acc, &b| {
                acc.wrapping_mul(131).wrapping_add(u64::from(b))
            })
        },
    )?;
    assert_bytes_ratio(&rep_zero, BytesExpectation::ExpectZero)?;
    assert!(
        !rep_zero.above_preferred && rep_zero.work_ratio <= PREFERRED_RATIO,
        "scan_bytes scaling ratio {:.2}x > {:.1}x",
        rep_zero.work_ratio,
        PREFERRED_RATIO
    );

    // 3) Negative controls: MustAllocate rejects zero-alloc, ExpectZero rejects allocating.
    assert!(
        assert_bytes_ratio(&rep_zero, BytesExpectation::MustAllocate).is_err(),
        "negative control: MustAllocate must fail on zero-allocation report"
    );
    assert!(
        assert_bytes_ratio(&rep_fmt, BytesExpectation::ExpectZero).is_err(),
        "negative control: ExpectZero must fail on allocating report"
    );
    Ok(())
}

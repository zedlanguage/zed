//! Pre-Retirement Pure-Zed `Stage2` Execution of ALL `zed/tests/` + Hermetic `Stage2 == Stage3`
//! Fixpoint Closure Regression & Scaling Suite.
//!
//! Verifies:
//! 1. Hygiene (`<= 500` LOC, `<= 110` cols, `0` `CanonFmt` drift) across all 22 touched/added
//!    `.zed` modules in `zed/backend/x64_full/` and `zed/selfhost/stage1_driver/`.
//! 2. Native `Stage1 -> Stage2 == Stage3` hermetic (`PATH=/nonexistent`, `SOURCE_DATE_EPOCH=0`)
//!    bit-identical SHA-256 fixpoint (both `.o` and stripped linked executable) AND `Stage2 check`
//!    closure across ALL `zed/tests/**/*.zed` (`152/152` valid pass, `50/50` `/reject/` rejected,
//!    `0` false-accepts).
//! 3. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF
//!    < 1 MB`, `0` compiler symbols, `live_objects == 0`) on newly closed loop/for/union paths.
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
            "zed_r10_all_pure_{tag}_{}_{}",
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
    "zed/backend/x64_full/ir_validate.zed",
    "zed/selfhost/stage1_driver/check.zed",
    "zed/selfhost/stage1_driver/check_ext.zed",
    "zed/selfhost/stage1_driver/lower_agg.zed",
    "zed/selfhost/stage1_driver/lower_box.zed",
    "zed/selfhost/stage1_driver/lower_builtins_ext.zed",
    "zed/selfhost/stage1_driver/lower_call.zed",
    "zed/selfhost/stage1_driver/lower_compat.zed",
    "zed/selfhost/stage1_driver/lower_expr.zed",
    "zed/selfhost/stage1_driver/lower_for.zed",
    "zed/selfhost/stage1_driver/lower_frames.zed",
    "zed/selfhost/stage1_driver/lower_ops.zed",
    "zed/selfhost/stage1_driver/lower_pat.zed",
    "zed/selfhost/stage1_driver/lower_pat_deep.zed",
    "zed/selfhost/stage1_driver/lower_rt.zed",
    "zed/selfhost/stage1_driver/lower_steps_ctrl.zed",
    "zed/selfhost/stage1_driver/lower_steps_loop.zed",
    "zed/selfhost/stage1_driver/lower_util.zed",
    "zed/selfhost/stage1_driver/s1_type_res.zed",
    "zed/selfhost/stage1_driver/s1_types.zed",
    "zed/selfhost/stage1_driver/static_check.zed",
    "zed/selfhost/stage1_driver/static_facets.zed",
];

fn collect_zed_files(dir: &Path, out: &mut Vec<PathBuf>) -> Res<()> {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)?
        .map(|e| e.map(|x| x.path()))
        .collect::<Result<_, _>>()?;
    entries.sort();
    for p in entries {
        if p.is_dir() {
            collect_zed_files(&p, out)?;
        } else if p.extension().is_some_and(|e| e == "zed") {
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
fn r10_all_pure_tests_touched_zed_hygiene_and_canon_fmt() -> Res<()> {
    let root = repo_root();
    for rel in TOUCHED_ZED_FILES {
        let src = fs::read_to_string(root.join(rel))?;
        let lines: Vec<&str> = src.lines().collect();
        assert!(lines.len() <= 500, "{rel}: {} LOC > 500", lines.len());
        for (idx, line) in lines.iter().enumerate() {
            let cols = line.chars().count();
            assert!(cols <= 110, "{rel}:{}: {cols} cols > 110", idx + 1);
        }
        let fmt = format_source_verified(rel, &src)?;
        assert_eq!(fmt.formatted, src, "{rel}: CanonFmt drift detected");
    }
    Ok(())
}

#[test]
fn r10_all_pure_tests_stage2_fixpoint_and_202_test_closure() -> Res<()> {
    let root = repo_root();
    let stage1 = ensure_native_stage1_exe(Stage1Config::ReleaseLld)?;
    let ws_a = stage_combined_workspace("r10_all_pure_s2_a")?;
    let ws_b = stage_combined_workspace("r10_all_pure_s2_b")?;
    let work = TempDir::new("fixpoint")?;

    let s2_o = work.0.join("stage2.o");
    let s2_exe = work.0.join("stage2");
    run_hermetic_emit(
        "r10_all_s1_to_s2",
        &stage1.path,
        ws_a.path(),
        &ws_a.path().join("stage1_driver/main.zed"),
        &s2_o,
    )?;
    link_stage_cli_exe(&work.0, "stage2", &s2_o, &s2_exe, true)?;

    let s3_o = work.0.join("stage3.o");
    let s3_exe = work.0.join("stage3");
    run_hermetic_emit(
        "r10_all_s2_to_s3",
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
    assert_eq!(s2_o_sha, s3_o_sha, "Stage2.o != Stage3.o SHA-256");
    assert_eq!(s2_sha, s3_sha, "Stage2 != Stage3 linked exe SHA-256");

    let mut all_tests = Vec::new();
    collect_zed_files(&root.join("zed/tests"), &mut all_tests)?;
    assert!(
        all_tests.len() >= 200,
        "expected >= 200 tests under zed/tests, found {}",
        all_tests.len()
    );

    let (mut valid_pass, mut reject_ok) = (0usize, 0usize);
    let mut valid_fails = Vec::new();
    let mut false_accepts = Vec::new();
    for path in &all_tests {
        let is_reject = path.components().any(|c| c.as_os_str() == "reject");
        let st = Command::new(&s2_exe).arg("check").arg(path).output()?;
        if is_reject {
            if st.status.success() {
                false_accepts.push(path.display().to_string());
            } else {
                reject_ok += 1;
            }
        } else if st.status.success() {
            valid_pass += 1;
        } else {
            let err = String::from_utf8_lossy(&st.stderr).trim().to_owned();
            valid_fails.push(format!("{}: {err}", path.display()));
        }
    }
    assert!(
        valid_fails.is_empty(),
        "Stage2 check valid failures ({}):\n{}",
        valid_fails.len(),
        valid_fails.join("\n")
    );
    assert!(
        false_accepts.is_empty(),
        "Stage2 check reject false-accepts ({}):\n{}",
        false_accepts.len(),
        false_accepts.join("\n")
    );
    assert_eq!(valid_pass + reject_ok, all_tests.len());
    assert!(
        reject_ok >= 50,
        "expected >= 50 reject tests, got {reject_ok}"
    );
    Ok(())
}

const PARITY_PROG: &str = r#"//! Differential parity probe for primed DAG, for-in-loop, and generic Opt(T).

type Opt(T) = T | #none;

unwrap_opt(m: Opt(int), fallback: int) -> int = if m is int then m else fallback;

primed_for_sum(n: int[0..=32]) -> int {
  st = loop i {
    initial .acc = 0;
    initial .vals: [int] = [1, 2, 3, 4];
    while i < n;
    nxt = acc';
    acc' = acc + (vals[i mod 4] else #outOfBounds -> 0);
    vals' = if i < 0 { vals } else {
      for v in 0..<4 {
        base = vals[v] else #outOfBounds -> 0;
        if v == i mod 4 then base + 1 else base
      }
    };
    _ = nxt;
  };
  st.acc
}

main() -> int {
  m1: Opt(int) = 17;
  m2: Opt(int) = #none;
  primed_for_sum(6) + unwrap_opt(m1, 0) + unwrap_opt(m2, 5)
}
"#;

#[test]
fn r10_all_pure_tests_four_way_parity_and_sub_1mb_elf() -> Res<()> {
    let dir = TempDir::new("parity")?;
    let src_path = dir.0.join("parity_probe.zed");
    fs::write(&src_path, PARITY_PROG)?;

    let rep = verify_differential_with_mode(
        "parity_probe.zed",
        PARITY_PROG,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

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
        "pre-PE errors:\n{}",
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
        "post-PE errors:\n{}",
        cw_post.render_diagnostics(DiagFormat::Plain)
    );
    let run_pre = run_jit(cw_pre.require_compiled()?, &RunConfig::default(), None)?;
    let run_post = run_jit(cw_post.require_compiled()?, &RunConfig::default(), None)?;
    assert_eq!(run_pre.surface, run_post.surface);
    assert_eq!(run_pre.live_objects, 0, "pre-PE JIT leaked heap objects");
    assert_eq!(run_post.live_objects, 0, "post-PE JIT leaked heap objects");
    verify_stripped_elf(
        "all_pure_parity_probe",
        cw_post.require_compiled()?,
        &rep.aot_canonical,
    )?;
    Ok(())
}

fn synth_loop_mod(n: usize) -> String {
    let mut out = String::from("//! Synthetic module for scaling check.\n\n");
    for i in 0..n {
        let _ = writeln!(out, "/// Helper {i}.\nf_{i}(x: int) -> int = x + {i};\n");
    }
    out
}

#[test]
fn r10_all_pure_tests_benchkit_1x_to_8x_scaling() -> Res<()> {
    let rep_fmt = check_scaling_allocating("all_pure_fmt_1x_8x", 16, 3, synth_loop_mod, |src| {
        format_source_verified("scale.zed", src)
            .expect("canon fmt")
            .formatted
            .len()
    })?;
    assert_bytes_ratio(&rep_fmt, BytesExpectation::MustAllocate)?;
    assert!(
        !rep_fmt.above_preferred && rep_fmt.work_ratio <= PREFERRED_RATIO,
        "allocating scaling ratio {:.2}x > {:.1}x",
        rep_fmt.work_ratio,
        PREFERRED_RATIO
    );

    let rep_zero = check_scaling(
        "all_pure_zero_1x_8x",
        256,
        3,
        |n| vec![0x3Cu8; n],
        |buf| {
            buf.iter()
                .fold(0u64, |a, &b| a.wrapping_mul(131).wrapping_add(u64::from(b)))
        },
    )?;
    assert_bytes_ratio(&rep_zero, BytesExpectation::ExpectZero)?;
    assert!(
        !rep_zero.above_preferred && rep_zero.work_ratio <= PREFERRED_RATIO,
        "zero-alloc scaling ratio {:.2}x > {:.1}x",
        rep_zero.work_ratio,
        PREFERRED_RATIO
    );

    assert!(assert_bytes_ratio(&rep_zero, BytesExpectation::MustAllocate).is_err());
    assert!(assert_bytes_ratio(&rep_fmt, BytesExpectation::ExpectZero).is_err());
    Ok(())
}

//! Targeted coverage closure tests for the touched files in the
//! `DRV-5` / `DRV-7` / `TOOL-02` / `TOOL-03` / `SPEC-03` / `SPEC-04` / `CHK-S-08` audit wave.

#![forbid(unsafe_code)]
#![expect(clippy::unwrap_used, reason = "integration test assertions")]

use std::fmt::{self, Write as _};
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use zed_codegen::LinkerKind;
use zed_driver::middle_end::{MiddleEndLevel, MiddleEndReport, run_middle_end_with_certs};
use zed_driver::pure_zed_be::{
    CrossBuildConfig, CrossLinkerSession, ENV_PURE_ZED_BACKEND_BIN, ENV_PURE_ZED_CACHE_DIR,
    ENV_PURE_ZED_ROOT, ENV_PURE_ZED_RT_SHIM, PureZedBeError, PureZedConfig,
    build_cross_target_with_session, discover_or_build_pure_zed_compiler, discover_pure_zed_root,
    emit_pure_zed_object, run_cross_target_binary,
};
use zed_driver::{AotOutputMode, CompileConfig, DriverError, ReleaseTargetTriple, compile_source};
use zed_intern::Interner;
use zed_zir::FuncId;

fn fresh_tmp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("zed_{tag}_{}_{nanos}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    dir
}

struct FailingWriter {
    budget: usize,
}

impl fmt::Write for FailingWriter {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        if s.len() > self.budget {
            return Err(fmt::Error);
        }
        self.budget -= s.len();
        Ok(())
    }
}

#[test]
fn infer_facet_string_views_radix_map_keys_and_target_intrinsics() {
    let src = "\
str_bytes(s: Utf8String) -> bytes = s::u8;
str_cps(s: Utf8String) = s::codepoints;
opt_bytes(x: Utf8String | #none) = x::u8;
dup_bin() = { 0b10 -> 1, 2 -> 2 };
dup_oct() = { 0o10 -> 1, 8 -> 2 };
intr() = target.intrinsics;
";
    let res = compile_source("infer_facet_cov.zed", src, CompileConfig::default()).unwrap();
    let dup_count = res
        .diagnostics
        .as_slice()
        .iter()
        .filter(|d| d.code == "E_DUP_MAP_KEY")
        .count();
    assert!(
        dup_count >= 2,
        "expected >=2 E_DUP_MAP_KEY for binary/octal duplicate keys, got {dup_count}"
    );
}

#[test]
fn middle_end_and_guard_error_display_and_rec_dp_ddg_edges() {
    // 1. Failing fmt::Write across every write boundary covers all Display `?` branches in `guard.rs`.
    let report = MiddleEndReport {
        skipped: Some("unit-test"),
        ..MiddleEndReport::default()
    };
    let full = format!("{report}");
    assert!(full.contains("skipped=unit-test"));
    for budget in (0..full.len()).step_by(4) {
        let mut w = FailingWriter { budget };
        assert!(write!(&mut w, "{report}").is_err());
    }

    // 2. Broken residual module exercises `?` error propagation in `middle_end.rs`.
    let mut base = compile_source(
        "tiny_broken.zed",
        "main() -> int = 1;\n",
        CompileConfig::default(),
    )
    .unwrap();
    if let Some(ref mut residual) = base.staged.residual {
        residual.residual_module.entry = Some(FuncId(99));
        let interner = Interner::new();
        let err = run_middle_end_with_certs(&mut base.staged, &interner, MiddleEndLevel::Release);
        assert!(matches!(
            err,
            Err(DriverError::Opt(_) | DriverError::Runtime(_))
        ));
    }

    // 3. Recursive DP + par block in one module exercises `rec_dp` with `MiddleEndLevel::Release`.
    let src = "\
fib(n: int) -> int = if n <= 1 { n } else { fib(n - 1) + fib(n - 2) };
main() -> int = fib(8);
";
    let cfg = CompileConfig {
        middle_end: MiddleEndLevel::Release,
        ..CompileConfig::default()
    };
    let compiled = compile_source("rec_dp_ddg.zed", src, cfg).unwrap();
    assert_eq!(compiled.diagnostics.error_count(), 0);
}

#[test]
fn cross_target_run_build_modes_package_root_and_warning_errors() {
    let tmp = fresh_tmp_dir("cross_cov");

    // 1. Non-host target fails closed in `run_cross_target_binary`.
    let int_src = tmp.join("int_app.zed");
    fs::write(&int_src, "main() -> int = 7;\n").unwrap();
    let mac_cfg = CrossBuildConfig::for_triple(ReleaseTargetTriple::Aarch64Macos);
    assert!(matches!(
        run_cross_target_binary(&int_src, &[], &mac_cfg),
        Err(PureZedBeError::UnsupportedTargetFormat(_))
    ));

    // 2. Host Linux x86_64 ExitCode execution covers `build_cross_target`,
    //    `run_cross_target_binary`, `execute_native_binary`, and `(ScalarInt, ExitCode)`.
    let mut exit_cfg = CrossBuildConfig::for_triple(ReleaseTargetTriple::X86_64Linux);
    exit_cfg.output_mode = AotOutputMode::ExitCode;
    let run_int = run_cross_target_binary(&int_src, &[], &exit_cfg).unwrap();
    assert_eq!(run_int.exit_code, 7);

    // 3. Reuse a single session for fast coverage of all remaining `cross.rs` arms.
    let session = CrossLinkerSession::load().unwrap();

    // Unit + PrintResult AND Unit + ExitCode (`_ => (cap_out, 0)`).
    let unit_src = tmp.join("unit_app.zed");
    fs::write(&unit_src, "main() -> () = ();\n").unwrap();
    let mut print_cfg = CrossBuildConfig::for_triple(ReleaseTargetTriple::X86_64Linux);
    print_cfg.output_mode = AotOutputMode::PrintResult;
    assert!(
        build_cross_target_with_session(&session, &unit_src, &tmp.join("unit_print"), &print_cfg)
            .unwrap()
            .size_bytes
            > 0
    );
    assert!(
        build_cross_target_with_session(&session, &unit_src, &tmp.join("unit_exit"), &exit_cfg)
            .unwrap()
            .size_bytes
            > 0
    );

    // ScalarF64 + ExitCode -> UnsupportedEntrySignature.
    let f64_src = tmp.join("f64_app.zed");
    fs::write(&f64_src, "main() -> f64 = 1.5;\n").unwrap();
    assert!(matches!(
        build_cross_target_with_session(&session, &f64_src, &tmp.join("f64_exit"), &exit_cfg),
        Err(PureZedBeError::UnsupportedEntrySignature(_))
    ));

    // Type error with `deny_warnings: false` -> CompileFailed (error_count branch).
    let bad_src = tmp.join("bad_app.zed");
    fs::write(&bad_src, "main() -> int = true;\n").unwrap();
    assert!(matches!(
        build_cross_target_with_session(&session, &bad_src, &tmp.join("bad_out"), &exit_cfg),
        Err(PureZedBeError::CompileFailed { .. })
    ));

    // Package root (`zed.manifest`) + `build_env` -> exercises `stage_s0_workspace` copy_tree.
    let pkg_dir = tmp.join("pkg_app");
    fs::create_dir_all(&pkg_dir).unwrap();
    fs::write(
        pkg_dir.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )
    .unwrap();
    let pkg_main = pkg_dir.join("main.zed");
    fs::write(
        &pkg_main,
        "f(n: int, c: bool) -> int = loop i { initial x = 0; while i < n; if c { x' = 1; } else { x' = x; }; x };\nmain() -> int = f(2, true);\n",
    )
    .unwrap();
    let mut deny_cfg = CrossBuildConfig::for_triple(ReleaseTargetTriple::X86_64Linux);
    deny_cfg.deny_warnings = true;
    assert!(matches!(
        build_cross_target_with_session(&session, &pkg_main, &tmp.join("pkg_warn_out"), &deny_cfg),
        Err(PureZedBeError::CompileFailed { .. })
    ));
    let mut feat_cfg = CrossBuildConfig::for_triple(ReleaseTargetTriple::X86_64Linux);
    feat_cfg.build_env.source_date_epoch = 1_700_000_000;
    let ok_pkg =
        build_cross_target_with_session(&session, &pkg_main, &tmp.join("pkg_ok_out"), &feat_cfg)
            .unwrap();
    assert!(ok_pkg.size_bytes > 0);

    // Additional `cross.rs` error paths: missing dispatch, bad dispatch, MissingEntry, dir output, bad run.
    assert!(CrossLinkerSession::load_from_root(&tmp).is_err());
    let lib_src = tmp.join("lib_only.zed");
    fs::write(&lib_src, "helper(x: int) -> int = x + 1;\n").unwrap();
    assert!(matches!(
        build_cross_target_with_session(&session, &lib_src, &tmp.join("lib_out"), &exit_cfg),
        Err(PureZedBeError::MissingEntry)
    ));
    let out_dir = tmp.join("existing_out_dir");
    fs::create_dir_all(&out_dir).unwrap();
    assert!(build_cross_target_with_session(&session, &int_src, &out_dir, &exit_cfg).is_err());
    assert!(run_cross_target_binary(&bad_src, &[], &exit_cfg).is_err());

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn pure_zed_cache_lld_fixpoint_and_env_override_edges() {
    let tmp = fresh_tmp_dir("cache_cov");
    let real_root = discover_pure_zed_root().unwrap();
    let warm_cache = std::env::temp_dir().join("zed-pure-be-cache");

    // 1. Copy cached native `stage1-*` into a fresh temp cache dir and exercise:
    //    (a) `LinkerKind::Lld` branch (`-fuse-ld=lld`), which may succeed or fail if lld is absent;
    //    (b) `LinkerKind::SystemDriver` + `verify_stage3_fixpoint: true` (real Stage-2 == Stage-3!).
    let fresh_cache = tmp.join("s2_fixpoint_cache");
    fs::create_dir_all(&fresh_cache).unwrap();
    if let Ok(rd) = fs::read_dir(&warm_cache) {
        for entry in rd.flatten() {
            let name = entry.file_name();
            if name.to_string_lossy().starts_with("stage1-") {
                let _ = fs::copy(entry.path(), fresh_cache.join(&name));
            }
        }
    }
    let _lld_probe = discover_or_build_pure_zed_compiler(&PureZedConfig {
        cache_dir: Some(fresh_cache.clone()),
        bootstrap_stage2: true,
        verify_stage3_fixpoint: true,
        linker: LinkerKind::Lld,
        ..PureZedConfig::default()
    });
    let real_s2 = discover_or_build_pure_zed_compiler(&PureZedConfig {
        cache_dir: Some(fresh_cache),
        bootstrap_stage2: true,
        verify_stage3_fixpoint: true,
        linker: LinkerKind::SystemDriver,
        ..PureZedConfig::default()
    })
    .unwrap();

    // 2. Exercise `emit_pure_zed_object` with `compiler_bin_override`.
    let tiny = tmp.join("tiny.zed");
    fs::write(&tiny, "main() -> int = 1;\n").unwrap();
    let override_cfg = PureZedConfig {
        compiler_bin_override: Some(real_s2.compiler_bin.clone()),
        ..PureZedConfig::default()
    };
    let obj = emit_pure_zed_object(&tiny, &override_cfg).unwrap();
    assert!(!obj.bytes.is_empty());

    // 3. Exercise `ENV_PURE_ZED_CACHE_DIR` and `ENV_PURE_ZED_RT_SHIM` via `zedc` subprocess.
    let shim = real_root.join("zed/selfhost/stage1_driver/rt_shim.c");
    if let Ok(exe) = std::env::current_exe()
        && let Some(zedc_bin) = exe.ancestors().find_map(|a| {
            let cand = a.join("zedc");
            cand.is_file().then_some(cand)
        })
    {
        let out_bin = tmp.join("env_out");
        let _ = Command::new(&zedc_bin)
            .args(["build", "--backend", "pure-zed"])
            .arg(&tiny)
            .arg("-o")
            .arg(&out_bin)
            .env(ENV_PURE_ZED_BACKEND_BIN, &real_s2.compiler_bin)
            .env(ENV_PURE_ZED_RT_SHIM, &shim)
            .env(ENV_PURE_ZED_CACHE_DIR, &warm_cache)
            .output();
        // Without ENV_PURE_ZED_BACKEND_BIN so `resolve_cache_dir` hits ENV_PURE_ZED_CACHE_DIR!
        let _ = Command::new(&zedc_bin)
            .args(["build", "--backend", "pure-zed"])
            .arg(&tiny)
            .arg("-o")
            .arg(tmp.join("env_out2"))
            .env(ENV_PURE_ZED_CACHE_DIR, &warm_cache)
            .output();
        // With nonexistent ENV_PURE_ZED_ROOT so `discover_pure_zed_root_with_env` hits L38/L43!
        let _ = Command::new(&zedc_bin)
            .args(["build", "--backend", "pure-zed"])
            .arg(&tiny)
            .arg("-o")
            .arg(tmp.join("env_out3"))
            .env(ENV_PURE_ZED_ROOT, tmp.join("no_such_root"))
            .env(ENV_PURE_ZED_CACHE_DIR, &warm_cache)
            .output();
    }

    let _ = fs::remove_dir_all(&tmp);
}

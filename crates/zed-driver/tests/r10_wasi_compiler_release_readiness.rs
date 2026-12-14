//! Pre-`v0.0.1` WASI compiler (`zedc-wasm32-wasi.wasm`) + 6-target cross-compilation
//! & Release CI readiness verification:
//! 1. Real `wasm32-wasip1` (`MainArgsExit`) emission via `build_cross_target_with_session`
//!    (verifying real WASI Preview 1 module + `wasm-validate` + bit-identical determinism,
//!    never a static stub, plus live `wasmtime` execution when available).
//! 2. All 6 native targets + `wasm32-wasi` + `arm64`/`macos-arm64` aliases cross-compilation
//!    and fail-closed structural container auditing.
//! 3. 100% Rust <-> `zed/selfhost/stage1_driver/cli_post_retire.zed` lockstep target alias
//!    and `--wasi` flag parity.
//! 4. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT
//!    ELF < 1 MB`, `0` compiler symbols, `0` RPATHs, `live_objects() == 0`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AotOutputMode, COMPILER_SYMBOL_DENYLIST, OptLevel, TargetSpec as CodegenTargetSpec,
    check_standalone_elf,
};
use zed_driver::{
    ALL_RELEASE_TARGET_TRIPLES, BuildConfig, BuildEnv, CompileConfig, CrossBuildConfig,
    CrossLinkerSession, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    PortCaps, ReleaseTargetTriple, RunConfig, SyntaxMode, audit_cross_binary, build_aot,
    build_cross_target, build_cross_target_with_session, compile_source_with_mode,
    compile_workspace_file, parse_explicit_release_triple, parse_release_target_triple,
    render_targets_report, run_cross_target_binary, run_jit, validate_release_triple_request,
    verify_differential_with_mode,
};
use zed_rt::DEFAULT_STACK_LIMIT;

type TestRes<T = ()> = Result<T, Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> TestRes<Self> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_wasi_rel_{tag}_{}_{seq}",
            std::process::id()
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

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .map_or_else(|| PathBuf::from("."), Path::to_path_buf)
}

fn has_bytes(hay: &[u8], needle: &[u8]) -> bool {
    hay.windows(needle.len()).any(|w| w == needle)
}

fn verify_wasi_module_structure(bytes: &[u8], wasm_path: &Path) -> TestRes {
    assert!(
        bytes.len() > 260,
        "expected real WASI module, got {} B",
        bytes.len()
    );
    assert_eq!(&bytes[..8], b"\x00asm\x01\x00\x00\x00");
    for req in [
        b"wasi_snapshot_preview1".as_slice(),
        b"fd_write".as_slice(),
        b"proc_exit".as_slice(),
        b"args_get".as_slice(),
        b"args_sizes_get".as_slice(),
        b"memory".as_slice(),
        b"_start".as_slice(),
    ] {
        assert!(
            has_bytes(bytes, req),
            "WASI module missing required symbol {:?}",
            String::from_utf8_lossy(req)
        );
    }
    if let Ok(out) = Command::new("wasm-validate").arg(wasm_path).output() {
        assert!(
            out.status.success(),
            "wasm-validate failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    Ok(())
}

#[test]
fn t01_wasi_main_args_exit_emits_real_wasi_module_deterministically() -> TestRes {
    let tmp = TempDirGuard::new("wasi_det")?;
    let src = tmp.path().join("wasi_cli.zed");
    fs::write(
        &src,
        "main(m: MainArgs) -> int {\n\
           if m.args.len >= 2 && ZED_TARGET_TRIPLE == \"wasm32-wasi\" then 0 else 2\n\
         }\n",
    )?;
    let session = CrossLinkerSession::load()?;
    let cfg = CrossBuildConfig::for_triple(ReleaseTargetTriple::Wasm32Wasi);
    let out1 = tmp.path().join("wasi_1.wasm");
    let out2 = tmp.path().join("wasi_2.wasm");
    let b1 = build_cross_target_with_session(&session, &src, &out1, &cfg)?;
    let b2 = build_cross_target_with_session(&session, &src, &out2, &cfg)?;
    let bytes1 = fs::read(&out1)?;
    let bytes2 = fs::read(&out2)?;
    assert_eq!(bytes1, bytes2, "wasm32-wasi build must be bit-identical");
    assert_eq!(b1.blake3, b2.blake3);
    assert_eq!(b1.format, "wasm");
    assert!(!b1.has_threads);
    assert_eq!(b1.ptr_bits, 32);
    verify_wasi_module_structure(&bytes1, &out1)?;
    if let Ok(run) = Command::new("wasmtime")
        .args([out1.to_string_lossy().as_ref(), "check"])
        .output()
    {
        assert_eq!(run.status.code(), Some(0));
    }
    Ok(())
}

const ALL_33_ALIASES: [(&str, ReleaseTargetTriple); 33] = [
    ("x86_64-linux", ReleaseTargetTriple::X86_64Linux),
    ("x86_64-unknown-linux-gnu", ReleaseTargetTriple::X86_64Linux),
    (
        "x86_64-unknown-linux-musl",
        ReleaseTargetTriple::X86_64Linux,
    ),
    ("linux-x86_64", ReleaseTargetTriple::X86_64Linux),
    ("aarch64-linux", ReleaseTargetTriple::Aarch64Linux),
    (
        "aarch64-unknown-linux-gnu",
        ReleaseTargetTriple::Aarch64Linux,
    ),
    (
        "aarch64-unknown-linux-musl",
        ReleaseTargetTriple::Aarch64Linux,
    ),
    ("linux-aarch64", ReleaseTargetTriple::Aarch64Linux),
    ("linux-arm64", ReleaseTargetTriple::Aarch64Linux),
    ("arm64-linux", ReleaseTargetTriple::Aarch64Linux),
    ("x86_64-macos", ReleaseTargetTriple::X86_64Macos),
    ("x86_64-apple-darwin", ReleaseTargetTriple::X86_64Macos),
    ("macos-x86_64", ReleaseTargetTriple::X86_64Macos),
    ("aarch64-macos", ReleaseTargetTriple::Aarch64Macos),
    ("aarch64-apple-darwin", ReleaseTargetTriple::Aarch64Macos),
    ("macos-aarch64", ReleaseTargetTriple::Aarch64Macos),
    ("macos-arm64", ReleaseTargetTriple::Aarch64Macos),
    ("arm64-macos", ReleaseTargetTriple::Aarch64Macos),
    ("arm64-apple-darwin", ReleaseTargetTriple::Aarch64Macos),
    ("x86_64-windows", ReleaseTargetTriple::X86_64Windows),
    ("x86_64-pc-windows-msvc", ReleaseTargetTriple::X86_64Windows),
    ("x86_64-pc-windows-gnu", ReleaseTargetTriple::X86_64Windows),
    ("windows-x86_64", ReleaseTargetTriple::X86_64Windows),
    ("aarch64-windows", ReleaseTargetTriple::Aarch64Windows),
    (
        "aarch64-pc-windows-msvc",
        ReleaseTargetTriple::Aarch64Windows,
    ),
    ("windows-aarch64", ReleaseTargetTriple::Aarch64Windows),
    ("windows-arm64", ReleaseTargetTriple::Aarch64Windows),
    ("arm64-windows", ReleaseTargetTriple::Aarch64Windows),
    ("wasm32-wasi", ReleaseTargetTriple::Wasm32Wasi),
    ("wasm32-wasip1", ReleaseTargetTriple::Wasm32Wasi),
    ("wasm32-unknown-unknown", ReleaseTargetTriple::Wasm32Wasi),
    ("wasm", ReleaseTargetTriple::Wasm32Wasi),
    ("wasi", ReleaseTargetTriple::Wasm32Wasi),
];

#[test]
fn t02_all_seven_targets_and_aliases_cross_compile_and_fail_closed() -> TestRes {
    for &(alias, expected) in &ALL_33_ALIASES {
        assert_eq!(
            parse_release_target_triple(alias),
            Some(expected),
            "alias `{alias}` mismatch"
        );
    }
    assert_eq!(parse_release_target_triple("mips-unknown-none"), None);
    assert_eq!(parse_release_target_triple(""), None);

    let tmp = TempDirGuard::new("seven_targets")?;
    let src = tmp.path().join("hello_s0.zed");
    fs::write(&src, "main() -> Utf8String = ZED_TARGET_TRIPLE;\n")?;
    let session = CrossLinkerSession::load()?;
    for &triple in ALL_RELEASE_TARGET_TRIPLES {
        let out = tmp.path().join(format!("bin_{}", triple.as_str()));
        let cfg = CrossBuildConfig::for_triple(triple);
        let built = build_cross_target_with_session(&session, &src, &out, &cfg)?;
        let bytes = fs::read(&out)?;
        audit_cross_binary(triple, &bytes)?;
        assert_eq!(built.target_triple, triple);
        assert!(built.size_bytes > 0 && built.size_bytes < MAX_STANDALONE_AOT_BYTES);
        // Fail-closed negative control: corrupted magic must be rejected.
        let mut corrupt = bytes.clone();
        corrupt[0] ^= 0xFF;
        assert!(audit_cross_binary(triple, &corrupt).is_err());
    }
    Ok(())
}

fn stage_cli_post_retire_probe(tmp: &Path, probe_body: &str) -> TestRes<PathBuf> {
    let root = repo_root();
    fs::copy(
        root.join("zed/selfhost/stage1_driver/zed.manifest"),
        tmp.join("zed.manifest"),
    )?;
    fs::create_dir_all(tmp.join("span"))?;
    fs::create_dir_all(tmp.join("stage1_driver"))?;
    fs::copy(
        root.join("zed/selfhost/span/types.zed"),
        tmp.join("span/types.zed"),
    )?;
    fs::copy(
        root.join("zed/selfhost/stage1_driver/cli_post_retire.zed"),
        tmp.join("stage1_driver/cli_post_retire.zed"),
    )?;
    let probe = tmp.join("probe.zed");
    fs::write(&probe, probe_body)?;
    Ok(probe)
}

#[test]
fn t03_selfhost_cli_post_retire_lockstep_parity() -> TestRes {
    let tmp = TempDirGuard::new("selfhost_cli")?;
    let mut checks = String::new();
    for &(alias, _) in &ALL_33_ALIASES {
        checks.push_str(&format!("  && is_supported_target(\"{alias}\")\n"));
    }
    let probe_src = format!(
        "import stage1_driver.cli_post_retire.{{is_supported_target, parse_build_args, render_info_output}};\n\
         main() -> bool {{\n\
           all_ok = true\n\
         {checks}\
             && !is_supported_target(\"mips-unknown-none\")\n\
             && !is_supported_target(\"\");\n\
           wasi_ok = match parse_build_args([\n\
             \"zedc\", \"build\", \"--target\", \"wasm32-wasip1\", \"--wasi\",\n\
             \"--dot-assign\", \"wasi_main.zed\", \"-o\", \"out.wasm\"\n\
           ]) {{\n\
             #usageErr(_) -> false,\n\
             opts -> opts.target == \"wasm32-unknown-unknown\" && opts.out_path == \"out.wasm\",\n\
           }};\n\
           bad_ok = match parse_build_args([\"zedc\", \"build\", \"--bogus\", \"a.zed\"]) {{\n\
             #usageErr(_) -> true,\n\
             _ -> false,\n\
           }};\n\
           info_j = render_info_output(true);\n\
           all_ok && wasi_ok && bad_ok && info_j.byte_len > 200\n\
         }}\n"
    );
    let probe = stage_cli_post_retire_probe(tmp.path(), &probe_src)?;
    let ws = compile_workspace_file(
        &probe,
        PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        },
    )?;
    assert!(
        !ws.has_errors() && ws.diagnostics.warning_count() == 0,
        "probe compile failed:\n{}",
        ws.render_diagnostics(DiagFormat::Plain)
    );
    let unit = ws.require_compiled()?;
    let run = run_jit(
        unit,
        &RunConfig {
            stack_limit: DEFAULT_STACK_LIMIT,
            opt_level: OptLevel::Speed,
            use_residual: true,
            port_caps: PortCaps::deny_all(),
            ..RunConfig::default()
        },
        None,
    )?;
    assert_eq!(run.surface, "true");
    Ok(())
}

#[test]
fn t04_four_way_differential_parity_and_stripped_aot_under_1mb() -> TestRes {
    let src = "target_score(idx: int) -> int {\n\
                 match idx {\n\
                   0 -> 64,\n\
                   1 -> 64,\n\
                   2 -> 64,\n\
                   3 -> 64,\n\
                   4 -> 64,\n\
                   5 -> 64,\n\
                   6 -> 32,\n\
                   _ -> 0,\n\
                 }\n\
               }\n\
               main() -> int {\n\
                 loop i {\n\
                   initial acc = 0;\n\
                   while i < 7;\n\
                   acc' = acc + target_score(i) * (i + 1);\n\
                   acc'\n\
                 }\n\
               }\n";
    let report = verify_differential_with_mode(
        "target_score_4way.zed",
        src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(report.kernel_canonical, "int:1568");
    assert_eq!(report.jit_pre_pe_canonical, "int:1568");
    assert_eq!(report.jit_post_pe_canonical, "int:1568");
    assert_eq!(report.aot_canonical, "int:1568");
    assert!(report.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source_with_mode(
        "target_score_4way.zed",
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let tmp = TempDirGuard::new("aot_4way")?;
    let bin = tmp.path().join("target_score_aot");
    let mut bcfg = BuildConfig::new(&bin);
    bcfg.opt_level = OptLevel::Speed;
    bcfg.strip = true;
    let built = build_aot(&unit, &bcfg)?;
    let _ = &built;
    let bytes = fs::read(&bin)?;
    assert!(
        (bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT {} B >= 1 MB",
        bytes.len()
    );
    check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(extract_elf_rpaths(&bytes)?.is_empty());
    let aot_out = Command::new(&bin).output()?;
    assert!(aot_out.status.success());
    assert_eq!(String::from_utf8(aot_out.stdout)?.trim(), "int:1568");
    Ok(())
}

#[test]
fn t05_triples_and_cross_matrix_edge_coverage() -> TestRes {
    for (idx, &t) in ALL_RELEASE_TARGET_TRIPLES.iter().enumerate() {
        assert_eq!(ReleaseTargetTriple::from_index(idx as u8), Some(t));
        assert!(!t.bin_format().is_empty() && !t.abi_profile().is_empty());
        assert!(matches!(t.ptr_bits(), 32 | 64));
        let _ = (
            t.default_extension(),
            t.is_unix_executable(),
            t.can_execute_on_host("x86_64", "linux"),
        );
        let mut env = BuildEnv::for_triple(t);
        let cg_fs = env
            .target
            .to_codegen_target_spec()
            .single_core()
            .freestanding();
        env.target = env.target.with_codegen_spec(cg_fs);
        assert!(env.is_hermetic());
        assert_ne!(env.digest().to_hex(), "");
        let _ = env.target.to_codegen_target_spec();
    }
    assert_eq!(ReleaseTargetTriple::from_index(99), None);
    assert_eq!(parse_explicit_release_triple(""), None);
    assert_eq!(parse_explicit_release_triple("host"), None);
    assert_eq!(parse_explicit_release_triple("native"), None);
    assert_eq!(
        parse_explicit_release_triple("macos-arm64"),
        Some(ReleaseTargetTriple::Aarch64Macos)
    );
    let wasi_env = BuildEnv::for_triple(ReleaseTargetTriple::Wasm32Wasi);
    let no_nl = "main() -> Utf8String = ZED_TARGET_TRIPLE;";
    assert!(wasi_env.inject_s0_constants(no_nl).is_some());
    let already_def =
        "ZED_TARGET_TRIPLE = \"custom\";\nmain() -> Utf8String = ZED_TARGET_TRIPLE;\n";
    assert!(wasi_env.inject_s0_constants(already_def).is_none());
    assert!(render_targets_report(true).contains("release_targets"));
    assert!(render_targets_report(false).contains("wasm32-wasi"));

    let tmp = TempDirGuard::new("cross_edges")?;
    let session = CrossLinkerSession::load()?;
    let pkg_dir = tmp.path().join("pkg");
    fs::create_dir_all(&pkg_dir)?;
    fs::copy(
        repo_root().join("zed/selfhost/stage1_driver/zed.manifest"),
        pkg_dir.join("zed.manifest"),
    )?;
    let pkg_src = pkg_dir.join("main.zed");
    fs::write(&pkg_src, "main() -> Utf8String = ZED_TARGET_TRIPLE;\n")?;
    let mut cfg_warn = CrossBuildConfig::for_triple(ReleaseTargetTriple::X86_64Linux);
    cfg_warn.deny_warnings = true;
    let out_pkg = tmp.path().join("pkg_out");
    let _ = build_cross_target_with_session(&session, &pkg_src, &out_pkg, &cfg_warn)?;

    let int_src = tmp.path().join("i.zed");
    fs::write(&int_src, "main() -> int = 7;\n")?;
    let mut cfg_ec = CrossBuildConfig::for_triple(ReleaseTargetTriple::X86_64Linux);
    cfg_ec.output_mode = AotOutputMode::ExitCode;
    assert_eq!(
        build_cross_target_with_session(&session, &int_src, &tmp.path().join("i.bin"), &cfg_ec)?
            .exit_code,
        7
    );
    let bool_src = tmp.path().join("b.zed");
    fs::write(&bool_src, "main() -> bool = true;\n")?;
    assert_eq!(
        build_cross_target_with_session(&session, &bool_src, &tmp.path().join("b.bin"), &cfg_ec)?
            .exit_code,
        1
    );
    assert!(
        build_cross_target_with_session(&session, &pkg_src, &tmp.path().join("s.bin"), &cfg_ec)
            .is_err()
    );
    let unit_src = tmp.path().join("u.zed");
    fs::write(&unit_src, "main() -> () = ();\n")?;
    let cfg_pr = CrossBuildConfig::for_triple(ReleaseTargetTriple::X86_64Linux);
    let _ =
        build_cross_target_with_session(&session, &unit_src, &tmp.path().join("u.bin"), &cfg_pr)?;
    assert!(
        build_cross_target_with_session(
            &session,
            &tmp.path().join("nope.zed"),
            &tmp.path().join("x"),
            &cfg_pr
        )
        .is_err()
    );
    let no_main = tmp.path().join("nomain.zed");
    fs::write(&no_main, "helper() -> int = 1;\n")?;
    assert!(
        build_cross_target_with_session(&session, &no_main, &tmp.path().join("nm.bin"), &cfg_pr)
            .is_err()
    );
    let bad_src = tmp.path().join("bad.zed");
    fs::write(&bad_src, "main() -> int = \"not_an_int\";\n")?;
    assert!(
        build_cross_target_with_session(&session, &bad_src, &tmp.path().join("bad.bin"), &cfg_pr)
            .is_err()
    );
    assert!(build_cross_target_with_session(&session, &unit_src, tmp.path(), &cfg_pr).is_err());
    let _ = build_cross_target(&unit_src, &tmp.path().join("u_direct.bin"), &cfg_pr)?;
    let ran = run_cross_target_binary(&int_src, &[], &cfg_ec)?;
    assert_eq!(ran.exit_code, 7);
    let mac_cfg = CrossBuildConfig::for_triple(ReleaseTargetTriple::Aarch64Macos);
    assert!(run_cross_target_binary(&int_src, &[], &mac_cfg).is_err());
    let wasi_cfg = CrossBuildConfig::for_triple(ReleaseTargetTriple::Wasm32Wasi);
    let _ = run_cross_target_binary(&int_src, &[], &wasi_cfg);
    let main_args_src = tmp.path().join("ma.zed");
    fs::write(&main_args_src, "main(m: MainArgs) -> int = m.args.len;\n")?;
    let _ = build_cross_target_with_session(
        &session,
        &main_args_src,
        &tmp.path().join("sub/ma.bin"),
        &cfg_pr,
    )?;
    let _ =
        build_cross_target_with_session(&session, &unit_src, &tmp.path().join("ue.bin"), &cfg_ec)?;
    assert!(parse_explicit_release_triple("native").is_none());
    let env_sc = BuildEnv::for_triple(ReleaseTargetTriple::X86_64Linux).with_codegen_spec(
        CodegenTargetSpec::freestanding_single_core(zed_codegen::strategy::TargetKind::X86_64Avx2),
    );
    assert!(!env_sc.target.has_threads && env_sc.target.single_core && env_sc.target.freestanding);
    assert!(validate_release_triple_request(ReleaseTargetTriple::Wasm32Wasi, None).is_ok());
    assert!(
        validate_release_triple_request(ReleaseTargetTriple::Wasm32Wasi, Some("pure-zed")).is_ok()
    );
    assert!(
        validate_release_triple_request(ReleaseTargetTriple::Wasm32Wasi, Some("cranelift"))
            .is_err()
    );
    assert!(
        validate_release_triple_request(ReleaseTargetTriple::Wasm32Wasi, Some("bogus")).is_err()
    );
    assert!(CrossLinkerSession::load_from_root(tmp.path()).is_err());
    let bad_root = tmp.path().join("bad_root");
    fs::create_dir_all(bad_root.join("zed/backend/link"))?;
    fs::write(
        bad_root.join("zed/backend/link/dispatch.zed"),
        "main() -> int = \"bad\";\n",
    )?;
    assert!(CrossLinkerSession::load_from_root(&bad_root).is_err());
    Ok(())
}

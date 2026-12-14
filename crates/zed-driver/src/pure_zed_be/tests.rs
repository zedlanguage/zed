//! Unit tests covering all pure-Zed backend error/edge paths, `agent_targets`
//! lifecycle/lookup invariants, harness generation, and ELF/Mach-O validators.

#![forbid(unsafe_code)]

use std::ffi::OsStr;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

use zed_codegen::{AotOutputMode, CodegenError, LinkerKind};
use zed_diag::TargetBlockerStage;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

use crate::DriverError;
use crate::agent_targets::{
    BACKEND_SPECS, BackendSpec, SEVEN_TARGETS, ToolchainReadiness, find_backend_spec,
    find_target_spec, validate_spec_pair, validate_target_with_toolchain,
};
use crate::oracle::TempDirGuard;
use crate::pure_zed_be::{
    PureZedArch, PureZedBeError, PureZedCompilerInfo, PureZedCompilerOrigin, PureZedConfig,
    PureZedEntryAbi, PureZedObjectFormat, PureZedObjectOutput, arm64, be_io,
    build_pure_zed_c_library, build_pure_zed_native_aot, cache, check_pure_zed_entry_frontend,
    compute_pure_zed_compiler_fingerprint, discover_or_build_pure_zed_compiler,
    discover_pure_zed_root, emit_pure_zed_object, link, run_pure_zed_native_binary,
};

fn full_tc() -> ToolchainReadiness {
    ToolchainReadiness {
        host_arch: "x86_64",
        host_os: "linux",
        active_linker: "ld.lld",
        lld: true,
        mold: false,
        cc: true,
        wasm_ld: true,
        mlir_opt: true,
        verilator: false,
    }
}

#[test]
fn agent_targets_pure_zed_release_matrix_and_synthetic_planned_backend() {
    let pz = find_backend_spec("pure-zed").unwrap();
    assert_eq!(pz.lifecycle, "release");
    assert_eq!(find_backend_spec("PURE-ZED").unwrap().id, "pure-zed");
    assert!(find_backend_spec("nonexistent").is_none());
    assert_eq!(find_target_spec("c_library").unwrap().id, "c-library");
    assert_eq!(find_target_spec("#CPU").unwrap().id, "cpu");
    assert!(BACKEND_SPECS.iter().all(|b| b.lifecycle == "release"));

    let tc = full_tc();
    assert!(validate_target_with_toolchain("cpu", Some("pure-zed"), &tc).is_ok());
    assert!(validate_target_with_toolchain("c-library", Some("pure-zed"), &tc).is_ok());
    assert!(validate_target_with_toolchain("cpu", Some("cranelift"), &tc).is_ok());
    assert!(validate_target_with_toolchain("cpu", Some("mlir-llvm"), &tc).is_ok());

    for (tgt, be, stage) in [
        (
            "wasm",
            Some("pure-zed"),
            TargetBlockerStage::BackendSelection,
        ),
        (
            "gpu",
            Some("pure-zed"),
            TargetBlockerStage::BackendSelection,
        ),
        ("cpu", Some("wami"), TargetBlockerStage::BackendSelection),
        (
            "cluster",
            Some("pure-zed"),
            TargetBlockerStage::Buildability,
        ),
        ("hdl", Some("pure-zed"), TargetBlockerStage::Buildability),
        ("mcu", Some("pure-zed"), TargetBlockerStage::Buildability),
    ] {
        let blk = validate_target_with_toolchain(tgt, be, &tc).unwrap_err();
        assert_eq!(blk.stage, stage, "wrong stage for ({tgt}, {be:?})");
    }

    // Cover defensive planned-backend guard in `validate_spec_pair`.
    let planned_be = BackendSpec {
        id: "future-be",
        lifecycle: "planned",
        role: "synthetic planned backend",
    };
    let cpu_spec = SEVEN_TARGETS.iter().find(|t| t.id == "cpu").unwrap();
    let clib_spec = SEVEN_TARGETS.iter().find(|t| t.id == "c-library").unwrap();
    let blk1 = validate_spec_pair(cpu_spec, &planned_be, &tc).unwrap_err();
    assert_eq!(blk1.stage, TargetBlockerStage::BackendSelection);
    let blk2 = validate_spec_pair(clib_spec, &planned_be, &tc).unwrap_err();
    assert_eq!(blk2.stage, TargetBlockerStage::BackendSelection);
    assert!(blk2.required_mode.is_some());

    // Missing `cc` blocks `("cpu", "pure-zed")` and `("c-library", "pure-zed")`.
    let mut no_cc = tc;
    no_cc.cc = false;
    assert_eq!(
        validate_target_with_toolchain("cpu", Some("pure-zed"), &no_cc)
            .unwrap_err()
            .stage,
        TargetBlockerStage::Toolchain
    );
    assert_eq!(
        validate_target_with_toolchain("c-library", Some("pure-zed"), &no_cc)
            .unwrap_err()
            .stage,
        TargetBlockerStage::Toolchain
    );
}

#[test]
fn pure_zed_root_fingerprint_override_and_format_guards() {
    assert_eq!(PureZedArch::X86_64.as_str(), "x86_64");
    assert_eq!(PureZedArch::Aarch64.as_str(), "aarch64");
    assert_eq!(PureZedObjectFormat::Elf64.as_str(), "elf64");
    assert_eq!(PureZedObjectFormat::MachO64.as_str(), "macho64");

    let root = discover_pure_zed_root().unwrap();
    let fp1 = compute_pure_zed_compiler_fingerprint(&root).unwrap();
    let fp2 = compute_pure_zed_compiler_fingerprint(&root).unwrap();
    assert_eq!(fp1, fp2);
    assert_eq!(fp1.len(), 64);

    // Explicit invalid ZED_PURE_ZED_ROOT fails closed.
    let tmp = TempDirGuard::new("bad_root").unwrap();
    let err = cache::discover_pure_zed_root_with_env(Some(tmp.dir.as_os_str())).unwrap_err();
    assert!(matches!(err, PureZedBeError::CompilerNotFound(_)));
    let ok_root = cache::discover_pure_zed_root_with_env(Some(root.as_os_str())).unwrap();
    assert_eq!(ok_root, root);
    let _ = cache::discover_pure_zed_root_with_env(Some(OsStr::new(""))).unwrap();

    // Missing/non-executable explicit override fails closed with zero fallback.
    let bad_bin = tmp.dir.join("not_a_compiler");
    fs::write(&bad_bin, b"not executable").unwrap();
    let cfg_bad = PureZedConfig {
        compiler_bin_override: Some(bad_bin.clone()),
        ..PureZedConfig::default()
    };
    assert!(matches!(
        discover_or_build_pure_zed_compiler(&cfg_bad),
        Err(PureZedBeError::CompilerNotFound(_))
    ));
    assert!(!cache::is_executable_file(&tmp.dir.join("absent")));

    // Unsupported target/format combinations fail closed.
    let ok_src = tmp.dir.join("ok.zed");
    fs::write(&ok_src, "main() -> int = 7;\n").unwrap();
    let bad_fmt = PureZedConfig {
        arch: PureZedArch::X86_64,
        object_format: PureZedObjectFormat::MachO64,
        ..PureZedConfig::default()
    };
    assert!(matches!(
        emit_pure_zed_object(&ok_src, &bad_fmt),
        Err(PureZedBeError::UnsupportedTargetFormat(_))
    ));
    let arm_exe = PureZedConfig {
        arch: PureZedArch::Aarch64,
        object_format: PureZedObjectFormat::Elf64,
        ..PureZedConfig::default()
    };
    assert!(matches!(
        build_pure_zed_native_aot(&ok_src, &tmp.dir.join("arm_exe"), &arm_exe),
        Err(PureZedBeError::UnsupportedTargetFormat(_))
    ));
    assert!(matches!(
        build_pure_zed_c_library(&ok_src, &tmp.dir.join("libarm.a"), &arm_exe),
        Err(PureZedBeError::UnsupportedTargetFormat(_))
    ));
}

#[test]
fn pure_zed_frontend_abi_harness_and_validators_cover_all_branches() {
    let tmp = TempDirGuard::new("fe_abi").unwrap();
    let cases = [
        (
            "int.zed",
            "main() -> int = 1;\n",
            Some(PureZedEntryAbi::ScalarInt),
        ),
        (
            "bool.zed",
            "main() -> bool = true;\n",
            Some(PureZedEntryAbi::ScalarBool),
        ),
        (
            "f64.zed",
            "main() -> f64 = 1.5;\n",
            Some(PureZedEntryAbi::ScalarF64),
        ),
        (
            "str.zed",
            "main() -> Utf8String = \"hi\";\n",
            Some(PureZedEntryAbi::Utf8Str),
        ),
        (
            "unit.zed",
            "main() -> () = ();\n",
            Some(PureZedEntryAbi::Unit),
        ),
        (
            "args.zed",
            "main(m: MainArgs) -> int { m.stdout <- \"ok\\n\"; 0 }\n",
            Some(PureZedEntryAbi::MainArgsExit),
        ),
        (
            "opaque.zed",
            "main() -> (int, int) = (1, 2);\n",
            Some(PureZedEntryAbi::Opaque),
        ),
        ("lib.zed", "helper(x: int) -> int = x + 1;\n", None),
    ];
    let cfg = PureZedConfig::default();
    for (name, src, want) in cases {
        let p = tmp.dir.join(name);
        fs::write(&p, src).unwrap();
        let sum = check_pure_zed_entry_frontend(&p, &cfg).unwrap();
        assert_eq!(sum.entry_abi, want, "wrong entry ABI for {name}");
    }

    // Frontend error & denied warning paths.
    let bad_src = tmp.dir.join("bad.zed");
    fs::write(&bad_src, "main() -> int = 10 div 0;\n").unwrap();
    assert!(matches!(
        check_pure_zed_entry_frontend(&bad_src, &cfg),
        Err(PureZedBeError::CompileFailed { .. })
    ));

    let bad_arity = tmp.dir.join("bad_arity.zed");
    fs::write(&bad_arity, "main(a: int, b: int) -> int = a + b;\n").unwrap();
    assert!(matches!(
        check_pure_zed_entry_frontend(&bad_arity, &cfg),
        Err(PureZedBeError::UnsupportedEntrySignature(_))
    ));

    // Cover every `render_entry_harness_c` branch.
    for abi in [
        PureZedEntryAbi::MainArgsExit,
        PureZedEntryAbi::ScalarInt,
        PureZedEntryAbi::ScalarBool,
        PureZedEntryAbi::ScalarF64,
        PureZedEntryAbi::Utf8Str,
        PureZedEntryAbi::Unit,
    ] {
        assert!(link::render_entry_harness_c(abi, AotOutputMode::PrintResult).is_ok());
        assert!(link::render_entry_harness_c(abi, AotOutputMode::Silent).is_ok());
    }
    assert!(link::render_entry_harness_c(PureZedEntryAbi::Opaque, AotOutputMode::Silent).is_ok());
    assert!(
        link::render_entry_harness_c(PureZedEntryAbi::ScalarInt, AotOutputMode::ExitCode).is_ok()
    );
    assert!(link::render_entry_harness_c(PureZedEntryAbi::Unit, AotOutputMode::ExitCode).is_ok());
    assert!(
        link::render_entry_harness_c(PureZedEntryAbi::MainArgsExit, AotOutputMode::ExitCode)
            .is_ok()
    );
    assert!(matches!(
        link::render_entry_harness_c(PureZedEntryAbi::Opaque, AotOutputMode::PrintResult),
        Err(PureZedBeError::UnsupportedEntrySignature(_))
    ));
    assert!(matches!(
        link::render_entry_harness_c(PureZedEntryAbi::ScalarF64, AotOutputMode::ExitCode),
        Err(PureZedBeError::UnsupportedEntrySignature(_))
    ));

    // Object/ELF/Mach-O validation negative controls.
    let dummy_info = PureZedCompilerInfo {
        compiler_bin: PathBuf::from("/bin/true"),
        origin: PureZedCompilerOrigin::EnvOverride,
        fingerprint: "env-override".to_owned(),
        rt_shim_path: None,
    };
    assert!(matches!(
        link::validate_x64_elf64_object(b"not-elf", &dummy_info),
        Err(PureZedBeError::ElfAuditFailed(_))
    ));
    let mut wrong_arch_elf = vec![0u8; 64];
    wrong_arch_elf[..4].copy_from_slice(b"\x7fELF");
    wrong_arch_elf[4] = 2;
    wrong_arch_elf[18..20].copy_from_slice(&183u16.to_le_bytes());
    assert!(matches!(
        link::validate_x64_elf64_object(&wrong_arch_elf, &dummy_info),
        Err(PureZedBeError::ElfAuditFailed(_))
    ));

    assert!(matches!(
        arm64::validate_arm64_object(vec![0u8; 16], PureZedObjectFormat::Elf64),
        Err(PureZedBeError::Arm64EmitFailed(_))
    ));
    let mut wrong_arm_elf = vec![0u8; 64];
    wrong_arm_elf[..4].copy_from_slice(b"\x7fELF");
    wrong_arm_elf[4] = 2;
    wrong_arm_elf[18..20].copy_from_slice(&62u16.to_le_bytes());
    assert!(matches!(
        arm64::validate_arm64_object(wrong_arm_elf, PureZedObjectFormat::Elf64),
        Err(PureZedBeError::Arm64EmitFailed(_))
    ));
    assert!(matches!(
        arm64::validate_arm64_object(vec![0u8; 8], PureZedObjectFormat::MachO64),
        Err(PureZedBeError::Arm64EmitFailed(_))
    ));
    assert!(matches!(
        arm64::validate_arm64_object(vec![0u8; 40], PureZedObjectFormat::MachO64),
        Err(PureZedBeError::Arm64EmitFailed(_))
    ));

    // Subprocess error branches: failing stub & missing output stub.
    assert!(matches!(
        link::invoke_hermetic_emit_obj(
            &PathBuf::from("/bin/false"),
            &tmp.dir,
            &bad_src,
            &tmp.dir.join("never.o"),
        ),
        Err(PureZedBeError::PureZedEmitFailed { .. })
    ));
    assert!(matches!(
        link::invoke_hermetic_emit_obj(
            &PathBuf::from("/bin/true"),
            &tmp.dir,
            &bad_src,
            &tmp.dir.join("missing.o"),
        ),
        Err(PureZedBeError::PureZedEmitFailed { .. })
    ));
    assert!(matches!(
        link::invoke_hermetic_emit_obj(
            &tmp.dir.join("no_such_bin"),
            &tmp.dir,
            &bad_src,
            &tmp.dir.join("missing.o"),
        ),
        Err(PureZedBeError::CompilerNotFound(_))
    ));
    assert!(matches!(
        link::execute_native_binary(&tmp.dir.join("no_such_exe"), &[]),
        Err(PureZedBeError::RunFailed(_))
    ));
    assert!(matches!(
        link::audit_standalone_elf_bytes(b"bad", Some(1024), true),
        Err(PureZedBeError::ElfAuditFailed(_))
    ));
    let empty_obj = PureZedObjectOutput {
        bytes: Vec::new(),
        arch: PureZedArch::X86_64,
        format: PureZedObjectFormat::Elf64,
        compiler_bin: None,
        compiler_origin: None,
        defined_symbols: Vec::new(),
        undefined_symbols: Vec::new(),
        text_bytes: 0,
        rodata_bytes: 0,
    };
    assert!(matches!(
        link::link_pure_zed_executable(
            &empty_obj,
            PureZedEntryAbi::ScalarInt,
            &tmp.dir.join("x"),
            &dummy_info,
            &PureZedConfig {
                linker: LinkerKind::SystemDriver,
                ..PureZedConfig::default()
            }
        ),
        Err(PureZedBeError::MissingEntry)
    ));
}

#[test]
fn pure_zed_error_helpers_elf_audits_arm64_extract_and_cache_edges() {
    let tmp = TempDirGuard::new("pz_edges").unwrap();

    // Cover `From<DriverError>`, `be_io`, `link_err`, and missing-file `DriverError` propagation.
    let io_err = std::io::Error::other("synthetic io error");
    assert!(matches!(be_io(io_err), PureZedBeError::Io(_)));
    let drv_err: PureZedBeError = DriverError::Io("synthetic driver io".to_owned()).into();
    assert!(matches!(drv_err, PureZedBeError::Driver(_)));
    assert!(matches!(
        link::link_err(CodegenError::Backend("synthetic".to_owned())),
        PureZedBeError::LinkFailed(_)
    ));

    let cfg = PureZedConfig::default();
    assert!(matches!(
        check_pure_zed_entry_frontend(&tmp.dir.join("missing.zed"), &cfg),
        Err(PureZedBeError::Driver(_))
    ));

    // Cover `deny_warnings` rejection (real warning with 0 errors!) and non-fn `main` identifier.
    let warn_src = tmp.dir.join("warn.zed");
    fs::write(
        &warn_src,
        "f(n: int, c: bool) -> int = loop i { initial x = 0; while i < n; if c { x' = 1; } else { x' = x; }; x };\nmain() -> int = f(2, true);\n",
    )
    .unwrap();
    assert!(check_pure_zed_entry_frontend(&warn_src, &cfg).is_ok());
    let deny_cfg = PureZedConfig {
        deny_warnings: true,
        ..PureZedConfig::default()
    };
    assert!(matches!(
        check_pure_zed_entry_frontend(&warn_src, &deny_cfg),
        Err(PureZedBeError::CompileFailed { .. })
    ));

    let param_main = tmp.dir.join("param_main.zed");
    fs::write(&param_main, "helper(main: int) -> int = main + 1;\n").unwrap();
    assert_eq!(
        check_pure_zed_entry_frontend(&param_main, &cfg)
            .unwrap()
            .entry_abi,
        None
    );

    // Cover `MissingEntry` on library file + error branches of `emit_pure_zed_object`,
    // `build_pure_zed_c_library`, and `run_pure_zed_native_binary`.
    assert!(matches!(
        build_pure_zed_native_aot(&param_main, &tmp.dir.join("lib_exe"), &cfg),
        Err(PureZedBeError::MissingEntry)
    ));
    let bad_src = tmp.dir.join("type_bad.zed");
    fs::write(&bad_src, "main() -> int = true;\n").unwrap();
    assert!(matches!(
        emit_pure_zed_object(&bad_src, &cfg),
        Err(PureZedBeError::CompileFailed { .. })
    ));
    let bad_override = PureZedConfig {
        compiler_bin_override: Some(tmp.dir.join("absent_bin")),
        ..PureZedConfig::default()
    };
    assert!(matches!(
        emit_pure_zed_object(&param_main, &bad_override),
        Err(PureZedBeError::CompilerNotFound(_))
    ));
    assert!(matches!(
        build_pure_zed_c_library(&bad_src, &tmp.dir.join("bad.a"), &cfg),
        Err(PureZedBeError::CompileFailed { .. })
    ));
    assert!(matches!(
        build_pure_zed_c_library(&param_main, &tmp.dir.join("bad.a"), &bad_override),
        Err(PureZedBeError::CompilerNotFound(_))
    ));
    let false_override = PureZedConfig {
        compiler_bin_override: Some(PathBuf::from("/bin/false")),
        ..PureZedConfig::default()
    };
    assert!(matches!(
        build_pure_zed_c_library(&param_main, &tmp.dir.join("bad.a"), &false_override),
        Err(PureZedBeError::PureZedEmitFailed { .. })
    ));
    assert!(matches!(
        run_pure_zed_native_binary(&bad_src, &[], &cfg),
        Err(PureZedBeError::CompileFailed { .. })
    ));

    // Cover `cache` root-not-found, nested `copy_tree_iterative`, and broken stage1 workspace.
    assert!(matches!(
        cache::discover_pure_zed_root_in_seeds(None, std::slice::from_ref(&tmp.dir)),
        Err(PureZedBeError::CompilerNotFound(_))
    ));
    let src_tree = tmp.dir.join("src_tree");
    fs::create_dir_all(src_tree.join("nested")).unwrap();
    fs::write(src_tree.join("nested/a.zed"), "f() -> int = 1;\n").unwrap();
    let dst_tree = tmp.dir.join("dst_tree");
    cache::copy_tree_io(&src_tree, &dst_tree).unwrap();
    assert!(dst_tree.join("nested/a.zed").is_file());

    let bad_stage1_ws = tmp.dir.join("bad_s1");
    fs::create_dir_all(bad_stage1_ws.join("stage1_driver")).unwrap();
    fs::write(
        bad_stage1_ws.join("stage1_driver/main.zed"),
        "main() -> int = true;\n",
    )
    .unwrap();
    assert!(matches!(
        cache::build_and_install_stage1(&bad_stage1_ws, &tmp.dir, &tmp.dir.join("s1_out"), &cfg),
        Err(PureZedBeError::CompileFailed { .. })
    ));

    // Cover `link::resolve_rt_shim_path` embedded fallback, `run_tool_checked` error,
    // stderr branch of `invoke_hermetic_emit_obj`, non-UTF-8 stdout/stderr in `execute_native_binary`,
    // and debug-bytes + RPATH rejection in `audit_standalone_elf_bytes`.
    let dummy_no_shim = PureZedCompilerInfo {
        compiler_bin: PathBuf::from("/bin/true"),
        origin: PureZedCompilerOrigin::EnvOverride,
        fingerprint: "env-override".to_owned(),
        rt_shim_path: None,
    };
    let fallback_shim = link::resolve_rt_shim_path(&dummy_no_shim, &tmp.dir).unwrap();
    assert!(fallback_shim.is_file());
    assert!(
        fs::read_to_string(&fallback_shim)
            .unwrap()
            .contains("s1_init_argv")
    );
    assert!(matches!(
        link::run_tool_checked(&mut Command::new("/bin/false")),
        Err(PureZedBeError::LinkFailed(_))
    ));

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let emit_err_sh = tmp.dir.join("emit_err.sh");
        fs::write(&emit_err_sh, "#!/bin/sh\necho 'boom stderr' >&2\nexit 2\n").unwrap();
        fs::set_permissions(&emit_err_sh, fs::Permissions::from_mode(0o755)).unwrap();
        let err = link::invoke_hermetic_emit_obj(
            &emit_err_sh,
            &tmp.dir,
            &param_main,
            &tmp.dir.join("x.o"),
        )
        .unwrap_err();
        assert!(matches!(
            err,
            PureZedBeError::PureZedEmitFailed { exit_code: 2, ref stderr } if stderr.contains("boom stderr")
        ));

        let bad_stdout_sh = tmp.dir.join("bad_stdout.sh");
        fs::write(&bad_stdout_sh, "#!/bin/sh\nprintf '\\377'\n").unwrap();
        fs::set_permissions(&bad_stdout_sh, fs::Permissions::from_mode(0o755)).unwrap();
        assert!(matches!(
            link::execute_native_binary(&bad_stdout_sh, &[]),
            Err(PureZedBeError::RunFailed(_))
        ));

        let bad_stderr_sh = tmp.dir.join("bad_stderr.sh");
        fs::write(&bad_stderr_sh, "#!/bin/sh\nprintf '\\377' >&2\n").unwrap();
        fs::set_permissions(&bad_stderr_sh, fs::Permissions::from_mode(0o755)).unwrap();
        assert!(matches!(
            link::execute_native_binary(&bad_stderr_sh, &[]),
            Err(PureZedBeError::RunFailed(_))
        ));
    }

    // Real ELF binaries compiled with `-g` (debug bytes) and `-Wl,-rpath,/tmp/bad` (RPATH).
    let tiny_c = tmp.dir.join("tiny.c");
    fs::write(&tiny_c, "int main(void) { return 0; }\n").unwrap();
    let dbg_exe = tmp.dir.join("dbg_exe");
    assert!(
        Command::new("cc")
            .args(["-g", "-O0", "-no-pie"])
            .arg(&tiny_c)
            .arg("-o")
            .arg(&dbg_exe)
            .status()
            .unwrap()
            .success()
    );
    assert!(matches!(
        link::audit_standalone_elf_file(&dbg_exe, None, true),
        Err(PureZedBeError::ElfAuditFailed(msg)) if msg.contains("debug bytes")
    ));

    let rpath_exe = tmp.dir.join("rpath_exe");
    assert!(
        Command::new("cc")
            .args(["-O2", "-no-pie", "-Wl,-rpath,/tmp/zed_forbidden_rpath"])
            .arg(&tiny_c)
            .arg("-o")
            .arg(&rpath_exe)
            .status()
            .unwrap()
            .success()
    );
    link::strip_elf_binary(&rpath_exe).unwrap();
    assert!(matches!(
        link::audit_standalone_elf_file(&rpath_exe, None, true),
        Err(PureZedBeError::ElfAuditFailed(msg)) if msg.contains("RPATH")
    ));

    // Cover `arm64::extract_u8_vec` across Array, PamSeq, wrong tag, non-int, and out-of-range byte,
    // plus `arm64::emit_pure_zed_arm64_object_from_suite` error paths and corrupt ELF/Mach-O headers.
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let b1 = OwnedWord::int(0x7f);
    let b2 = OwnedWord::int(0x45);
    let arr = ctx.heap.alloc_array_owned(&[&b1, &b2]).unwrap();
    assert_eq!(arm64::extract_u8_vec(&ctx, &arr).unwrap(), vec![0x7f, 0x45]);
    ctx.heap.release(arr).unwrap();

    let pvec = ctx.heap.alloc_pvec_owned(&[&b1, &b2]).unwrap();
    assert_eq!(
        arm64::extract_u8_vec(&ctx, &pvec).unwrap(),
        vec![0x7f, 0x45]
    );
    ctx.heap.release(pvec).unwrap();

    let wrong_tag = ctx.heap.alloc_rope_str_owned("abc").unwrap();
    assert!(arm64::extract_u8_vec(&ctx, &wrong_tag).is_err());
    ctx.heap.release(wrong_tag).unwrap();

    let non_int = OwnedWord::bool(true);
    let bad_elem_arr = ctx.heap.alloc_array_owned(&[&non_int]).unwrap();
    assert!(arm64::extract_u8_vec(&ctx, &bad_elem_arr).is_err());
    ctx.heap.release(bad_elem_arr).unwrap();

    let oob_int = OwnedWord::int(300);
    let oob_arr = ctx.heap.alloc_array_owned(&[&oob_int]).unwrap();
    assert!(arm64::extract_u8_vec(&ctx, &oob_arr).is_err());
    ctx.heap.release(oob_arr).unwrap();
    assert_eq!(ctx.heap.live_objects(), 0);

    let bad_suite = tmp.dir.join("bad_arm_suite.zed");
    fs::write(&bad_suite, "main() -> int = 1;\n").unwrap();
    assert!(matches!(
        arm64::emit_pure_zed_arm64_object_from_suite(&bad_suite, PureZedObjectFormat::Elf64),
        Err(PureZedBeError::Arm64EmitFailed(_))
    ));
    let parse_err_suite = tmp.dir.join("parse_err_suite.zed");
    fs::write(&parse_err_suite, "main( -> int = ;\n").unwrap();
    assert!(matches!(
        arm64::emit_pure_zed_arm64_object_from_suite(&parse_err_suite, PureZedObjectFormat::Elf64),
        Err(PureZedBeError::Arm64EmitFailed(_))
    ));
    let type_err_suite = tmp.dir.join("type_err_suite.zed");
    fs::write(&type_err_suite, "emit_suite_elf64() -> int = true;\n").unwrap();
    assert!(matches!(
        arm64::emit_pure_zed_arm64_object_from_suite(&type_err_suite, PureZedObjectFormat::Elf64),
        Err(PureZedBeError::Arm64EmitFailed(_))
    ));

    // Valid magic/arch prefix with truncated/corrupt section headers exercises `inspect_elf64` / `inspect_elf_summary` error path.
    let mut corrupt_arm_elf = vec![0u8; 64];
    corrupt_arm_elf[..4].copy_from_slice(b"\x7fELF");
    corrupt_arm_elf[4] = 2;
    corrupt_arm_elf[18..20].copy_from_slice(&183u16.to_le_bytes());
    assert!(matches!(
        arm64::validate_arm64_object(corrupt_arm_elf, PureZedObjectFormat::Elf64),
        Err(PureZedBeError::Arm64EmitFailed(_))
    ));
    let mut corrupt_arm_macho = vec![0u8; 56];
    corrupt_arm_macho[0..4].copy_from_slice(&0xFEED_FACFu32.to_le_bytes());
    corrupt_arm_macho[4..8].copy_from_slice(&0x0100_000Cu32.to_le_bytes());
    corrupt_arm_macho[12..16].copy_from_slice(&1u32.to_le_bytes());
    corrupt_arm_macho[16..20].copy_from_slice(&1u32.to_le_bytes());
    corrupt_arm_macho[20..24].copy_from_slice(&24u32.to_le_bytes());
    corrupt_arm_macho[32..36].copy_from_slice(&2u32.to_le_bytes()); // LC_SYMTAB
    corrupt_arm_macho[36..40].copy_from_slice(&24u32.to_le_bytes());
    corrupt_arm_macho[40..44].copy_from_slice(&9999u32.to_le_bytes());
    corrupt_arm_macho[44..48].copy_from_slice(&10u32.to_le_bytes());
    assert!(matches!(
        arm64::validate_arm64_object(corrupt_arm_macho, PureZedObjectFormat::MachO64),
        Err(PureZedBeError::Arm64EmitFailed(_))
    ));

    // Fast (< 1s) end-to-end cache lifecycle test over a real minimal selfhost root:
    // exercises `stage_combined_compiler_workspace`, `build_and_install_stage1`,
    // `BuiltStage1 -> CachedStage1`, and `bootstrap_and_install_stage2` (`BootstrappedStage2 -> CachedStage2`).
    let real_root = discover_pure_zed_root().unwrap();
    let mini_root = tmp.dir.join("mini_root");
    for pkg in ["span", "intern", "hash", "ds", "syntax", "stage1_driver"] {
        fs::create_dir_all(mini_root.join("zed/selfhost").join(pkg)).unwrap();
    }
    fs::create_dir_all(mini_root.join("zed/backend/x64_full")).unwrap();
    fs::create_dir_all(mini_root.join("zed/backend/arm64_full")).unwrap();
    fs::write(
        mini_root.join("zed/selfhost/stage1_driver/zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )
    .unwrap();
    fs::copy(
        real_root.join("zed/selfhost/stage1_driver/rt_shim.c"),
        mini_root.join("zed/selfhost/stage1_driver/rt_shim.c"),
    )
    .unwrap();
    fs::write(
        mini_root.join("zed/selfhost/stage1_driver/main.zed"),
        "main(m: MainArgs) -> int = 0;\n",
    )
    .unwrap();
    fs::write(
        mini_root.join("zed/backend/x64_full/elf64.zed"),
        "x64_stub() -> int = 1;\n",
    )
    .unwrap();
    fs::write(
        mini_root.join("zed/backend/arm64_full/suite.zed"),
        "arm_stub() -> int = 1;\n",
    )
    .unwrap();

    let mini_cache = tmp.dir.join("mini_cache");
    let mini_s1_cfg = PureZedConfig {
        cache_dir: Some(mini_cache.clone()),
        bootstrap_stage2: false,
        ..PureZedConfig::default()
    };
    let s1_built = cache::discover_or_build_compiler_at_root(&mini_root, &mini_s1_cfg).unwrap();
    assert_eq!(s1_built.origin, PureZedCompilerOrigin::BuiltStage1);
    let s1_cached = cache::discover_or_build_compiler_at_root(&mini_root, &mini_s1_cfg).unwrap();
    assert_eq!(s1_cached.origin, PureZedCompilerOrigin::CachedStage1);
    assert_eq!(s1_cached.compiler_bin, s1_built.compiler_bin);

    // Swap `stage1-<fp>` in `mini_cache` with the real cached pure-Zed compiler so
    // `bootstrap_and_install_stage2` runs real hermetic `emit-obj` + C99 link + strip + audit in < 0.3s!
    let real_s2 = discover_or_build_pure_zed_compiler(&PureZedConfig {
        bootstrap_stage2: true,
        ..PureZedConfig::default()
    })
    .unwrap();
    fs::copy(&real_s2.compiler_bin, &s1_built.compiler_bin).unwrap();
    let mini_s2_cfg = PureZedConfig {
        cache_dir: Some(mini_cache),
        bootstrap_stage2: true,
        verify_stage3_fixpoint: false,
        ..PureZedConfig::default()
    };
    let s2_boot = cache::discover_or_build_compiler_at_root(&mini_root, &mini_s2_cfg).unwrap();
    assert_eq!(s2_boot.origin, PureZedCompilerOrigin::BootstrappedStage2);
    let s2_cached = cache::discover_or_build_compiler_at_root(&mini_root, &mini_s2_cfg).unwrap();
    assert_eq!(s2_cached.origin, PureZedCompilerOrigin::CachedStage2);
    assert_eq!(s2_cached.compiler_bin, s2_boot.compiler_bin);

    // Additional targeted failure/branch coverage for `cache`, `link`, and `arm64`.
    assert!(matches!(
        cache::discover_pure_zed_root_in_seeds(None, &[tmp.dir.join("nonexistent_seed")]),
        Err(PureZedBeError::CompilerNotFound(_))
    ));
    assert!(cache::compute_pure_zed_compiler_fingerprint(&tmp.dir).is_err());
    assert!(cache::stage_combined_compiler_workspace(&tmp.dir).is_err());
    assert!(cache::copy_tree_io(&tmp.dir.join("absent_src"), &tmp.dir.join("out")).is_err());
    let regular_file = tmp.dir.join("regular_file");
    fs::write(&regular_file, b"x").unwrap();
    assert!(cache::copy_tree_io(&src_tree, &regular_file).is_err());
    assert!(
        cache::discover_or_build_compiler_at_root(
            &mini_root,
            &PureZedConfig {
                cache_dir: Some(regular_file.clone()),
                ..PureZedConfig::default()
            }
        )
        .is_err()
    );

    // SystemDriver linker branch in `bootstrap_and_install_stage2` + error branches.
    let mini_sys_cache = tmp.dir.join("mini_sys_cache");
    fs::create_dir_all(&mini_sys_cache).unwrap();
    let mini_fp = compute_pure_zed_compiler_fingerprint(&mini_root).unwrap();
    let sys_s1 = mini_sys_cache.join(format!("stage1-{}", &mini_fp[..16]));
    fs::copy(&real_s2.compiler_bin, &sys_s1).unwrap();
    let sys_s2_cfg = PureZedConfig {
        cache_dir: Some(mini_sys_cache.clone()),
        bootstrap_stage2: true,
        verify_stage3_fixpoint: false,
        linker: LinkerKind::SystemDriver,
        ..PureZedConfig::default()
    };
    assert_eq!(
        cache::discover_or_build_compiler_at_root(&mini_root, &sys_s2_cfg)
            .unwrap()
            .origin,
        PureZedCompilerOrigin::BootstrappedStage2
    );
    let mini_ws_staged = cache::stage_combined_compiler_workspace(&mini_root).unwrap();
    assert!(
        cache::bootstrap_and_install_stage2(
            &PathBuf::from("/bin/false"),
            &mini_ws_staged.dir,
            &mini_root.join("zed/selfhost/stage1_driver/rt_shim.c"),
            &mini_sys_cache,
            &tmp.dir.join("never_s2"),
            &sys_s2_cfg,
        )
        .is_err()
    );
    let bad_c_shim = tmp.dir.join("bad_shim.c");
    fs::write(&bad_c_shim, "int ???;\n").unwrap();
    assert!(
        cache::bootstrap_and_install_stage2(
            &real_s2.compiler_bin,
            &mini_ws_staged.dir,
            &bad_c_shim,
            &mini_sys_cache,
            &tmp.dir.join("never_s2_link"),
            &sys_s2_cfg,
        )
        .is_err()
    );

    // `link` error and SystemDriver/unstripped branches.
    assert!(link::emit_x64_object_hermetic(&tmp.dir.join("absent.zed"), &dummy_no_shim).is_err());
    let mut bad_x64_elf = vec![0u8; 64];
    bad_x64_elf[..4].copy_from_slice(b"\x7fELF");
    bad_x64_elf[4] = 2;
    bad_x64_elf[18..20].copy_from_slice(&62u16.to_le_bytes());
    assert!(link::validate_x64_elf64_object(&bad_x64_elf, &dummy_no_shim).is_err());

    let corrupt_obj = PureZedObjectOutput {
        bytes: b"not-an-object".to_vec(),
        arch: PureZedArch::X86_64,
        format: PureZedObjectFormat::Elf64,
        compiler_bin: None,
        compiler_origin: None,
        defined_symbols: vec!["zed_main".to_owned()],
        undefined_symbols: vec!["s1_alloc".to_owned()],
        text_bytes: 0,
        rodata_bytes: 0,
    };
    assert!(
        link::link_pure_zed_executable(
            &corrupt_obj,
            PureZedEntryAbi::Opaque,
            &tmp.dir.join("opaque_exe"),
            &dummy_no_shim,
            &cfg,
        )
        .is_err()
    );
    assert!(
        link::link_pure_zed_executable(
            &corrupt_obj,
            PureZedEntryAbi::ScalarInt,
            &regular_file.join("sub/exe"),
            &dummy_no_shim,
            &cfg,
        )
        .is_err()
    );
    assert!(
        link::link_pure_zed_executable(
            &corrupt_obj,
            PureZedEntryAbi::ScalarInt,
            &tmp.dir.join("corrupt_exe"),
            &dummy_no_shim,
            &cfg,
        )
        .is_err()
    );
    assert!(link::audit_standalone_elf_file(&tmp.dir.join("absent_elf"), None, true).is_err());
    assert!(link::audit_standalone_elf_file(&rpath_exe, Some(16), false).is_err());
    assert!(
        link::build_c_library_artifact(
            &corrupt_obj,
            &regular_file.join("x.o"),
            &dummy_no_shim,
            &cfg
        )
        .is_err()
    );
    let dir_o = tmp.dir.join("dir_as.o");
    let dir_a = tmp.dir.join("dir_as.a");
    fs::create_dir_all(&dir_o).unwrap();
    fs::create_dir_all(&dir_a).unwrap();
    assert!(link::build_c_library_artifact(&corrupt_obj, &dir_o, &dummy_no_shim, &cfg).is_err());
    assert!(link::build_c_library_artifact(&corrupt_obj, &dir_a, &dummy_no_shim, &cfg).is_err());
    assert!(
        link::build_c_library_artifact(&corrupt_obj, &tmp.dir.join("bad.so"), &dummy_no_shim, &cfg)
            .is_err()
    );
    let bad_shim_info = PureZedCompilerInfo {
        compiler_bin: real_s2.compiler_bin.clone(),
        origin: PureZedCompilerOrigin::EnvOverride,
        fingerprint: "env-override".to_owned(),
        rt_shim_path: Some(bad_c_shim),
    };
    assert!(
        link::build_static_archive(&corrupt_obj, &tmp.dir.join("bad_shim.a"), &bad_shim_info)
            .is_err()
    );
    assert!(link::run_tool_checked(&mut Command::new("/nonexistent_tool_xyz")).is_err());
    assert!(link::strip_elf_binary(&tiny_c).is_err());

    let unstripped_src = tmp.dir.join("unstripped.zed");
    fs::write(&unstripped_src, "main() -> int = 123;\n").unwrap();
    let unstripped_cfg = PureZedConfig {
        compiler_bin_override: Some(real_s2.compiler_bin),
        strip: false,
        linker: LinkerKind::SystemDriver,
        ..PureZedConfig::default()
    };
    let built_unstripped = build_pure_zed_native_aot(
        &unstripped_src,
        &tmp.dir.join("unstripped_exe"),
        &unstripped_cfg,
    )
    .unwrap();
    assert!(!built_unstripped.stripped);
    let ran = run_pure_zed_native_binary(&unstripped_src, &[], &unstripped_cfg).unwrap();
    assert_eq!(ran.stdout.trim(), "123");
    assert_eq!(ran.exit_code, 0);
    let obj_ok = emit_pure_zed_object(&unstripped_src, &unstripped_cfg).unwrap();
    assert!(obj_ok.bytes.len() >= 64);
    assert!(
        build_pure_zed_c_library(&unstripped_src, &tmp.dir.join("u.o"), &unstripped_cfg)
            .unwrap()
            .size_bytes
            > 0
    );
    assert!(
        build_pure_zed_c_library(&unstripped_src, &tmp.dir.join("u.a"), &unstripped_cfg)
            .unwrap()
            .size_bytes
            > 0
    );
    assert!(
        build_pure_zed_c_library(&unstripped_src, &tmp.dir.join("u.so"), &unstripped_cfg)
            .unwrap()
            .size_bytes
            > 0
    );
    assert!(link::resolve_rt_shim_path(&dummy_no_shim, &regular_file).is_err());
    assert!(link::write_temp_file(&dir_o, b"x").is_err());
    assert!(
        arm64::emit_pure_zed_arm64_object_with_env(
            Some(tmp.dir.as_os_str()),
            PureZedObjectFormat::Elf64,
        )
        .is_err()
    );

    // Extra `cache` branch coverage: missing `x64_full`, non-`.zed` files, `TempDirGuard::in_base` errors,
    // rename-over-directory errors, broken `main.zed` in `discover_or_build_compiler_at_root`, and `stage1_port_caps(&[""])`.
    let _ = cache::stage1_port_caps(&[""]);
    fs::write(mini_root.join("zed/selfhost/span/README.txt"), "note").unwrap();
    fs::write(mini_root.join("zed/backend/x64_full/README.txt"), "note").unwrap();
    let _ = compute_pure_zed_compiler_fingerprint(&mini_root).unwrap();
    let _ = cache::stage_combined_compiler_workspace(&mini_root).unwrap();

    let no_x64_root = tmp.dir.join("no_x64_root");
    for pkg in ["span", "intern", "hash", "ds", "syntax", "stage1_driver"] {
        fs::create_dir_all(no_x64_root.join("zed/selfhost").join(pkg)).unwrap();
    }
    fs::write(
        no_x64_root.join("zed/selfhost/stage1_driver/zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )
    .unwrap();
    assert!(compute_pure_zed_compiler_fingerprint(&no_x64_root).is_err());
    assert!(cache::stage_combined_compiler_workspace(&no_x64_root).is_err());
    assert!(cache::discover_or_build_compiler_at_root(&no_x64_root, &cfg).is_err());

    let missing_span_root = tmp.dir.join("missing_span_root");
    fs::create_dir_all(missing_span_root.join("zed/selfhost/stage1_driver")).unwrap();
    fs::write(
        missing_span_root.join("zed/selfhost/stage1_driver/zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )
    .unwrap();
    assert!(cache::stage_combined_compiler_workspace(&missing_span_root).is_err());

    let no_manifest_root = tmp.dir.join("no_manifest_root");
    for pkg in ["span", "intern", "hash", "ds", "syntax", "stage1_driver"] {
        fs::create_dir_all(no_manifest_root.join("zed/selfhost").join(pkg)).unwrap();
    }
    fs::create_dir_all(no_manifest_root.join("zed/backend/x64_full")).unwrap();
    assert!(
        cache::discover_or_build_compiler_at_root(
            &no_manifest_root,
            &PureZedConfig {
                cache_dir: Some(tmp.dir.join("nm_cache")),
                ..PureZedConfig::default()
            }
        )
        .is_err()
    );

    let broken_s1_root = tmp.dir.join("broken_s1_root");
    cache::copy_tree_io(&mini_root, &broken_s1_root).unwrap();
    fs::write(
        broken_s1_root.join("zed/selfhost/stage1_driver/main.zed"),
        "main() -> int = true;\n",
    )
    .unwrap();
    assert!(
        cache::discover_or_build_compiler_at_root(
            &broken_s1_root,
            &PureZedConfig {
                cache_dir: Some(tmp.dir.join("bs1_cache")),
                ..PureZedConfig::default()
            }
        )
        .is_err()
    );
    let broken_s2_cache = tmp.dir.join("bs2_cache");
    fs::create_dir_all(&broken_s2_cache).unwrap();
    let mini_fp2 = compute_pure_zed_compiler_fingerprint(&mini_root).unwrap();
    fs::copy(
        "/bin/false",
        broken_s2_cache.join(format!("stage1-{}", &mini_fp2[..16])),
    )
    .unwrap();
    assert!(
        cache::discover_or_build_compiler_at_root(
            &mini_root,
            &PureZedConfig {
                cache_dir: Some(broken_s2_cache),
                bootstrap_stage2: true,
                ..PureZedConfig::default()
            }
        )
        .is_err()
    );
    assert!(
        cache::build_and_install_stage1(
            &mini_ws_staged.dir,
            &regular_file,
            &tmp.dir.join("x"),
            &cfg
        )
        .is_err()
    );
    assert!(cache::build_and_install_stage1(&mini_ws_staged.dir, &tmp.dir, &dir_o, &cfg).is_err());
    assert!(
        cache::bootstrap_and_install_stage2(
            unstripped_cfg.compiler_bin_override.as_ref().unwrap(),
            &mini_ws_staged.dir,
            &mini_root.join("zed/selfhost/stage1_driver/rt_shim.c"),
            &regular_file,
            &tmp.dir.join("x"),
            &cfg,
        )
        .is_err()
    );
    assert!(
        cache::bootstrap_and_install_stage2(
            unstripped_cfg.compiler_bin_override.as_ref().unwrap(),
            &mini_ws_staged.dir,
            &mini_root.join("zed/selfhost/stage1_driver/rt_shim.c"),
            &tmp.dir,
            &dir_o,
            &cfg,
        )
        .is_err()
    );

    // `arm64` happy + remaining error paths (`emit_pure_zed_arm64_object`, `extract_u8_vec` on immediate int,
    // `check_no_rc_leak`, missing file, arity mismatch).
    assert!(arm64::extract_u8_vec(&ctx, &OwnedWord::int(7)).is_err());
    assert!(arm64::check_no_rc_leak(0).is_ok());
    assert!(arm64::check_no_rc_leak(1).is_err());
    assert!(
        arm64::emit_pure_zed_arm64_object_from_suite(
            &tmp.dir.join("absent_suite.zed"),
            PureZedObjectFormat::Elf64,
        )
        .is_err()
    );
    let arity_suite = tmp.dir.join("arity_suite.zed");
    fs::write(&arity_suite, "emit_suite_elf64(x: int) -> [int] = [x];\n").unwrap();
    assert!(
        arm64::emit_pure_zed_arm64_object_from_suite(&arity_suite, PureZedObjectFormat::Elf64)
            .is_err()
    );
    assert!(arm64::emit_pure_zed_arm64_object(PureZedObjectFormat::Elf64).is_ok());
    assert!(arm64::emit_pure_zed_arm64_object(PureZedObjectFormat::MachO64).is_ok());
    assert!(
        emit_pure_zed_object(
            &unstripped_src,
            &PureZedConfig {
                arch: PureZedArch::Aarch64,
                object_format: PureZedObjectFormat::Elf64,
                ..PureZedConfig::default()
            }
        )
        .is_ok()
    );
}

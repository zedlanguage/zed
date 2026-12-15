//! Unit tests covering pure-Zed target/backend matrices, root discovery, entry ABI
//! detection, C99 harness synthesis, and ELF/Mach-O validators.

#![forbid(unsafe_code)]

use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_codegen::{AotOutputMode, LinkerKind};
use zed_diag::TargetBlockerStage;

use crate::agent_targets::{
    BACKEND_SPECS, BackendSpec, SEVEN_TARGETS, ToolchainReadiness, find_backend_spec,
    find_target_spec, validate_spec_pair, validate_target_with_toolchain,
};
use crate::oracle::TempDirGuard;
use crate::pure_zed_be::private_dir::seed_verified_cached_binary_io;
use crate::pure_zed_be::{
    ENV_PURE_BE_ROOT_ALIAS, ENV_PURE_ZED_ALLOW_CWD_ROOT, ENV_PURE_ZED_BACKEND_BIN,
    ENV_PURE_ZED_CACHE_DIR, ENV_PURE_ZED_ROOT, ENV_PURE_ZED_RT_SHIM, PureZedArch, PureZedBeError,
    PureZedCompilerInfo, PureZedCompilerOrigin, PureZedConfig, PureZedEntryAbi,
    PureZedObjectFormat, PureZedObjectOutput, arm64, build_pure_zed_c_library,
    build_pure_zed_native_aot, cache, check_pure_zed_entry_frontend,
    compute_pure_zed_compiler_fingerprint, discover_or_build_pure_zed_compiler,
    discover_pure_zed_root, emit_pure_zed_object, link,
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

    let tmp = TempDirGuard::new("bad_root").unwrap();
    let err = cache::discover_pure_zed_root_with_env(Some(tmp.dir.as_os_str())).unwrap_err();
    assert!(matches!(err, PureZedBeError::CompilerNotFound(_)));
    let ok_root = cache::discover_pure_zed_root_with_env(Some(root.as_os_str())).unwrap();
    assert_eq!(ok_root, root);
    let _ = cache::discover_pure_zed_root_with_env(Some(OsStr::new(""))).unwrap();

    let bad_bin = tmp.dir.join("not_a_compiler");
    fs::write(&bad_bin, b"not executable").unwrap();
    let cfg_bad = PureZedConfig {
        compiler_bin_override: Some(bad_bin),
        ..PureZedConfig::default()
    };
    assert!(matches!(
        discover_or_build_pure_zed_compiler(&cfg_bad),
        Err(PureZedBeError::CompilerNotFound(_))
    ));
    assert!(!cache::is_executable_file(&tmp.dir.join("absent")));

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

const PZ_ENV_CHILD_MODE: &str = "ZED_PZ_CACHE_LINK_CHILD_MODE";

fn run_pz_env_child(mode: &str) -> Result<(), Box<dyn std::error::Error>> {
    let cfg = PureZedConfig::default();
    match mode {
        "root_and_discover" => {
            let root = discover_pure_zed_root()?;
            assert!(root.join("zed/selfhost/stage1_driver/main.zed").is_file());
            assert!(cache::resolve_and_ensure_cache_dir(&cfg)?.is_dir());
            let info = discover_or_build_pure_zed_compiler(&cfg)?;
            assert_eq!(info.origin, PureZedCompilerOrigin::CachedStage1);
            let stub_obj = PureZedObjectOutput {
                bytes: vec![0x7f, b'E', b'L', b'F'],
                arch: PureZedArch::X86_64,
                format: PureZedObjectFormat::Elf64,
                compiler_bin: None,
                compiler_origin: None,
                defined_symbols: vec!["zed_main".to_owned()],
                undefined_symbols: Vec::new(),
                text_bytes: 0,
                rodata_bytes: 0,
            };
            let out =
                link::build_c_library_artifact(&stub_obj, Path::new("bare_clib.o"), &info, &cfg)?;
            assert_eq!(out.size_bytes, 4);
        }
        "alias_and_bin_override" => {
            let root = discover_pure_zed_root()?;
            assert!(root.join("zed/backend/x64_full/elf64.zed").is_file());
            let info = discover_or_build_pure_zed_compiler(&cfg)?;
            assert_eq!(info.origin, PureZedCompilerOrigin::EnvOverride);
            assert!(info.rt_shim_path.is_some());
        }
        "blocked_env_fallbacks" => {
            assert!(discover_or_build_pure_zed_compiler(&cfg).is_err());
            let fb = cache::resolve_cache_dir_with(&cfg, None);
            assert!(fb.ends_with("zed-pure-be-cache"));
            assert!(cache::resolve_and_ensure_cache_dir(&cfg).is_err());
            let ov = cache::resolve_explicit_override_with(std::env::current_exe()?, None)?;
            assert!(ov.rt_shim_path.is_none());
        }
        other => return Err(format!("unknown child mode `{other}`").into()),
    }
    Ok(())
}

#[test]
fn pure_zed_cache_and_link_env_subproc() -> Result<(), Box<dyn std::error::Error>> {
    if let Ok(mode) = std::env::var(PZ_ENV_CHILD_MODE) {
        return run_pz_env_child(&mode);
    }
    let tmp = TempDirGuard::new("pz_env_sub")?;
    let (work_dir, mini_root) = (tmp.dir.join("work"), tmp.dir.join("mini_root"));
    fs::create_dir_all(&work_dir)?;
    for pkg in ["span", "intern", "hash", "ds", "syntax", "stage1_driver"] {
        fs::create_dir_all(mini_root.join("zed/selfhost").join(pkg))?;
    }
    fs::create_dir_all(mini_root.join("zed/backend/x64_full"))?;
    fs::create_dir_all(mini_root.join("zed/backend/arm64_full"))?;
    for (rel, body) in [
        (
            "zed/selfhost/stage1_driver/zed.manifest",
            "version = \"0.1.0\";\n",
        ),
        ("zed/selfhost/stage1_driver/rt_shim.c", "/* shim */\n"),
        (
            "zed/selfhost/stage1_driver/main.zed",
            "main() -> int = 0;\n",
        ),
        ("zed/backend/x64_full/elf64.zed", "x64() -> int = 1;\n"),
        ("zed/backend/arm64_full/suite.zed", "arm() -> int = 1;\n"),
    ] {
        fs::write(mini_root.join(rel), body)?;
    }

    let exe = std::env::current_exe()?;
    let fp = compute_pure_zed_compiler_fingerprint(&mini_root)?;
    let seeded_cache = tmp.dir.join("seeded_cache");
    let s1_seed = seeded_cache.join(format!("stage1-{}", &fp[..16]));
    seed_verified_cached_binary_io(&exe, &s1_seed)?;
    let (blocker, shim_file) = (tmp.dir.join("blocker_file"), tmp.dir.join("custom_shim.c"));
    fs::write(&blocker, b"not-a-dir")?;
    fs::write(&shim_file, "/* custom */\n")?;

    let spawn = |mode: &str, envs: &[(&str, &OsStr)]| -> Result<(), Box<dyn std::error::Error>> {
        let mut cmd = Command::new(&exe);
        cmd.arg("pure_zed_cache_and_link_env_subproc")
            .current_dir(&work_dir)
            .env(PZ_ENV_CHILD_MODE, mode);
        for key in [
            ENV_PURE_ZED_ROOT,
            ENV_PURE_BE_ROOT_ALIAS,
            ENV_PURE_ZED_ALLOW_CWD_ROOT,
            ENV_PURE_ZED_BACKEND_BIN,
            ENV_PURE_ZED_CACHE_DIR,
            ENV_PURE_ZED_RT_SHIM,
        ] {
            cmd.env_remove(key);
        }
        for &(k, v) in envs {
            cmd.env(k, v);
        }
        let out = cmd.output()?;
        let so = String::from_utf8_lossy(&out.stdout);
        let se = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success() && so.contains("1 passed"),
            "child `{mode}`:\n{so}\n{se}"
        );
        Ok(())
    };

    spawn(
        "root_and_discover",
        &[
            (ENV_PURE_ZED_ROOT, mini_root.as_os_str()),
            (ENV_PURE_ZED_ALLOW_CWD_ROOT, OsStr::new("1")),
            (ENV_PURE_ZED_CACHE_DIR, seeded_cache.as_os_str()),
        ],
    )?;
    spawn(
        "alias_and_bin_override",
        &[
            (ENV_PURE_ZED_ROOT, OsStr::new("")),
            (ENV_PURE_BE_ROOT_ALIAS, mini_root.as_os_str()),
            (ENV_PURE_ZED_ALLOW_CWD_ROOT, OsStr::new("0")),
            (ENV_PURE_ZED_BACKEND_BIN, exe.as_os_str()),
            (ENV_PURE_ZED_RT_SHIM, shim_file.as_os_str()),
        ],
    )?;
    spawn(
        "blocked_env_fallbacks",
        &[
            (ENV_PURE_ZED_ROOT, blocker.as_os_str()),
            ("XDG_RUNTIME_DIR", blocker.as_os_str()),
            ("XDG_CACHE_HOME", blocker.as_os_str()),
            ("HOME", blocker.as_os_str()),
            ("TMPDIR", blocker.as_os_str()),
        ],
    )?;
    Ok(())
}

//! Security and error-path tests for `pure_zed_be` per-user `0700` caching, BLAKE3
//! sidecar verification, narrowed `stage1` capabilities, symlink cycle detection,
//! trusted-root discovery precedence, and ARM64/error helpers.

#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};

use zed_codegen::CodegenError;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

use crate::DriverError;
use crate::oracle::TempDirGuard;
use crate::pure_zed_be::private_dir::{binary_sidecar_path, ensure_private_dir};
use crate::pure_zed_be::{
    PureZedBeError, PureZedConfig, PureZedObjectFormat, arm64, be_io, build_pure_zed_c_library,
    build_pure_zed_native_aot, cache, check_pure_zed_entry_frontend,
    compute_pure_zed_compiler_fingerprint, discover_pure_zed_root, emit_pure_zed_object, link,
    run_pure_zed_native_binary,
};

fn build_minimal_valid_root(base: &Path, marker: &str) {
    for pkg in ["span", "intern", "hash", "ds", "syntax", "stage1_driver"] {
        fs::create_dir_all(base.join("zed/selfhost").join(pkg)).unwrap();
    }
    fs::create_dir_all(base.join("zed/backend/x64_full")).unwrap();
    fs::create_dir_all(base.join("zed/backend/arm64_full")).unwrap();
    fs::write(
        base.join("zed/selfhost/stage1_driver/zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )
    .unwrap();
    fs::write(
        base.join("zed/selfhost/stage1_driver/rt_shim.c"),
        format!("/* {marker} */\n"),
    )
    .unwrap();
    fs::write(
        base.join("zed/selfhost/stage1_driver/main.zed"),
        "main(m: MainArgs) -> int = 0;\n",
    )
    .unwrap();
    fs::write(
        base.join("zed/backend/x64_full/elf64.zed"),
        "x64_stub() -> int = 1;\n",
    )
    .unwrap();
    fs::write(
        base.join("zed/backend/arm64_full/suite.zed"),
        concat!(
            "emit_suite_elf64() -> [int] = [\n",
            "  127, 69, 76, 70, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,\n",
            "  1, 0, 183, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,\n",
            "  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,\n",
            "  0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0,\n",
            "];\n",
            "emit_suite_macho64() -> [int] = [\n",
            "  207, 250, 237, 254, 12, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0,\n",
            "  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,\n",
            "];\n",
        ),
    )
    .unwrap();
}

#[test]
fn pure_zed_error_helpers_elf_audits_and_arm64_extract() {
    let tmp = TempDirGuard::new("pz_edges").unwrap();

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

    let warn_src = tmp.dir.join("warn.zed");
    fs::write(
        &warn_src,
        concat!(
            "f(n: int, c: bool) -> int = loop i { initial x = 0; while i < n; ",
            "if c { x' = 1; } else { x' = x; }; x };\n",
            "main() -> int = f(2, true);\n",
        ),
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

        for (name, script) in [
            ("bad_stdout.sh", "#!/bin/sh\nprintf '\\377'\n"),
            ("bad_stderr.sh", "#!/bin/sh\nprintf '\\377' >&2\n"),
        ] {
            let p = tmp.dir.join(name);
            fs::write(&p, script).unwrap();
            fs::set_permissions(&p, fs::Permissions::from_mode(0o755)).unwrap();
            assert!(matches!(
                link::execute_native_binary(&p, &[]),
                Err(PureZedBeError::RunFailed(_))
            ));
        }
    }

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
    assert!(arm64::extract_u8_vec(&ctx, &OwnedWord::int(7)).is_err());
    assert_eq!(ctx.heap.live_objects(), 0);
    assert!(arm64::check_no_rc_leak(0).is_ok());
    assert!(arm64::check_no_rc_leak(1).is_err());

    for (name, src) in [
        ("bad_arm_suite.zed", "main() -> int = 1;\n"),
        ("parse_err_suite.zed", "main( -> int = ;\n"),
        ("type_err_suite.zed", "emit_suite_elf64() -> int = true;\n"),
        (
            "arity_suite.zed",
            "emit_suite_elf64(x: int) -> [int] = [x];\n",
        ),
    ] {
        let p = tmp.dir.join(name);
        fs::write(&p, src).unwrap();
        assert!(
            arm64::emit_pure_zed_arm64_object_from_suite(&p, PureZedObjectFormat::Elf64).is_err()
        );
    }
    assert!(
        arm64::emit_pure_zed_arm64_object_from_suite(
            &tmp.dir.join("absent_suite.zed"),
            PureZedObjectFormat::Elf64,
        )
        .is_err()
    );
    assert!(
        arm64::emit_pure_zed_arm64_object_with_env(
            Some(tmp.dir.as_os_str()),
            PureZedObjectFormat::Elf64,
        )
        .is_err()
    );
    let mut corrupt_arm_elf = vec![0u8; 64];
    corrupt_arm_elf[..4].copy_from_slice(b"\x7fELF");
    corrupt_arm_elf[4] = 2;
    corrupt_arm_elf[18..20].copy_from_slice(&183u16.to_le_bytes());
    assert!(arm64::validate_arm64_object(corrupt_arm_elf, PureZedObjectFormat::Elf64).is_err());
    let mut corrupt_arm_macho = vec![0u8; 56];
    corrupt_arm_macho[0..4].copy_from_slice(&0xFEED_FACFu32.to_le_bytes());
    corrupt_arm_macho[4..8].copy_from_slice(&0x0100_000Cu32.to_le_bytes());
    corrupt_arm_macho[12..16].copy_from_slice(&1u32.to_le_bytes());
    corrupt_arm_macho[16..20].copy_from_slice(&1u32.to_le_bytes());
    corrupt_arm_macho[20..24].copy_from_slice(&24u32.to_le_bytes());
    corrupt_arm_macho[32..36].copy_from_slice(&2u32.to_le_bytes());
    corrupt_arm_macho[36..40].copy_from_slice(&24u32.to_le_bytes());
    corrupt_arm_macho[40..44].copy_from_slice(&9999u32.to_le_bytes());
    corrupt_arm_macho[44..48].copy_from_slice(&10u32.to_le_bytes());
    assert!(arm64::validate_arm64_object(corrupt_arm_macho, PureZedObjectFormat::MachO64).is_err());
    let mini_arm_root = tmp.dir.join("mini_arm_root");
    build_minimal_valid_root(&mini_arm_root, "arm64_fast");
    assert!(
        arm64::emit_pure_zed_arm64_object_with_env(
            Some(mini_arm_root.as_os_str()),
            PureZedObjectFormat::Elf64,
        )
        .is_ok()
    );
    assert!(
        arm64::emit_pure_zed_arm64_object_with_env(
            Some(mini_arm_root.as_os_str()),
            PureZedObjectFormat::MachO64,
        )
        .is_ok()
    );
}

#[test]
fn pure_zed_cache_enforces_0700_dir_blake3_sidecar_and_narrow_stage1_caps() {
    let tmp = TempDirGuard::new("pz_sec_cache").unwrap();
    let caps = cache::stage1_port_caps(&["/", "."]);
    assert!(!caps.read_paths.contains("/"));
    assert!(!caps.write_paths.contains("/"));
    assert!(caps.read_paths.contains("."));
    assert!(caps.write_paths.contains("."));

    let default_dir = cache::resolve_and_ensure_cache_dir(&PureZedConfig::default()).unwrap();
    assert_ne!(default_dir, std::env::temp_dir().join("zed-pure-be-cache"));

    let mini_root = tmp.dir.join("mini_root");
    build_minimal_valid_root(&mini_root, "clean");
    let real_root = discover_pure_zed_root().unwrap();
    fs::copy(
        real_root.join("zed/selfhost/stage1_driver/rt_shim.c"),
        mini_root.join("zed/selfhost/stage1_driver/rt_shim.c"),
    )
    .unwrap();

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        assert_eq!(
            fs::metadata(&default_dir).unwrap().permissions().mode() & 0o777,
            0o700
        );
        let world_cache = tmp.dir.join("world_cache");
        fs::create_dir_all(&world_cache).unwrap();
        fs::set_permissions(&world_cache, fs::Permissions::from_mode(0o777)).unwrap();
        let bad_cfg = PureZedConfig {
            cache_dir: Some(world_cache),
            ..PureZedConfig::default()
        };
        assert!(cache::discover_or_build_compiler_at_root(&mini_root, &bad_cfg).is_err());
    }

    let sec_cache = tmp.dir.join("sec_cache");
    ensure_private_dir(&sec_cache).unwrap();
    let cfg = PureZedConfig {
        cache_dir: Some(sec_cache.clone()),
        bootstrap_stage2: false,
        ..PureZedConfig::default()
    };
    let built = cache::discover_or_build_compiler_at_root(&mini_root, &cfg).unwrap();
    let sidecar = binary_sidecar_path(&built.compiler_bin);
    assert!(sidecar.is_file());

    let orig_bytes = fs::read(&built.compiler_bin).unwrap();
    let mut tampered = orig_bytes.clone();
    if let Some(last) = tampered.last_mut() {
        *last ^= 0x55;
    }
    fs::write(&built.compiler_bin, &tampered).unwrap();
    assert!(matches!(
        cache::discover_or_build_compiler_at_root(&mini_root, &cfg),
        Err(PureZedBeError::CompilerNotFound(msg)) if msg.contains("BLAKE3 digest mismatch")
    ));

    // Unverified `stage2-<short>` binary also fails closed before falling back to `stage1`.
    fs::write(&built.compiler_bin, &orig_bytes).unwrap();
    let fp = compute_pure_zed_compiler_fingerprint(&mini_root).unwrap();
    let fake_s2 = sec_cache.join(format!("stage2-{}", &fp[..16]));
    fs::write(&fake_s2, b"unverified-s2").unwrap();
    assert!(matches!(
        cache::discover_or_build_compiler_at_root(&mini_root, &cfg),
        Err(PureZedBeError::CompilerNotFound(_))
    ));
    fs::remove_file(&fake_s2).unwrap();

    assert!(cache::discover_or_build_compiler_at_root(&mini_root, &cfg).is_ok());
    fs::remove_file(&sidecar).unwrap();
    assert!(matches!(
        cache::discover_or_build_compiler_at_root(&mini_root, &cfg),
        Err(PureZedBeError::CompilerNotFound(msg)) if msg.contains("sidecar")
    ));

    // Workspace staging partial-tree failure branches.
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
}

#[test]
fn pure_zed_root_discovery_ignores_untrusted_cwd_and_rejects_symlink_cycles() {
    let tmp = TempDirGuard::new("pz_sec_root").unwrap();
    let trusted_root = tmp.dir.join("trusted_root");
    let hostile_cwd = tmp.dir.join("hostile_cwd");
    build_minimal_valid_root(&trusted_root, "trusted");
    build_minimal_valid_root(&hostile_cwd, "hostile");
    let canon_trusted = fs::canonicalize(&trusted_root).unwrap();
    let canon_hostile = fs::canonicalize(&hostile_cwd).unwrap();

    assert_eq!(
        cache::discover_pure_zed_root_ordered(
            None,
            std::slice::from_ref(&trusted_root),
            Some(&hostile_cwd),
            false,
        )
        .unwrap(),
        canon_trusted
    );
    assert_eq!(
        cache::discover_pure_zed_root_ordered(
            None,
            std::slice::from_ref(&trusted_root),
            Some(&hostile_cwd),
            true,
        )
        .unwrap(),
        canon_hostile
    );
    let empty_seed = tmp.dir.join("no_root_here");
    fs::create_dir_all(&empty_seed).unwrap();
    assert_eq!(
        cache::discover_pure_zed_root_ordered(
            None,
            std::slice::from_ref(&empty_seed),
            Some(&hostile_cwd),
            false,
        )
        .unwrap(),
        canon_hostile
    );

    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let cyc_root = tmp.dir.join("cyc_root");
        build_minimal_valid_root(&cyc_root, "cycle");
        let span_dir = cyc_root.join("zed/selfhost/span");
        symlink(&span_dir, span_dir.join("loop_self")).unwrap();
        assert!(
            compute_pure_zed_compiler_fingerprint(&cyc_root)
                .unwrap_err()
                .to_string()
                .contains("symlink cycle")
        );
        assert!(
            cache::copy_tree_io(&span_dir, &tmp.dir.join("copied_cycle"))
                .unwrap_err()
                .to_string()
                .contains("symlink cycle")
        );
    }
}

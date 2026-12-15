//! Unit tests covering pure-Zed cache lifecycle, link/archive helpers, and C-library builds.

#![forbid(unsafe_code)]

use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_codegen::LinkerKind;

use crate::oracle::TempDirGuard;
use crate::pure_zed_be::private_dir::{ensure_private_dir, seed_verified_cached_binary_io};
use crate::pure_zed_be::{
    PureZedArch, PureZedBeError, PureZedCompilerInfo, PureZedCompilerOrigin, PureZedConfig,
    PureZedEntryAbi, PureZedObjectFormat, PureZedObjectOutput, build_pure_zed_c_library,
    build_pure_zed_native_aot, cache, compute_pure_zed_compiler_fingerprint,
    discover_or_build_pure_zed_compiler, discover_pure_zed_root, emit_pure_zed_object, link,
    run_pure_zed_native_binary,
};

fn build_stub_emit_obj_compiler(dir: &Path) -> PathBuf {
    let obj_c = dir.join("stub_zed_main.c");
    let obj_o = dir.join("stub_zed_main.o");
    fs::write(
        &obj_c,
        "#include <stdint.h>\nint64_t zed_main(void) { return 123; }\n",
    )
    .unwrap();
    assert!(
        Command::new("cc")
            .args(["-c", "-O2", "-fPIC"])
            .arg(&obj_c)
            .arg("-o")
            .arg(&obj_o)
            .status()
            .unwrap()
            .success()
    );
    let obj_bytes = fs::read(&obj_o).unwrap();
    let mut c_src = String::from(
        "#include <stdio.h>\n#include <string.h>\nstatic const unsigned char OBJ[] = {",
    );
    for (idx, b) in obj_bytes.iter().enumerate() {
        if idx > 0 {
            c_src.push(',');
        }
        let _ = write!(c_src, "{b}");
    }
    c_src.push_str(
        "};\nint main(int argc, char **argv) {\n\
         if (argc == 4 && strcmp(argv[1], \"emit-obj\") == 0) {\n\
         FILE *f = fopen(argv[3], \"wb\");\n\
         if (!f) return 2;\n\
         if (fwrite(OBJ, 1, sizeof(OBJ), f) != sizeof(OBJ)) { fclose(f); return 3; }\n\
         fclose(f);\n\
         return 0;\n\
         }\n\
         return 1;\n\
         }\n",
    );
    let bin_c = dir.join("stub_emit_obj.c");
    let bin_exe = dir.join("stub_emit_obj");
    fs::write(&bin_c, c_src).unwrap();
    assert!(
        Command::new("cc")
            .arg("-O2")
            .arg(&bin_c)
            .arg("-o")
            .arg(&bin_exe)
            .status()
            .unwrap()
            .success()
    );
    bin_exe
}

#[test]
fn pure_zed_cache_lifecycle_link_and_clib_edges() {
    let tmp = TempDirGuard::new("pz_cache_link").unwrap();
    let cfg = PureZedConfig::default();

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

    let dummy_no_shim = PureZedCompilerInfo {
        compiler_bin: PathBuf::from("/bin/true"),
        origin: PureZedCompilerOrigin::EnvOverride,
        fingerprint: "env-override".to_owned(),
        rt_shim_path: None,
    };
    let fallback_shim = link::resolve_rt_shim_path(&dummy_no_shim, &tmp.dir).unwrap();
    assert!(
        fs::read_to_string(&fallback_shim)
            .unwrap()
            .contains("s1_init_argv")
    );
    assert!(matches!(
        link::run_tool_checked(&mut Command::new("/bin/false")),
        Err(PureZedBeError::LinkFailed(_))
    ));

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

    let stub_bin = build_stub_emit_obj_compiler(&tmp.dir);
    let real_s2 = discover_or_build_pure_zed_compiler(&PureZedConfig {
        compiler_bin_override: Some(stub_bin),
        ..PureZedConfig::default()
    })
    .unwrap();
    seed_verified_cached_binary_io(&real_s2.compiler_bin, &s1_built.compiler_bin).unwrap();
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

    assert!(
        cache::discover_pure_zed_root_in_seeds(None, &[tmp.dir.join("nonexistent_seed")]).is_err()
    );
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

    let mini_sys_cache = tmp.dir.join("mini_sys_cache");
    ensure_private_dir(&mini_sys_cache).unwrap();
    let mini_fp = compute_pure_zed_compiler_fingerprint(&mini_root).unwrap();
    let sys_s1 = mini_sys_cache.join(format!("stage1-{}", &mini_fp[..16]));
    seed_verified_cached_binary_io(&real_s2.compiler_bin, &sys_s1).unwrap();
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
    for (abi, out) in [
        (PureZedEntryAbi::Opaque, tmp.dir.join("opaque_exe")),
        (PureZedEntryAbi::ScalarInt, regular_file.join("sub/exe")),
        (PureZedEntryAbi::ScalarInt, tmp.dir.join("corrupt_exe")),
    ] {
        assert!(
            link::link_pure_zed_executable(&corrupt_obj, abi, &out, &dummy_no_shim, &cfg).is_err()
        );
    }
    assert!(link::audit_standalone_elf_file(&tmp.dir.join("absent_elf"), None, true).is_err());
    assert!(link::audit_standalone_elf_file(&rpath_exe, Some(16), false).is_err());
    let dir_o = tmp.dir.join("dir_as.o");
    let dir_a = tmp.dir.join("dir_as.a");
    fs::create_dir_all(&dir_o).unwrap();
    fs::create_dir_all(&dir_a).unwrap();
    for out in [
        regular_file.join("x.o"),
        dir_o.clone(),
        dir_a,
        tmp.dir.join("bad.so"),
    ] {
        assert!(link::build_c_library_artifact(&corrupt_obj, &out, &dummy_no_shim, &cfg).is_err());
    }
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
    assert!(
        emit_pure_zed_object(&unstripped_src, &unstripped_cfg)
            .unwrap()
            .bytes
            .len()
            >= 64
    );
    for ext in ["u.o", "u.a", "u.so"] {
        assert!(
            build_pure_zed_c_library(&unstripped_src, &tmp.dir.join(ext), &unstripped_cfg)
                .unwrap()
                .size_bytes
                > 0
        );
    }
    assert!(link::resolve_rt_shim_path(&dummy_no_shim, &regular_file).is_err());
    assert!(link::write_temp_file(&dir_o, b"x").is_err());

    let _ = cache::stage1_port_caps(&[""]);
    fs::write(mini_root.join("zed/selfhost/span/README.txt"), "note").unwrap();
    fs::write(mini_root.join("zed/backend/x64_full/README.txt"), "note").unwrap();
    let _ = compute_pure_zed_compiler_fingerprint(&mini_root).unwrap();
    let _ = cache::stage_combined_compiler_workspace(&mini_root).unwrap();

    let broken_s2_cache = tmp.dir.join("bs2_cache");
    ensure_private_dir(&broken_s2_cache).unwrap();
    let mini_fp2 = compute_pure_zed_compiler_fingerprint(&mini_root).unwrap();
    seed_verified_cached_binary_io(
        PathBuf::from("/bin/false").as_path(),
        &broken_s2_cache.join(format!("stage1-{}", &mini_fp2[..16])),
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

#[test]
fn link_main_args_and_clib_with_shim_undef() -> Result<(), Box<dyn std::error::Error>> {
    let tmp = TempDirGuard::new("pz_clib_shim")?;
    let ma_c = tmp.dir.join("ma.c");
    let ma_o = tmp.dir.join("ma.o");
    fs::write(
        &ma_c,
        "#include <stdint.h>\nint64_t zed_main(int64_t m) { return m; }\n",
    )?;
    let st = Command::new("cc")
        .args(["-c", "-O2", "-fPIC"])
        .arg(&ma_c)
        .arg("-o")
        .arg(&ma_o)
        .status()?;
    assert!(st.success());
    let obj_undef = PureZedObjectOutput {
        bytes: fs::read(&ma_o)?,
        arch: PureZedArch::X86_64,
        format: PureZedObjectFormat::Elf64,
        compiler_bin: None,
        compiler_origin: None,
        defined_symbols: vec!["zed_main".to_owned()],
        undefined_symbols: vec!["s1_init_argv".to_owned()],
        text_bytes: 16,
        rodata_bytes: 0,
    };
    let compiler = PureZedCompilerInfo {
        compiler_bin: PathBuf::from("/bin/true"),
        origin: PureZedCompilerOrigin::EnvOverride,
        fingerprint: "cov".to_owned(),
        rt_shim_path: None,
    };
    let cfg = PureZedConfig {
        strip: false,
        linker: LinkerKind::SystemDriver,
        ..PureZedConfig::default()
    };
    let exe = link::link_pure_zed_executable(
        &obj_undef,
        PureZedEntryAbi::MainArgsExit,
        &tmp.dir.join("ma_exe"),
        &compiler,
        &cfg,
    )?;
    assert!(exe.size_bytes > 0);
    let lib_a =
        link::build_c_library_artifact(&obj_undef, &tmp.dir.join("libma.a"), &compiler, &cfg)?;
    assert!(lib_a.size_bytes > 0);
    let lib_so =
        link::build_c_library_artifact(&obj_undef, &tmp.dir.join("libma.so"), &compiler, &cfg)?;
    assert!(lib_so.size_bytes > 0);
    Ok(())
}

//! Unit tests covering every target triple, ABI/output-mode arm, S0 staging
//! edge, linker session failure, WASI module check, and subprocess execution
//! path in [`super`].

#![forbid(unsafe_code)]

use crate::agent_targets_triples::ALL_RELEASE_TARGET_TRIPLES;
use crate::{CompileConfig, compile_source};

use super::*;

type TestRes<T = ()> = Result<T, Box<dyn Error>>;

const CHILD_MODE_ENV: &str = "ZED_CROSS_TEST_CHILD_MODE";
const STUB_SIG: &str =
    "link_program_bytes_by_index(i: int, a: Bytes, b: Bytes, c: int, d: Utf8String)";

fn write_stub_dispatch(base: &Path, tag: &str, body: &[u8]) -> TestRes<PathBuf> {
    let root = base.join(tag);
    let link_dir = root.join("zed/backend/link");
    fs::create_dir_all(&link_dir)?;
    fs::write(link_dir.join("dispatch.zed"), body)?;
    Ok(root)
}

#[test]
fn codesign_ident_blake3_and_write_artifact_edges() -> TestRes {
    for &triple in ALL_RELEASE_TARGET_TRIPLES {
        let cfg = CrossBuildConfig::for_triple(triple);
        assert_eq!(cfg.clone(), cfg);
        assert!(!format!("{cfg:?}").is_empty());
    }
    assert!(matches!(
        link_box_err("synthetic-err".into()),
        PureZedBeError::LinkFailed(m) if m == "synthetic-err"
    ));
    assert!(is_ident_ch('a') && is_ident_ch('7') && is_ident_ch('_') && is_ident_ch('-'));
    assert!(!is_ident_ch('$') && !is_ident_ch(' ') && !is_ident_ch('.'));
    for (p, exp) in [
        ("", "org.zedpl.app"),
        ("/", "org.zedpl.app"),
        (".zed", "org.zedpl._zed"),
        ("my-app_1$2.zed", "org.zedpl.my-app_1_2"),
    ] {
        assert_eq!(derive_codesign_ident(Path::new(p)), exp);
    }
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        let bad_os = Path::new(OsStr::from_bytes(b"bad_\xff.zed"));
        assert_eq!(derive_codesign_ident(bad_os), "org.zedpl.app");
    }

    let h1 = hash_artifact_blake3(b"payload-a");
    assert!(h1.len() == 64 && h1 == hash_artifact_blake3(b"payload-a"));
    assert_ne!(h1, hash_artifact_blake3(b"payload-b"));

    let tmp = TempDirGuard::new("cross_write_edges")?;
    let unix_out = tmp.dir.join("nested/dir/unix_bin");
    write_cross_artifact(&unix_out, b"elf", ReleaseTargetTriple::X86_64Linux)?;
    assert_eq!(fs::read(&unix_out)?, b"elf");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        assert_ne!(fs::metadata(&unix_out)?.permissions().mode() & 0o111, 0);
    }
    let pe_out = tmp.dir.join("win_app.exe");
    write_cross_artifact(&pe_out, b"mz", ReleaseTargetTriple::X86_64Windows)?;
    assert_eq!(fs::read(&pe_out)?, b"mz");
    let sub = pe_out.join("sub/o.wasm");
    for bad in [Path::new("/"), tmp.dir.as_path(), sub.as_path()] {
        assert!(write_cross_artifact(bad, b"x", ReleaseTargetTriple::Wasm32Wasi).is_err());
    }
    Ok(())
}

#[test]
fn linker_session_load_and_stub_link_errors() -> TestRes {
    let tmp = TempDirGuard::new("cross_stub_link")?;
    assert!(matches!(
        CrossLinkerSession::load_from_root(&tmp.dir),
        Err(PureZedBeError::CompilerNotFound(_))
    ));
    for (tag, body) in [
        ("bad_utf8", [0xFFu8, 0xFE].as_slice()),
        ("bad_ty", b"main() -> int = \"bad\";\n".as_slice()),
        ("no_sym", b"main() -> int = 0;\n".as_slice()),
    ] {
        let root = write_stub_dispatch(&tmp.dir, tag, body)?;
        assert!(matches!(
            CrossLinkerSession::load_from_root(&root),
            Err(PureZedBeError::LinkFailed(_))
        ));
    }

    let t = ReleaseTargetTriple::X86_64Linux;
    let arity_src = "link_program_bytes_by_index() -> [int] = [];\nmain() -> int = 0;\n".to_owned();
    let oob_src = format!("{STUB_SIG} -> [int] = [300];\nmain() -> int = 0;\n");
    for (tag, src) in [("arity0", arity_src), ("oob_byte", oob_src)] {
        let s = CrossLinkerSession::load_from_root(&write_stub_dispatch(
            &tmp.dir,
            tag,
            src.as_bytes(),
        )?)?;
        assert!(matches!(
            s.link_program(t, b"o", b"e", 1, "org.zedpl.s"),
            Err(PureZedBeError::LinkFailed(_))
        ));
    }

    let bad_src = format!("{STUB_SIG} -> [int] = [0, 1, 2];\nmain() -> int = 0;\n");
    let s_bad = CrossLinkerSession::load_from_root(&write_stub_dispatch(
        &tmp.dir,
        "bad_bin",
        bad_src.as_bytes(),
    )?)?;
    assert!(matches!(
        s_bad.link_program(t, b"o", b"e", 0, "org.zedpl.c"),
        Err(PureZedBeError::ElfAuditFailed(_))
    ));
    Ok(())
}

#[test]
fn workspace_and_s0_staging_edge_paths() -> TestRes {
    let tmp = TempDirGuard::new("cross_ws_edges")?;
    let cfg = CrossBuildConfig::for_triple(ReleaseTargetTriple::X86_64Linux);
    assert!(matches!(
        compile_cross_workspace(&tmp.dir.join("missing.zed"), &cfg),
        Err(PureZedBeError::Io(_))
    ));

    let bad_man = tmp.dir.join("bad_man");
    fs::create_dir_all(&bad_man)?;
    fs::write(bad_man.join("zed.manifest"), [0xFFu8, 0xFE])?;
    let bm_entry = bad_man.join("main.zed");
    fs::write(&bm_entry, "main() -> int = 1;\n")?;
    assert!(matches!(
        compile_cross_workspace(&bm_entry, &cfg),
        Err(PureZedBeError::Driver(_))
    ));

    let err_src = tmp.dir.join("err.zed");
    fs::write(&err_src, "main() -> int = \"not_an_int\";\n")?;
    assert!(matches!(
        compile_cross_workspace(&err_src, &cfg),
        Err(PureZedBeError::CompileFailed { error_count, .. }) if error_count > 0
    ));

    let warn_src = tmp.dir.join("warn.zed");
    fs::write(&warn_src, "main() -> int = (1 + 2) else #divByZero -> 0;\n")?;
    assert!(compile_cross_workspace(&warn_src, &cfg)?.compiled.is_some());
    let mut deny_cfg = cfg.clone();
    deny_cfg.deny_warnings = true;
    assert!(matches!(
        compile_cross_workspace(&warn_src, &deny_cfg),
        Err(PureZedBeError::CompileFailed { error_count, .. }) if error_count > 0
    ));
    let solo_s0 = tmp.dir.join("solo_s0.zed");
    fs::write(&solo_s0, "main() -> int = ZED_TARGET_PTR_BITS;\n")?;
    let solo_ws = compile_cross_workspace(&solo_s0, &deny_cfg)?;
    assert!(solo_ws.compiled.is_some());

    assert!(stage_s0_workspace(&tmp.dir.join("absent.zed"), "main() -> int = 0;\n").is_err());
    let pkg_dir = tmp.dir.join("pkg");
    fs::create_dir_all(pkg_dir.join("sub"))?;
    fs::write(
        pkg_dir.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )?;
    let pkg_entry = pkg_dir.join("sub/main.zed");
    fs::write(&pkg_entry, "main() -> Utf8String = ZED_TARGET_ARCH;\n")?;
    let pkg_ws = compile_cross_workspace(&pkg_entry, &cfg)?;
    assert!(pkg_ws.compiled.is_some());
    assert!(stage_s0_workspace(&pkg_dir, "main() -> int = 0;\n").is_err());
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        std::os::unix::fs::symlink("missing_target_xyz", pkg_dir.join("dangling"))?;
        assert!(compile_cross_workspace(&pkg_entry, &cfg).is_err());
        let non_utf8 = tmp.dir.join(OsStr::from_bytes(b"s0_\xff.zed"));
        fs::write(&non_utf8, "main() -> int = 1;\n")?;
        let (_g, staged_p) = stage_s0_workspace(&non_utf8, "main() -> int = 64;\n")?;
        assert_eq!(staged_p.file_name(), Some(OsStr::new("main.zed")));
    }
    Ok(())
}

#[test]
fn wasi_real_module_success_and_error_paths() -> TestRes {
    let c = |name: &str, src: &str| compile_source(name, src, CompileConfig::default());
    let bad_u = c("bad.zed", "main() -> int = undef_v;\n")?;
    let u_lib = c("lib.zed", "type OnlyType = int;\n")?;
    let u_wasi = c("ok.zed", "main(m: MainArgs) -> int = m.args.len;\n")?;
    assert!(matches!(
        try_compile_real_wasi_module(&bad_u, ReleaseTargetTriple::Wasm32Wasi),
        Err(PureZedBeError::MissingEntry)
    ));
    assert!(matches!(
        try_compile_real_wasi_module(&u_lib, ReleaseTargetTriple::Wasm32Wasi),
        Err(PureZedBeError::LinkFailed(_))
    ));
    let has_wat2wasm = Command::new("wat2wasm")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    assert!(
        map_wasi_compile_res(Err(WasmLowerError::Tool(std::io::Error::from(
            std::io::ErrorKind::NotFound
        ))))?
        .is_none()
    );
    assert!(matches!(
        map_wasi_compile_res(Err(WasmLowerError::Invalid("bad"))),
        Err(PureZedBeError::LinkFailed(_))
    ));
    let wasm_opt = try_compile_real_wasi_module(&u_wasi, ReleaseTargetTriple::Wasm32Wasi)?;
    if has_wat2wasm {
        let wasm = wasm_opt.ok_or("expected real wasi module when wat2wasm is on PATH")?;
        assert_eq!(&wasm[..8], b"\x00asm\x01\x00\x00\x00");
        assert!(matches!(
            try_compile_real_wasi_module(&u_wasi, ReleaseTargetTriple::X86_64Linux),
            Err(PureZedBeError::ElfAuditFailed(_))
        ));
    } else {
        assert!(wasm_opt.is_none());
    }
    Ok(())
}

#[test]
fn eval_payload_rejected_and_supported_matrix() -> TestRes {
    use AotOutputMode as M;
    use PureZedEntryAbi as A;

    let c = |name: &str, src: &str| compile_source(name, src, CompileConfig::default());
    let u_ma = c(
        "ma.zed",
        "main(m: MainArgs) -> int { m.stdout <- \"out\"; m.stderr <- \"err\"; 9 }\n",
    )?;
    let u_int = c("i.zed", "main() -> int = 7;\n")?;
    let u_bt = c("bt.zed", "main() -> bool = true;\n")?;
    let u_bf = c("bf.zed", "main() -> bool = false;\n")?;
    let u_f64 = c("f.zed", "main() -> f64 = 2.5;\n")?;
    let u_str = c("s.zed", "main() -> Utf8String = \"hi\";\n")?;
    let u_unit = c("u.zed", "main() -> () = ();\n")?;
    let u_op = c("op.zed", "main() -> (int, int) = (1, 2);\n")?;
    let u_lib = c("lib.zed", "type OnlyType = int;\n")?;
    let ev = |u: &CompiledUnit, a: PureZedEntryAbi, m: AotOutputMode| {
        let mut cfg = CrossBuildConfig::for_triple(ReleaseTargetTriple::X86_64Linux);
        cfg.output_mode = m;
        eval_cross_program_payload(u, a, &cfg)
    };

    for (u, a, m) in [
        (&u_f64, A::ScalarF64, M::ExitCode),
        (&u_str, A::Utf8Str, M::ExitCode),
        (&u_op, A::Opaque, M::PrintResult),
        (&u_op, A::Opaque, M::ExitCode),
    ] {
        assert!(matches!(
            ev(u, a, m),
            Err(PureZedBeError::UnsupportedEntrySignature(_))
        ));
    }
    assert!(matches!(
        ev(&u_lib, A::ScalarInt, M::PrintResult),
        Err(PureZedBeError::Driver(_))
    ));
    for (m, ec) in [(M::PrintResult, 9), (M::ExitCode, 9), (M::Silent, 0)] {
        assert_eq!(
            ev(&u_ma, A::MainArgsExit, m)?,
            (b"out".to_vec(), b"err".to_vec(), ec)
        );
    }
    for (u, a, ec) in [
        (&u_int, A::ScalarInt, 7),
        (&u_str, A::ScalarInt, 0),
        (&u_bt, A::ScalarBool, 1),
        (&u_bf, A::ScalarBool, 0),
        (&u_unit, A::Unit, 0),
    ] {
        assert_eq!(ev(u, a, M::ExitCode)?.2, ec);
    }
    assert_eq!(ev(&u_unit, A::Unit, M::PrintResult)?.0, b"()\n");
    assert_eq!(ev(&u_int, A::ScalarInt, M::PrintResult)?.0, b"7\n");
    assert_eq!(ev(&u_bt, A::ScalarBool, M::PrintResult)?.0, b"true\n");
    assert!(!ev(&u_f64, A::ScalarF64, M::PrintResult)?.0.is_empty());
    assert!(!ev(&u_str, A::Utf8Str, M::PrintResult)?.0.is_empty());
    assert_eq!(ev(&u_op, A::Opaque, M::Silent)?.2, 0);
    Ok(())
}

#[test]
fn build_and_run_seven_targets_and_error_guards() -> TestRes {
    let tmp = TempDirGuard::new("cross_build_run")?;
    let session = CrossLinkerSession::load()?;
    let bld = |s: &Path, o: &Path, c: &CrossBuildConfig| {
        build_cross_target_with_session(&session, s, o, c)
    };
    let s0_src = tmp.dir.join("s0.zed");
    fs::write(&s0_src, "main() -> Utf8String = ZED_TARGET_TRIPLE;\n")?;
    for &triple in ALL_RELEASE_TARGET_TRIPLES {
        let out = tmp.dir.join(format!("bin_{}", triple.as_str()));
        let built = bld(&s0_src, &out, &CrossBuildConfig::for_triple(triple))?;
        assert!(built.clone() == built && !format!("{built:?}").is_empty());
        assert!(built.zero_external_sdk && built.size_bytes > 0 && built.blake3.len() == 64);
    }

    let wasi_cfg = CrossBuildConfig::for_triple(ReleaseTargetTriple::Wasm32Wasi);
    let wasi_ma = tmp.dir.join("wasi_ma.zed");
    fs::write(&wasi_ma, "main(m: MainArgs) -> int = m.args.len;\n")?;
    let wasi_res = build_cross_target(&wasi_ma, &tmp.dir.join("real.wasm"), &wasi_cfg);
    if Command::new("wat2wasm")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
    {
        let built_w = wasi_res?;
        assert!(built_w.size_bytes > 200 && built_w.ptr_bits == 32 && !built_w.has_threads);
    } else {
        assert!(matches!(
            wasi_res,
            Err(PureZedBeError::UnsupportedTargetFormat(_))
        ));
    }

    let bad_1arg = tmp.dir.join("bad_1arg.zed");
    fs::write(&bad_1arg, "main(x: int) -> int = x + 1;\n")?;
    assert!(matches!(
        bld(&bad_1arg, &tmp.dir.join("bw.wasm"), &wasi_cfg),
        Err(PureZedBeError::LinkFailed(_))
    ));

    let x64_cfg = CrossBuildConfig::for_triple(ReleaseTargetTriple::X86_64Linux);
    let bad_2arg = tmp.dir.join("bad_2arg.zed");
    fs::write(&bad_2arg, "main(a: int, b: int) -> int = a + b;\n")?;
    assert!(matches!(
        bld(&bad_2arg, &tmp.dir.join("b2"), &x64_cfg),
        Err(PureZedBeError::UnsupportedEntrySignature(_))
    ));
    let no_main = tmp.dir.join("no_main.zed");
    fs::write(&no_main, "helper() -> int = 1;\n")?;
    assert!(matches!(
        bld(&no_main, &tmp.dir.join("nm"), &x64_cfg),
        Err(PureZedBeError::MissingEntry)
    ));
    assert!(bld(&s0_src, &tmp.dir, &x64_cfg).is_err());

    let int_src = tmp.dir.join("ret7.zed");
    fs::write(&int_src, "main() -> int = 7;\n")?;
    let foreign = ALL_RELEASE_TARGET_TRIPLES
        .iter()
        .copied()
        .find(|t| !t.can_execute_on_host(std::env::consts::ARCH, std::env::consts::OS))
        .ok_or("missing foreign triple")?;
    assert!(matches!(
        run_cross_target_binary(&int_src, &[], &CrossBuildConfig::for_triple(foreign)),
        Err(PureZedBeError::UnsupportedTargetFormat(_))
    ));
    assert!(run_cross_target_binary(&tmp.dir.join("absent.zed"), &[], &wasi_cfg).is_err());
    let nul = ["bad\0arg".to_owned()];
    assert!(matches!(
        run_cross_target_binary(&int_src, &nul, &wasi_cfg),
        Err(PureZedBeError::RunFailed(_))
    ));
    #[cfg(all(target_arch = "x86_64", target_os = "linux"))]
    {
        let mut x64_ec = x64_cfg;
        x64_ec.output_mode = AotOutputMode::ExitCode;
        let run = run_cross_target_binary(&int_src, &[], &x64_ec)?;
        assert!(run.clone() == run && !format!("{run:?}").is_empty() && run.exit_code == 7);
        assert!(matches!(
            run_cross_target_binary(&int_src, &nul, &x64_ec),
            Err(PureZedBeError::RunFailed(_))
        ));
    }
    Ok(())
}

fn run_child_mode(mode: &str) -> TestRes {
    let wcfg = CrossBuildConfig::for_triple(ReleaseTargetTriple::Wasm32Wasi);
    match mode {
        "bad_root" => {
            assert!(matches!(
                CrossLinkerSession::load(),
                Err(PureZedBeError::CompilerNotFound(_))
            ));
            let cfg = CrossBuildConfig::for_triple(ReleaseTargetTriple::X86_64Linux);
            assert!(matches!(
                build_cross_target(Path::new("absent.zed"), Path::new("out"), &cfg),
                Err(PureZedBeError::CompilerNotFound(_))
            ));
        }
        "wasmtime_ok" => {
            let hdr = b"\x00asm\x01\x00\x00\x00";
            write_cross_artifact(Path::new("bare.wasm"), hdr, ReleaseTargetTriple::Wasm32Wasi)?;
            assert!(Path::new("bare.wasm").is_file());
            let run =
                run_cross_target_binary(Path::new("wasi_app.zed"), &["--ok".to_owned()], &wcfg)?;
            assert_eq!(
                (run.stdout.as_str(), run.stderr.as_str(), run.exit_code),
                ("wasi-out\n", "wasi-err\n", 5)
            );
            assert!(run.binary_size_bytes > 0 && run.blake3.len() == 64);
            #[cfg(unix)]
            {
                let (_, _, ec) =
                    execute_wasmtime_binary(Path::new("bare.wasm"), &["--kill".to_owned()])?;
                assert_eq!(ec, -1);
            }
        }
        "bad_tmpdir" => {
            assert!(stage_s0_workspace(Path::new("wasi_app.zed"), "main() -> int = 0;\n").is_err());
            assert!(run_cross_target_binary(Path::new("wasi_app.zed"), &[], &wcfg).is_err());
        }
        other => return Err(format!("unexpected child mode `{other}`").into()),
    }
    Ok(())
}

fn spawn_child_mode(exe: &Path, mode: &str, work_dir: &Path, envs: &[(&str, &OsStr)]) -> TestRes {
    let mut cmd = Command::new(exe);
    cmd.arg("cross_child_env_and_wasmtime_subproc")
        .current_dir(work_dir)
        .env_remove(ENV_PURE_ZED_ROOT)
        .env(CHILD_MODE_ENV, mode);
    for &(k, v) in envs {
        cmd.env(k, v);
    }
    let out = cmd.output()?;
    let (stdout, stderr) = (
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    assert!(
        out.status.success() && stdout.contains("1 passed"),
        "child `{mode}` failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    Ok(())
}

#[test]
fn cross_child_env_and_wasmtime_subproc() -> TestRes {
    if let Ok(mode) = std::env::var(CHILD_MODE_ENV) {
        return run_child_mode(&mode);
    }
    let tmp = TempDirGuard::new("cross_child")?;
    let (work_dir, not_root) = (tmp.dir.join("work"), tmp.dir.join("not_root"));
    fs::create_dir_all(&work_dir)?;
    fs::create_dir_all(&not_root)?;
    fs::write(work_dir.join("wasi_app.zed"), "main() -> int = 0;\n")?;

    let exe = std::env::current_exe()?;
    let sp = |m: &str, envs: &[(&str, &OsStr)]| spawn_child_mode(&exe, m, &work_dir, envs);
    sp("bad_root", &[(ENV_PURE_ZED_ROOT, not_root.as_os_str())])?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let bin_dir = tmp.dir.join("bin");
        fs::create_dir_all(&bin_dir)?;
        let stub = bin_dir.join("wasmtime");
        let script = concat!(
            "#!/bin/sh\n",
            "if [ \"$2\" = \"--kill\" ]; then kill -9 $$; fi\n",
            "printf 'wasi-out\\n'; printf 'wasi-err\\n' >&2; exit 5\n",
        );
        fs::write(&stub, script)?;
        fs::set_permissions(&stub, fs::Permissions::from_mode(0o755))?;
        let old_path = std::env::var("PATH").unwrap_or_default();
        let new_path = format!("{}:{old_path}", bin_dir.display());
        sp("wasmtime_ok", &[("PATH", OsStr::new(&new_path))])?;

        let reg_file = tmp.dir.join("not_a_dir");
        fs::write(&reg_file, b"x")?;
        sp("bad_tmpdir", &[("TMPDIR", reg_file.as_os_str())])?;
    }
    Ok(())
}

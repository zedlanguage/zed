//! Negative control and API edge-case helpers for `r10_cross_target_cli_parity`.

#![forbid(unsafe_code)]

use std::fs;
use std::path::Path;

use zed_codegen::AotOutputMode;
use zed_driver::{
    ALL_RELEASE_TARGET_TRIPLES, CrossBuildConfig, CrossLinkerSession, ReleaseTargetTriple,
    audit_cross_binary, build_cross_target, build_cross_target_with_session,
    run_cross_target_binary, validate_release_triple_request,
};

use crate::helpers::{PURE_PARITY_SRC, TempDirGuard, TestRes, run_zedc};

const BAD_CLI_INVOCATIONS: &[&[&str]] = &[
    &[
        "build",
        "--target",
        "sparc64-solaris",
        "app.zed",
        "-o",
        "nope",
    ],
    &[
        "build",
        "--target",
        "x86_64-linux",
        "--c-library",
        "app.zed",
        "-o",
        "nope",
    ],
    &[
        "build",
        "--target",
        "aarch64-macos",
        "--gpu-backend",
        "cuda",
        "app.zed",
        "-o",
        "nope",
    ],
    &[
        "build",
        "--target",
        "aarch64-windows",
        "--backend",
        "cranelift",
        "--json",
        "app.zed",
        "-o",
        "nope",
    ],
    &[
        "build",
        "--target",
        "x86_64-windows",
        "--backend",
        "unknown-be",
        "app.zed",
        "-o",
        "nope",
    ],
    &[
        "build",
        "--target",
        "x86_64-macos",
        "--wasi",
        "app.zed",
        "-o",
        "nope",
    ],
    &[
        "build",
        "--target",
        "wasm32-wasi",
        "--standalone",
        "app.zed",
        "-o",
        "nope",
    ],
    &[
        "build",
        "--target",
        "x86_64-linux",
        "--debug-nan-origin",
        "app.zed",
        "-o",
        "nope",
    ],
    &[
        "build",
        "--target",
        "x86_64-linux",
        "--cpu-tiers",
        "baseline",
        "app.zed",
        "-o",
        "nope",
    ],
    &[
        "build",
        "--target",
        "x86_64-linux",
        "--remarks",
        "all",
        "app.zed",
        "-o",
        "nope",
    ],
    &[
        "build",
        "--target",
        "x86_64-windows",
        "--backend",
        "pure-zed",
        "--emit-obj",
        "app.zed",
        "-o",
        "nope.o",
    ],
    &["build", "--target", "x86_64-linux", "bad.zed", "-o", "nope"],
    &[
        "targets",
        "--check",
        "aarch64-macos",
        "--backend",
        "cranelift",
        "--json",
    ],
    &["targets", "--check", "sparc64-solaris", "--json"],
    &["run", "--target", "aarch64-windows", "app.zed"],
    &["run", "--target", "x86_64-macos", "app.zed"],
    &["run", "--target", "aarch64-macos", "app.zed"],
    &["run", "--target", "aarch64-linux", "app.zed"],
    &["run", "--target", "x86_64-linux", "--interp", "app.zed"],
    &[
        "run",
        "--target",
        "x86_64-linux",
        "--debug-nan-origin",
        "app.zed",
    ],
    &[
        "run",
        "--target",
        "x86_64-linux",
        "--backend",
        "cranelift",
        "app.zed",
    ],
    &["info", "--target", "x86_64-linux"],
];

pub fn run_cli_negative_controls(zedc: &Path) -> TestRes {
    let tmp = TempDirGuard::new("neg_cli")?;
    fs::write(tmp.path().join("app.zed"), PURE_PARITY_SRC)?;
    fs::write(tmp.path().join("bad.zed"), "main() -> int = true;\n")?;
    for args in BAD_CLI_INVOCATIONS {
        let out = run_zedc(zedc, tmp.path(), args, false)?;
        assert!(!out.status.success(), "expected fail-closed for {args:?}");
        assert!(
            !tmp.path().join("nope").exists(),
            "artifact written for {args:?}"
        );
    }
    let win_run = run_zedc(
        zedc,
        tmp.path(),
        &["run", "--target", "aarch64-windows", "app.zed"],
        false,
    )?;
    let win_err = String::from_utf8(win_run.stderr)?;
    assert!(win_err.contains("cannot execute target `aarch64-windows`"));
    assert!(win_err.contains("zedc build --target aarch64-windows"));
    let no_wt = run_zedc(
        zedc,
        tmp.path(),
        &["run", "--target", "wasm32-wasi", "app.zed"],
        true,
    )?;
    assert!(
        !no_wt.status.success(),
        "expected error without wasmtime on PATH"
    );
    let bad_root = std::process::Command::new(zedc)
        .current_dir(tmp.path())
        .env("ZED_PURE_ZED_ROOT", tmp.path())
        .args(["build", "--target", "x86_64-linux", "app.zed", "-o", "nope"])
        .output()?;
    assert!(
        !bad_root.status.success(),
        "expected error with invalid ZED_PURE_ZED_ROOT"
    );
    Ok(())
}

pub fn run_api_abi_and_audit_checks() -> TestRes {
    let tmp = TempDirGuard::new("neg_api")?;
    let app = tmp.path().join("app.zed");
    fs::write(&app, PURE_PARITY_SRC)?;
    let session = CrossLinkerSession::load()?;
    check_supported_abis(&session, tmp.path())?;
    check_rejected_apis(&session, tmp.path(), &app)?;
    check_audit_rejections(tmp.path(), &app)
}

fn check_supported_abis(session: &CrossLinkerSession, dir: &Path) -> TestRes {
    let cases = [
        (
            "bool_ec.zed",
            "main() -> bool = true;\n",
            AotOutputMode::ExitCode,
        ),
        (
            "int_ec.zed",
            "main() -> int = 7;\n",
            AotOutputMode::ExitCode,
        ),
        (
            "f64_pr.zed",
            "main() -> f64 = 1.5;\n",
            AotOutputMode::PrintResult,
        ),
        (
            "str_pr.zed",
            "main() -> Utf8String = \"hi\";\n",
            AotOutputMode::PrintResult,
        ),
        (
            "unit_pr.zed",
            "main() -> () = ();\n",
            AotOutputMode::PrintResult,
        ),
        (
            "op_sil.zed",
            "main() -> (int, int) = (1, 2);\n",
            AotOutputMode::Silent,
        ),
        (
            "ma_sil.zed",
            "main(m: MainArgs) -> int { m.stdout <- \"ok\"; 3 }\n",
            AotOutputMode::Silent,
        ),
    ];
    for (name, code, mode) in cases {
        let p = dir.join(name);
        fs::write(&p, code)?;
        let mut cfg = CrossBuildConfig::for_triple(ReleaseTargetTriple::X86_64Linux);
        cfg.output_mode = mode;
        let built =
            build_cross_target_with_session(session, &p, &dir.join(format!("{name}.bin")), &cfg)?;
        assert!(built.zero_external_sdk && built.size_bytes > 0);
        if name == "int_ec.zed" {
            assert_eq!(built.exit_code, 7);
        }
    }
    Ok(())
}

fn check_rejected_apis(session: &CrossLinkerSession, dir: &Path, app: &Path) -> TestRes {
    for (fname, mode) in [
        ("f64_pr.zed", AotOutputMode::ExitCode),
        ("op_sil.zed", AotOutputMode::PrintResult),
    ] {
        let mut cfg = CrossBuildConfig::for_triple(ReleaseTargetTriple::X86_64Linux);
        cfg.output_mode = mode;
        assert!(
            build_cross_target_with_session(session, &dir.join(fname), &dir.join("bad"), &cfg)
                .is_err()
        );
    }
    let no_main = dir.join("lib_only.zed");
    fs::write(&no_main, "helper(x: int) -> int = x + 1;\n")?;
    let x64_cfg = CrossBuildConfig::for_triple(ReleaseTargetTriple::X86_64Linux);
    assert!(
        build_cross_target_with_session(session, &no_main, &dir.join("bad"), &x64_cfg).is_err()
    );
    let warn_f = dir.join("warn.zed");
    fs::write(&warn_f, "main() -> int = (1 + 2) else #divByZero -> 0;\n")?;
    let mut wcfg = CrossBuildConfig::for_triple(ReleaseTargetTriple::X86_64Linux);
    wcfg.deny_warnings = true;
    assert!(build_cross_target_with_session(session, &warn_f, &dir.join("bad"), &wcfg).is_err());
    let fake_root = dir.join("bad_link_root");
    fs::create_dir_all(fake_root.join("zed/backend/link"))?;
    fs::write(
        fake_root.join("zed/backend/link/dispatch.zed"),
        "main() -> int = 0;\n",
    )?;
    assert!(CrossLinkerSession::load_from_root(&fake_root).is_err());
    let syn_root = dir.join("syn_link_root");
    fs::create_dir_all(syn_root.join("zed/backend/link"))?;
    fs::write(
        syn_root.join("zed/backend/link/dispatch.zed"),
        "broken( = ;\n",
    )?;
    assert!(CrossLinkerSession::load_from_root(&syn_root).is_err());
    let space_app = dir.join("my app.zed");
    fs::write(&space_app, "main() -> int = 1;\n")?;
    assert!(
        build_cross_target_with_session(session, &space_app, &dir.join("sp.out"), &x64_cfg).is_ok()
    );
    assert!(build_cross_target(&dir.join("absent.zed"), &dir.join("x"), &x64_cfg).is_err());
    assert!(build_cross_target_with_session(session, app, &app.join("sub/out"), &x64_cfg).is_err());
    assert!(build_cross_target_with_session(session, app, dir, &x64_cfg).is_err());
    let bad_arity = dir.join("bad_arity.zed");
    fs::write(&bad_arity, "main(a: int, b: int) -> int = a + b;\n")?;
    assert!(
        build_cross_target_with_session(session, &bad_arity, &dir.join("ba.out"), &x64_cfg)
            .is_err()
    );
    assert!(run_cross_target_binary(&dir.join("absent.zed"), &[], &x64_cfg).is_err());
    assert!(CrossLinkerSession::load_from_root(dir).is_err());
    Ok(())
}

fn check_audit_rejections(dir: &Path, app: &Path) -> TestRes {
    let x64_cfg = CrossBuildConfig::for_triple(ReleaseTargetTriple::X86_64Linux);
    for (tag, body) in [
        (
            "stub_err",
            "link_program_bytes_by_index(i: int, a: Bytes, b: Bytes, c: int, d: Utf8String) -> #linkError = #linkError;\nmain() -> int = 0;\n",
        ),
        (
            "stub_bad_bin",
            "link_program_bytes_by_index(i: int, a: Bytes, b: Bytes, c: int, d: Utf8String) -> [int] = [0, 1, 2];\nmain() -> int = 0;\n",
        ),
        (
            "stub_arity",
            "link_program_bytes_by_index() -> [int] = [];\nmain() -> int = 0;\n",
        ),
    ] {
        let rt = dir.join(tag);
        fs::create_dir_all(rt.join("zed/backend/link"))?;
        fs::write(rt.join("zed/backend/link/dispatch.zed"), body)?;
        let stub = CrossLinkerSession::load_from_root(&rt)?;
        assert!(
            build_cross_target_with_session(&stub, app, &dir.join(format!("{tag}.out")), &x64_cfg)
                .is_err()
        );
    }
    let bad_utf8_root = dir.join("bad_utf8_root");
    fs::create_dir_all(bad_utf8_root.join("zed/backend/link"))?;
    fs::write(
        bad_utf8_root.join("zed/backend/link/dispatch.zed"),
        [0xffu8, 0xfe],
    )?;
    assert!(CrossLinkerSession::load_from_root(&bad_utf8_root).is_err());
    let bad_manifest_dir = dir.join("bad_man_ws");
    fs::create_dir_all(&bad_manifest_dir)?;
    fs::write(bad_manifest_dir.join("zed.manifest"), [0xffu8, 0xfe])?;
    let bm_app = bad_manifest_dir.join("m.zed");
    fs::write(&bm_app, "main() -> int = 1;\n")?;
    assert!(build_cross_target(&bm_app, &dir.join("bm.out"), &x64_cfg).is_err());
    let mut trunc_elf = vec![0u8; 64];
    trunc_elf[..5].copy_from_slice(b"\x7fELF\x02");
    trunc_elf[18..20].copy_from_slice(&62u16.to_le_bytes());
    assert!(audit_cross_binary(ReleaseTargetTriple::X86_64Linux, &trunc_elf).is_err());
    assert!(
        run_cross_target_binary(
            app,
            &[],
            &CrossBuildConfig::for_triple(ReleaseTargetTriple::Aarch64Windows)
        )
        .is_err()
    );
    assert!(
        validate_release_triple_request(ReleaseTargetTriple::X86_64Linux, Some("cranelift"))
            .is_err()
    );
    assert!(
        validate_release_triple_request(ReleaseTargetTriple::X86_64Linux, Some("bogus")).is_err()
    );
    for &t in ALL_RELEASE_TARGET_TRIPLES {
        assert_eq!(ReleaseTargetTriple::from_index(t.index()), Some(t));
        assert!(audit_cross_binary(t, b"bad").is_err());
    }
    assert_eq!(ReleaseTargetTriple::from_index(99), None);
    let mut bad_pe = vec![0u8; 128];
    bad_pe[0..2].copy_from_slice(b"MZ");
    bad_pe[0x3c..0x40].copy_from_slice(&64u32.to_le_bytes());
    assert!(audit_cross_binary(ReleaseTargetTriple::X86_64Windows, &bad_pe).is_err());
    assert!(
        build_cross_target(
            app,
            &dir.join("direct_out"),
            &CrossBuildConfig::for_triple(ReleaseTargetTriple::Wasm32Wasi)
        )
        .is_ok()
    );
    Ok(())
}

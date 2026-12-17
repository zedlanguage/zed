//! In-process unit coverage tests for `zedc build/run/targets --target <release-triple>`.

#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use clap::Parser;
use zed_driver::{BuildEnv, ReleaseTargetTriple, discover_libzed_root};

use crate::commands::execute_target;
use crate::inspect_commands::TargetsArgs;
use crate::{BuildCliArgs, Cli, CliOptLevel, CliOutputMode, Command, TargetSpecArgs, execute};

static SEQ: AtomicU64 = AtomicU64::new(0);

fn scratch(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!(
        "zedc-cross-unit-{tag}-{}-{}",
        std::process::id(),
        SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

fn write_sum_app(dir: &Path) -> PathBuf {
    let src = dir.join("app.zed");
    fs::write(
        &src,
        "sum_n(n: int) -> int = loop i { initial .s = 0; while i <= n; s' = s + i; }.s;\n\
         main() -> int = sum_n(10);\n",
    )
    .unwrap();
    src
}

fn build_args(file: PathBuf, output: PathBuf, target: &str, json: bool) -> BuildCliArgs {
    BuildCliArgs {
        file,
        output,
        strip: true,
        no_dwarf: true,
        opt: CliOptLevel::Release,
        stack_limit: 64,
        output_mode: CliOutputMode::Print,
        target: Some(target.to_owned()),
        backend: None,
        json,
        verify_pins: false,
        remarks: None,
        deny_warnings: false,
        cpu_tiers: None,
        dot_assign: true,
        c_library: false,
        debug: false,
        debug_info: false,
        strict: false,
        target_spec: TargetSpecArgs::default(),
    }
}

#[test]
fn cross_target_cli_targets_build_and_emit_obj_paths() {
    let dir = scratch("build");
    let src = write_sum_app(&dir);
    let src_s = src.to_str().unwrap();

    let chk_j = execute(Command::Targets(TargetsArgs {
        check: Some("aarch64-macos".to_owned()),
        backend: Some("pure-zed".to_owned()),
        json: true,
    }))
    .unwrap();
    assert!(chk_j.contains("\"target_triple\":\"aarch64-macos\""));
    let chk_p = execute(Command::Targets(TargetsArgs {
        check: Some("x86_64-windows".to_owned()),
        backend: None,
        json: false,
    }))
    .unwrap();
    assert!(chk_p.contains("zero_external_sdk=true"));
    assert!(
        execute(Command::Targets(TargetsArgs {
            check: Some("aarch64-windows".to_owned()),
            backend: Some("cranelift".to_owned()),
            json: true,
        }))
        .is_err()
    );

    let out_lx = dir.join("app_lx");
    let built_j = execute(Command::Build(build_args(
        src.clone(),
        out_lx.clone(),
        "x86_64-linux",
        true,
    )))
    .unwrap();
    assert!(built_j.contains("\"schema\":\"zedc.build.v1\"") && out_lx.is_file());

    let out_wasi = dir.join("app.wasm");
    let cli_wasi = Cli::try_parse_from([
        "zedc",
        "build",
        "--target",
        "wasm32-wasi",
        "--wasi",
        src_s,
        "-o",
        out_wasi.to_str().unwrap(),
    ])
    .unwrap();
    assert!(execute_target(cli_wasi).unwrap().contains("format=wasm") && out_wasi.is_file());

    let out_mac = dir.join("app_mac");
    let cli_mac = Cli::try_parse_from([
        "zedc",
        "build",
        "--backend",
        "pure-zed",
        "--target",
        "aarch64-macos",
        src_s,
        "-o",
        out_mac.to_str().unwrap(),
    ])
    .unwrap();
    assert!(execute_target(cli_mac).unwrap().contains("format=macho64"));
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cross_target_cli_emit_obj_and_host_run_paths() {
    let dir = scratch("run");
    let src = write_sum_app(&dir);
    let src_s = src.to_str().unwrap();

    for (triple, ext_name) in [
        ("x86_64-linux", "obj_x64.o"),
        ("aarch64-linux", "obj_a64.o"),
        ("aarch64-macos", "obj_a64_mac.o"),
    ] {
        let op = dir.join(ext_name);
        let cli_obj = Cli::try_parse_from([
            "zedc",
            "build",
            "--backend",
            "pure-zed",
            "--target",
            triple,
            "--emit-obj",
            src_s,
            "-o",
            op.to_str().unwrap(),
        ])
        .unwrap();
        assert!(execute_target(cli_obj).unwrap().contains("emitted ") && op.is_file());
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let run_lx =
            Cli::try_parse_from(["zedc", "run", "--target", "x86_64-linux", src_s]).unwrap();
        assert_eq!(execute_target(run_lx).unwrap(), "55");
        let run_pz = Cli::try_parse_from([
            "zedc",
            "run",
            "--backend",
            "pure-zed",
            "--target",
            "x86_64-linux",
            src_s,
        ])
        .unwrap();
        assert_eq!(execute_target(run_pz).unwrap(), "55");
    }
    let run_wasi = Cli::try_parse_from(["zedc", "run", "--target", "wasm32-wasi", src_s]).unwrap();
    let has_wasmtime = std::process::Command::new("wasmtime")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    if has_wasmtime {
        assert_eq!(execute_target(run_wasi).unwrap(), "55");
    } else {
        assert!(execute_target(run_wasi).is_err());
    }
    let _ = fs::remove_dir_all(&dir);
}

const FAIL_CLOSED_PREFIXES: &[&[&str]] = &[
    &["zedc", "build", "--target", "x86_64-linux", "--c-library"],
    &[
        "zedc",
        "build",
        "--target",
        "x86_64-linux",
        "--backend",
        "cranelift",
    ],
    &[
        "zedc",
        "build",
        "--target",
        "x86_64-linux",
        "--debug-nan-origin",
    ],
    &[
        "zedc",
        "build",
        "--target",
        "x86_64-linux",
        "--cpu-tiers",
        "baseline",
    ],
    &[
        "zedc",
        "build",
        "--target",
        "x86_64-linux",
        "--remarks",
        "all",
    ],
    &[
        "zedc",
        "build",
        "--target",
        "x86_64-windows",
        "--backend",
        "pure-zed",
        "--emit-obj",
    ],
    &[
        "zedc",
        "build",
        "--target",
        "aarch64-macos",
        "--gpu-backend",
        "cuda",
    ],
    &["zedc", "build", "--target", "x86_64-macos", "--wasi"],
    &["zedc", "build", "--target", "wasm32-wasi", "--standalone"],
    &["zedc", "run", "--target", "aarch64-windows"],
    &[
        "zedc",
        "run",
        "--target",
        "x86_64-linux",
        "--backend",
        "cranelift",
    ],
    &[
        "zedc",
        "run",
        "--target",
        "x86_64-linux",
        "--debug-nan-origin",
    ],
    &["zedc", "run", "--target", "x86_64-linux", "--interp"],
];

#[test]
fn cross_target_cli_fail_closed_and_s0_injection_guards() {
    let dir = scratch("neg");
    let src = write_sum_app(&dir);
    let src_s = src.to_str().unwrap();
    for prefix in FAIL_CLOSED_PREFIXES {
        let mut argv: Vec<&str> = prefix.to_vec();
        argv.push(src_s);
        let parsed = Cli::try_parse_from(argv.iter().copied()).unwrap();
        assert!(
            execute_target(parsed).is_err(),
            "expected error for {argv:?}"
        );
    }
    let bad_sub = Cli::try_parse_from(["zedc", "targets", "--target", "x86_64-linux"]).unwrap();
    assert!(execute_target(bad_sub).is_err());
    let non_run = Cli::try_parse_from(["zedc", "targets"]).unwrap();
    assert!(
        crate::pure_zed_cmd::run_cross_target(&non_run, ReleaseTargetTriple::X86_64Linux).is_err()
    );
    if discover_libzed_root(&dir).is_some()
        || discover_libzed_root(Path::new(env!("CARGO_MANIFEST_DIR"))).is_some()
    {
        let env_wasi = BuildEnv::for_triple(ReleaseTargetTriple::Wasm32Wasi);
        assert!(
            env_wasi
                .inject_s0_constants("x = ZED_TARGET_TRIPLE;\n")
                .is_some()
        );
        assert!(
            env_wasi
                .inject_s0_constants("ZED_TARGET_TRIPLE = \"x\";\n")
                .is_none()
        );
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn pure_zed_cmd_fast_helpers_and_renderers() {
    use super::*;
    assert!(finish_run_output("hi\n".into(), "warn\n".into(), 0).unwrap() == "hi");
    assert!(
        finish_run_output("hi".into(), String::new(), 0)
            .unwrap()
            .is_empty()
    );
    assert!(finish_run_output("out".into(), "err".into(), 2).is_err());

    assert_eq!(resolve_pure_zed_target(false, None).unwrap(), "cpu");
    assert_eq!(resolve_pure_zed_target(false, Some("gpu")).unwrap(), "gpu");
    assert_eq!(resolve_pure_zed_target(true, None).unwrap(), "c-library");
    assert_eq!(
        resolve_pure_zed_target(true, Some("c_library")).unwrap(),
        "c-library"
    );
    assert!(resolve_pure_zed_target(true, Some("gpu")).is_err());

    let p = Path::new("/tmp/a.zed");
    assert_eq!(
        resolve_output_path(p, Path::new("/tmp/x"), None),
        PathBuf::from("/tmp/x")
    );
    assert_eq!(
        resolve_output_path(p, Path::new(""), Some("o")),
        PathBuf::from("/tmp/a.o")
    );
    assert_eq!(
        resolve_output_path(p, Path::new(""), None),
        PathBuf::from("/tmp/a")
    );
    assert_eq!(
        resolve_output_path(Path::new("/tmp/noext"), Path::new(""), None),
        PathBuf::from("/tmp/noext.out")
    );

    assert!(render_emit_obj_output(p, "x86_64", "elf64", 10, 4, 1, true).contains("object"));
    assert!(render_emit_obj_output(p, "x86_64", "elf64", 10, 4, 1, false).contains("emitted"));
    assert!(render_clib_output(p, 10, 1, true).contains("c-library"));
    assert!(render_clib_output(p, 10, 1, false).contains("c-library"));

    let non_build = Cli::try_parse_from(["zedc", "targets"]).unwrap();
    assert!(build_pure_zed_from_cli(&non_build).is_err());
    assert!(run_pure_zed(&non_build).is_err());

    let dir = scratch("pz_fast");
    let src = write_sum_app(&dir);
    let s = src.to_str().unwrap();
    for argv in [
        &[
            "zedc",
            "build",
            "--backend",
            "pure-zed",
            "--debug-nan-origin",
            s,
        ][..],
        &[
            "zedc",
            "build",
            "--backend",
            "pure-zed",
            "--cpu-tiers",
            "baseline",
            s,
        ][..],
        &[
            "zedc",
            "build",
            "--backend",
            "pure-zed",
            "--remarks",
            "all",
            s,
        ][..],
        &[
            "zedc",
            "build",
            "--backend",
            "pure-zed",
            "--emit-obj",
            "--c-library",
            s,
        ][..],
        &[
            "zedc",
            "build",
            "--backend",
            "pure-zed",
            "--target",
            "gpu",
            s,
        ][..],
        &[
            "zedc",
            "run",
            "--backend",
            "pure-zed",
            "--debug-nan-origin",
            s,
        ][..],
        &["zedc", "run", "--backend", "pure-zed", "--interp", s][..],
        &["zedc", "run", "--backend", "pure-zed", "--target", "gpu", s][..],
    ] {
        let cli = Cli::try_parse_from(argv).unwrap();
        assert!(execute_target(cli).is_err(), "argv={argv:?}");
    }
    let exe_built = zed_driver::PureZedBuildOutput {
        output_path: PathBuf::from("/tmp/app"),
        size_bytes: 12345,
        object_bytes: 6789,
        text_bytes: 4096,
        rodata_bytes: 512,
        debug_bytes: 0,
        stripped: true,
        compiler_bin: PathBuf::from("/tmp/zed-pure-cc"),
        compiler_origin: zed_driver::PureZedCompilerOrigin::CachedStage2,
    };
    assert!(render_exe_output(&exe_built, false).contains("built "));
    assert!(render_exe_output(&exe_built, true).contains("\"pure-zed\""));
    let _ = fs::remove_dir_all(&dir);
}

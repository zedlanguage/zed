//! End-to-end verification of `zedc build --target <triple>` and `zedc run --target <triple>`
//! zero-external-SDK cross-compilation across all 7 release targets (`design/05-04 §7`).

#![forbid(unsafe_code)]

#[path = "r10_cross_target_cli_parity/helpers.rs"]
mod helpers;
#[path = "r10_cross_target_cli_parity/neg_helpers.rs"]
mod neg_helpers;

use std::fs;
use std::path::Path;
use std::process::Command;

use helpers::{
    APP_MAIN_ARGS_SRC, PURE_PARITY_SRC, TempDirGuard, TestRes, assert_all_aliases, json_num_field,
    json_str_field, locate_or_build_zedc, run_zedc, verify_target_binary,
};
use zed_codegen::strategy::{SchedulerModel, TargetSpec as CgTargetSpec};
use zed_driver::{
    ALL_RELEASE_TARGET_TRIPLES, BuildEnv, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    ReleaseTargetTriple, SyntaxMode, discover_libzed_root, verify_cli_differential_with_mode,
    verify_differential_with_mode,
};

fn build_and_compare_pair(
    zedc: &Path,
    dir_a: &Path,
    dir_b: &Path,
    triple: ReleaseTargetTriple,
) -> TestRes {
    let slug = triple.as_str();
    let (out_a, out_b) = (
        dir_a.join(format!("bin_{slug}")),
        dir_b.join(format!("bin_{slug}")),
    );
    let (oa_s, ob_s) = (out_a.to_str().ok_or("utf8")?, out_b.to_str().ok_or("utf8")?);
    let ra = run_zedc(
        zedc,
        dir_a,
        &["build", "--target", slug, "--json", "app.zed", "-o", oa_s],
        true,
    )?;
    assert!(
        ra.status.success(),
        "[{slug}] {}",
        String::from_utf8_lossy(&ra.stderr)
    );
    let ja = String::from_utf8(ra.stdout)?;
    assert_eq!(json_str_field(&ja, "schema"), Some("zedc.build.v1"));
    assert_eq!(json_str_field(&ja, "target_triple"), Some(slug));
    assert_eq!(json_str_field(&ja, "format"), Some(triple.bin_format()));
    assert_eq!(json_str_field(&ja, "backend"), Some("pure-zed"));
    assert!(ja.contains("\"zero_external_sdk\":true"));

    let rb = run_zedc(
        zedc,
        dir_b,
        &[
            "build",
            "--target",
            slug,
            "--backend",
            "pure-zed",
            "--json",
            "app.zed",
            "-o",
            ob_s,
        ],
        true,
    )?;
    assert!(
        rb.status.success(),
        "[{slug}] {}",
        String::from_utf8_lossy(&rb.stderr)
    );
    let jb = String::from_utf8(rb.stdout)?;
    assert_eq!(json_str_field(&ja, "blake3"), json_str_field(&jb, "blake3"));
    let (ba, bb) = (fs::read(&out_a)?, fs::read(&out_b)?);
    assert_eq!(ba, bb, "[{slug}] determinism drift");
    assert_eq!(json_num_field(&ja, "size_bytes"), Some(ba.len() as u64));
    verify_target_binary(triple, &out_a, &ba)
}

#[test]
fn cli_builds_all_seven_targets_deterministically_with_zero_external_sdk() -> TestRes {
    let zedc = locate_or_build_zedc()?;
    let (dir_a, dir_b) = (TempDirGuard::new("all7_a")?, TempDirGuard::new("all7_b")?);
    fs::write(dir_a.path().join("app.zed"), APP_MAIN_ARGS_SRC)?;
    fs::write(dir_b.path().join("app.zed"), APP_MAIN_ARGS_SRC)?;

    for &triple in ALL_RELEASE_TARGET_TRIPLES {
        build_and_compare_pair(&zedc, dir_a.path(), dir_b.path(), triple)?;
    }
    let x64_s = dir_a.path().join("bin_x86_64-linux").display().to_string();
    let chk = run_zedc(
        &zedc,
        dir_a.path(),
        &["check-exe", &x64_s, "app.zed", "--json"],
        false,
    )?;
    assert!(
        chk.status.success(),
        "{}",
        String::from_utf8_lossy(&chk.stderr)
    );
    let ct = String::from_utf8(chk.stdout)?;
    assert!(
        ct.contains("\"ok\":true")
            && ct.contains("\"disallowed_symbols\":0")
            && ct.contains("\"rpath_count\":0")
    );

    assert_all_aliases();
    let alias_out = dir_a.path().join("alias_mac");
    let ar = run_zedc(
        &zedc,
        dir_a.path(),
        &[
            "build",
            "--target",
            "aarch64-apple-darwin",
            "app.zed",
            "-o",
            alias_out.to_str().ok_or("utf8")?,
        ],
        true,
    )?;
    assert!(
        ar.status.success()
            && String::from_utf8(ar.stdout)?.contains("target=aarch64-macos, format=macho64")
    );
    assert_eq!(
        fs::read(&alias_out)?,
        fs::read(dir_a.path().join("bin_aarch64-macos"))?
    );
    assert!(
        run_zedc(
            &zedc,
            dir_a.path(),
            &["build", "--target", "x86_64-pc-windows-msvc", "app.zed"],
            true
        )?
        .status
        .success()
    );
    assert!(dir_a.path().join("app.exe").is_file());
    assert!(
        run_zedc(
            &zedc,
            dir_a.path(),
            &["build", "--target", "wasm32-wasip1", "--wasi", "app.zed"],
            true
        )?
        .status
        .success()
    );
    assert!(dir_a.path().join("app.wasm").is_file());
    Ok(())
}

fn verify_libzed_arch_s0(zedc: &Path, tmp_dir: &Path) -> TestRes {
    let Some(libzed_dir) = discover_libzed_root(Path::new(env!("CARGO_MANIFEST_DIR"))) else {
        return Ok(());
    };
    let pkg = tmp_dir.join("libzed_s0");
    fs::create_dir_all(&pkg)?;
    fs::write(
        pkg.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\ngrants = \"arch_s0: stdio;\";\n",
    )?;
    fs::write(
        pkg.join("arch_s0.zed"),
        "import libzed.sys.arch.spec.{target_from_triple, target_x86_64_linux, target_is_serial};\n\
         main(m: MainArgs) -> int {\n\
           spec = target_from_triple(ZED_TARGET_TRIPLE) else #unknownTarget -> target_x86_64_linux();\n\
           ser = if target_is_serial(spec) then \"serial\" else \"mt\";\n\
           m.stdout <- spec.triple ++ \":\" ++ ser ++ \"\\n\";\n\
           0\n\
         }\n",
    )?;
    let out_w = pkg.join("arch_wasi.wasm");
    let cmd = Command::new(zedc)
        .current_dir(&pkg)
        .env("ZED_LIBZED_DIR", &libzed_dir)
        .args([
            "build",
            "--target",
            "wasm32-wasi",
            "arch_s0.zed",
            "-o",
            out_w.to_str().ok_or("utf8")?,
        ])
        .output()?;
    assert!(
        cmd.status.success(),
        "{}",
        String::from_utf8_lossy(&cmd.stderr)
    );
    if let Ok(wt) = Command::new("wasmtime").arg(&out_w).output() {
        assert!(wt.status.success());
        assert_eq!(String::from_utf8(wt.stdout)?, "wasm32-wasi:serial\n");
    }
    Ok(())
}

#[test]
fn s0_target_spec_specialization_and_libzed_arch_pe() -> TestRes {
    let zedc = locate_or_build_zedc()?;
    let tmp = TempDirGuard::new("s0_spec")?;
    let s0_src = "main(m: MainArgs) -> int {\n\
      bits = if ZED_TARGET_PTR_BITS == 32 then \"32b\" else \"64b\";\n\
      thr = if ZED_TARGET_HAS_THREADS then \"mt\" else \"st\";\n\
      m.stdout <- ZED_TARGET_OS ++ \":\" ++ ZED_TARGET_ARCH ++ \":\" ++ bits ++ \":\" ++ thr ++ \"\\n\";\n\
      0\n\
    }\n";
    fs::write(tmp.path().join("s0_spec.zed"), s0_src)?;
    let (lx, ws) = (tmp.path().join("s0_lx"), tmp.path().join("s0_ws.wasm"));
    assert!(
        run_zedc(
            &zedc,
            tmp.path(),
            &[
                "build",
                "--target",
                "x86_64-linux",
                "--no-threads",
                "s0_spec.zed",
                "-o",
                lx.to_str().ok_or("utf8")?
            ],
            true
        )?
        .status
        .success()
    );
    assert!(
        run_zedc(
            &zedc,
            tmp.path(),
            &[
                "build",
                "--target",
                "wasm32-wasi",
                "s0_spec.zed",
                "-o",
                ws.to_str().ok_or("utf8")?
            ],
            true
        )?
        .status
        .success()
    );
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    assert_eq!(
        String::from_utf8(Command::new(&lx).output()?.stdout)?,
        "linux:x86_64:64b:st\n"
    );
    if let Ok(out_ws) = Command::new("wasmtime").arg(&ws).output() {
        assert!(out_ws.status.success());
        assert_eq!(String::from_utf8(out_ws.stdout)?, "wasi:wasm32:32b:st\n");
    }
    verify_libzed_arch_s0(&zedc, tmp.path())?;

    let env_mac = BuildEnv::for_triple(ReleaseTargetTriple::Aarch64Macos);
    let env_wasi = BuildEnv::for_triple(ReleaseTargetTriple::Wasm32Wasi);
    let env_sc = env_mac.with_codegen_spec(CgTargetSpec::default().single_core().freestanding());
    assert_eq!(
        ReleaseTargetTriple::Aarch64Macos.abi_profile(),
        "apple-arm64"
    );
    assert_eq!(ReleaseTargetTriple::Wasm32Wasi.ptr_bits(), 32);
    assert!(
        env_wasi
            .inject_s0_constants("x = MY_ZED_TARGET_TRIPLE ++ ZED_TARGET_TRIPLE")
            .is_some()
    );
    assert!(env_mac.is_hermetic() && env_wasi.is_hermetic() && env_sc.is_hermetic());
    assert_ne!(env_mac.digest(), env_wasi.digest());
    assert_ne!(env_mac.digest(), env_sc.digest());
    assert_eq!(
        env_sc.target.to_codegen_target_spec().scheduler(),
        SchedulerModel::SerialCooperative
    );
    assert_eq!(
        env_wasi.target.to_codegen_target_spec().scheduler(),
        SchedulerModel::SerialCooperative
    );
    Ok(())
}

#[test]
fn four_way_differential_parity_host_run_and_targets_report() -> TestRes {
    let zedc = locate_or_build_zedc()?;
    let tmp = TempDirGuard::new("4way_run")?;

    let rep = verify_differential_with_mode(
        "r10_cross_pure_4way",
        PURE_PARITY_SRC,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, "int:400");
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let cli_rep = verify_cli_differential_with_mode(
        "r10_cross_cli_4way",
        APP_MAIN_ARGS_SRC,
        &["app.zed"],
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(cli_rep.exit_code, 42);
    assert_eq!(cli_rep.kernel_stdout, b"sum_sq=385\n");
    assert_eq!(cli_rep.kernel_stderr, b"audit:ok\n");
    assert!(cli_rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    fs::write(tmp.path().join("pure.zed"), PURE_PARITY_SRC)?;
    let run_out = |args: &[&str]| -> Result<String, Box<dyn std::error::Error>> {
        let o = run_zedc(&zedc, tmp.path(), args, false)?;
        assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
        Ok(String::from_utf8(o.stdout)?)
    };
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    assert_eq!(
        run_out(&["run", "--target", "x86_64-linux", "pure.zed"])?.trim(),
        "400"
    );
    assert_eq!(
        run_out(&["run", "--target", "wasm32-wasi", "pure.zed"])?.trim(),
        "400"
    );
    let tj = run_out(&["targets", "--json"])?;
    assert!(tj.contains("\"release_targets\":[") && tj.contains("\"triple\":\"aarch64-macos\""));
    assert!(
        run_out(&["targets", "--check", "aarch64-windows", "--json"])?.contains("\"ready\":true")
    );
    assert!(run_out(&["targets", "--check", "x86_64-macos"])?.contains("zero_external_sdk=true"));
    Ok(())
}

#[test]
fn fail_closed_cli_negative_controls_and_api_audit() -> TestRes {
    let zedc = locate_or_build_zedc()?;
    neg_helpers::run_cli_negative_controls(&zedc)?;
    neg_helpers::run_api_abi_and_audit_checks()
}

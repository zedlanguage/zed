//! End-to-end CLI verification of live RTX 3050 CUDA + Vulkan/SPIR-V compute queue execution
//! (`zedc run --target gpu --gpu-backend cuda|spirv`, `zedc build --target gpu --gpu-backend spirv`)
//! matching `zed-kernel` / differential oracle bit-for-bit across both `Legacy` and `DotAssign`
//! syntax modes, plus fail-closed negative controls (`R9-02b`).
#![forbid(unsafe_code)]

use std::{
    error::Error,
    fs,
    path::Path,
    process::{Command, Output},
};
use zed_codegen::{
    gpu::{
        ozaki::{OzakiSku, default_ozaki_int8_spec, verify_ozaki_cert_with},
        vulkan_exec::{SPIRV_MAGIC, vulkan_launcher_path},
    },
    mlir::with_temporary_artifact,
};
use zed_driver::{OracleConfig, verify_differential_with_mode};
use zed_syntax::SyntaxMode;
use zed_verify::{encode_bilinear_cert, karatsuba_2limb_cert, verify_bilinear_cert};

type Res<T = ()> = Result<T, Box<dyn Error>>;

fn zedc(dir: &Path, args: &[&str]) -> Res<Output> {
    Ok(Command::new(env!("CARGO_BIN_EXE_zedc"))
        .current_dir(dir)
        .args(args)
        .output()?)
}

fn require_ok(out: Output) -> Res<(String, String)> {
    let stderr = String::from_utf8(out.stderr)?;
    assert!(out.status.success(), "zedc failed:\n{stderr}");
    Ok((String::from_utf8(out.stdout)?, stderr))
}

#[test]
fn live_rtx3050_cuda_and_vulkan_cli_match_kernel_oracle_bit_for_bit() -> Res {
    let cases: &[(&str, &str, SyntaxMode, &str)] = &[
        (
            "karatsuba_mul",
            "main() -> int = 65537 * 65537;",
            SyntaxMode::Legacy,
            "4295098369",
        ),
        (
            "float_mix",
            "mix(x: f64, y: f64) -> f64 = (x + y) * 0.5;\nmain() -> f64 = mix(1.25, 2.5);",
            SyntaxMode::Legacy,
            "1.875",
        ),
        (
            "tiled_dot_dotassign",
            "dot4(a: [int], b: [int]) -> int {\n  loop i {\n    initial acc = 0;\n    while i < 4;\n    acc' = acc + (a[i] else _ -> 0) * (b[i] else _ -> 0);\n    acc'\n  }\n}\nmain() -> int {\n  r0 = dot4([3, -2, 5, 7], [4, 1, -3, 2]);\n  r1 = dot4([1, 6, -4, 8], [2, -1, 5, 3]);\n  r0 * 100 + r1\n}",
            SyntaxMode::DotAssign,
            "900",
        ),
        (
            "array_record_tuple",
            "main() -> (int, f64, bool) {\n  xs = [10, 20, 30];\n  ys = xs.set(1, 25) else _ -> xs;\n  s = (ys[0] else _ -> 0) + (ys[1] else _ -> 0) + (ys[2] else _ -> 0);\n  (s, 3.5 + 0.25, s == 65)\n}",
            SyntaxMode::DotAssign,
            "(65, 3.75, true)",
        ),
    ];

    with_temporary_artifact(|anchor| {
        let dir = anchor.parent().ok_or("missing temp dir")?;
        for &(tag, src, mode, expected) in cases {
            let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), mode)?;
            assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical, "{tag}");
            assert_eq!(rep.kernel_canonical, rep.aot_canonical, "{tag}");

            let file_name = format!("{tag}.zed");
            fs::write(dir.join(&file_name), src)?;

            let mut cuda_args = vec![
                "run",
                &file_name,
                "--target",
                "gpu",
                "--gpu-backend",
                "cuda",
            ];
            let mut spv_args = vec![
                "run",
                &file_name,
                "--target",
                "gpu",
                "--gpu-backend",
                "spirv",
            ];
            if mode == SyntaxMode::DotAssign {
                cuda_args.push("--dot-assign");
                spv_args.push("--dot-assign");
            }
            let (cuda_out, _) = require_ok(zedc(dir, &cuda_args)?)?;
            let (vk_out, _) = require_ok(zedc(dir, &spv_args)?)?;
            assert_eq!(cuda_out.trim(), expected, "[{tag}] CUDA mismatch");
            assert_eq!(vk_out.trim(), expected, "[{tag}] Vulkan SPIR-V mismatch");
            assert_eq!(cuda_out, vk_out, "[{tag}] CUDA != Vulkan stdout");
        }
        Ok::<_, Box<dyn Error>>(())
    })
}

#[test]
fn live_vulkan_and_cuda_nan_origin_and_built_launcher_parity() -> Res {
    with_temporary_artifact(|anchor| {
        let dir = anchor.parent().ok_or("missing temp dir")?;
        let nan_src = "bad(x: f64) -> f64 = x / x;\nmain() -> f64 = (bad(0.0) + 4.0) * 2.0;\n";
        fs::write(dir.join("nan.zed"), nan_src)?;

        for backend in ["cuda", "spirv"] {
            let (out, err) = require_ok(zedc(
                dir,
                &[
                    "run",
                    "nan.zed",
                    "--target",
                    "gpu",
                    "--gpu-backend",
                    backend,
                    "--debug-nan-origin",
                ],
            )?)?;
            assert_eq!(out.trim(), "NaN", "[{backend}] expected NaN");
            assert!(
                err.contains("function=bad NodeId=") && err.contains("operation=Prim(Div)"),
                "[{backend}] unexpected NaN trace: {err}"
            );
            assert_eq!(err.matches("nan-origin:").count(), 1, "[{backend}]");
        }

        // `zedc build --target gpu --gpu-backend spirv -o shader.spv` emits validated `.spv` + launcher.
        fs::write(dir.join("calc.zed"), "main() -> int = 19 * 23;")?;
        let spv_path = dir.join("calc.spv");
        let (built_msg, _) = require_ok(zedc(
            dir,
            &[
                "build",
                "calc.zed",
                "--target",
                "gpu",
                "--gpu-backend",
                "spirv",
                "-o",
                "calc.spv",
            ],
        )?)?;
        assert!(built_msg.contains("built"));
        let spv_bytes = fs::read(&spv_path)?;
        assert!(spv_bytes.starts_with(&SPIRV_MAGIC));
        let launcher = vulkan_launcher_path(&spv_path);
        assert!(launcher.is_file(), "expected companion Vulkan launcher");
        let (run_emb, _) = require_ok(Command::new(&launcher).output()?)?;
        assert_eq!(run_emb.trim(), "437");
        let (run_ext, _) = require_ok(Command::new(&launcher).arg(&spv_path).output()?)?;
        assert_eq!(run_ext.trim(), "437");
        Ok::<_, Box<dyn Error>>(())
    })
}

#[test]
fn fail_closed_negative_controls_vulkan_cuda_and_ozaki_cert() -> Res {
    // 1. Tampered Ozaki II BilinearCert rejected before GPU emission.
    let mut bad_cert = karatsuba_2limb_cert();
    bad_cert.w[0].value = bad_cert.scale.add(&bad_cert.scale);
    let spec = default_ozaki_int8_spec(OzakiSku::AmpereSm86);
    assert!(
        verify_ozaki_cert_with(&spec, || {
            verify_bilinear_cert(&bad_cert)
                .map(|_| encode_bilinear_cert(&bad_cert))
                .map_err(|e| e.to_string())
        })
        .is_err()
    );
    assert!(
        verify_ozaki_cert_with(&spec, || {
            let good = karatsuba_2limb_cert();
            verify_bilinear_cert(&good)
                .map(|_| encode_bilinear_cert(&good))
                .map_err(|e| e.to_string())
        })
        .is_ok()
    );

    // 2. Missing Vulkan ICD / missing CUDA device / corrupted external SPIR-V fail closed cleanly.
    with_temporary_artifact(|anchor| {
        let dir = anchor.parent().ok_or("missing temp dir")?;
        fs::write(dir.join("ok.zed"), "main() -> int = 11 + 31;")?;
        let spv_path = dir.join("ok.spv");
        require_ok(zedc(
            dir,
            &[
                "build",
                "ok.zed",
                "--target",
                "gpu",
                "--gpu-backend",
                "spirv",
                "-o",
                "ok.spv",
            ],
        )?)?;
        let launcher = vulkan_launcher_path(&spv_path);

        let no_vk = Command::new(env!("CARGO_BIN_EXE_zedc"))
            .current_dir(dir)
            .args(["run", "ok.zed", "--target", "gpu", "--gpu-backend", "spirv"])
            .env("VK_ICD_FILENAMES", "/nonexistent/zed_icd.json")
            .env("VK_DRIVER_FILES", "/nonexistent/zed_icd.json")
            .output()?;
        assert!(!no_vk.status.success());
        assert!(String::from_utf8(no_vk.stderr)?.contains("Vulkan:"));

        let no_cuda = Command::new(env!("CARGO_BIN_EXE_zedc"))
            .current_dir(dir)
            .args(["run", "ok.zed", "--target", "gpu", "--gpu-backend", "cuda"])
            .env("CUDA_VISIBLE_DEVICES", "")
            .output()?;
        assert!(!no_cuda.status.success());
        assert!(String::from_utf8(no_cuda.stderr)?.contains("CUDA:"));

        let corrupt_spv = dir.join("corrupt.spv");
        let mut raw = fs::read(&spv_path)?;
        raw[0] = 0xFF;
        fs::write(&corrupt_spv, &raw)?;
        let bad_ext = Command::new(&launcher).arg(&corrupt_spv).output()?;
        assert!(!bad_ext.status.success());
        assert!(String::from_utf8(bad_ext.stderr)?.contains("Vulkan:"));

        // Mocked failing `c++` fails closed atomically without overwriting existing `.spv`.
        let tools = dir.join("mock_tools");
        fs::create_dir(&tools)?;
        std::os::unix::fs::symlink("/usr/bin/false", tools.join("c++"))?;
        let search = std::env::join_paths(std::iter::once(tools).chain(std::env::split_paths(
            &std::env::var_os("PATH").ok_or("PATH")?,
        )))?;
        let orig = fs::read(&spv_path)?;
        let bad_cxx = Command::new(env!("CARGO_BIN_EXE_zedc"))
            .current_dir(dir)
            .args([
                "build",
                "ok.zed",
                "--target",
                "gpu",
                "--gpu-backend",
                "spirv",
                "-o",
                "ok.spv",
            ])
            .env("PATH", &search)
            .output()?;
        assert!(!bad_cxx.status.success());
        assert!(String::from_utf8(bad_cxx.stderr)?.contains("c++"));
        assert_eq!(fs::read(&spv_path)?, orig);
        Ok::<_, Box<dyn Error>>(())
    })
}

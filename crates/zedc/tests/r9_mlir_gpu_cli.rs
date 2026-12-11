//! Numerical artifact routing, exact dynamic provenance and CLI failure handling.
#![forbid(unsafe_code)]
use std::{
    error::Error,
    fs,
    path::Path,
    process::{Command, Output},
};
use zed_codegen::mlir::with_temporary_artifact;
type Result<T = ()> = std::result::Result<T, Box<dyn Error>>;
fn cli(dir: &Path, args: &[&str]) -> Result<Output> {
    Ok(Command::new(env!("CARGO_BIN_EXE_zedc"))
        .current_dir(dir)
        .args(args)
        .output()?)
}
fn success(o: Output) -> Result<(String, String)> {
    let err = String::from_utf8(o.stderr)?;
    assert!(o.status.success(), "{err}");
    Ok((String::from_utf8(o.stdout)?, err))
}
#[test]
fn build_run_and_provenance() -> Result {
    with_temporary_artifact(|file| {
        let dir = file.parent().ok_or("missing directory")?;
        let src = "bad(x: f64) -> f64 = x / x;\nmain() -> f64 = (bad(0.0) + 4.0) * 2.0;\n";
        fs::write(dir.join("test.zed"), src)?;
        for options in [
            &["--debug-nan-origin"][..],
            &["--target", "gpu", "--debug-nan-origin"],
        ] {
            let mut args = vec!["run", "test.zed"];
            args.extend(options);
            let (value, diag) = success(cli(dir, &args)?)?;
            assert_eq!(value.trim(), "NaN");
            assert!(
                diag.contains("function=bad NodeId=") && diag.contains("operation=Prim(Div)"),
                "{diag}"
            );
            let start = src.find("x / x").ok_or("span")?;
            assert!(
                diag.contains(&format!("span={start}..{}", start + 5)),
                "{diag}"
            );
            assert_eq!(diag.matches("nan-origin:").count(), 1);
        }
        fs::write(dir.join("test.zed"), "main() -> int = 7 * 6;")?;
        let (v, diag) = success(cli(
            dir,
            &[
                "run",
                "test.zed",
                "--backend",
                "mlir-llvm",
                "--debug-nan-origin",
            ],
        )?)?;
        assert_eq!(v.trim(), "42");
        assert_eq!(diag.trim(), "nan-origins=0");
        for args in [
            &["--backend", "mlir-llvm"][..],
            &["--target", "gpu", "--gpu-backend", "cuda"],
        ] {
            let mut cmd = vec!["build", "test.zed", "-o", "artifact"];
            cmd.extend(args);
            success(cli(dir, &cmd)?)?;
            let (v, _) = success(Command::new(dir.join("artifact")).output()?)?;
            assert_eq!(v.trim(), "42");
        }
        success(cli(
            dir,
            &[
                "build",
                "test.zed",
                "--target",
                "gpu",
                "--gpu-backend",
                "spirv",
                "-o",
                "shader.spv",
            ],
        )?)?;
        let spv = fs::read(dir.join("shader.spv"))?;
        assert!(spv.starts_with(&[3, 2, 35, 7]));
        let run = cli(
            dir,
            &[
                "run",
                "test.zed",
                "--target",
                "gpu",
                "--gpu-backend",
                "spirv",
            ],
        )?;
        assert!(run.status.success());
        assert_eq!(String::from_utf8(run.stdout)?.trim(), "42");
        for args in [
            &["run", "test.zed", "--gpu-backend", "cuda"][..],
            &[
                "run",
                "test.zed",
                "--target",
                "gpu",
                "--backend",
                "cranelift",
            ],
            &[
                "run",
                "test.zed",
                "--target",
                "mcu",
                "--backend",
                "mlir-llvm",
            ],
        ] {
            assert!(!cli(dir, args)?.status.success());
        }
        Ok(())
    })
}

#[test]
fn negative_certificate_and_checked_cuda_launch() -> Result {
    use zed_codegen::gpu::{GpuTarget, compile_gpu};
    use zed_driver::{CompileConfig, compile_source};
    use zed_verify::{
        encode_bilinear_cert, karatsuba_2limb_cert, toom_cook_3way_cert, verify_bilinear_cert,
    };
    let unit = compile_source(
        "mul.zed",
        "main() -> int = 65537 * 65537;",
        CompileConfig::default(),
    )?;
    let module = &unit.elaborated().ok_or("missing module")?.module;
    with_temporary_artifact(|path| {
        let mut bad = karatsuba_2limb_cert();
        bad.w[0].value = bad.scale.add(&bad.scale);
        for (cert, why) in [
            (bad, "bilinear mismatch"),
            (toom_cook_3way_cert(), "does not describe"),
        ] {
            let err = compile_gpu(
                module,
                &unit.interner,
                unit.atoms,
                GpuTarget::Cuda,
                false,
                path,
                || {
                    verify_bilinear_cert(&cert)
                        .map(|_| encode_bilinear_cert(&cert))
                        .map_err(|e| e.to_string())
                },
            )
            .unwrap_err();
            assert!(err.to_string().contains(why));
            assert!(!path.exists());
        }
        let root = path.parent().ok_or("output parent")?;
        fs::write(root.join("calc.zed"), "main() -> int = 65537 * 65537;")?;
        success(cli(
            root,
            &["build", "calc.zed", "--target", "gpu", "-o", "device"],
        )?)?;
        let binary = root.join("device");
        let (arch, _) = success(
            Command::new("/opt/cuda-13.5/bin/cuobjdump")
                .arg("--list-elf")
                .arg(&binary)
                .output()?,
        )?;
        assert!(arch.contains("sm_86"), "{arch}");
        let live = success(Command::new(&binary).output()?)?;
        assert_eq!(live.0.trim(), "4295098369");
        let hidden = Command::new(binary)
            .env("CUDA_VISIBLE_DEVICES", "")
            .output()?;
        assert!(!hidden.status.success());
        assert!(String::from_utf8(hidden.stderr)?.contains("CUDA:"));
        Ok(())
    })
}

#[test]
fn mutated_backend_input_is_detected_by_the_kernel_reference() -> Result {
    use zed_codegen::{
        gpu::{GpuTarget, compile_gpu},
        mlir::compile_mlir,
    };
    use zed_driver::{CompileConfig, OracleConfig, compile_source, verify_differential};
    use zed_verify::{encode_bilinear_cert, karatsuba_2limb_cert, verify_bilinear_cert};
    let source = "main() -> int = 20 + 22;";
    let reference =
        verify_differential("mutation", source, &OracleConfig::default())?.kernel_canonical;
    let unit = compile_source("mutation.zed", source, CompileConfig::default())?;
    let mut broken = unit.elaborated().ok_or("missing module")?.module.clone();
    let id = broken
        .consts
        .iter_enumerated()
        .find(|(_, c)| matches!(c,zed_zir::ConstVal::Int(x) if x.to_i64()==Some(20)))
        .ok_or("missing literal")?
        .0;
    let Some(zed_zir::ConstVal::Int(value)) = broken.consts.get_mut(id) else {
        return Err("missing literal".into());
    };
    *value = value.add(&value.clone());
    with_temporary_artifact(|path| {
        for gpu in [false, true] {
            if gpu {
                compile_gpu(
                    &broken,
                    &unit.interner,
                    unit.atoms,
                    GpuTarget::Cuda,
                    false,
                    path,
                    || {
                        let c = karatsuba_2limb_cert();
                        verify_bilinear_cert(&c)
                            .map(|_| encode_bilinear_cert(&c))
                            .map_err(|e| e.to_string())
                    },
                )?;
            } else {
                compile_mlir(&broken, &unit.interner, unit.atoms, false, path)?;
            }
            let (text, _) = success(Command::new(path).output()?)?;
            assert_eq!(text.trim(), "62");
            assert_ne!(format!("int:{}", text.trim()), reference);
        }
        Ok(())
    })
}

#[test]
fn discarded_nan_and_unexecuted_arm_have_distinct_traces() -> Result {
    with_temporary_artifact(|path| {
        let root = path.parent().ok_or("parent")?;
        for (input, expected, origin) in [
            ("0.0", "false", "operation=Prim(Div)"),
            ("2.0", "true", "nan-origins=0"),
        ] {
            let src = format!(
                "check_value(x: f64) -> bool = if x == 0.0 {{ (x / x) == 1.0 }} else {{ true }}; main() -> bool = check_value({input});"
            );
            fs::write(root.join("branch.zed"), src)?;
            let (out, err) = success(cli(root, &["run", "branch.zed", "--debug-nan-origin"])?)?;
            assert_eq!(out.trim(), expected);
            assert!(err.contains(origin), "{err}");
        }
        Ok(())
    })
}

#[test]
fn invalid_capabilities_and_tool_errors_leave_the_destination_intact() -> Result {
    with_temporary_artifact(|path| {
        let root = path.parent().ok_or("parent")?;
        fs::write(root.join("main.zed"), "main() -> int = 7;")?;
        fs::write(root.join("out"), "original")?;
        let flags = ["build", "main.zed", "--target", "gpu", "-o", "out"];
        for (suffix, key, val) in [
            (&["--gpu-backend", "cuda"][..], "ZED_CUDA_ARCH", "-o"),
            (&["--gpu-backend", "spirv"][..], "PATH", ""),
        ] {
            let result = Command::new(env!("CARGO_BIN_EXE_zedc"))
                .current_dir(root)
                .args(flags)
                .args(suffix)
                .env(key, val)
                .output()?;
            assert!(!result.status.success());
            assert_eq!(fs::read(root.join("out"))?, b"original");
        }
        for suffix in [
            &["--strict", "--remarks", "all"][..],
            &["--c-library"],
            &["--output-mode", "exit"],
            &["--cpu-tiers", "base"],
        ] {
            let result = Command::new(env!("CARGO_BIN_EXE_zedc"))
                .current_dir(root)
                .args(flags)
                .args(suffix)
                .output()?;
            assert!(!result.status.success());
        }
        let json = success(cli(
            root,
            &[
                "build",
                "main.zed",
                "--backend",
                "MLIR-LLVM",
                "-o",
                "other",
                "--json",
            ],
        )?)?
        .0;
        assert_eq!(
            serde_json::from_str::<serde_json::Value>(&json)?["target"],
            "cpu"
        );
        let unsupported = cli(root, &["run", "main.zed", "--backend", "invalid"])?;
        assert!(!unsupported.status.success());
        assert!(
            !cli(root, &["run", "main.zed", "--target", "gpu", "--interp"])?
                .status
                .success()
        );
        Ok(())
    })
}

#[test]
fn native_and_shader_verifier_failures_are_atomic() -> Result {
    use std::os::unix::fs::symlink;
    with_temporary_artifact(|path| {
        let root = path.parent().ok_or("output parent")?;
        fs::write(root.join("main.zed"), "main() -> int = 9;")?;
        fs::write(root.join("out"), "previous")?;
        let tools = root.join("tools");
        fs::create_dir(&tools)?;
        let search = std::env::join_paths(std::iter::once(tools.clone()).chain(
            std::env::split_paths(&std::env::var_os("PATH").ok_or("PATH")?),
        ))?;
        for (name, device) in [
            ("mlir-opt", false),
            ("mlir-translate", false),
            ("llvm-as", false),
            ("clang++", false),
            ("llvm-link", false),
            ("opt", false),
            ("llc", false),
            ("glslc", true),
            ("spirv-val", true),
        ] {
            let rejected = tools.join(name);
            symlink("/usr/bin/false", &rejected)?;
            let mut cmd = Command::new(env!("CARGO_BIN_EXE_zedc"));
            cmd.current_dir(root)
                .args(["build", "main.zed", "-o", "out"])
                .env("PATH", &search);
            if device {
                cmd.args(["--target", "gpu", "--gpu-backend", "spirv"]);
            } else {
                cmd.args(["--backend", "mlir-llvm"]);
            }
            let result = cmd.output()?;
            assert!(!result.status.success());
            assert!(String::from_utf8(result.stderr)?.contains(name));
            assert_eq!(fs::read(root.join("out"))?, b"previous");
            fs::remove_file(rejected)?;
        }
        let out = Command::new(env!("CARGO_BIN_EXE_zedc"))
            .current_dir(root)
            .args(["build", "main.zed", "--target", "gpu", "-o", "out"])
            .env("ZED_CUDA_ARCH", "sm_99999")
            .output()?;
        assert!(!out.status.success());
        assert!(String::from_utf8(out.stderr)?.contains("nvcc"));
        for opts in [&["--backend", "mlir-llvm"][..], &["--target", "gpu"]] {
            let mut args = vec!["build", "main.zed", "-o", "missing/out"];
            args.extend(opts);
            assert!(!cli(root, &args)?.status.success());
        }
        Ok(())
    })
}

#[test]
fn numerical_entry_reports_frontend_warning_and_runtime_errors() -> Result {
    with_temporary_artifact(|path| {
        let dir = path.parent().ok_or("output parent")?;
        fs::write(
            dir.join("warn.zed"),
            "main() -> int = (1 + 2) else #divByZero -> 0;",
        )?;
        fs::write(dir.join("bad.zed"), "main() -> int = missing_value;")?;
        fs::write(
            dir.join("deep.zed"),
            "count(n: int) -> int = if n == 0 { 0 } else { count(n-1) + 1 }; main() -> int = count(100);",
        )?;
        fs::write(
            dir.join("inf.zed"),
            "main() -> f64 = (1.0 / 0.0) - (1.0 / 0.0);",
        )?;
        for args in [
            &["run", "absent.zed", "--backend", "mlir-llvm"][..],
            &["run", "bad.zed", "--target", "gpu"],
            &[
                "build",
                "warn.zed",
                "--strict",
                "--backend",
                "mlir-llvm",
                "-o",
                "out",
            ],
            &["run", "deep.zed", "--target", "gpu"],
            &["run", "absent.zed", "--debug-nan-origin"],
            &["run", "bad.zed", "--debug-nan-origin"],
            &[
                "build",
                "bad.zed",
                "--backend",
                "cranelift",
                "--debug-nan-origin",
                "-o",
                "out",
            ],
        ] {
            assert!(!cli(dir, args)?.status.success(), "{args:?}");
        }
        let (value, trace) = success(cli(
            dir,
            &["run", "inf.zed", "--debug-nan-origin", "--interp"],
        )?)?;
        assert_eq!(value.trim(), "NaN");
        assert!(trace.contains("operation=Prim(Sub)"), "{trace}");
        Ok(())
    })
}

#[test]
fn provenance_reports_instrumentation_failures_before_running_the_reference() -> Result {
    with_temporary_artifact(|path| {
        let dir = path.parent().ok_or("output parent")?;
        fs::write(
            dir.join("mix.zed"),
            "power(n: int) -> int = if n == 0 { 1 } else { 2 * power(n - 1) }; main() -> f64 = [1.5][power(64)] else _ -> 2.5;",
        )?;
        let err = cli(dir, &["run", "mix.zed", "--debug-nan-origin"])?;
        assert!(!err.status.success());
        let text = String::from_utf8(err.stderr)?;
        assert!(text.contains("NaN provenance execution failed"), "{text}");
        fs::write(dir.join("numeric.zed"), "main() -> f64 = 0.5;")?;
        let err = Command::new(env!("CARGO_BIN_EXE_zedc"))
            .current_dir(dir)
            .env("PATH", "")
            .args(["run", "numeric.zed", "--debug-nan-origin"])
            .output()?;
        assert!(!err.status.success());
        assert!(String::from_utf8(err.stderr)?.contains("mlir-opt"));
        let err = Command::new(env!("CARGO_BIN_EXE_zedc"))
            .current_dir(dir)
            .env("ZED_CUDA_ARCH", "bad")
            .args(["run", "numeric.zed", "--target", "gpu"])
            .output()?;
        assert!(!err.status.success());
        assert!(String::from_utf8(err.stderr)?.contains("invalid CUDA architecture"));
        Ok(())
    })
}

//! Build and execution of optimizing native and device artifacts.
#![forbid(unsafe_code)]
use crate::{Cli, CliOptLevel, Command as Sub, syntax_mode_flag};
use anyhow::{Context, Result, anyhow, bail, ensure};
use clap::{Args, ValueEnum};
use std::{
    path::{Path, PathBuf},
    process::Command,
};
use zed_codegen::{
    OptLevel,
    gpu::{
        GpuTarget, compile_gpu,
        vulkan_exec::{compile_spirv_with_launcher, compile_zir_vulkan_runner},
    },
    mlir::{
        MlirCompileConfig, MlirPgoMode, compile_mlir, compile_mlir_with_config,
        with_temporary_artifact,
    },
};
use zed_driver::{PackageConfig, compile_workspace_file};
use zed_verify::{BilinearCert, karatsuba_2limb_cert, verify_bilinear_cert};

#[derive(Clone, Copy, Debug, ValueEnum)]
enum Device {
    Cuda,
    Spirv,
}
#[derive(Args, Debug)]
pub(crate) struct DeviceArgs {
    /// Select the compiler backend for build or run.
    #[arg(long, global = true)]
    pub(crate) backend: Option<String>,
    /// Select the CUDA executable or validated Vulkan shader format.
    #[arg(long, value_enum, global = true)]
    gpu_backend: Option<Device>,
    /// Record the first numerical node that produces a NaN.
    #[arg(long, global = true)]
    pub(crate) debug_nan_origin: bool,
    /// Emit a relocatable native `.o` object file without linking (`--backend pure-zed`).
    #[arg(long, global = true)]
    pub(crate) emit_obj: bool,
    /// Emit LLVM PGO instrumentation (`-fprofile-generate[=<dir>]`) via the MLIR/LLVM backend.
    #[arg(long = "pgo-generate", global = true, num_args = 0..=1, default_missing_value = "")]
    pub(crate) pgo_generate: Option<PathBuf>,
    /// Optimize MLIR/LLVM output using a merged LLVM `.profdata` file (`-fprofile-use=<path>`).
    #[arg(long = "pgo-use", global = true)]
    pub(crate) pgo_use: Option<PathBuf>,
}
pub(crate) fn dispatch(cli: &Cli) -> Option<Result<String>> {
    let d = &cli.device;
    let gpu = target_id(cli.target.as_deref()) == Some("gpu");
    let backend = d.backend.as_deref();
    let has_pgo = d.pgo_generate.is_some() || d.pgo_use.is_some();
    if d.emit_obj && !matches!(cli.command, Sub::Build(_)) {
        return Some(Err(anyhow!("--emit-obj requires `zedc build`")));
    }
    if has_pgo && !matches!(cli.command, Sub::Build(_)) {
        return Some(Err(anyhow!(
            "--pgo-generate and --pgo-use require `zedc build`"
        )));
    }
    if d.pgo_generate.is_some() && d.pgo_use.is_some() {
        return Some(Err(anyhow!(
            "conflicting flags: `--pgo-generate` cannot be combined with `--pgo-use`"
        )));
    }
    if !matches!(cli.command, Sub::Run { .. } | Sub::Build(_)) {
        return None;
    }
    if d.gpu_backend.is_some() && !gpu {
        return Some(Err(anyhow!("--gpu-backend requires --target gpu")));
    }
    if has_pgo && backend.is_some() && !is_mlir(backend) {
        return Some(Err(anyhow!(
            "`--pgo-generate` / `--pgo-use` require `--backend mlir-llvm`"
        )));
    }
    if d.emit_obj && !crate::pure_zed_cmd::is_pure_zed(backend) {
        return Some(Err(anyhow!("--emit-obj requires `--backend pure-zed`")));
    }
    if crate::pure_zed_cmd::is_pure_zed(backend) {
        return Some(if matches!(cli.command, Sub::Build(_)) {
            crate::pure_zed_cmd::build_pure_zed_from_cli(cli)
        } else {
            crate::pure_zed_cmd::run_pure_zed(cli)
        });
    }
    if cli
        .target
        .as_deref()
        .and_then(zed_driver::parse_explicit_release_triple)
        .is_some()
    {
        return None;
    }
    // Build options shared with the programmatic CLI entry point use its dispatch.
    if matches!(cli.command, Sub::Build(_))
        && d.gpu_backend.is_none()
        && !d.debug_nan_origin
        && !has_pgo
    {
        return None;
    }
    if gpu
        || is_mlir(backend)
        || has_pgo
        || (d.debug_nan_origin && matches!(cli.command, Sub::Build(_)))
    {
        return Some(build_or_run(cli, gpu));
    }
    if matches!(cli.command, Sub::Run { .. })
        && backend.is_some()
        && let Err(b) =
            zed_driver::validate_target_request(cli.target.as_deref().unwrap_or("cpu"), backend)
    {
        return Some(Err(anyhow!(
            "{}",
            zed_driver::render_target_blocker(&b, false)
        )));
    }
    None
}
fn build_or_run(cli: &Cli, gpu: bool) -> Result<String> {
    let d = &cli.device;
    let target = cli.target.as_deref().unwrap_or("cpu");
    let json = matches!(&cli.command,Sub::Build(b) if b.json);
    let backend = d.backend.as_deref().unwrap_or("mlir-llvm");
    let spec = zed_driver::validate_target_request(target, Some(backend))
        .map_err(|b| anyhow!("{}", zed_driver::render_target_blocker(&b, json)))?;
    ensure!(
        backend.eq_ignore_ascii_case("mlir-llvm") && matches!(spec.id, "cpu" | "gpu"),
        "unsupported numerical instrumentation backend"
    );
    let (ws, output) = load(cli)?;
    let unit = ws.require_compiled()?;
    let z = &unit.elaborated().context("missing elaborated ZIR")?.module;
    let mlir_cfg = mlir_config_from_cli(cli)?;
    let device = match d.gpu_backend.unwrap_or(Device::Cuda) {
        Device::Cuda => GpuTarget::Cuda,
        Device::Spirv => GpuTarget::Spirv,
    };
    if let Some(path) = output {
        if gpu && device == GpuTarget::Spirv {
            compile_spirv_with_launcher(
                z,
                &unit.interner,
                unit.atoms,
                d.debug_nan_origin,
                path,
                || admit(&karatsuba_2limb_cert()),
            )?;
        } else if gpu {
            compile_gpu(
                z,
                &unit.interner,
                unit.atoms,
                device,
                d.debug_nan_origin,
                path,
                || admit(&karatsuba_2limb_cert()),
            )?;
        } else {
            compile_mlir_with_config(z, &unit.interner, unit.atoms, &mlir_cfg, path)?;
        }
        if json {
            return Ok(
                serde_json::json!({"built":path,"target":spec.id,"backend":backend}).to_string(),
            );
        }
        return Ok(format!("built {}", path.display()));
    }
    with_temporary_artifact(|path| {
        if gpu && device == GpuTarget::Spirv {
            compile_zir_vulkan_runner(
                z,
                &unit.interner,
                unit.atoms,
                d.debug_nan_origin,
                path,
                || admit(&karatsuba_2limb_cert()),
            )?;
        } else if gpu {
            compile_gpu(
                z,
                &unit.interner,
                unit.atoms,
                device,
                d.debug_nan_origin,
                path,
                || admit(&karatsuba_2limb_cert()),
            )?;
        } else {
            compile_mlir_with_config(z, &unit.interner, unit.atoms, &mlir_cfg, path)?;
        }
        let status = Command::new(path).status()?;
        ensure!(status.success(), "compiled program exited with {status}");
        Ok(String::new())
    })
}

pub(crate) fn mlir_config_from_cli(cli: &Cli) -> Result<MlirCompileConfig> {
    let d = &cli.device;
    let opt_cli = match &cli.command {
        Sub::Build(b) => b.opt,
        Sub::Run { opt, .. } => *opt,
        _ => CliOptLevel::Release,
    };
    let is_speed = opt_cli == CliOptLevel::Speed;
    let pgo = match (&d.pgo_generate, &d.pgo_use) {
        (Some(_), Some(_)) => {
            bail!("conflicting flags: `--pgo-generate` cannot be combined with `--pgo-use`")
        }
        (Some(dir), None) => {
            let opt_dir = (!dir.as_os_str().is_empty()).then(|| dir.clone());
            MlirPgoMode::Generate(opt_dir)
        }
        (None, Some(profdata)) => MlirPgoMode::Use(profdata.clone()),
        (None, None) => MlirPgoMode::None,
    };
    Ok(MlirCompileConfig {
        debug_nan_origin: d.debug_nan_origin,
        opt_level: if is_speed {
            OptLevel::Speed
        } else {
            OptLevel::Fast
        },
        native_cpu: is_speed,
        pgo,
    })
}
fn load(cli: &Cli) -> Result<(zed_driver::CompiledWorkspace, Option<&Path>)> {
    let (file, verify_pins, dot, deny, output) = match &cli.command {
        Sub::Build(b) => {
            ensure!(
                !b.output.as_os_str().is_empty(),
                "missing required `-o <output>` path"
            );
            ensure!(
                !b.c_library
                    && !b.debug
                    && !b.debug_info
                    && b.cpu_tiers.is_none()
                    && b.remarks.is_none()
                    && b.stack_limit == zed_driver::DEFAULT_STACK_LIMIT
                    && b.output_mode == crate::CliOutputMode::Print,
                "unsupported numerical build option"
            );
            (
                &b.file,
                b.verify_pins,
                b.dot_assign,
                b.deny_warnings || b.strict,
                Some(b.output.as_path()),
            )
        }
        Sub::Run {
            file,
            verify_pins,
            dot_assign,
            deny_warnings,
            args,
            interp,
            diff_interp,
            replay_record,
            remarks,
            stack_limit,
            no_proof_opts,
            ..
        } => {
            ensure!(
                args.is_empty()
                    && !interp
                    && !diff_interp
                    && replay_record.is_none()
                    && remarks.is_none()
                    && !no_proof_opts
                    && *stack_limit == zed_driver::DEFAULT_STACK_LIMIT,
                "unsupported numerical run option"
            );
            (file, *verify_pins, *dot_assign, *deny_warnings, None)
        }
        _ => bail!("numerical targets require build or run"),
    };
    let ws = compile_workspace_file(
        file,
        PackageConfig {
            verify_pins,
            syntax_mode: syntax_mode_flag(dot),
            ..Default::default()
        },
    )?;
    if deny && ws.diagnostics.warning_count() > 0 {
        bail!("{}", ws.render_diagnostics(zed_driver::DiagFormat::Plain))
    }
    Ok((ws, output))
}
fn admit(cert: &BilinearCert) -> Result<Vec<u8>, String> {
    verify_bilinear_cert(cert).map_err(|e| e.to_string())?;
    Ok(zed_verify::encode_bilinear_cert(cert))
}

pub(crate) fn run_cpu(args: &mut crate::RunArgs<'_>, pins: bool) -> Result<String> {
    if args.debug_nan_origin {
        let ws = compile_workspace_file(
            args.file,
            PackageConfig {
                verify_pins: pins,
                syntax_mode: args.syntax_mode,
                ..Default::default()
            },
        )?;
        let unit = ws.require_compiled()?;
        let z = &unit.elaborated().context("missing elaborated ZIR")?.module;
        let numeric = z
            .edge_facts
            .iter()
            .any(|f| matches!(f.ty, zed_zir::ZirType::F64 | zed_zir::ZirType::F32))
            || z.consts
                .iter_enumerated()
                .any(|(_, c)| matches!(c, zed_zir::ConstVal::F64(_) | zed_zir::ConstVal::F32(_)));
        if numeric {
            with_temporary_artifact::<_, anyhow::Error>(|path| {
                compile_mlir(z, &unit.interner, unit.atoms, true, path)?;
                let out = Command::new(path)
                    .stdout(std::process::Stdio::null())
                    .status()?;
                ensure!(out.success(), "NaN provenance execution failed: {out}");
                Ok(())
            })?;
        } else {
            eprintln!("nan-origin[debug]: clean finite result (nan-origins=0)");
        }
        args.debug_nan_origin = false;
    }
    crate::cmd_run_pkg(args, pins)
}

pub(crate) fn build(b: crate::BuildCliArgs) -> Result<String> {
    let target = b.target.clone();
    let gpu = target
        .as_deref()
        .and_then(zed_driver::find_target_spec)
        .is_some_and(|t| t.id == "gpu");
    let device = DeviceArgs {
        backend: b.backend.clone(),
        gpu_backend: None,
        debug_nan_origin: false,
        emit_obj: false,
        pgo_generate: None,
        pgo_use: None,
    };
    build_or_run(
        &Cli {
            target,
            device,
            wasi: false,
            standalone: false,
            command: Sub::Build(b),
        },
        gpu,
    )
}

pub(crate) fn target_id(target: Option<&str>) -> Option<&'static str> {
    target.and_then(zed_driver::find_target_spec).map(|t| t.id)
}

pub(crate) fn is_mlir(backend: Option<&str>) -> bool {
    backend.is_some_and(|b| b.eq_ignore_ascii_case("mlir-llvm"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use clap::Parser;

    #[test]
    fn compiler_admission_rejects_a_modified_coefficient() {
        let mut cert = karatsuba_2limb_cert();
        cert.w[0].value = cert.scale.add(&cert.scale);
        assert!(admit(&cert).is_err());
    }

    #[test]
    fn pgo_and_opt_speed_cli_flags_route_and_reject_conflicts() {
        let cli_speed = Cli::try_parse_from([
            "zedc",
            "build",
            "--backend",
            "mlir-llvm",
            "--opt",
            "speed",
            "a.zed",
            "-o",
            "out",
        ])
        .expect("parse speed");
        let cfg_speed = mlir_config_from_cli(&cli_speed).expect("cfg speed");
        assert_eq!(cfg_speed.opt_level, OptLevel::Speed);
        assert!(cfg_speed.native_cpu);
        assert_eq!(cfg_speed.pgo, MlirPgoMode::None);

        let cli_gen = Cli::try_parse_from([
            "zedc",
            "build",
            "--opt",
            "speed",
            "--pgo-generate",
            "pdir",
            "a.zed",
            "-o",
            "out",
        ])
        .expect("parse pgo-generate");
        let cfg_gen = mlir_config_from_cli(&cli_gen).expect("cfg gen");
        assert_eq!(
            cfg_gen.pgo,
            MlirPgoMode::Generate(Some(PathBuf::from("pdir")))
        );

        let cli_gen_bare = Cli::try_parse_from([
            "zedc",
            "build",
            "--pgo-generate",
            "--",
            "a.zed",
            "-o",
            "out",
        ]);
        let _ = cli_gen_bare;
        let cli_use = Cli::try_parse_from([
            "zedc",
            "build",
            "--opt",
            "speed",
            "--pgo-use",
            "m.profdata",
            "a.zed",
            "-o",
            "out",
        ])
        .expect("parse pgo-use");
        let cfg_use = mlir_config_from_cli(&cli_use).expect("cfg use");
        assert_eq!(cfg_use.pgo, MlirPgoMode::Use(PathBuf::from("m.profdata")));

        // Conflict: `--pgo-generate` + `--pgo-use` fails closed.
        let cli_both = Cli::try_parse_from([
            "zedc",
            "build",
            "--pgo-generate",
            "d",
            "--pgo-use",
            "m.profdata",
            "a.zed",
            "-o",
            "out",
        ])
        .expect("parse both");
        assert!(dispatch(&cli_both).is_some_and(|r| r.is_err()));
        assert!(mlir_config_from_cli(&cli_both).is_err());

        // Default (non-speed) build and `run` subcommand resolve to `OptLevel::Fast` + `native_cpu = false`.
        let cli_fast = Cli::try_parse_from([
            "zedc",
            "build",
            "--backend",
            "mlir-llvm",
            "--opt",
            "fast",
            "a.zed",
            "-o",
            "out",
        ])
        .expect("parse fast");
        let cfg_fast = mlir_config_from_cli(&cli_fast).expect("cfg fast");
        assert_eq!(cfg_fast.opt_level, OptLevel::Fast);
        assert!(!cfg_fast.native_cpu);
        let cli_run_ok =
            Cli::try_parse_from(["zedc", "run", "--backend", "mlir-llvm", "a.zed"]).expect("run");
        let cfg_run = mlir_config_from_cli(&cli_run_ok).expect("cfg run");
        assert_eq!(cfg_run.opt_level, OptLevel::Fast);
        let cli_check = Cli::try_parse_from(["zedc", "check", "a.zed"]).expect("check");
        assert!(mlir_config_from_cli(&cli_check).is_ok());

        // Non-build subcommand rejects `--pgo-generate`.
        let cli_run = Cli::try_parse_from(["zedc", "run", "--pgo-generate", "d", "a.zed"])
            .expect("parse run");
        assert!(dispatch(&cli_run).is_some_and(|r| r.is_err()));

        // Non-mlir explicit backend rejects `--pgo-use`.
        let cli_bad_be = Cli::try_parse_from([
            "zedc",
            "build",
            "--backend",
            "cranelift",
            "--pgo-use",
            "m.profdata",
            "a.zed",
            "-o",
            "out",
        ])
        .expect("parse bad backend");
        assert!(dispatch(&cli_bad_be).is_some_and(|r| r.is_err()));
    }
}

//! `zedc build --backend pure-zed` and `zedc run --backend pure-zed` CLI handlers
//! routing strictly through [`zed_driver::pure_zed_be`] with zero silent fallback.

#![forbid(unsafe_code)]

use std::path::{Path, PathBuf};

use anyhow::{Result, bail, ensure};
use zed_driver::{
    BuildEnv, CrossBuildConfig, CrossBuildOutput, JsonWriter, PureZedArch, PureZedConfig,
    PureZedObjectFormat, ReleaseTargetTriple, build_cross_target, build_pure_zed_c_library,
    build_pure_zed_native_aot, emit_pure_zed_object, parse_explicit_release_triple,
    render_target_blocker, run_cross_target_binary, run_pure_zed_native_binary,
    validate_release_triple_request, validate_target_request,
};

use crate::commands::{CliExitCode, nonzero_exit_u8, write_bytes};
use crate::{BuildCliArgs, Cli, CliOptLevel, Command};

/// Parses optional `-o <path>` allowing empty default for `--backend pure-zed`.
pub(crate) fn parse_opt_output(
    raw: &str,
) -> std::result::Result<PathBuf, std::convert::Infallible> {
    Ok(PathBuf::from(raw))
}

/// Returns `true` when the CLI `--backend` flag selects `pure-zed`.
pub(crate) fn is_pure_zed(backend: Option<&str>) -> bool {
    backend.is_some_and(|b| b.eq_ignore_ascii_case("pure-zed"))
}

/// Dispatches `zedc build --backend pure-zed` from the top-level parsed [`Cli`].
pub(crate) fn build_pure_zed_from_cli(cli: &Cli) -> Result<String> {
    let Command::Build(ref b) = cli.command else {
        bail!("--emit-obj requires `zedc build`");
    };
    if let Some(triple) = b.target.as_deref().and_then(parse_explicit_release_triple) {
        return cmd_build_cross_target(b, triple, cli.device.emit_obj, cli.device.debug_nan_origin);
    }
    if cli.device.debug_nan_origin {
        bail!("--debug-nan-origin is not supported with `--backend pure-zed`");
    }
    cmd_build_pure_zed(b, cli.device.emit_obj)
}

/// Executes `zedc build --target <release-triple> <file.zed> [-o <out>] [--json]`.
pub(crate) fn cmd_build_cross_target(
    b: &BuildCliArgs,
    triple: ReleaseTargetTriple,
    emit_obj: bool,
    debug_nan_origin: bool,
) -> Result<String> {
    if b.c_library {
        let t = b.target.as_deref().unwrap_or(triple.as_str());
        bail!("conflicting flags: `--c-library` cannot be combined with `--target {t}`");
    }
    if let Err(blocker) = validate_release_triple_request(triple, b.backend.as_deref()) {
        bail!("{}", render_target_blocker(&blocker, b.json));
    }
    ensure!(
        !debug_nan_origin,
        "--debug-nan-origin is not supported for cross-target release builds"
    );
    ensure!(
        b.cpu_tiers.is_none(),
        "--cpu-tiers is not supported for cross-target release builds"
    );
    ensure!(
        b.remarks.is_none(),
        "--remarks is not supported for cross-target release builds"
    );
    if emit_obj {
        return emit_cross_target_obj(b, triple);
    }
    let out_path = resolve_output_path(&b.file, &b.output, triple.default_extension());
    let cfg = CrossBuildConfig {
        triple,
        build_env: BuildEnv::for_triple(triple).with_codegen_spec(b.target_spec.spec()),
        output_mode: b.output_mode.into(),
        verify_pins: b.verify_pins,
        deny_warnings: b.deny_warnings || b.strict,
    };
    let built = build_cross_target(&b.file, &out_path, &cfg)?;
    Ok(render_cross_build_output(&built, b.json))
}

fn emit_cross_target_obj(b: &BuildCliArgs, triple: ReleaseTargetTriple) -> Result<String> {
    let (arch, object_format) = match triple {
        ReleaseTargetTriple::X86_64Linux => (PureZedArch::X86_64, PureZedObjectFormat::Elf64),
        ReleaseTargetTriple::Aarch64Linux => (PureZedArch::Aarch64, PureZedObjectFormat::Elf64),
        ReleaseTargetTriple::Aarch64Macos => (PureZedArch::Aarch64, PureZedObjectFormat::MachO64),
        other => bail!(
            "`--emit-obj` is not supported for target `{}` (supported: x86_64-linux, aarch64-linux, aarch64-macos)",
            other.as_str()
        ),
    };
    let cfg = PureZedConfig {
        arch,
        object_format,
        verify_pins: b.verify_pins,
        deny_warnings: b.deny_warnings || b.strict,
        ..PureZedConfig::default()
    };
    let out_path = resolve_output_path(&b.file, &b.output, Some("o"));
    let obj = emit_pure_zed_object(&b.file, &cfg)?;
    write_bytes(&out_path, &obj.bytes)?;
    Ok(render_emit_obj_output(
        &out_path,
        obj.arch.as_str(),
        obj.format.as_str(),
        obj.bytes.len(),
        obj.text_bytes,
        obj.defined_symbols.len(),
        b.json,
    ))
}

/// Executes `zedc run --target <release-triple> <file.zed> [-- args...]`.
pub(crate) fn run_cross_target(cli: &Cli, triple: ReleaseTargetTriple) -> Result<String> {
    if let Err(blocker) = validate_release_triple_request(triple, cli.device.backend.as_deref()) {
        bail!("{}", render_target_blocker(&blocker, false));
    }
    ensure!(
        !cli.device.debug_nan_origin,
        "--debug-nan-origin is not supported for cross-target runs"
    );
    let Command::Run {
        ref file,
        verify_pins,
        deny_warnings,
        interp,
        diff_interp,
        ref replay_record,
        ref remarks,
        ref port,
        target_spec,
        ref args,
        ..
    } = cli.command
    else {
        bail!("cross-target run dispatch requires `zedc run`");
    };
    ensure!(
        !interp && !diff_interp && replay_record.is_none() && remarks.is_none() && !port.has_any(),
        "unsupported `zedc run` option for target `{}`",
        triple.as_str()
    );
    let cfg = CrossBuildConfig {
        triple,
        build_env: BuildEnv::for_triple(triple).with_codegen_spec(target_spec.spec()),
        verify_pins,
        deny_warnings,
        ..CrossBuildConfig::for_triple(triple)
    };
    let out = run_cross_target_binary(file, args, &cfg)?;
    finish_run_output(out.stdout, out.stderr, out.exit_code)
}

/// Executes `zedc build --backend pure-zed <file.zed> [-o <out>] [--emit-obj]`.
pub(crate) fn cmd_build_pure_zed(b: &BuildCliArgs, emit_obj: bool) -> Result<String> {
    let eff_target = resolve_pure_zed_target(b.c_library, b.target.as_deref())?;
    if let Err(blocker) = validate_target_request(eff_target, Some("pure-zed")) {
        bail!("{}", render_target_blocker(&blocker, b.json));
    }
    ensure!(
        b.cpu_tiers.is_none(),
        "--cpu-tiers is not supported with `--backend pure-zed`"
    );
    ensure!(
        b.remarks.is_none(),
        "--remarks is not supported with `--backend pure-zed`"
    );
    ensure!(
        !(emit_obj && eff_target == "c-library"),
        "conflicting flags: `--emit-obj` cannot be combined with `--c-library`"
    );

    let cfg = PureZedConfig {
        strip: !b.debug && (b.strip || matches!(b.opt, CliOptLevel::Release | CliOptLevel::Speed)),
        output_mode: b.output_mode.into(),
        verify_pins: b.verify_pins,
        deny_warnings: b.deny_warnings || b.strict,
        ..PureZedConfig::default()
    };

    if emit_obj {
        let out_path = resolve_output_path(&b.file, &b.output, Some("o"));
        let obj = emit_pure_zed_object(&b.file, &cfg)?;
        write_bytes(&out_path, &obj.bytes)?;
        return Ok(render_emit_obj_output(
            &out_path,
            obj.arch.as_str(),
            obj.format.as_str(),
            obj.bytes.len(),
            obj.text_bytes,
            obj.defined_symbols.len(),
            b.json,
        ));
    }
    if eff_target == "c-library" {
        let out_path = resolve_output_path(&b.file, &b.output, Some("a"));
        let lib = build_pure_zed_c_library(&b.file, &out_path, &cfg)?;
        return Ok(render_clib_output(
            &lib.output_path,
            lib.size_bytes,
            lib.defined_symbols.len(),
            b.json,
        ));
    }
    let out_path = resolve_output_path(&b.file, &b.output, None);
    let built = build_pure_zed_native_aot(&b.file, &out_path, &cfg)?;
    Ok(render_exe_output(&built, b.json))
}

/// Executes `zedc run --backend pure-zed <file.zed> [-- args...]`.
pub(crate) fn run_pure_zed(cli: &Cli) -> Result<String> {
    if let Some(triple) = cli
        .target
        .as_deref()
        .and_then(parse_explicit_release_triple)
    {
        return run_cross_target(cli, triple);
    }
    let target = cli.target.as_deref().unwrap_or("cpu");
    let spec = validate_target_request(target, Some("pure-zed"))
        .map_err(|b| anyhow::anyhow!("{}", render_target_blocker(&b, false)))?;
    ensure!(
        spec.id == "cpu",
        "cannot run target `{}` with `--backend pure-zed`; use `zedc build`",
        spec.id
    );
    ensure!(
        !cli.device.debug_nan_origin,
        "--debug-nan-origin is not supported with `--backend pure-zed`"
    );
    let Command::Run {
        ref file,
        verify_pins,
        deny_warnings,
        interp,
        diff_interp,
        ref replay_record,
        ref remarks,
        ref port,
        ref args,
        ..
    } = cli.command
    else {
        bail!("pure-zed run dispatch requires `zedc run`");
    };
    ensure!(
        !interp && !diff_interp && replay_record.is_none() && remarks.is_none() && !port.has_any(),
        "unsupported `zedc run` option for `--backend pure-zed`"
    );
    let cfg = PureZedConfig {
        verify_pins,
        deny_warnings,
        ..PureZedConfig::default()
    };
    let out = run_pure_zed_native_binary(file, args, &cfg)?;
    finish_run_output(out.stdout, out.stderr, out.exit_code)
}

fn finish_run_output(stdout: String, stderr: String, exit_code: i32) -> Result<String> {
    if !stderr.is_empty() {
        eprint!("{stderr}");
    }
    if exit_code != 0 {
        if !stdout.is_empty() {
            print!("{stdout}");
        }
        return Err(CliExitCode(nonzero_exit_u8(exit_code)).into());
    }
    if let Some(line) = stdout.strip_suffix('\n') {
        return Ok(line.to_owned());
    }
    if !stdout.is_empty() {
        print!("{stdout}");
    }
    Ok(String::new())
}

fn resolve_pure_zed_target(c_library: bool, target: Option<&str>) -> Result<&str> {
    if !c_library {
        return Ok(target.unwrap_or("cpu"));
    }
    if let Some(t) = target
        && !t.eq_ignore_ascii_case("c-library")
        && !t.eq_ignore_ascii_case("c_library")
    {
        bail!("conflicting flags: `--c-library` cannot be combined with `--target {t}`");
    }
    Ok("c-library")
}

pub(crate) fn resolve_output_path(
    file: &Path,
    explicit: &Path,
    default_ext: Option<&str>,
) -> PathBuf {
    if !explicit.as_os_str().is_empty() {
        return explicit.to_path_buf();
    }
    match default_ext {
        Some(ext) => file.with_extension(ext),
        None => {
            let stripped = file.with_extension("");
            if stripped == file {
                file.with_extension("out")
            } else {
                stripped
            }
        }
    }
}

fn render_emit_obj_output(
    out_path: &Path,
    arch: &str,
    format: &str,
    size_bytes: usize,
    text_bytes: u64,
    symbol_count: usize,
    json: bool,
) -> String {
    if json {
        let mut w = JsonWriter::with_capacity(256);
        w.begin_obj();
        w.field_str("schema", "zedc.build.v1");
        w.field_str("built", &out_path.display().to_string());
        w.field_str("target", "cpu");
        w.field_str("backend", "pure-zed");
        w.field_str("kind", "object");
        w.field_str("arch", arch);
        w.field_str("format", format);
        w.field_usize("size_bytes", size_bytes);
        w.field_u64("text_bytes", text_bytes);
        w.field_usize("symbol_count", symbol_count);
        w.end_obj();
        return w.finish();
    }
    format!(
        "emitted {} ({size_bytes} bytes, backend=pure-zed, arch={arch}, format={format}, symbols={symbol_count})",
        out_path.display()
    )
}

fn render_clib_output(out_path: &Path, size_bytes: u64, symbol_count: usize, json: bool) -> String {
    if json {
        let mut w = JsonWriter::with_capacity(256);
        w.begin_obj();
        w.field_str("schema", "zedc.build.v1");
        w.field_str("built", &out_path.display().to_string());
        w.field_str("target", "c-library");
        w.field_str("backend", "pure-zed");
        w.field_str("kind", "c-library");
        w.field_u64("size_bytes", size_bytes);
        w.field_usize("symbol_count", symbol_count);
        w.end_obj();
        return w.finish();
    }
    format!(
        "built c-library {} ({size_bytes} bytes, backend=pure-zed, symbols={symbol_count})",
        out_path.display()
    )
}

fn render_exe_output(built: &zed_driver::PureZedBuildOutput, json: bool) -> String {
    if json {
        let mut w = JsonWriter::with_capacity(320);
        w.begin_obj();
        w.field_str("schema", "zedc.build.v1");
        w.field_str("built", &built.output_path.display().to_string());
        w.field_str("target", "cpu");
        w.field_str("backend", "pure-zed");
        w.field_str("kind", "executable");
        w.field_u64("size_bytes", built.size_bytes);
        w.field_usize("object_bytes", built.object_bytes);
        w.field_u64("text_bytes", built.text_bytes);
        w.field_u64("rodata_bytes", built.rodata_bytes);
        w.field_u64("debug_bytes", built.debug_bytes);
        w.field_bool("stripped", built.stripped);
        w.end_obj();
        return w.finish();
    }
    format!(
        "built {} ({} bytes, backend=pure-zed, stripped={}, text={}, rpaths=0)",
        built.output_path.display(),
        built.size_bytes,
        built.stripped,
        built.text_bytes,
    )
}

pub(crate) fn render_cross_build_output(built: &CrossBuildOutput, json: bool) -> String {
    if json {
        let mut w = JsonWriter::with_capacity(384);
        w.begin_obj();
        w.field_str("schema", "zedc.build.v1");
        w.field_str("built", &built.output_path.display().to_string());
        w.field_str("target_triple", built.target_triple.as_str());
        w.field_str("arch", built.arch);
        w.field_str("os", built.os);
        w.field_str("format", built.format);
        w.field_str("abi_profile", built.abi_profile);
        w.field_str("backend", "pure-zed");
        w.field_str("kind", "executable");
        w.field_u64("size_bytes", built.size_bytes);
        w.field_str("blake3", &built.blake3);
        w.field_bool("zero_external_sdk", built.zero_external_sdk);
        w.field_bool("has_threads", built.has_threads);
        w.field_usize("ptr_bits", usize::from(built.ptr_bits));
        w.end_obj();
        return w.finish();
    }
    format!(
        "built {} ({} bytes, target={}, format={}, backend=pure-zed, blake3={}, zero_external_sdk={})",
        built.output_path.display(),
        built.size_bytes,
        built.target_triple.as_str(),
        built.format,
        &built.blake3[..16.min(built.blake3.len())],
        built.zero_external_sdk,
    )
}

#[cfg(test)]
#[path = "pure_zed_cmd_tests.rs"]
mod cross_tests;

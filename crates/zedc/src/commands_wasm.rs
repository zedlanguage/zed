//! WebAssembly (`--target wasm`) build and WASI run helpers for `zedc`.

use anyhow::{Context, Result};
use zed_driver::{PackageConfig, SyntaxMode, compile_workspace_file};

use crate::commands::{CliExitCode, CliOutputMode, RunArgs, nonzero_exit_u8, write_bytes};

pub(crate) fn build_wasm(b: &crate::BuildCliArgs, standalone: bool) -> Result<String> {
    zed_driver::validate_target_request("wasm", b.backend.as_deref()).map_err(|blocker| {
        anyhow::anyhow!("{}", zed_driver::render_target_blocker(&blocker, b.json))
    })?;
    anyhow::ensure!(
        !b.output.as_os_str().is_empty(),
        "missing required `-o <output>` path"
    );
    anyhow::ensure!(
        !b.c_library
            && b.cpu_tiers.is_none()
            && !b.debug
            && !b.debug_info
            && b.remarks.is_none()
            && b.stack_limit == zed_driver::DEFAULT_STACK_LIMIT
            && b.output_mode == CliOutputMode::Print,
        "unsupported build option for --target wasm"
    );
    let bytes = wasm_bytes(
        &b.file,
        b.verify_pins,
        crate::syntax_mode_flag(b.dot_assign),
        b.deny_warnings || b.strict,
        standalone,
    )?;
    write_bytes(&b.output, &bytes)?;
    Ok(format!("built {}", b.output.display()))
}

fn wasm_bytes(
    file: &std::path::Path,
    verify_pins: bool,
    syntax_mode: SyntaxMode,
    deny: bool,
    standalone: bool,
) -> Result<Vec<u8>> {
    use zed_codegen::wasm::{WasmHost, compile_wasm};
    let cfg = PackageConfig {
        verify_pins,
        syntax_mode,
        ..Default::default()
    };
    let ws = compile_workspace_file(file, cfg)?;
    if deny && ws.diagnostics.warning_count() > 0 {
        anyhow::bail!("{}", ws.render_diagnostics(zed_driver::DiagFormat::Plain));
    }
    let unit = ws.require_compiled()?;
    let module = &unit.elaborated().context("missing elaborated ZIR")?.module;
    let host = if standalone {
        WasmHost::Standalone
    } else {
        WasmHost::Wasi
    };
    Ok(compile_wasm(module, &unit.interner, unit.atoms, host)?)
}

pub(crate) fn run_wasm(args: &RunArgs<'_>, verify_pins: bool) -> Result<String> {
    anyhow::ensure!(
        !args.interp
            && !args.diff_interp
            && args.replay_record.is_none()
            && !args.port.has_any()
            && args.remarks.is_none()
            && !args.debug_nan_origin
            && args.enable_proof_opts
            && args.stack_limit == zed_driver::DEFAULT_STACK_LIMIT,
        "unsupported run option for the WASI command host"
    );
    let bytes = wasm_bytes(
        args.file,
        verify_pins,
        args.syntax_mode,
        args.deny_warnings,
        false,
    )?;
    let status = zed_codegen::wasm::run_wasi(&bytes, args.file, args.cli_args)?;
    if !status.success() {
        return Err(CliExitCode(nonzero_exit_u8(status.code().unwrap_or(1))).into());
    }
    Ok(String::new())
}

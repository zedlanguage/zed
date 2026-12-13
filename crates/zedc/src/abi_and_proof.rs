//! C ABI schema/header emission (`zedc abi`) and `zed.proof` witness lifecycle
//! (`zedc proof update|check|inspect`) (`R9-04c` `A9`).

#![forbid(unsafe_code)]

use std::path::{Path, PathBuf};

use anyhow::{Context, Result};
use clap::{Args, Subcommand};
use zed_codegen::c_abi::{AbiStandard, CTypeArena};
use zed_codegen::ffi_export::{
    CLibraryConfig, ExportModuleSpec, build_c_library, emit_abi_dump_json, emit_c_header,
    plan_c_exports,
};
use zed_codegen::{OptLevel as CodegenOptLevel, RuntimeArchiveConfig};
use zed_driver::{CompiledUnit, JsonWriter, OptLevel, PackageConfig, compile_workspace_file};
use zed_syntax::ast::AstArena;
mod artifact;
pub(crate) mod bindings;
mod bindings_py;
mod bundle;
pub(crate) mod c_spec;
mod c_spec_types;
mod cost;
mod egraph_cert;
mod goals;
mod numeric;
use c_spec::{build_export_spec_checked, host_c_abi_target, parse_abi_standard, parse_target_abi};
pub(crate) use egraph_cert::verify_proof_artifact_compat as verify_proof_artifact;
use egraph_cert::{inspect_proof_with_egraph, update_proof_with_egraph, verify_proof_with_egraph};

use crate::info_and_test::default_proof_path;

/// CLI arguments for `zedc abi`.
#[derive(Debug, Args)]
pub(crate) struct AbiArgs {
    #[command(subcommand)]
    pub(crate) action: AbiAction,
}

#[derive(Debug, Subcommand)]
pub(crate) enum AbiAction {
    /// Emit canonical C ABI JSON metadata or a C11/C++11 header for a Zed unit.
    Dump {
        /// Path to the `.zed` entry source file.
        file: PathBuf,
        /// C symbol/type prefix (defaults to sanitized file stem).
        #[arg(long)]
        prefix: Option<String>,
        /// Emit a C11 header instead of JSON metadata.
        #[arg(long)]
        header: bool,
        /// Emit deterministic JSON (default when `--header` is not set).
        #[arg(long)]
        json: bool,
        /// Parse using `SyntaxMode::DotAssign`.
        #[arg(long)]
        dot_assign: bool,
        /// Target C psABI profile (`sysv-amd64`, `aarch64-aapcs64`, `win64`, `wasm32`, `rv32im`, `cortex-m`).
        #[arg(long)]
        target_abi: Option<String>,
        /// Target header language standard (`c11` or `cpp11`).
        #[arg(long)]
        std: Option<String>,
    },
    /// Emit typed C11 (`--lang c`) or Python `ctypes` (`--lang python`) ABI bindings.
    Bindings {
        /// Path to the `.zed` entry source file.
        file: PathBuf,
        /// Target binding language (`c` or `python`, defaults to `c`).
        #[arg(long, default_value = "c")]
        lang: String,
        /// C symbol/type prefix (defaults to sanitized file stem).
        #[arg(long)]
        prefix: Option<String>,
        /// Optional output path to write generated bindings (prints to stdout when omitted).
        #[arg(short = 'o', long = "out")]
        out: Option<PathBuf>,
        /// Target C psABI profile (`sysv-amd64`, `aarch64-aapcs64`, `win64`, `wasm32`, `rv32im`, `cortex-m`).
        #[arg(long)]
        target_abi: Option<String>,
        /// Target header language standard (`c11` or `cpp11`).
        #[arg(long)]
        std: Option<String>,
        /// Parse using `SyntaxMode::DotAssign`.
        #[arg(long)]
        dot_assign: bool,
    },
}

/// CLI arguments for `zedc proof`.
#[derive(Debug, Args)]
pub(crate) struct ProofArgs {
    #[command(subcommand)]
    pub(crate) action: ProofAction,
}

#[derive(Debug, Subcommand)]
pub(crate) enum ProofAction {
    /// Compile and write `zed.proof` with the default `check` pin policy.
    /// Run `zedc check --verify-pins` to audit package pins separately.
    Update {
        /// Path to the `.zed` entry source file.
        file: PathBuf,
        /// Optional custom path for the proof artifact (defaults to sibling `zed.proof`).
        #[arg(long)]
        proof_file: Option<PathBuf>,
        /// Emit structured JSON output.
        #[arg(long)]
        json: bool,
        /// Parse using `SyntaxMode::DotAssign`.
        #[arg(long)]
        dot_assign: bool,
    },
    /// Verify `zed.proof` against the live unit via cold-cache replay.
    Check {
        /// Path to the `.zed` entry source file.
        file: PathBuf,
        /// Optional custom path for the proof artifact.
        #[arg(long)]
        proof_file: Option<PathBuf>,
        /// Emit structured JSON output.
        #[arg(long)]
        json: bool,
        /// Parse using `SyntaxMode::DotAssign`.
        #[arg(long)]
        dot_assign: bool,
        /// Enforce cold-cache replay-only verification with search disabled.
        #[arg(long)]
        replay_only: bool,
    },
    /// Print per-certificate obligation and trace-order summaries.
    Inspect {
        /// Path to the `.zed` entry source file.
        file: PathBuf,
        /// Optional custom path for the proof artifact.
        #[arg(long)]
        proof_file: Option<PathBuf>,
        /// Emit structured JSON output.
        #[arg(long)]
        json: bool,
        /// Parse using `SyntaxMode::DotAssign`.
        #[arg(long)]
        dot_assign: bool,
    },
}

/// Executes `zedc abi ...`.
pub(crate) fn cmd_abi(args: AbiArgs) -> Result<String> {
    match args.action {
        AbiAction::Dump {
            file,
            prefix,
            header,
            dot_assign,
            target_abi,
            std,
            ..
        } => {
            let (arena, cache, manifest) =
                plan_abi_file(&file, prefix, target_abi, std, dot_assign)?;
            if header {
                return emit_c_header(&arena, &cache, &manifest)
                    .context("C header emission failed");
            }
            emit_abi_dump_json(&arena, &cache, &manifest).context("ABI JSON emission failed")
        }
        AbiAction::Bindings {
            file,
            lang,
            prefix,
            out,
            target_abi,
            std,
            dot_assign,
        } => {
            let target_lang = bindings::BindingsLang::parse(&lang)?;
            let (arena, cache, manifest) =
                plan_abi_file(&file, prefix, target_abi, std, dot_assign)?;
            let code = bindings::emit_bindings(target_lang, &arena, &cache, &manifest)?;
            if let Some(out_path) = out {
                crate::commands::write_bytes(&out_path, code.as_bytes())?;
                return Ok(format!("wrote {} bindings -> {}", lang, out_path.display()));
            }
            Ok(code)
        }
    }
}

fn plan_abi_file(
    file: &Path,
    prefix: Option<String>,
    target_abi: Option<String>,
    std: Option<String>,
    dot_assign: bool,
) -> Result<(
    CTypeArena,
    zed_codegen::c_abi::LayoutCache,
    zed_codegen::ffi_export::ExportManifest,
)> {
    let target = match target_abi {
        Some(raw) => parse_target_abi(&raw)?,
        None => host_c_abi_target(),
    };
    let standard = match std {
        Some(raw) => parse_abi_standard(&raw)?,
        None => AbiStandard::C11,
    };
    let mode = crate::syntax_mode_flag(dot_assign);
    let ws = compile_workspace_file(
        file,
        PackageConfig {
            syntax_mode: mode,
            ..PackageConfig::default()
        },
    )?;
    let unit = ws.require_compiled()?;
    let c_prefix = prefix.unwrap_or_else(|| sanitize_c_prefix(file));
    let mut arena = CTypeArena::new();
    let spec = build_export_spec_checked(
        &mut arena,
        &unit.staged.parsed.arena,
        &unit.staged.parsed.top_decls,
        &unit.interner,
        &c_prefix,
        target,
        standard,
        false,
    )?;
    let (cache, manifest) = plan_c_exports(&arena, &spec).context("C ABI planning failed")?;
    Ok((arena, cache, manifest))
}

pub(crate) fn sanitize_c_prefix(file: &Path) -> String {
    let stem = file.file_stem().and_then(|s| s.to_str()).unwrap_or("zed");
    let mut out = String::new();
    for ch in stem.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch.to_ascii_lowercase());
        } else {
            out.push('_');
        }
    }
    if out.is_empty() || out.as_bytes()[0].is_ascii_digit() {
        format!("zed_{out}")
    } else {
        out
    }
}

pub(crate) fn build_export_spec(
    arena: &mut CTypeArena,
    ast: &AstArena,
    top_decls: &[zed_syntax::ast::DeclId],
    interner: &zed_intern::Interner,
    prefix: &str,
) -> Result<ExportModuleSpec> {
    build_export_spec_checked(
        arena,
        ast,
        top_decls,
        interner,
        prefix,
        host_c_abi_target(),
        AbiStandard::C11,
        false,
    )
}

/// Builds a native linkable C library (`.so`/`.a`) + `<prefix>.h` + `<prefix>.abi.json`
/// for `zedc build --c-library` (`R7-03a/dag-export`).
pub(crate) fn cmd_build_c_library(
    unit: &CompiledUnit,
    args: &crate::commands::BuildArgs<'_>,
    json: bool,
) -> Result<String> {
    let prefix = sanitize_c_prefix(args.file);
    let mut arena = CTypeArena::new();
    let spec = build_export_spec_checked(
        &mut arena,
        &unit.staged.parsed.arena,
        &unit.staged.parsed.top_decls,
        &unit.interner,
        &prefix,
        host_c_abi_target(),
        AbiStandard::C11,
        true,
    )?;
    let residual = unit
        .residual()
        .context("missing residual ZIR for `--c-library` build")?;
    let opt = if args.debug { OptLevel::Fast } else { args.opt };
    let clcfg = CLibraryConfig {
        output_path: args.output.to_path_buf(),
        strip: if args.debug { false } else { args.strip },
        opt_level: match opt {
            OptLevel::Fast => CodegenOptLevel::Fast,
            OptLevel::Speed => CodegenOptLevel::Speed,
        },
        enable_proof_opts: if args.debug {
            false
        } else {
            args.enable_proof_opts
        },
        atoms: unit.atoms,
        archive: RuntimeArchiveConfig::default(),
    };
    let art = build_c_library(
        &residual.residual_module,
        &residual.residual_rc_plan,
        &spec,
        &arena,
        Some(&unit.interner),
        &clcfg,
    )?;
    if json {
        let mut w = JsonWriter::with_capacity(512);
        w.begin_obj();
        w.field_str("schema", "zedc.c_library.v1");
        w.field_str("target", "c-library");
        w.field_str("library", &art.library_path.to_string_lossy());
        w.field_str("header", &art.header_path.to_string_lossy());
        w.field_str("abi_json", &art.abi_json_path.to_string_lossy());
        w.field_str("abi_hash", &art.abi_hash.to_hex());
        w.field_u64("size_bytes", art.size_bytes);
        w.field_bool("is_static", art.is_static);
        w.begin_field_arr("exported_symbols");
        for sym in &art.exported_symbols {
            w.str_val(sym);
        }
        w.end_arr();
        w.end_obj();
        return Ok(w.finish());
    }
    Ok(format!(
        "built c-library {} ({} bytes, static={}, header={}, abi_json={}, exports={})",
        art.library_path.display(),
        art.size_bytes,
        art.is_static,
        art.header_path.display(),
        art.abi_json_path.display(),
        art.exported_symbols.len(),
    ))
}

/// Executes `zedc proof update|check|inspect`.
pub(crate) fn cmd_proof(args: ProofArgs) -> Result<String> {
    match args.action {
        ProofAction::Update {
            file,
            proof_file,
            json,
            dot_assign,
        } => {
            let ppath = proof_file.unwrap_or_else(|| default_proof_path(&file));
            update_proof_with_egraph(&file, &ppath, dot_assign, json)
        }
        ProofAction::Check {
            file,
            proof_file,
            json,
            dot_assign,
            replay_only,
        } => {
            let ppath = proof_file.unwrap_or_else(|| default_proof_path(&file));
            verify_proof_with_egraph(&file, &ppath, dot_assign, json, replay_only)
        }
        ProofAction::Inspect {
            file,
            proof_file,
            json,
            dot_assign,
        } => {
            let ppath = proof_file.unwrap_or_else(|| default_proof_path(&file));
            inspect_proof_with_egraph(&file, &ppath, dot_assign, json)
        }
    }
}

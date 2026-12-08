//! C ABI schema/header emission (`zedc abi`) and `zed.proof` witness lifecycle
//! (`zedc proof update|check|inspect`) (`R9-04c` `A9`).

#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail};
use clap::{Args, Subcommand};
use zed_codegen::c_abi::{
    AbiStandard, CAbiTarget, CFieldDef, CPrim, CTypeArena, CTypeId, LayoutAttr,
};
use zed_codegen::ffi_export::{
    ExportFnSpec, ExportKind, ExportModuleSpec, ExportParam, ExportParamContract, ExportReturnMode,
    emit_abi_dump_json, emit_c_header, plan_c_exports,
};
use zed_driver::{
    DiagFormat, JsonWriter, PackageConfig, SyntaxMode, compile_workspace_file, hash_source_hex,
};
use zed_hash::FxHashMap;
use zed_syntax::ast::{AstArena, Decl, StructField, Type, TypeId};
use zed_verify::verify_trace_order_cert;

use crate::commands::{read_source, write_bytes};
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
    /// Compile and write deterministic BLAKE3-pinned `zed.proof` certificates.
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
    let AbiAction::Dump {
        file,
        prefix,
        header,
        dot_assign,
        ..
    } = args.action;
    let mode = if dot_assign {
        SyntaxMode::DotAssign
    } else {
        SyntaxMode::Legacy
    };
    let ws = compile_workspace_file(
        &file,
        PackageConfig {
            syntax_mode: mode,
            ..PackageConfig::default()
        },
    )?;
    let unit = ws.require_compiled()?;
    let c_prefix = prefix.unwrap_or_else(|| sanitize_c_prefix(&file));
    let mut arena = CTypeArena::new();
    let spec = build_export_spec(
        &mut arena,
        &unit.staged.parsed.arena,
        &unit.staged.parsed.top_decls,
        &unit.interner,
        &c_prefix,
    );
    let (cache, manifest) = plan_c_exports(&arena, &spec).context("C ABI planning failed")?;
    if header {
        return emit_c_header(&arena, &cache, &manifest).context("C header emission failed");
    }
    emit_abi_dump_json(&arena, &cache, &manifest).context("ABI JSON emission failed")
}

fn sanitize_c_prefix(file: &Path) -> String {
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
) -> ExportModuleSpec {
    let mut exported_types = Vec::new();
    let mut functions = Vec::new();
    let mut struct_map: FxHashMap<String, CTypeId> = FxHashMap::default();

    for &raw in top_decls {
        let id = unwrap_decl(ast, raw);
        if let Some(Decl::Struct {
            name,
            fields,
            local: false,
            ..
        }) = ast.decl(id)
        {
            let sname = interner.resolve_or_empty(*name).to_owned();
            let c_fields: Vec<CFieldDef> = fields
                .iter()
                .filter_map(|f| match f {
                    StructField::Typed { name, ty, .. } => {
                        let fname = interner.resolve_or_empty(*name).to_owned();
                        let fty = lower_surface_to_c(arena, ast, *ty, interner, &struct_map);
                        Some(CFieldDef::new(fname, fty))
                    }
                    _ => None,
                })
                .collect();
            let tid = arena.c_struct(sname.clone(), c_fields, LayoutAttr::default());
            struct_map.insert(sname, tid);
            exported_types.push(tid);
        }
    }
    for &raw in top_decls {
        let id = unwrap_decl(ast, raw);
        if let Some(spec) = build_exported_fn_spec(arena, ast, id, interner, prefix, &struct_map) {
            functions.push(spec);
        }
    }
    ExportModuleSpec {
        prefix: prefix.to_owned(),
        version: env!("CARGO_PKG_VERSION").to_owned(),
        target: CAbiTarget::SysVAmd64,
        standard: AbiStandard::C11,
        exported_types,
        functions,
    }
}

fn build_exported_fn_spec(
    arena: &mut CTypeArena,
    ast: &AstArena,
    id: zed_syntax::ast::DeclId,
    interner: &zed_intern::Interner,
    prefix: &str,
    struct_map: &FxHashMap<String, CTypeId>,
) -> Option<ExportFnSpec> {
    let Some(Decl::Function {
        name,
        params,
        ret_ty,
        local: false,
        ..
    }) = ast.decl(id)
    else {
        return None;
    };
    let fname = interner.resolve_or_empty(*name).to_owned();
    if fname == "main" || fname.starts_with("__") {
        return None;
    }
    let c_params = params
        .iter()
        .map(|p| {
            let pname = interner.resolve_or_empty(p.name).to_owned();
            let pty = match p.ty {
                Some(t) => lower_surface_to_c(arena, ast, t, interner, struct_map),
                None => arena.prim(CPrim::I64),
            };
            let mut ep = ExportParam::plain(pname, pty);
            if p.default.is_some() {
                ep = ep.with_default();
            }
            if matches!(p.ty.and_then(|t| ast.ty(t)), Some(Type::Name(path)) if path.last().and_then(|s| interner.resolve(*s)) == Some("Utf8String"))
            {
                ep = ep.with_contract(ExportParamContract::LentUtf8String);
            }
            ep
        })
        .collect();
    let ret_c_ty = match ret_ty {
        Some(t) => lower_surface_to_c(arena, ast, *t, interner, struct_map),
        None => arena.prim(CPrim::Void),
    };
    Some(ExportFnSpec {
        c_symbol: format!("{prefix}_{fname}"),
        zed_name: fname,
        kind: ExportKind::C,
        params: c_params,
        ret_c_ty,
        ret_mode: ExportReturnMode::DirectValue,
        monomorph_args: Vec::new(),
        failure_atoms: Vec::new(),
    })
}

fn unwrap_decl(ast: &AstArena, mut id: zed_syntax::ast::DeclId) -> zed_syntax::ast::DeclId {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(id) {
        id = *decl;
    }
    id
}

fn lower_surface_to_c(
    arena: &mut CTypeArena,
    ast: &AstArena,
    tid: TypeId,
    interner: &zed_intern::Interner,
    structs: &FxHashMap<String, CTypeId>,
) -> CTypeId {
    match ast.ty(tid) {
        Some(Type::Name(path)) => {
            let name = path.last().map_or("", |s| interner.resolve_or_empty(*s));
            if let Some(&sid) = structs.get(name) {
                return sid;
            }
            match name {
                "bool" => arena.prim(CPrim::Bool),
                "i8" => arena.prim(CPrim::I8),
                "u8" => arena.prim(CPrim::U8),
                "i16" => arena.prim(CPrim::I16),
                "u16" => arena.prim(CPrim::U16),
                "i32" => arena.prim(CPrim::I32),
                "u32" => arena.prim(CPrim::U32),
                "u64" => arena.prim(CPrim::U64),
                "f32" => arena.prim(CPrim::F32),
                "f64" => arena.prim(CPrim::F64),
                "Utf8String" => {
                    let u8_ty = arena.prim(CPrim::U8);
                    arena.ptr(u8_ty, true, false)
                }
                _ => arena.prim(CPrim::I64),
            }
        }
        Some(Type::Tuple(items)) if items.is_empty() => arena.prim(CPrim::Void),
        _ => arena.prim(CPrim::I64),
    }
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
            update_proof_artifact(&file, &ppath, dot_assign, json)
        }
        ProofAction::Check {
            file,
            proof_file,
            json,
            dot_assign,
        } => {
            let ppath = proof_file.unwrap_or_else(|| default_proof_path(&file));
            verify_proof_artifact(&file, &ppath, dot_assign, json)
        }
        ProofAction::Inspect {
            file,
            proof_file,
            json,
            dot_assign,
        } => {
            let ppath = proof_file.unwrap_or_else(|| default_proof_path(&file));
            inspect_proof_artifact(&file, &ppath, dot_assign, json)
        }
    }
}

struct ProofSummary {
    source_blake3: String,
    zir_blake3: String,
    trace_order_verified: bool,
    trace_sites: usize,
    func_count: usize,
}

fn compute_proof_summary(file: &Path, dot_assign: bool) -> Result<ProofSummary> {
    let (_, source) = read_source(file)?;
    let source_blake3 = hash_source_hex(&source);
    let mode = if dot_assign {
        SyntaxMode::DotAssign
    } else {
        SyntaxMode::Legacy
    };
    let ws = compile_workspace_file(
        file,
        PackageConfig {
            syntax_mode: mode,
            ..PackageConfig::default()
        },
    )?;
    if ws.has_errors() {
        bail!("{}", ws.render_diagnostics(DiagFormat::Plain));
    }
    let unit = ws.require_compiled()?;
    let res = unit.residual().context("missing residual ZIR")?;
    let zir_blake3 = zed_zir::hash::alpha_hash_module(&res.residual_module, &unit.interner)
        .context("ZIR alpha hash failed")?
        .to_hex();
    let (trace_order_verified, trace_sites) = match unit.trace_order_cert.as_ref() {
        Some(cert) => {
            let rep = verify_trace_order_cert(&res.residual_module, cert, &unit.interner)
                .context("trace-order certificate failed")?;
            let sites =
                rep.tier1_count + rep.tier2_count + rep.tier3_count + rep.verified_stream_plans;
            (true, sites)
        }
        None => (false, 0),
    };
    Ok(ProofSummary {
        source_blake3,
        zir_blake3,
        trace_order_verified,
        trace_sites,
        func_count: res.residual_module.funcs.len(),
    })
}

fn write_proof_summary_fields(w: &mut JsonWriter, s: &ProofSummary) {
    w.field_str("source_blake3", &s.source_blake3);
    w.field_str("zir_blake3", &s.zir_blake3);
    w.field_bool("trace_order_verified", s.trace_order_verified);
    w.field_u64("trace_sites", s.trace_sites as u64);
    w.field_u64("functions", s.func_count as u64);
}

fn render_proof_json(file: &Path, s: &ProofSummary, mode: &str) -> String {
    let mut w = JsonWriter::with_capacity(256);
    w.begin_obj();
    w.field_str("schema", "zed.proof.v1");
    w.field_str("action", mode);
    w.field_str("file", &file.display().to_string());
    write_proof_summary_fields(&mut w, s);
    w.end_obj();
    w.finish()
}

fn update_proof_artifact(
    file: &Path,
    proof_path: &Path,
    dot_assign: bool,
    json: bool,
) -> Result<String> {
    let summary = compute_proof_summary(file, dot_assign)?;
    let payload = render_proof_json(file, &summary, "update");
    write_bytes(proof_path, payload.as_bytes())?;
    if json {
        return Ok(payload);
    }
    Ok(format!(
        "updated {} (zir={}, trace_order={}, sites={})",
        proof_path.display(),
        &summary.zir_blake3[..16],
        summary.trace_order_verified,
        summary.trace_sites
    ))
}

/// Verifies `proof_path` against `file` in cold-cache replay-only mode.
pub(crate) fn verify_proof_artifact(
    file: &Path,
    proof_path: &Path,
    dot_assign: bool,
    json: bool,
) -> Result<String> {
    let Ok(recorded) = fs::read_to_string(proof_path) else {
        bail!("missing proof artifact `{}`", proof_path.display());
    };
    let summary = compute_proof_summary(file, dot_assign)?;
    let expected_src = format!("\"source_blake3\":\"{}\"", summary.source_blake3);
    let expected_zir = format!("\"zir_blake3\":\"{}\"", summary.zir_blake3);
    if !recorded.contains(&expected_src) || !recorded.contains(&expected_zir) {
        bail!(
            "proof replay mismatch for `{}`: artifact `{}` is stale or tampered",
            file.display(),
            proof_path.display()
        );
    }
    if json {
        return Ok(render_proof_json(file, &summary, "check"));
    }
    Ok(format!(
        "proof check OK: {} (zir={}, trace_sites={})",
        file.display(),
        &summary.zir_blake3[..16],
        summary.trace_sites
    ))
}

fn inspect_proof_artifact(
    file: &Path,
    proof_path: &Path,
    dot_assign: bool,
    json: bool,
) -> Result<String> {
    let summary = compute_proof_summary(file, dot_assign)?;
    let on_disk = proof_path.is_file();
    if json {
        let mut w = JsonWriter::with_capacity(256);
        w.begin_obj();
        w.field_str("schema", "zed.proof.inspect.v1");
        w.field_str("file", &file.display().to_string());
        w.field_bool("proof_file_present", on_disk);
        write_proof_summary_fields(&mut w, &summary);
        w.end_obj();
        return Ok(w.finish());
    }
    Ok(format!(
        "proof inspect: {}\n  proof_file: {} (present={on_disk})\n  zir_blake3: {}\n  trace_order: verified={} sites={} functions={}",
        file.display(),
        proof_path.display(),
        summary.zir_blake3,
        summary.trace_order_verified,
        summary.trace_sites,
        summary.func_count
    ))
}

//! C ABI schema/header emission (`zedc abi`) and `zed.proof` witness lifecycle
//! (`zedc proof update|check|inspect`) (`R9-04c` `A9`).

#![forbid(unsafe_code)]

use std::path::{Path, PathBuf};

use anyhow::{Context, Result};
use clap::{Args, Subcommand};
use zed_codegen::c_abi::{
    AbiStandard, CAbiTarget, CFieldDef, CPrim, CTypeArena, CTypeId, LayoutAttr,
};
use zed_codegen::ffi_export::{
    ExportFnSpec, ExportKind, ExportModuleSpec, ExportParam, ExportParamContract, ExportReturnMode,
    emit_abi_dump_json, emit_c_header, plan_c_exports,
};
use zed_driver::{PackageConfig, SyntaxMode, compile_workspace_file};
use zed_hash::FxHashMap;
use zed_syntax::ast::{AstArena, Decl, StructField, Type, TypeId};
mod artifact;
mod bundle;
mod cost;
mod egraph_cert;
mod goals;
mod numeric;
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

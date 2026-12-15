//! Version-pinned agent-review and standalone-binary verification subcommands
//! for `zedc` (`skill`, `spec`, `context`, `check-exe`) (`R9-04c`, `R9-02c`).

#![forbid(unsafe_code)]

use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;

use anyhow::{Context, Result, bail};
use clap::Args;
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    JsonWriter, MAX_STANDALONE_AOT_BYTES, SyntaxMode, hash_source_hex, inspect_elf64,
};

use crate::agent_review_extract::{ModuleSpecSurface, extract_module_spec};
use crate::agent_review_pack::{ContextDigest, pack_context_bfs};
use crate::commands::read_source;

/// Authoritative authoring reference compiled verbatim into the `zedc` binary
/// so `zedc skill` has zero drift from the installed toolchain.
const AUTHORING_PROMPT: &str = include_str!("../../../design/ZED_AUTHORING_PROMPT.md");

/// CLI arguments for `zedc skill`.
#[derive(Debug, Args)]
pub(crate) struct SkillArgs {
    /// Print the complete verbatim authoring prompt (`design/ZED_AUTHORING_PROMPT.md`).
    #[arg(long)]
    pub(crate) full: bool,
    /// Emit deterministic JSON instead of concise plain text.
    #[arg(long)]
    pub(crate) json: bool,
}

/// CLI arguments for `zedc spec`.
#[derive(Debug, Args)]
pub(crate) struct SpecArgs {
    /// Path to the `.zed` source file.
    pub(crate) file: PathBuf,
    /// Parse using `SyntaxMode::DotAssign`.
    #[arg(long)]
    pub(crate) dot_assign: bool,
    /// Emit deterministic JSON instead of concise plain text.
    #[arg(long)]
    pub(crate) json: bool,
}

/// CLI arguments for `zedc context`.
#[derive(Debug, Args)]
pub(crate) struct ContextArgs {
    /// Path to the `.zed` source file.
    pub(crate) file: PathBuf,
    /// Maximum deterministic token budget for the packed digest.
    #[arg(long, default_value_t = 512)]
    pub(crate) budget: usize,
    /// Optional entry function name (defaults to `main` or first declaration).
    #[arg(long)]
    pub(crate) entry: Option<String>,
    /// Parse using `SyntaxMode::DotAssign`.
    #[arg(long)]
    pub(crate) dot_assign: bool,
    /// Emit deterministic JSON instead of concise plain text.
    #[arg(long)]
    pub(crate) json: bool,
}

/// CLI arguments for `zedc check-exe`.
#[derive(Debug, Args)]
pub(crate) struct CheckExeArgs {
    /// Path to the standalone AOT ELF binary to audit.
    pub(crate) binary: PathBuf,
    /// Path to the corresponding `.zed` source file or `.zir` artifact.
    pub(crate) source_or_zir: PathBuf,
    /// Strict maximum ELF size ceiling in bytes (default: 1 MiB).
    #[arg(long, default_value_t = MAX_STANDALONE_AOT_BYTES)]
    pub(crate) max_bytes: u64,
    /// Parse `.zed` input using `SyntaxMode::DotAssign`.
    #[arg(long)]
    pub(crate) dot_assign: bool,
    /// Emit deterministic JSON instead of concise plain text.
    #[arg(long)]
    pub(crate) json: bool,
}

/// Executes `zedc skill [--full] [--json]`.
pub(crate) fn cmd_skill(args: SkillArgs) -> Result<String> {
    let version = env!("CARGO_PKG_VERSION");
    let digest = hash_source_hex(AUTHORING_PROMPT);
    let sections: Vec<&str> = AUTHORING_PROMPT
        .lines()
        .filter_map(|line| line.strip_prefix("## ").map(str::trim))
        .collect();
    let content = if args.full {
        AUTHORING_PROMPT.trim_end_matches('\n').to_owned()
    } else {
        render_skill_summary(version, &digest, &sections)
    };
    if args.json {
        let mut w = JsonWriter::with_capacity(content.len() + 256);
        w.begin_obj();
        w.field_str("schema", "zedc.skill.v1");
        w.field_str("version", version);
        w.field_str("prompt_blake3", &digest);
        w.field_bool("full", args.full);
        w.field_usize("bytes", AUTHORING_PROMPT.len());
        w.field_usize("approx_tokens", AUTHORING_PROMPT.len().div_ceil(4));
        w.begin_field_arr("sections");
        for sec in &sections {
            w.str_val(sec);
        }
        w.end_arr();
        w.field_str("content", &content);
        w.end_obj();
        return Ok(w.finish());
    }
    Ok(content)
}

fn render_skill_summary(version: &str, digest: &str, sections: &[&str]) -> String {
    let mut out = String::with_capacity(512);
    let _ = writeln!(
        out,
        "zedc skill v{version} (prompt_blake3={}, {} bytes, ~{} tokens)",
        &digest[..12],
        AUTHORING_PROMPT.len(),
        AUTHORING_PROMPT.len().div_ceil(4)
    );
    out.push_str("sections:\n");
    for sec in sections {
        let _ = writeln!(out, "  - {sec}");
    }
    out.push_str("hint: run `zedc skill --full` for the complete verified authoring prompt.");
    out
}

/// Executes `zedc spec <FILE> [--dot-assign] [--json]`.
pub(crate) fn cmd_spec(args: SpecArgs) -> Result<String> {
    let (label, source) = read_source(&args.file)?;
    let mode = syntax_mode(args.dot_assign);
    let spec = extract_module_spec(&label, &source, mode)?;
    if args.json {
        return Ok(render_spec_json(&spec));
    }
    Ok(render_spec_plain(&spec))
}

fn render_spec_json(spec: &ModuleSpecSurface) -> String {
    let mut w = JsonWriter::with_capacity(512 + spec.functions.len() * 192);
    w.begin_obj();
    w.field_str("schema", "zedc.spec.v1");
    w.field_str("file", &spec.file);
    w.field_str("unit_hash", &spec.unit_hash);
    write_str_arr(&mut w, "capabilities", &spec.capabilities);
    write_str_arr(&mut w, "effects", &spec.effects);
    write_str_arr(&mut w, "foreign_calls", &spec.foreign_calls);
    write_str_arr(&mut w, "assumptions", &spec.assumptions);
    write_str_arr(&mut w, "bug_markers", &spec.bug_markers);
    w.begin_field_arr("functions");
    for f in &spec.functions {
        w.begin_obj();
        w.field_str("name", &f.name);
        w.field_bool("local", f.local);
        w.begin_field_arr("params");
        for p in &f.params {
            w.begin_obj();
            w.field_str("name", &p.name);
            w.field_str("type", &p.ty);
            w.end_obj();
        }
        w.end_arr();
        w.field_str("return_type", &f.ret_ty);
        w.field_str("signature", &f.signature);
        write_str_arr(&mut w, "effects", &f.effects);
        write_str_arr(&mut w, "capabilities", &f.capabilities);
        write_str_arr(&mut w, "contracts", &f.contracts);
        write_str_arr(&mut w, "foreign_calls", &f.foreign_calls);
        write_str_arr(&mut w, "assumptions", &f.assumptions);
        write_str_arr(&mut w, "bug_markers", &f.bug_markers);
        w.field_bool("idempotent_write", f.idempotent_write);
        w.end_obj();
    }
    w.end_arr();
    w.end_obj();
    w.finish()
}

fn render_spec_plain(spec: &ModuleSpecSurface) -> String {
    let mut out = format!(
        "spec {} ({} function(s), capabilities=[{}], effects=[{}])",
        spec.file,
        spec.functions.len(),
        spec.capabilities.join(", "),
        spec.effects.join(", "),
    );
    for f in &spec.functions {
        let vis = if f.local { "local " } else { "" };
        let _ = write!(out, "\n  {vis}{} {}", f.name, f.signature);
        if !f.effects.is_empty() {
            let _ = write!(out, " effects=[{}]", f.effects.join(", "));
        }
        if !f.capabilities.is_empty() {
            let _ = write!(out, " caps=[{}]", f.capabilities.join(", "));
        }
        if !f.contracts.is_empty() {
            let _ = write!(out, " contracts=[{}]", f.contracts.join(", "));
        }
    }
    out
}

/// Executes `zedc context <FILE> --budget <tokens> [--entry <fn>] [--dot-assign] [--json]`.
pub(crate) fn cmd_context(args: ContextArgs) -> Result<String> {
    let (label, source) = read_source(&args.file)?;
    let mode = syntax_mode(args.dot_assign);
    let spec = extract_module_spec(&label, &source, mode)?;
    if let Some(req_entry) = args.entry.as_deref()
        && !spec.functions.iter().any(|f| f.name == req_entry)
    {
        bail!("unknown `--entry` function `{req_entry}` in `{label}`");
    }
    let digest = pack_context_bfs(&spec, args.entry.as_deref(), args.budget);
    if args.json {
        return Ok(render_context_json(&digest));
    }
    Ok(render_context_plain(&digest))
}

fn render_context_json(digest: &ContextDigest) -> String {
    let mut w = JsonWriter::with_capacity(384 + digest.items.len() * 160);
    w.begin_obj();
    w.field_str("schema", "zedc.context.v1");
    w.field_str("file", &digest.file);
    w.field_str("entry", &digest.entry);
    w.field_usize("budget", digest.max_tokens);
    w.field_usize("tokens_used", digest.tokens_used);
    w.field_bool("truncated", digest.truncated);
    w.field_usize("included_count", digest.items.len());
    w.field_usize("omitted_count", digest.omitted.len());
    write_str_arr(&mut w, "omitted", &digest.omitted);
    w.begin_field_arr("items");
    for item in &digest.items {
        w.begin_obj();
        w.field_str("name", &item.name);
        w.field_usize("depth", item.depth);
        w.field_usize("tokens", item.tokens);
        w.field_str("signature", &item.signature);
        write_str_arr(&mut w, "effects", &item.effects);
        write_str_arr(&mut w, "capabilities", &item.capabilities);
        write_str_arr(&mut w, "contracts", &item.contracts);
        w.end_obj();
    }
    w.end_arr();
    w.end_obj();
    w.finish()
}

fn render_context_plain(digest: &ContextDigest) -> String {
    let mut out = format!(
        "context {} (entry={}, tokens={}/{}, truncated={}, included={}, omitted={})",
        digest.file,
        digest.entry,
        digest.tokens_used,
        digest.max_tokens,
        digest.truncated,
        digest.items.len(),
        digest.omitted.len(),
    );
    for item in &digest.items {
        let _ = write!(
            out,
            "\n  [d={} tok={}] {} {}",
            item.depth, item.tokens, item.name, item.signature
        );
        if !item.contracts.is_empty() {
            let _ = write!(out, " contracts=[{}]", item.contracts.join(", "));
        }
    }
    out
}

/// Executes `zedc check-exe <BINARY> <SOURCE_OR_ZIR> [--max-bytes <N>] [--dot-assign] [--json]`.
pub(crate) fn cmd_check_exe(args: CheckExeArgs) -> Result<String> {
    let elf_bytes = fs::read(&args.binary)
        .with_context(|| format!("failed to read binary `{}`", args.binary.display()))?;
    let source_kind = validate_source_or_zir(&args.source_or_zir, syntax_mode(args.dot_assign))?;

    // Run `inspect_elf64` (safe zero-dep ELF64 parser), `check_standalone_elf`
    // (symbol denylist + size ceiling), and `extract_elf_rpaths` (DT_RPATH/DT_RUNPATH audit).
    let _elf_info = inspect_elf64(&elf_bytes)?;
    let summary = check_standalone_elf(&elf_bytes, COMPILER_SYMBOL_DENYLIST, Some(args.max_bytes))?;
    let rpaths = extract_elf_rpaths(&elf_bytes)?;
    if !rpaths.is_empty() {
        bail!(
            "standalone ELF `{}` contains disallowed RPATH/RUNPATH entries: {}",
            args.binary.display(),
            rpaths.join(", ")
        );
    }

    if args.json {
        let mut w = JsonWriter::with_capacity(384);
        w.begin_obj();
        w.field_str("schema", "zedc.check_exe.v1");
        w.field_bool("ok", true);
        w.field_str("binary", &args.binary.display().to_string());
        w.field_str("source_or_zir", &args.source_or_zir.display().to_string());
        w.field_str("source_kind", source_kind);
        w.field_u64("total_bytes", summary.total_bytes);
        w.field_u64("max_bytes", args.max_bytes);
        w.field_u64("text_bytes", summary.text_bytes);
        w.field_u64("rodata_bytes", summary.rodata_bytes);
        w.field_u64("debug_bytes", summary.debug_bytes);
        w.field_usize("symbol_count", summary.symbol_count);
        w.field_usize("disallowed_symbols", 0);
        w.field_usize("rpath_count", 0);
        w.end_obj();
        return Ok(w.finish());
    }
    Ok(format!(
        "check-exe OK: {} ({} bytes < {}, text={}, rodata={}, debug={}, symbols={}, compiler_symbols=0, rpaths=0, source_kind={})",
        args.binary.display(),
        summary.total_bytes,
        args.max_bytes,
        summary.text_bytes,
        summary.rodata_bytes,
        summary.debug_bytes,
        summary.symbol_count,
        source_kind,
    ))
}

fn validate_source_or_zir(path: &std::path::Path, mode: SyntaxMode) -> Result<&'static str> {
    let raw = fs::read(path)
        .with_context(|| format!("failed to read source/ZIR `{}`", path.display()))?;
    if raw.is_empty() {
        bail!("source/ZIR input `{}` is empty", path.display());
    }
    let ext = path.extension().and_then(|e| e.to_str()).unwrap_or("");
    if ext == "zed" {
        let src = std::str::from_utf8(&raw)
            .with_context(|| format!("source `{}` is not valid UTF-8", path.display()))?;
        let label = path.display().to_string();
        let _ = extract_module_spec(&label, src, mode)?;
        return Ok("zed-source");
    }
    if raw.starts_with(&zed_zir::BINARY_MAGIC) {
        let mut interner = zed_intern::Interner::new();
        let _ = zed_zir::decode_binary(&raw, &mut interner)
            .with_context(|| format!("invalid binary ZIR artifact `{}`", path.display()))?;
        return Ok("zir-artifact");
    }
    if let Ok(text) = std::str::from_utf8(&raw)
        && text.trim_start().starts_with("(zir-module")
    {
        let mut interner = zed_intern::Interner::new();
        let _ = zed_zir::decode_text(text, &mut interner)
            .with_context(|| format!("invalid text ZIR artifact `{}`", path.display()))?;
        return Ok("zir-artifact");
    }
    bail!(
        "unrecognized artifact `{}` (expected `.zed` source, binary ZIR, or `(zir-module ...)` text ZIR)",
        path.display()
    )
}

fn write_str_arr(w: &mut JsonWriter, field: &str, items: &[String]) {
    w.begin_field_arr(field);
    for item in items {
        w.str_val(item);
    }
    w.end_arr();
}

const fn syntax_mode(_dot_assign: bool) -> SyntaxMode {
    SyntaxMode::DotAssign
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn zedc_b_06_validate_source_or_zir_rejects_arbitrary_non_zir_text() {
        let dir = std::env::temp_dir().join("zedc_b06_validate_target_test");
        let _ = std::fs::create_dir_all(&dir);
        let bogus = dir.join("not_zir.txt");
        std::fs::write(&bogus, "hello world not zir").expect("write bogus");
        assert!(validate_source_or_zir(&bogus, SyntaxMode::DotAssign).is_err());

        let bad_txt = dir.join("bad.zir");
        std::fs::write(&bad_txt, "(zir-module (version 99))").expect("write bad txt");
        assert!(validate_source_or_zir(&bad_txt, SyntaxMode::DotAssign).is_err());

        let bad_bin = dir.join("bad_bin.zir");
        let mut raw_bin = zed_zir::BINARY_MAGIC.to_vec();
        raw_bin.extend_from_slice(&[0xff, 0xff]);
        std::fs::write(&bad_bin, &raw_bin).expect("write bad bin");
        assert!(validate_source_or_zir(&bad_bin, SyntaxMode::DotAssign).is_err());

        let ok_bin = dir.join("ok_bin.zir");
        let mut it = zed_intern::Interner::new();
        let m = zed_zir::decode_text(
            "(zir-module (version 1) (entry none) (consts) (values) (nodes) (regions) (funcs))",
            &mut it,
        )
        .expect("decode minimal text zir");
        let enc = zed_zir::encode_binary(&m, &it).expect("encode binary zir");
        std::fs::write(&ok_bin, &enc).expect("write ok bin");
        assert_eq!(
            validate_source_or_zir(&ok_bin, SyntaxMode::DotAssign).expect("valid bin zir"),
            "zir-artifact"
        );

        for f in [&bogus, &bad_txt, &bad_bin, &ok_bin] {
            let _ = std::fs::remove_file(f);
        }
        let _ = std::fs::remove_dir(&dir);
    }
}

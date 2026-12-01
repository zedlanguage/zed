//! Checked atomic semantic edit engine (`zedc edit`) over sole canonical `.zed`
//! source files with fail-closed `--expect-hash` precondition checking,
//! resolved call-site rewriting, canonical `zed-syntax::format_module` emission,
//! and pre-write type-check verification.

use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_resolve::is_valid_zed_name;

use crate::agent_edit_ops::{EditPlanCtx, plan_add_param, plan_rename, plan_replace_decl};
use crate::agent_handles::extract_decl_entries;
use crate::agent_json::{JsonWriter, hash_source_hex};
use crate::diag_bridge::DiagFormat;
use crate::pipeline::{CompileConfig, compile_source, format_source};
use crate::workspace_fs::apply_non_overlapping_edits;
use crate::{DriverError, io_err};

static EDIT_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Checked semantic edit operation applied to a canonical `.zed` unit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EditOp {
    /// Replaces a top-level declaration matched by name or `#handle` with `body`.
    ReplaceDecl {
        /// Target declaration name (`foo`, `Point.norm`) or `#handle`.
        name: String,
        /// Replacement declaration source text.
        body: String,
    },
    /// Renames a resolved symbol definition and every resolved reference site.
    Rename {
        /// Existing symbol identifier.
        old: String,
        /// New valid Zed identifier.
        new: String,
    },
    /// Appends a typed parameter to `func` and inserts `default_expr` at every resolved call site.
    AddParam {
        /// Target function name or `#handle`.
        func: String,
        /// New parameter name.
        param_name: String,
        /// New parameter type expression text.
        param_type: String,
        /// Default argument expression inserted at all resolved call sites.
        default_expr: String,
    },
}

/// Options governing [`edit_source`] and [`edit_file`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EditOptions {
    /// Required exact BLAKE3 hex digest of the existing `.zed` file (fail-closed on drift).
    pub expect_hash: String,
    /// Semantic edit operation to perform.
    pub op: EditOp,
    /// Preview the canonically formatted result without writing to disk.
    pub dry_run: bool,
    /// Allow writing even if post-edit checking reports type errors (default: `false`).
    pub force: bool,
}

/// Structured result of an atomic semantic edit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EditOutput {
    /// Logical file path/name.
    pub file: String,
    /// Pre-edit BLAKE3 hex digest.
    pub old_hash: String,
    /// Post-edit canonical formatted BLAKE3 hex digest.
    pub new_hash: String,
    /// Operation tag (`replace-decl`, `rename`, `add-param`).
    pub op: &'static str,
    /// Number of raw source span edits applied before canonical formatting.
    pub edits_applied: usize,
    /// `true` when the edit was written to disk.
    pub written: bool,
    /// `true` when `--dry-run` prevented disk writes.
    pub dry_run: bool,
    /// Number of post-edit error diagnostics (`0` unless `--force`).
    pub error_count: usize,
    /// Number of post-edit warning diagnostics.
    pub warning_count: usize,
    /// Canonically formatted post-edit `.zed` source.
    pub formatted: String,
    /// Rendered post-edit diagnostics (JSON array).
    pub diagnostics_json: String,
}

/// Parses `name:Type` into `(param_name, param_type)` with validation.
pub fn parse_param_spec(spec: &str) -> Result<(String, String), DriverError> {
    let Some((raw_name, raw_ty)) = spec.split_once(':') else {
        return Err(DriverError::Runtime(format!(
            "invalid parameter spec `{spec}`: expected `<name>:<Type>`"
        )));
    };
    let name = raw_name.trim();
    let ty = raw_ty.trim();
    if !is_valid_zed_name(name) {
        return Err(DriverError::Runtime(format!(
            "invalid parameter name `{name}`"
        )));
    }
    if ty.is_empty() {
        return Err(DriverError::Runtime(format!(
            "missing parameter type in `{spec}`"
        )));
    }
    Ok((name.to_owned(), ty.to_owned()))
}

/// Executes a hash-guarded, checker-verified semantic edit in memory over `source`.
pub fn edit_source(
    file_name: &str,
    source: &str,
    opts: &EditOptions,
) -> Result<EditOutput, DriverError> {
    let old_hash = hash_source_hex(source);
    let expected = opts.expect_hash.trim().to_ascii_lowercase();
    if old_hash != expected {
        return Err(DriverError::Runtime(format!(
            "hash mismatch for `{file_name}`: expected {expected}, actual {old_hash}"
        )));
    }

    let unit = compile_source(file_name, source, CompileConfig::default())?;
    let Some(sf) = unit.sources.get(unit.file_id) else {
        return Err(DriverError::Runtime("missing source file entry".to_owned()));
    };
    let decls = extract_decl_entries(
        &unit.staged.parsed.arena,
        &unit.staged.parsed.top_decls,
        &unit.interner,
        sf,
        source.len(),
    );
    let ctx = EditPlanCtx {
        source,
        arena: &unit.staged.parsed.arena,
        decls: &decls,
        resolved: &unit.staged.resolved,
        typed: &unit.staged.typed,
        interner: &unit.interner,
    };

    let (op_tag, edits) = match &opts.op {
        EditOp::ReplaceDecl { name, body } => (
            "replace-decl",
            plan_replace_decl(&decls, name, body, source.len())?,
        ),
        EditOp::Rename { old, new } => ("rename", plan_rename(&ctx, old, new)?),
        EditOp::AddParam {
            func,
            param_name,
            param_type,
            default_expr,
        } => (
            "add-param",
            plan_add_param(&ctx, func, param_name, param_type, default_expr)?,
        ),
    };

    let edits_applied = edits.len();
    let rewritten = apply_non_overlapping_edits(source, edits);
    let formatted = format_source(file_name, &rewritten)?.formatted;
    let checked = compile_source(file_name, &formatted, CompileConfig::default())?;
    let error_count = checked.diagnostics.error_count();
    let warning_count = checked.diagnostics.warning_count();
    if error_count > 0 && !opts.force {
        return Err(DriverError::CompileFailed {
            error_count,
            rendered: checked.render_diagnostics(DiagFormat::Plain),
        });
    }

    Ok(EditOutput {
        file: file_name.to_owned(),
        old_hash,
        new_hash: hash_source_hex(&formatted),
        op: op_tag,
        edits_applied,
        written: false,
        dry_run: opts.dry_run,
        error_count,
        warning_count,
        formatted,
        diagnostics_json: checked.render_diagnostics(DiagFormat::Json),
    })
}

/// Reads `path`, validates and applies `opts`, and atomically writes the canonical
/// formatted `.zed` file to disk unless `opts.dry_run` is set.
pub fn edit_file(path: &Path, opts: &EditOptions) -> Result<EditOutput, DriverError> {
    let source = fs::read_to_string(path).map_err(io_err)?;
    let name = path.display().to_string();
    let mut out = edit_source(&name, &source, opts)?;
    if !opts.dry_run {
        atomic_write_file(path, out.formatted.as_bytes())?;
        out.written = true;
    }
    Ok(out)
}

/// Renders an [`EditOutput`] in concise plain text or deterministic JSON.
#[must_use]
pub fn render_edit(out: &EditOutput, json: bool) -> String {
    if !json {
        let mut s = String::new();
        let status = if out.dry_run {
            "dry-run"
        } else if out.written {
            "written"
        } else {
            "checked"
        };
        let old_s = &out.old_hash[..out.old_hash.len().min(12)];
        let new_s = &out.new_hash[..out.new_hash.len().min(12)];
        let _ = writeln!(
            s,
            "edit {} ({}, op={}, edits={}, hash={}->{}, errors={}, warnings={})",
            out.file,
            status,
            out.op,
            out.edits_applied,
            old_s,
            new_s,
            out.error_count,
            out.warning_count
        );
        if out.dry_run {
            let _ = write!(s, "{}", out.formatted);
        }
        return s.trim_end_matches('\n').to_owned();
    }

    let mut w = JsonWriter::with_capacity(512 + out.formatted.len());
    w.begin_obj();
    w.field_str("schema", "zedc.edit.v1");
    w.field_str("file", &out.file);
    w.field_str("op", out.op);
    w.field_str("old_hash", &out.old_hash);
    w.field_str("new_hash", &out.new_hash);
    w.field_usize("edits_applied", out.edits_applied);
    w.field_bool("written", out.written);
    w.field_bool("dry_run", out.dry_run);
    w.field_usize("error_count", out.error_count);
    w.field_usize("warning_count", out.warning_count);
    w.field_raw("diagnostics", &out.diagnostics_json);
    w.field_str("formatted", &out.formatted);
    w.end_obj();
    w.finish()
}

fn atomic_write_file(path: &Path, bytes: &[u8]) -> Result<(), DriverError> {
    let seq = EDIT_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let mut tmp = path.as_os_str().to_os_string();
    tmp.push(format!(".zedc-edit-{}-{seq}.tmp", std::process::id()));
    let tmp_path = std::path::PathBuf::from(tmp);
    fs::write(&tmp_path, bytes).map_err(io_err)?;
    if let Err(err) = fs::rename(&tmp_path, path) {
        let _ = fs::remove_file(&tmp_path);
        return Err(io_err(err));
    }
    Ok(())
}

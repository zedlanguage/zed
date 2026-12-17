//! Checked atomic semantic edit engine (`zedc edit`) over sole canonical `.zed`
//! source files with fail-closed `--expect-hash` precondition checking,
//! resolved call-site rewriting, canonical `zed-syntax::format_module` emission,
//! and pre-write type-check verification.

use std::fmt::Write as _;
use std::fs;
use std::path::Path;

use zed_resolve::is_valid_zed_name;

use crate::agent_edit_ws::{edit_package_file, plan_local_unit_edits};
use crate::agent_json::{JsonWriter, hash_source_hex};
use crate::diag_bridge::DiagFormat;
use crate::pipeline::{CompileConfig, compile_source, format_source};
use crate::workspace_fs::{
    acquire_path_lock, apply_non_overlapping_edits, atomic_write_file, discover_package_root,
};
use crate::{DriverError, io_err};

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

    let (_, op_tag, edits) = plan_local_unit_edits(file_name, source, &opts.op)?;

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

/// Reads `path` under an exclusive advisory file lock, validates `--expect-hash`
/// against the locked on-disk bytes, applies `opts` (including workspace sibling
/// callers when inside a `zed.manifest` package), and atomically writes the
/// canonical formatted `.zed` file(s) to disk unless `opts.dry_run` is set.
pub fn edit_file(path: &Path, opts: &EditOptions) -> Result<EditOutput, DriverError> {
    if let Some(pkg_root) = discover_package_root(path) {
        return edit_package_file(path, &pkg_root, opts);
    }
    if fs::symlink_metadata(path)
        .map_err(io_err)?
        .file_type()
        .is_symlink()
    {
        return Err(io_err(std::io::Error::new(
            std::io::ErrorKind::PermissionDenied,
            format!("refusing symlink edit target `{}`", path.display()),
        )));
    }
    let canonical = fs::canonicalize(path).map_err(io_err)?;
    let _lock = acquire_path_lock(&canonical)?;
    let source = crate::workspace_fs::read_to_string_nofollow(&canonical).map_err(io_err)?;
    let name = path.display().to_string();
    let mut out = edit_source(&name, &source, opts)?;
    if !opts.dry_run {
        atomic_write_file(&canonical, out.formatted.as_bytes())?;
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
        let old_s = &out.old_hash[..out.old_hash.floor_char_boundary(out.old_hash.len().min(12))];
        let new_s = &out.new_hash[..out.new_hash.floor_char_boundary(out.new_hash.len().min(12))];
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

pub(crate) fn canonicalize_confined_edit_target(
    path: &Path,
    pkg_root: &Path,
) -> Result<(std::path::PathBuf, std::path::PathBuf), DriverError> {
    let canon_path = fs::canonicalize(path).map_err(io_err)?;
    let canon_root = fs::canonicalize(pkg_root).map_err(io_err)?;
    if !canon_path.starts_with(&canon_root) {
        return Err(io_err(std::io::Error::new(
            std::io::ErrorKind::PermissionDenied,
            format!(
                "refusing edit target `{}` outside package root `{}`",
                path.display(),
                pkg_root.display()
            ),
        )));
    }
    Ok((canon_path, canon_root))
}

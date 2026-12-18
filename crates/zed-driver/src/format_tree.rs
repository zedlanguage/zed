//! Recursive source-tree formatting, per-file failure isolation, fail-closed
//! structural AST equality verification, and atomic overwrite (`R9-01b/canon-fmt`,
//! `design/02-03 §7`).

#![forbid(unsafe_code)]

use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use zed_span::{FileId, SourceMap};
use zed_syntax::{
    CanonicalFormatError, SyntaxMode, format_source_canonical, format_source_canonical_with_mode,
    verify_formatted_ast_equality,
};

use crate::diag_bridge::{DiagFormat, render_diagnostics, syntax_errors_to_docs};
/// Result of canonical source formatting via [`crate::format_source`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FormatOutput {
    /// Canonically formatted Zed source text.
    pub formatted: String,
    /// `true` iff `formatted != original`.
    pub changed: bool,
}
use crate::{DriverError, atomic_write_file, io_err};

/// Per-file outcome produced by [`format_path`] and [`format_path_with`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FormatFileStatus {
    /// File differed from canonical style, passed AST equality verification, and was atomically replaced.
    Formatted,
    /// File was already in canonical form and left untouched on disk.
    Unchanged,
    /// `--check` mode detected that the file requires formatting (not modified on disk).
    NeedsFormat,
    /// File failed I/O, parsing, or fail-closed AST equality and was left untouched on disk.
    Failed(String),
}

/// Outcome record for one `.zed` file visited during [`format_path`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FormatFileOutcome {
    /// Path to the visited `.zed` file.
    pub path: PathBuf,
    /// Outcome status for this file.
    pub status: FormatFileStatus,
}

/// Summary report returned by [`format_path`] and [`format_path_with`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FormatTreeReport {
    /// Per-file outcomes in canonical lexicographic path order.
    pub files: Vec<FormatFileOutcome>,
    /// Count of files atomically rewritten in canonical form.
    pub formatted: usize,
    /// Count of files already canonically formatted.
    pub unchanged: usize,
    /// Count of files requiring formatting under `--check`.
    pub needs_format: usize,
    /// Count of files aborted due to parse, I/O, or AST-equality failures.
    pub failed: usize,
}

impl FormatTreeReport {
    /// Returns `true` when every visited file succeeded (and, in `check` mode,
    /// zero files required formatting).
    #[must_use]
    pub const fn is_clean(&self, check: bool) -> bool {
        self.failed == 0 && (!check || self.needs_format == 0)
    }

    /// Renders a deterministic human-readable report suitable for CLI stdout/stderr.
    #[must_use]
    pub fn render_summary(&self, check: bool) -> String {
        let active = self.formatted + self.needs_format + self.failed;
        let mut out = String::with_capacity(72 + active * 48);
        for item in &self.files {
            match &item.status {
                FormatFileStatus::Formatted => {
                    let _ = writeln!(out, "formatted {}", item.path.display());
                }
                FormatFileStatus::NeedsFormat => {
                    let _ = writeln!(out, "needs format {}", item.path.display());
                }
                FormatFileStatus::Failed(msg) => {
                    let _ = writeln!(out, "error {}: {msg}", item.path.display());
                }
                FormatFileStatus::Unchanged => {}
            }
        }
        if check {
            let _ = write!(
                out,
                "checked {} file(s): {} formatted, {} need formatting, {} failed",
                self.files.len(),
                self.unchanged,
                self.needs_format,
                self.failed,
            );
        } else {
            let _ = write!(
                out,
                "processed {} file(s): {} formatted, {} unchanged, {} failed",
                self.files.len(),
                self.formatted,
                self.unchanged,
                self.failed,
            );
        }
        out
    }
}

fn map_canonical_format_error(
    file_name: &str,
    source: &str,
    err: CanonicalFormatError,
) -> DriverError {
    match err {
        CanonicalFormatError::ParseFailed(errors) => {
            let mut sources = SourceMap::new();
            let docs = syntax_errors_to_docs(&errors);
            let rendered = if sources.add_file_raw(file_name, source).is_ok() {
                render_diagnostics(&docs, &sources, DiagFormat::Plain)
            } else {
                format!("{file_name}: parse failed")
            };
            DriverError::CompileFailed {
                error_count: docs.len(),
                rendered,
            }
        }
        other => DriverError::CompileFailed {
            error_count: 1,
            rendered: format!("{file_name}: {other}"),
        },
    }
}

/// Formats `source` under an explicit [`SyntaxMode`] (`Legacy` or `DotAssign`)
/// with lossless comment trivia preservation and fail-closed AST equality verification.
pub fn format_source_verified_with_mode(
    file_name: &str,
    source: &str,
    mode: SyntaxMode,
) -> Result<FormatOutput, DriverError> {
    match format_source_canonical_with_mode(FileId(0), source, mode) {
        Ok(out) => Ok(FormatOutput {
            formatted: out.formatted,
            changed: out.changed,
        }),
        Err(err) => Err(map_canonical_format_error(file_name, source, err)),
    }
}

/// Formats `source` using the non-configurable 110-column canonical Zed
/// formatter with lossless comment trivia preservation and fail-closed
/// structural AST equality verification.
pub fn format_source_verified(file_name: &str, source: &str) -> Result<FormatOutput, DriverError> {
    match format_source_canonical(FileId(0), source) {
        Ok(out) => Ok(FormatOutput {
            formatted: out.formatted,
            changed: out.changed,
        }),
        Err(err) => Err(map_canonical_format_error(file_name, source, err)),
    }
}

/// Deterministically discovers `.zed` source files under `root` in lexicographic
/// path order using a strictly iterative directory traversal.
///
/// Skips hidden directories (starting with `.`) and build artifact directories
/// (`build`, `target`), and never follows directory symlinks.
pub fn discover_zed_files(root: &Path) -> Result<Vec<PathBuf>, DriverError> {
    let meta = fs::symlink_metadata(root)
        .map_err(|err| DriverError::Io(format!("failed to inspect `{}`: {err}", root.display())))?;
    if meta.file_type().is_symlink() {
        return Err(DriverError::Io(format!(
            "refusing symlink path `{}`",
            root.display()
        )));
    }
    if meta.is_file() {
        return Ok(vec![root.to_path_buf()]);
    }
    if !meta.is_dir() {
        return Err(DriverError::Io(format!(
            "`{}` is neither a regular file nor a directory",
            root.display()
        )));
    }

    let mut files = Vec::new();
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let entries = fs::read_dir(&dir).map_err(io_err)?;
        for entry_res in entries {
            let entry = entry_res.map_err(io_err)?;
            let file_type = entry.file_type().map_err(io_err)?;
            if file_type.is_symlink() {
                continue;
            }
            let name = entry.file_name();
            if file_type.is_dir() {
                if !should_skip_dir_name(&name) {
                    stack.push(entry.path());
                }
                continue;
            }
            if file_type.is_file() && is_zed_file_name(&name) {
                files.push(entry.path());
            }
        }
    }
    files.sort();
    Ok(files)
}

/// Formats a single `.zed` file or recursively formats all `.zed` files under
/// a directory tree with per-file failure isolation, fail-closed AST equality
/// verification, and atomic sibling temp-file replacement.
pub fn format_path(path: &Path, check: bool) -> Result<FormatTreeReport, DriverError> {
    format_path_inner(path, check, &format_source_verified, false)
}

/// Like [`format_path`], using a caller-supplied formatting closure while still
/// enforcing fail-closed [`verify_formatted_ast_equality`] before any disk write.
pub fn format_path_with<F>(
    path: &Path,
    check: bool,
    formatter: F,
) -> Result<FormatTreeReport, DriverError>
where
    F: Fn(&str, &str) -> Result<FormatOutput, DriverError>,
{
    format_path_inner(path, check, &formatter, true)
}

fn format_path_inner(
    path: &Path,
    check: bool,
    formatter: &dyn Fn(&str, &str) -> Result<FormatOutput, DriverError>,
    enforce_post_ast_check: bool,
) -> Result<FormatTreeReport, DriverError> {
    let targets = discover_zed_files(path)?;
    let mut report = FormatTreeReport {
        files: Vec::with_capacity(targets.len()),
        ..FormatTreeReport::default()
    };

    for file in targets {
        let status = format_one_file(&file, check, formatter, enforce_post_ast_check);
        match &status {
            FormatFileStatus::Formatted => report.formatted += 1,
            FormatFileStatus::Unchanged => report.unchanged += 1,
            FormatFileStatus::NeedsFormat => report.needs_format += 1,
            FormatFileStatus::Failed(_) => report.failed += 1,
        }
        report.files.push(FormatFileOutcome { path: file, status });
    }
    Ok(report)
}

fn format_one_file(
    file: &Path,
    check: bool,
    formatter: &dyn Fn(&str, &str) -> Result<FormatOutput, DriverError>,
    enforce_post_ast_check: bool,
) -> FormatFileStatus {
    let source = match crate::workspace_fs::read_to_string_nofollow(file) {
        Ok(text) => text,
        Err(err) => return FormatFileStatus::Failed(format!("failed to read file: {err}")),
    };
    let name = file.to_string_lossy();
    let out = match formatter(&name, &source) {
        Ok(out) => out,
        Err(err) => return FormatFileStatus::Failed(err.to_string()),
    };
    if enforce_post_ast_check
        && let Err(err) = verify_formatted_ast_equality(FileId(0), &source, &out.formatted)
    {
        return FormatFileStatus::Failed(err.to_string());
    }
    if check {
        return if out.changed {
            FormatFileStatus::NeedsFormat
        } else {
            FormatFileStatus::Unchanged
        };
    }
    if !out.changed {
        return FormatFileStatus::Unchanged;
    }
    match atomic_write_file(file, out.formatted.as_bytes()) {
        Ok(()) => FormatFileStatus::Formatted,
        Err(err) => FormatFileStatus::Failed(format!("atomic write failed: {err}")),
    }
}

/// Reads a UTF-8 regular file with `O_NOFOLLOW` on Unix, rejecting symlinks and non-files.
pub(crate) fn read_to_string_nofollow(path: &Path) -> std::io::Result<String> {
    use std::io::{ErrorKind, Read as _};
    let mut opts = fs::OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt as _;
        let nofollow = crate::pure_zed_be::private_dir::unix_o_nofollow();
        if nofollow != 0 {
            opts.custom_flags(nofollow);
        }
    }
    let mut file = opts.open(path)?;
    let meta = file.metadata()?;
    if !meta.is_file() {
        return Err(std::io::Error::new(
            ErrorKind::PermissionDenied,
            format!("refusing non-regular file `{}`", path.display()),
        ));
    }
    let cap = usize::try_from(meta.len())
        .unwrap_or(0)
        .min(16 * 1024 * 1024);
    let mut text = String::with_capacity(cap);
    file.read_to_string(&mut text)?;
    Ok(text)
}

fn should_skip_dir_name(name: &std::ffi::OsStr) -> bool {
    name.to_str()
        .is_some_and(|n| n.starts_with('.') || matches!(n, "build" | "target"))
}

fn is_zed_file_name(name: &std::ffi::OsStr) -> bool {
    name.to_str().is_some_and(|n| n.ends_with(".zed"))
}

#[cfg(test)]
mod tests {
    use zed_syntax::AstMismatch;

    use super::*;

    #[test]
    fn map_canonical_format_error_handles_reparse_and_mismatch() {
        let err = map_canonical_format_error(
            "a.zed",
            "",
            CanonicalFormatError::AstMismatch {
                formatted: String::new(),
                mismatch: AstMismatch {
                    kind: "expr",
                    detail: "diff".into(),
                },
            },
        );
        assert!(err.to_string().contains("a.zed"));
    }
}

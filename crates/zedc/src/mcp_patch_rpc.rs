//! Verified closed-repair `patch_apply` RPC handler for `zedc mcp` backed by
//! [`CompileDag`] and [`DiagnosticFixPlan`] (`R9-01a/agent-api`, `design/06-01 §1.5`).

#![forbid(unsafe_code)]

use std::fs;
use std::io;
use std::path::{Component, Path, PathBuf};

use anyhow::{Context, Result, bail};
use serde_json::Value as JsonValue;
use zed_diag::{DiagnosticFixPlan, RepairOption, RepairSafety, TextEdit};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, JsonWriter, SyntaxMode, atomic_write_file,
    compile_source_with_mode, hash_source_hex, parse_max_safety,
};
use zed_span::{BytePos, FileId, Span};
use zed_stage::{CompileDag, CompileNodeId, CompileNodeKind, EdgeKind};
use zed_syntax::format_source_canonical_with_mode;

/// Single byte-span text replacement edit supplied to `patch_apply`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PatchEditSpec {
    /// Inclusive UTF-8 start byte offset.
    pub start: usize,
    /// Exclusive UTF-8 end byte offset.
    pub end: usize,
    /// Replacement UTF-8 text.
    pub replacement: String,
}

/// Structured request parameters for the `zedc mcp` `patch_apply` RPC.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PatchApplyRequest {
    /// Optional path to a `.zed` file on disk (written atomically when `!dry_run`).
    pub file: Option<PathBuf>,
    /// Optional inline `.zed` source buffer (used when `file` is omitted or for in-memory RPCs).
    pub source: Option<String>,
    /// Optional BLAKE3 hex digest guard (fail-closed on source drift when provided).
    pub expect_hash: Option<String>,
    /// Zero-based index into eligible closed compiler repairs when `edits` is empty.
    pub repair_index: Option<usize>,
    /// Maximum [`RepairSafety`] tier admitted for closed compiler repairs.
    pub max_safety: RepairSafety,
    /// Explicit byte-span edits (mutually exclusive with automatic compiler repair selection).
    pub edits: Vec<PatchEditSpec>,
    /// Preview patched source and post-patch diagnostics without modifying disk.
    pub dry_run: bool,
    /// Permit committing even when post-patch checking still has errors.
    pub force: bool,
    /// Surface syntax mode (`Legacy` or `DotAssign`).
    pub syntax_mode: SyntaxMode,
}

/// Structured verified result emitted by [`McpPatchSession::apply_verified_patch`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PatchApplyOutcome {
    /// Whether the patch was applied and accepted by verification.
    pub applied: bool,
    /// Whether the patched file was atomically written to disk.
    pub written: bool,
    /// Whether `--dry-run` suppressed disk writes.
    pub dry_run: bool,
    /// Pre-patch BLAKE3 hex digest of the source buffer.
    pub old_hash: String,
    /// Post-patch BLAKE3 hex digest of the verified source buffer.
    pub new_hash: String,
    /// Total fact nodes recorded in the live [`CompileDag`].
    pub dag_nodes: usize,
    /// Total dependency edges recorded in the live [`CompileDag`].
    pub dag_edges: usize,
    /// Number of text edits applied.
    pub edits_applied: usize,
    /// Safety tier of the applied repair.
    pub repair_safety: RepairSafety,
    /// Error diagnostic count prior to patching.
    pub before_errors: usize,
    /// Error diagnostic count after patching.
    pub after_errors: usize,
    /// Warning diagnostic count after patching.
    pub after_warnings: usize,
    /// Updated structured RFC-8259 JSON diagnostics array from `zed-diag`.
    pub diagnostics_json: String,
    /// Verified post-patch `.zed` source text.
    pub source: String,
}

/// Stateful `zedc mcp` session holding a live [`CompileDag`] across `patch_apply` RPCs.
#[derive(Clone, Debug, Default)]
pub struct McpPatchSession {
    dag: CompileDag,
    last_revision_root: Option<CompileNodeId>,
    edge_count: usize,
    revisions_applied: u64,
    workspace_root: Option<PathBuf>,
}

impl McpPatchSession {
    /// Creates an empty MCP patch session with a fresh [`CompileDag`].
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Creates an MCP patch session confined strictly under canonical directory `root`.
    pub fn with_root(root: &Path) -> Result<Self> {
        let canon = fs::canonicalize(root)
            .with_context(|| format!("failed to canonicalize MCP `--root` `{}`", root.display()))?;
        if !canon.is_dir() {
            bail!("MCP `--root` `{}` is not a directory", canon.display());
        }
        Ok(Self {
            workspace_root: Some(canon),
            ..Self::default()
        })
    }

    /// Borrows the canonical workspace root directory when path confinement is active.
    #[inline]
    #[must_use]
    pub fn workspace_root(&self) -> Option<&Path> {
        self.workspace_root.as_deref()
    }

    /// Borrows the live [`CompileDag`] tracking verified patch revisions.
    #[inline]
    #[must_use]
    pub const fn dag(&self) -> &CompileDag {
        &self.dag
    }

    /// Returns the number of verified patch revisions committed in this session.
    #[inline]
    #[must_use]
    pub const fn revisions_applied(&self) -> u64 {
        self.revisions_applied
    }

    /// Verifies and applies a closed compiler repair or explicit span edit set
    /// over the live [`CompileDag`], failing closed on hash drift, unsafe repair
    /// tier, malformed spans, or post-patch errors.
    pub fn apply_verified_patch(&mut self, req: &PatchApplyRequest) -> Result<PatchApplyOutcome> {
        let resolved_file = match (&req.file, self.workspace_root.as_deref()) {
            (Some(p), Some(root)) => Some(resolve_confined_mcp_path(root, p)?),
            (Some(p), None) => Some(p.clone()),
            (None, _) => None,
        };
        let (label, source) = load_patch_source(req, resolved_file.as_deref())?;
        let old_hash = hash_source_hex(&source);
        if let Some(exp) = &req.expect_hash {
            let norm = exp.trim().to_ascii_lowercase();
            if norm != old_hash {
                bail!("stale buffer hash for `{label}`: expected {norm}, actual {old_hash}");
            }
        }

        let before_unit =
            compile_source_with_mode(&label, &source, CompileConfig::default(), req.syntax_mode)?;
        let before_errors = before_unit.diagnostics.error_count();
        let (repair, safety) = select_verified_repair(&before_unit, req)?;
        let edits_applied = repair.edits.len();
        let raw_patched = repair
            .apply(&source, before_unit.file_id)
            .map_err(|e| anyhow::anyhow!("failed to apply verified edit(s): {e}"))?;
        let patched = format_source_canonical_with_mode(FileId(0), &raw_patched, req.syntax_mode)
            .map_or(raw_patched, |out| out.formatted);

        let after_unit =
            compile_source_with_mode(&label, &patched, CompileConfig::default(), req.syntax_mode)?;
        let after_errors = after_unit.diagnostics.error_count();
        let after_warnings = after_unit.diagnostics.warning_count();
        if !req.force && after_errors > 0 && (before_errors == 0 || after_errors >= before_errors) {
            bail!(
                "patch_apply rejected fail-closed ({after_errors} post-patch error(s)):\n{}",
                after_unit.render_diagnostics(DiagFormat::Plain)
            );
        }

        self.record_revision_in_dag(&label, &patched, &after_unit);
        let mut written = false;
        if !req.dry_run
            && let Some(path) = resolved_file.as_deref()
        {
            atomic_write_file(path, patched.as_bytes())?;
            written = true;
        }
        self.revisions_applied = self.revisions_applied.saturating_add(1);

        Ok(PatchApplyOutcome {
            applied: true,
            written,
            dry_run: req.dry_run,
            old_hash,
            new_hash: hash_source_hex(&patched),
            dag_nodes: self.dag.len(),
            dag_edges: self.edge_count,
            edits_applied,
            repair_safety: safety,
            before_errors,
            after_errors,
            after_warnings,
            diagnostics_json: after_unit.render_diagnostics(DiagFormat::Json),
            source: patched,
        })
    }

    fn record_revision_in_dag(&mut self, label: &str, source: &str, unit: &CompiledUnit) {
        let rev_seq = u32::try_from(self.revisions_applied.saturating_add(1)).unwrap_or(u32::MAX);
        let rev_node = self.dag.add_node(
            CompileNodeKind::Effects(rev_seq),
            format!("{label}#rev{rev_seq}"),
            Span::synthetic(),
        );
        if let Some(prev) = self.last_revision_root {
            self.dag.add_edge(prev, rev_node, EdgeKind::HardDep);
            self.edge_count = self.edge_count.saturating_add(1);
        }
        let parsed = &unit.staged.parsed;
        for &decl in &parsed.top_decls {
            if let Some(span) = parsed.arena.decl_span(decl)
                && span.start.as_usize() < source.len()
            {
                let def = unit.staged.resolved.decl_def(decl);
                let dnode = self.dag.add_node(
                    CompileNodeKind::CheckDecl { decl, def },
                    "checked decl",
                    span,
                );
                self.dag.add_edge(rev_node, dnode, EdgeKind::HardDep);
                self.edge_count = self.edge_count.saturating_add(1);
            }
        }
        let _ = self.dag.analyze();
        self.last_revision_root = Some(rev_node);
    }
}

/// Renders a [`PatchApplyOutcome`] as strict deterministic RFC-8259 JSON.
#[must_use]
pub fn render_patch_apply_json(out: &PatchApplyOutcome) -> String {
    let mut w = JsonWriter::with_capacity(512 + out.diagnostics_json.len() + out.source.len());
    w.begin_obj();
    w.field_str("schema", "zedc.mcp.patch_apply.v1");
    w.field_bool("applied", out.applied);
    w.field_bool("written", out.written);
    w.field_bool("dry_run", out.dry_run);
    w.field_str("old_hash", &out.old_hash);
    w.field_str("new_hash", &out.new_hash);
    w.field_usize("dag_nodes", out.dag_nodes);
    w.field_usize("dag_edges", out.dag_edges);
    w.field_usize("edits_applied", out.edits_applied);
    w.field_str("repair_safety", out.repair_safety.as_str());
    w.field_usize("before_errors", out.before_errors);
    w.field_usize("after_errors", out.after_errors);
    w.field_usize("after_warnings", out.after_warnings);
    w.field_raw("diagnostics", &out.diagnostics_json);
    w.field_str("source", &out.source);
    w.end_obj();
    w.finish()
}

/// Parses a JSON-RPC `tools/call` payload targeting `patch_apply`, executes it
/// against `session`, and returns its RFC-8259 JSON payload.
pub fn handle_mcp_patch_apply(req_json: &str, session: &mut McpPatchSession) -> Result<String> {
    let parsed: JsonValue =
        serde_json::from_str(req_json).context("invalid JSON-RPC payload for patch_apply")?;
    let args = extract_args_object(&parsed);
    let file = args
        .get("file")
        .and_then(JsonValue::as_str)
        .map(PathBuf::from);
    let source = args
        .get("source")
        .and_then(JsonValue::as_str)
        .map(str::to_owned);
    let expect_hash = args
        .get("expect_hash")
        .and_then(JsonValue::as_str)
        .map(str::to_owned);
    let repair_index = args
        .get("repair_index")
        .and_then(JsonValue::as_u64)
        .and_then(|n| usize::try_from(n).ok());
    let max_safety = match args.get("max_safety").and_then(JsonValue::as_str) {
        Some(raw) => parse_max_safety(raw)?,
        None => RepairSafety::BehaviorPreserving,
    };
    let dry_run = args
        .get("dry_run")
        .and_then(JsonValue::as_bool)
        .unwrap_or(false);
    let force = args
        .get("force")
        .and_then(JsonValue::as_bool)
        .unwrap_or(false);
    let syntax_mode = if args
        .get("legacy")
        .and_then(JsonValue::as_bool)
        .unwrap_or(false)
        || args.get("dot_assign").and_then(JsonValue::as_bool) == Some(false)
    {
        SyntaxMode::Legacy
    } else {
        SyntaxMode::DotAssign
    };
    let edits = parse_edits_array(args.get("edits"))?;
    let req = PatchApplyRequest {
        file,
        source,
        expect_hash,
        repair_index,
        max_safety,
        edits,
        dry_run,
        force,
        syntax_mode,
    };
    let outcome = session.apply_verified_patch(&req)?;
    Ok(render_patch_apply_json(&outcome))
}

fn extract_args_object(root: &JsonValue) -> &JsonValue {
    if let Some(params) = root.get("params") {
        if let Some(arguments) = params.get("arguments") {
            return arguments;
        }
        return params;
    }
    root
}

fn parse_edits_array(val: Option<&JsonValue>) -> Result<Vec<PatchEditSpec>> {
    let Some(raw_arr) = val else {
        return Ok(Vec::new());
    };
    let arr = raw_arr
        .as_array()
        .context("`edits` field must be a JSON array")?;
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        let start = item
            .get("start")
            .and_then(JsonValue::as_u64)
            .and_then(|n| usize::try_from(n).ok())
            .context("edit entry missing non-negative integer `start`")?;
        let end = item
            .get("end")
            .and_then(JsonValue::as_u64)
            .and_then(|n| usize::try_from(n).ok())
            .context("edit entry missing non-negative integer `end`")?;
        let replacement = item
            .get("replacement")
            .and_then(JsonValue::as_str)
            .context("edit entry missing string `replacement`")?
            .to_owned();
        out.push(PatchEditSpec {
            start,
            end,
            replacement,
        });
    }
    Ok(out)
}

pub(crate) fn resolve_confined_mcp_path(canon_root: &Path, raw: &Path) -> Result<PathBuf> {
    if raw.as_os_str().is_empty() {
        bail!("MCP target path must not be empty");
    }
    let mut acc = if raw.is_absolute() {
        PathBuf::new()
    } else {
        canon_root.to_path_buf()
    };
    let mut uncreated = false;
    for comp in raw.components() {
        match comp {
            Component::Prefix(p) => acc.push(p.as_os_str()),
            Component::RootDir => acc.push(comp.as_os_str()),
            Component::CurDir => {}
            Component::ParentDir => {
                if uncreated {
                    bail!(
                        "MCP path `{}` traverses `..` beneath a non-existent directory",
                        raw.display()
                    );
                }
                acc = fs::canonicalize(&acc)
                    .with_context(|| format!("failed to canonicalize `{}`", raw.display()))?;
                if !acc.pop() {
                    bail!(
                        "MCP path `{}` escapes workspace root `{}`",
                        raw.display(),
                        canon_root.display()
                    );
                }
            }
            Component::Normal(seg) => {
                acc.push(seg);
                if !uncreated {
                    match fs::symlink_metadata(&acc) {
                        Ok(_) => {
                            acc = fs::canonicalize(&acc).with_context(|| {
                                format!("failed to canonicalize MCP path `{}`", raw.display())
                            })?;
                        }
                        Err(e) if e.kind() == io::ErrorKind::NotFound => uncreated = true,
                        Err(e) => {
                            return Err(e)
                                .with_context(|| format!("failed to stat `{}`", raw.display()));
                        }
                    }
                }
            }
        }
    }
    if !uncreated {
        acc = fs::canonicalize(&acc)
            .with_context(|| format!("failed to canonicalize MCP path `{}`", raw.display()))?;
    }
    if !acc.starts_with(canon_root) || acc == canon_root {
        bail!(
            "MCP path `{}` escapes workspace root `{}`",
            raw.display(),
            canon_root.display()
        );
    }
    Ok(acc)
}

fn load_patch_source(
    req: &PatchApplyRequest,
    resolved_file: Option<&Path>,
) -> Result<(String, String)> {
    if let Some(src) = &req.source {
        let label = req
            .file
            .as_ref()
            .map_or_else(|| "<mcp-patch>".to_owned(), |p| p.display().to_string());
        return Ok((label, src.clone()));
    }
    let path = resolved_file.context("patch_apply requires either `file` or `source`")?;
    const MAX_MCP_PATCH_FILE_BYTES: u64 = 8 * 1024 * 1024;
    let src = crate::lsp_framing::read_bounded_utf8_file(path, MAX_MCP_PATCH_FILE_BYTES)
        .with_context(|| format!("failed to read `{}`", path.display()))?;
    let label = req
        .file
        .as_ref()
        .map_or_else(|| path.display().to_string(), |p| p.display().to_string());
    Ok((label, src))
}

fn select_verified_repair(
    unit: &CompiledUnit,
    req: &PatchApplyRequest,
) -> Result<(RepairOption, RepairSafety)> {
    if !req.edits.is_empty() {
        let mut text_edits = Vec::with_capacity(req.edits.len());
        for e in &req.edits {
            if e.start > e.end {
                bail!(
                    "invalid MCP edit range: start ({}) > end ({})",
                    e.start,
                    e.end
                );
            }
            let s = u32::try_from(e.start).context("MCP edit start exceeds u32::MAX")?;
            let end = u32::try_from(e.end).context("MCP edit end exceeds u32::MAX")?;
            text_edits.push(TextEdit {
                span: Span::new(unit.file_id, BytePos(s), BytePos(end)),
                replacement: e.replacement.clone(),
            });
        }
        return Ok((
            RepairOption::multi("mcp patch_apply edit", text_edits).with_safety(req.max_safety),
            req.max_safety,
        ));
    }
    let plan = DiagnosticFixPlan::from_diagnostics(unit.diagnostics.as_slice(), req.max_safety);
    let idx = req.repair_index.unwrap_or(0);
    let entry = plan.entries.get(idx).with_context(|| {
        format!(
            "no eligible closed repair at index {idx} under max_safety={} (eligible={}, skipped={})",
            req.max_safety.as_str(),
            plan.entries.len(),
            plan.skipped_repairs
        )
    })?;
    Ok((entry.repair.clone(), entry.repair.safety))
}

#[cfg(test)]
#[path = "mcp_patch_rpc_cov_tests.rs"]
mod cov_tests;

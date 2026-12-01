//! Token-budgeted scoped source views (`zedc view`) over sole canonical `.zed`
//! source files with deterministic `O(n log n)` `#handle` annotations.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use zed_intern::Interner;
use zed_span::SourceMap;
use zed_syntax::parse_module;

use crate::DriverError;
use crate::agent_handles::{DeclEntry, extract_decl_entries, resolve_handle};
use crate::agent_json::{JsonWriter, hash_source_hex};

/// Default radius (lines above and below) for `zedc view --around`.
pub const DEFAULT_AROUND_RADIUS: usize = 10;

/// Scoped selection mode for [`view_source`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ViewMode {
    /// Whole file with line numbers (and optional `#handle` annotations).
    Full,
    /// Declaration signatures, line ranges, and doc summaries without bodies.
    Outline,
    /// Exact source slice for one declaration matched by name (`foo`, `T.m`) or `#handle`.
    Decl(String),
    /// Window centered on a 1-based line number or matching source text (± `radius` lines).
    Around {
        /// Numeric 1-based line number or literal search text.
        target: String,
        /// Number of context lines above and below the anchor line.
        radius: usize,
    },
}

/// Options controlling [`view_source`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ViewOptions {
    /// Selection mode (`Full`, `Outline`, `Decl`, or `Around`).
    pub mode: ViewMode,
    /// Annotate declarations with shortest-unique-prefix BLAKE3 `#handle` tags.
    pub handles: bool,
}

impl Default for ViewOptions {
    fn default() -> Self {
        Self {
            mode: ViewMode::Full,
            handles: false,
        }
    }
}

/// One source line returned by a scoped view.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ViewLine {
    /// 1-based line number in the canonical `.zed` file.
    pub line: usize,
    /// Raw line text without trailing newline.
    pub text: String,
    /// Optional `#handle` of the declaration starting on this line.
    pub handle: Option<String>,
}

/// Structured result of `zedc view`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ViewOutput {
    /// Logical file path/name.
    pub file: String,
    /// Exact BLAKE3 hex digest of the viewed `.zed` file (`--expect-hash`).
    pub unit_hash: String,
    /// Total lines in the file.
    pub total_lines: usize,
    /// Active view mode tag (`full`, `outline`, `decl`, `around`).
    pub mode: &'static str,
    /// Whether `#handle` tags were requested.
    pub show_handles: bool,
    /// Declaration entries relevant to this view (all for `outline`/`full`, matched for `decl`).
    pub decls: Vec<DeclEntry>,
    /// Selected source lines (empty for `outline` mode).
    pub lines: Vec<ViewLine>,
}

/// Produces a scoped, deterministic view over canonical `.zed` `source`.
pub fn view_source(
    file_name: &str,
    source: &str,
    opts: &ViewOptions,
) -> Result<ViewOutput, DriverError> {
    let mut sources = SourceMap::new();
    let file_id = sources
        .add_file_raw(file_name, source)
        .map_err(crate::io_err)?;
    let mut interner = Interner::new();
    let parsed = parse_module(file_id, source, &mut interner);
    let Some(sf) = sources.get(file_id) else {
        return Err(DriverError::Runtime("missing source file entry".to_owned()));
    };
    let all_decls = extract_decl_entries(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        sf,
        source.len(),
    );
    let raw_lines: Vec<&str> = source.lines().collect();
    let total_lines = raw_lines.len();
    let unit_hash = hash_source_hex(source);
    let handle_by_line = build_handle_line_map(&all_decls, opts.handles);
    let (mode, decls, lines) =
        select_view_slice(all_decls, &raw_lines, &handle_by_line, &opts.mode)?;
    Ok(ViewOutput {
        file: file_name.to_owned(),
        unit_hash,
        total_lines,
        mode,
        show_handles: opts.handles,
        decls,
        lines,
    })
}

fn select_view_slice(
    all_decls: Vec<DeclEntry>,
    raw_lines: &[&str],
    handle_by_line: &BTreeMap<usize, String>,
    mode: &ViewMode,
) -> Result<(&'static str, Vec<DeclEntry>, Vec<ViewLine>), DriverError> {
    let total_lines = raw_lines.len();
    match mode {
        ViewMode::Outline => Ok(("outline", all_decls, Vec::new())),
        ViewMode::Full => {
            let lines = slice_lines(raw_lines, 1, total_lines, handle_by_line);
            Ok(("full", all_decls, lines))
        }
        ViewMode::Decl(selector) => {
            let matched = select_decl(&all_decls, selector)?.clone();
            let lines = slice_lines(
                raw_lines,
                matched.line_start,
                matched.line_end,
                handle_by_line,
            );
            Ok(("decl", vec![matched], lines))
        }
        ViewMode::Around { target, radius } => {
            let center = resolve_around_line(raw_lines, target)?;
            let lo = center.saturating_sub(*radius).max(1);
            let hi = center.saturating_add(*radius).min(total_lines.max(1));
            let lines = slice_lines(raw_lines, lo, hi, handle_by_line);
            let overlapping = all_decls
                .into_iter()
                .filter(|d| d.line_end >= lo && d.line_start <= hi)
                .collect();
            Ok(("around", overlapping, lines))
        }
    }
}

/// Renders a [`ViewOutput`] in concise plain text or deterministic RFC 8259 JSON.
#[must_use]
pub fn render_view(view: &ViewOutput, json: bool) -> String {
    if !json {
        return render_view_plain(view);
    }
    let mut w = JsonWriter::with_capacity(512 + view.lines.len() * 64);
    w.begin_obj();
    w.field_str("schema", "zedc.view.v1");
    w.field_str("file", &view.file);
    w.field_str("unit_hash", &view.unit_hash);
    w.field_str("mode", view.mode);
    w.field_usize("total_lines", view.total_lines);
    w.field_bool("handles", view.show_handles);
    w.begin_field_arr("decls");
    for d in &view.decls {
        write_decl_json(&mut w, d);
    }
    w.end_arr();
    w.begin_field_arr("lines");
    for line in &view.lines {
        w.begin_obj();
        w.field_usize("line", line.line);
        w.field_str("text", &line.text);
        w.field_opt_str("handle", line.handle.as_deref());
        w.end_obj();
    }
    w.end_arr();
    w.end_obj();
    w.finish()
}

fn render_view_plain(view: &ViewOutput) -> String {
    let mut out = String::new();
    let short_hash = &view.unit_hash[..view.unit_hash.len().min(12)];
    let _ = writeln!(
        out,
        "{} (mode={}, hash={short_hash}, lines={})",
        view.file, view.mode, view.total_lines
    );
    if view.mode == "outline" {
        for d in &view.decls {
            let handle_tag = if view.show_handles {
                format!("{} ", d.short_handle)
            } else {
                String::new()
            };
            let _ = writeln!(
                out,
                "  {handle_tag}L{}-L{} [{}] {}",
                d.line_start, d.line_end, d.kind, d.signature
            );
            if let Some(doc) = &d.doc_first_line {
                let _ = writeln!(out, "    /// {doc}");
            }
        }
        return out.trim_end_matches('\n').to_owned();
    }

    for line in &view.lines {
        match &line.handle {
            Some(h) => {
                let _ = writeln!(out, "{:>4} | {}  // {h}", line.line, line.text);
            }
            None => {
                let _ = writeln!(out, "{:>4} | {}", line.line, line.text);
            }
        }
    }
    out.trim_end_matches('\n').to_owned()
}

fn write_decl_json(w: &mut JsonWriter, d: &DeclEntry) {
    w.begin_obj();
    w.field_str("handle", &d.short_handle);
    w.field_str("hash", &d.full_hash);
    w.field_str("interface_fingerprint", &d.interface_fingerprint);
    w.field_str("kind", d.kind);
    w.field_str("name", &d.name);
    w.field_bool("local", d.local);
    w.field_usize("line_start", d.line_start);
    w.field_usize("line_end", d.line_end);
    w.field_str("signature", &d.signature);
    w.field_opt_str("doc", d.doc_first_line.as_deref());
    w.end_obj();
}

fn build_handle_line_map(decls: &[DeclEntry], enabled: bool) -> BTreeMap<usize, String> {
    let mut map = BTreeMap::new();
    if !enabled {
        return map;
    }
    for d in decls {
        map.entry(d.line_start)
            .or_insert_with(|| d.short_handle.clone());
    }
    map
}

fn slice_lines(
    raw_lines: &[&str],
    lo: usize,
    hi: usize,
    handles: &BTreeMap<usize, String>,
) -> Vec<ViewLine> {
    if raw_lines.is_empty() || lo > hi {
        return Vec::new();
    }
    let start = lo.max(1);
    let end = hi.min(raw_lines.len());
    let mut out = Vec::with_capacity(end.saturating_sub(start) + 1);
    for line_no in start..=end {
        let text = raw_lines[line_no - 1].to_owned();
        let handle = handles.get(&line_no).cloned();
        out.push(ViewLine {
            line: line_no,
            text,
            handle,
        });
    }
    out
}

fn select_decl<'a>(decls: &'a [DeclEntry], selector: &str) -> Result<&'a DeclEntry, DriverError> {
    let trimmed = selector.trim();
    if trimmed.starts_with('#') {
        return resolve_handle(decls, trimmed);
    }
    let matches: Vec<&DeclEntry> = decls.iter().filter(|d| d.name == trimmed).collect();
    match matches.as_slice() {
        [only] => Ok(only),
        [] => Err(DriverError::Runtime(format!(
            "declaration `{trimmed}` not found"
        ))),
        many => {
            let handles: Vec<&str> = many.iter().map(|d| d.short_handle.as_str()).collect();
            Err(DriverError::Runtime(format!(
                "declaration `{trimmed}` has {} overloads; disambiguate with handle: {}",
                many.len(),
                handles.join(", ")
            )))
        }
    }
}

fn resolve_around_line(raw_lines: &[&str], target: &str) -> Result<usize, DriverError> {
    let trimmed = target.trim();
    if let Ok(line) = trimmed.parse::<usize>() {
        if line == 0 || line > raw_lines.len().max(1) {
            return Err(DriverError::Runtime(format!(
                "line {line} is out of range 1..={}",
                raw_lines.len().max(1)
            )));
        }
        return Ok(line);
    }
    for (idx, line) in raw_lines.iter().enumerate() {
        if line.contains(trimmed) {
            return Ok(idx + 1);
        }
    }
    Err(DriverError::Runtime(format!(
        "text `{trimmed}` not found in file"
    )))
}

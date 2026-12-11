//! Typed `?` hole query engine and deterministic JSON / plain-text renderers
//! (`zedc query --holes [--json] [--dot-assign]`, `R9-04c`, `design/04-01 §1.1`).

#![forbid(unsafe_code)]

use std::fmt::Write as _;
use std::fs;
use std::path::Path;

use zed_check::TypedHoleRecord;
use zed_syntax::SyntaxMode;

use crate::agent_json::{JsonWriter, hash_source_hex};
use crate::middle_end::MiddleEndLevel;
use crate::pipeline::{CompileConfig, compile_source_with_mode};
use crate::{DriverError, io_err};

/// One subtype-compatible in-scope candidate returned by [`query_typed_holes`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HoleQueryCandidate {
    /// Surface identifier or zero-arg call name (`x` or `helper()`).
    pub name: String,
    /// Canonical printed surface type.
    pub ty: String,
    /// Exact surface replacement expression.
    pub replacement: String,
}

/// One verified machine-applicable repair returned by [`query_typed_holes`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HoleQueryRepair {
    /// Human-readable repair summary.
    pub description: String,
    /// Replacement surface text for the `?` span.
    pub replacement: String,
    /// Closed `RepairSafety` classification slug.
    pub safety: String,
    /// Inclusive byte start offset of the replaced span.
    pub span_start: u32,
    /// Exclusive byte end offset of the replaced span.
    pub span_end: u32,
}

/// Complete structured query record for one typed `?` hole in a source file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HoleQueryEntry {
    /// Source file path / logical name.
    pub file: String,
    /// 1-based UTF-8 line number.
    pub line: u32,
    /// 1-based UTF-8 scalar column number.
    pub col: u32,
    /// Inclusive byte start offset of `?`.
    pub span_start: u32,
    /// Exclusive byte end offset of `?`.
    pub span_end: u32,
    /// Canonical hole kind (`"expr"` or `"type"`).
    pub kind: &'static str,
    /// Enclosing function, method, or binding declaration name.
    pub enclosing: String,
    /// Canonical printed expected (or inferred, for type holes) surface type.
    pub expected_type: String,
    /// Deterministic sorted subtype-compatible in-scope candidates.
    pub candidates: Vec<HoleQueryCandidate>,
    /// Verified surface repairs replacing `?`.
    pub repairs: Vec<HoleQueryRepair>,
}

/// Top-level output of [`query_typed_holes`] and [`query_typed_holes_file`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypedHolesOutput {
    /// Source file path / logical name.
    pub file: String,
    /// Canonical 64-hex BLAKE3 digest of the raw source text.
    pub unit_hash: String,
    /// Deterministic source-ordered typed `?` hole entries.
    pub holes: Vec<HoleQueryEntry>,
}

/// Queries all typed `?` holes in `source` under `mode` (`Legacy` or `DotAssign`),
/// returning deterministic source-ordered [`TypedHolesOutput`].
pub fn query_typed_holes(
    file_name: &str,
    source: &str,
    mode: SyntaxMode,
) -> Result<TypedHolesOutput, DriverError> {
    let unit = compile_source_with_mode(
        file_name,
        source,
        CompileConfig::at(MiddleEndLevel::Off),
        mode,
    )?;
    let Some(sf) = unit.sources.get(unit.file_id) else {
        return Err(DriverError::Runtime("missing source file entry".to_owned()));
    };
    let user_len = source.len();
    let mut holes: Vec<HoleQueryEntry> = unit
        .staged
        .typed
        .typed_holes
        .iter()
        .filter(|h| !h.span.is_synthetic() && (h.span.start.0 as usize) <= user_len)
        .map(|h| convert_hole_record(file_name, sf, h))
        .collect();
    holes.sort_by(|a, b| {
        (a.span_start, a.span_end, a.kind).cmp(&(b.span_start, b.span_end, b.kind))
    });
    holes.dedup_by(|a, b| {
        a.span_start == b.span_start && a.span_end == b.span_end && a.kind == b.kind
    });
    Ok(TypedHolesOutput {
        file: file_name.to_owned(),
        unit_hash: hash_source_hex(source),
        holes,
    })
}

/// Reads `path` from disk and runs [`query_typed_holes`] under `mode`.
pub fn query_typed_holes_file(
    path: &Path,
    mode: SyntaxMode,
) -> Result<TypedHolesOutput, DriverError> {
    let source = fs::read_to_string(path).map_err(io_err)?;
    query_typed_holes(&path.display().to_string(), &source, mode)
}

fn convert_hole_record(
    file_name: &str,
    sf: &zed_span::SourceFile,
    rec: &TypedHoleRecord,
) -> HoleQueryEntry {
    let lc = sf.line_col(rec.span.start);
    let candidates = rec
        .in_scope_candidates
        .iter()
        .map(|c| HoleQueryCandidate {
            name: c.name.clone(),
            ty: c.ty.clone(),
            replacement: c.replacement.clone(),
        })
        .collect();
    let repairs = rec
        .repairs
        .iter()
        .filter_map(|r| {
            let edit = r.edits.first()?;
            Some(HoleQueryRepair {
                description: r.description.clone(),
                replacement: edit.replacement.clone(),
                safety: r.safety.as_str().to_owned(),
                span_start: edit.span.start.0,
                span_end: edit.span.end.0,
            })
        })
        .collect();
    HoleQueryEntry {
        file: file_name.to_owned(),
        line: lc.line,
        col: lc.col,
        span_start: rec.span.start.0,
        span_end: rec.span.end.0,
        kind: rec.kind.as_str(),
        enclosing: rec.enclosing_fn.clone(),
        expected_type: rec.expected_type.clone(),
        candidates,
        repairs,
    }
}

/// Renders [`TypedHolesOutput`] as deterministic RFC 8259 JSON or concise plain text.
#[must_use]
pub fn render_typed_holes(out: &TypedHolesOutput, json: bool) -> String {
    if json {
        render_typed_holes_json(out)
    } else {
        render_typed_holes_plain(out)
    }
}

/// Renders [`TypedHolesOutput`] as deterministic RFC 8259 JSON:
/// `{"file":...,"unit_hash":...,"holes":[{"file","line","col","kind","enclosing","expected_type","candidates":[...],"repairs":[...]}]}`.
#[must_use]
pub fn render_typed_holes_json(out: &TypedHolesOutput) -> String {
    let mut w = JsonWriter::with_capacity(128 + out.holes.len() * 192);
    w.begin_obj();
    w.field_str("file", &out.file);
    w.field_str("unit_hash", &out.unit_hash);
    w.key("holes");
    w.begin_arr();
    for h in &out.holes {
        write_hole_json(&mut w, h);
    }
    w.end_arr();
    w.end_obj();
    w.finish()
}

fn write_hole_json(w: &mut JsonWriter, h: &HoleQueryEntry) {
    w.begin_obj();
    w.field_str("file", &h.file);
    w.field_u64("line", u64::from(h.line));
    w.field_u64("col", u64::from(h.col));
    w.field_u64("span_start", u64::from(h.span_start));
    w.field_u64("span_end", u64::from(h.span_end));
    w.field_str("kind", h.kind);
    w.field_str("enclosing", &h.enclosing);
    w.field_str("expected_type", &h.expected_type);
    w.key("candidates");
    w.begin_arr();
    for c in &h.candidates {
        w.begin_obj();
        w.field_str("name", &c.name);
        w.field_str("ty", &c.ty);
        w.field_str("replacement", &c.replacement);
        w.end_obj();
    }
    w.end_arr();
    w.key("repairs");
    w.begin_arr();
    for r in &h.repairs {
        w.begin_obj();
        w.field_str("description", &r.description);
        w.field_str("replacement", &r.replacement);
        w.field_str("safety", &r.safety);
        w.field_u64("span_start", u64::from(r.span_start));
        w.field_u64("span_end", u64::from(r.span_end));
        w.end_obj();
    }
    w.end_arr();
    w.end_obj();
}

/// Renders [`TypedHolesOutput`] as concise human-readable plain text.
#[must_use]
pub fn render_typed_holes_plain(out: &TypedHolesOutput) -> String {
    let mut s = String::with_capacity(64 + out.holes.len() * 96);
    if out.holes.is_empty() {
        let _ = writeln!(s, "holes: 0 ({})", out.file);
        return s;
    }
    let _ = writeln!(s, "holes: {} ({})", out.holes.len(), out.file);
    for h in &out.holes {
        let enc = if h.enclosing.is_empty() {
            "<top>"
        } else {
            h.enclosing.as_str()
        };
        let _ = writeln!(
            s,
            "  {}:{}:{} [{}] in `{}`: expected `{}`",
            h.file, h.line, h.col, h.kind, enc, h.expected_type
        );
        if !h.candidates.is_empty() {
            let names: Vec<String> = h
                .candidates
                .iter()
                .map(|c| format!("{}: {}", c.name, c.ty))
                .collect();
            let _ = writeln!(s, "    candidates: {}", names.join(", "));
        }
        if !h.repairs.is_empty() {
            let reps: Vec<&str> = h.repairs.iter().map(|r| r.replacement.as_str()).collect();
            let _ = writeln!(s, "    repairs: {}", reps.join(" | "));
        }
    }
    s
}

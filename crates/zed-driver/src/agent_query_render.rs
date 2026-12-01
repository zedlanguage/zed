//! Data model and deterministic plain-text / RFC 8259 JSON rendering for
//! [`crate::agent_query`].

use std::fmt::Write as _;

use crate::agent_handles::DeclEntry;
use crate::agent_json::JsonWriter;

/// Exact structural query selector for `zedc query`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum QueryMode {
    /// All definitions and resolved references to symbol `name`.
    Refs(String),
    /// All incoming callers and outgoing callees for function/method `name`.
    Calls(String),
    /// All port push/read sites referencing `port` (e.g. `stdout`, `stderr`, `clock`).
    UsesPort(String),
    /// Declaration metadata and source slice matching structural handle `#a3f1`.
    Handle(String),
}

/// Single structural match returned by [`crate::query_source`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QueryHit {
    /// Classification (`def`, `expr_ref`, `type_ref`, `pat_ref`, `incoming_call`,
    /// `outgoing_call`, `port_push`, `port_ref`, `handle`).
    pub kind: &'static str,
    /// Matched symbol or callee name.
    pub name: String,
    /// Enclosing top-level declaration name (if inside one).
    pub enclosing_decl: Option<String>,
    /// 1-based start line.
    pub line: usize,
    /// 1-based start column.
    pub col: usize,
    /// Byte offset start in the canonical `.zed` file.
    pub span_start: u32,
    /// Byte offset end in the canonical `.zed` file.
    pub span_end: u32,
    /// Trimmed source line snippet at this site.
    pub snippet: String,
}

/// Complete structured response for `zedc query`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QueryOutput {
    /// Logical file path/name.
    pub file: String,
    /// Exact BLAKE3 hex digest of the queried `.zed` source.
    pub unit_hash: String,
    /// Active query mode tag (`refs`, `calls`, `uses-port`, `handle`).
    pub mode: &'static str,
    /// User query argument string.
    pub target: String,
    /// Matched declaration when `--handle` was used.
    pub matched_decl: Option<DeclEntry>,
    /// Canonically sorted hit list.
    pub hits: Vec<QueryHit>,
}

/// Renders a [`QueryOutput`] in concise plain text or deterministic JSON.
#[must_use]
pub fn render_query(q: &QueryOutput, json: bool) -> String {
    if !json {
        let mut out = String::new();
        let _ = writeln!(
            out,
            "{} (query={} `{}`, {} hit(s))",
            q.file,
            q.mode,
            q.target,
            q.hits.len()
        );
        for h in &q.hits {
            let scope = h.enclosing_decl.as_deref().unwrap_or("<top>");
            let _ = writeln!(
                out,
                "  L{}:{} [{}] ({scope}) {}  | {}",
                h.line, h.col, h.kind, h.name, h.snippet
            );
        }
        return out.trim_end_matches('\n').to_owned();
    }
    render_query_json(q)
}

fn render_query_json(q: &QueryOutput) -> String {
    let mut w = JsonWriter::with_capacity(256 + q.hits.len() * 128);
    w.begin_obj();
    w.field_str("schema", "zedc.query.v1");
    w.field_str("file", &q.file);
    w.field_str("unit_hash", &q.unit_hash);
    w.field_str("mode", q.mode);
    w.field_str("target", &q.target);
    w.field_usize("count", q.hits.len());
    if let Some(d) = &q.matched_decl {
        w.begin_field_obj("decl");
        w.field_str("handle", &d.short_handle);
        w.field_str("hash", &d.full_hash);
        w.field_str("kind", d.kind);
        w.field_str("name", &d.name);
        w.field_usize("line_start", d.line_start);
        w.field_usize("line_end", d.line_end);
        w.field_str("signature", &d.signature);
        w.end_obj();
    } else {
        w.field_raw("decl", "null");
    }
    w.begin_field_arr("hits");
    for h in &q.hits {
        w.begin_obj();
        w.field_str("kind", h.kind);
        w.field_str("name", &h.name);
        w.field_opt_str("enclosing_decl", h.enclosing_decl.as_deref());
        w.field_usize("line", h.line);
        w.field_usize("col", h.col);
        w.field_u64("span_start", u64::from(h.span_start));
        w.field_u64("span_end", u64::from(h.span_end));
        w.field_str("snippet", &h.snippet);
        w.end_obj();
    }
    w.end_arr();
    w.end_obj();
    w.finish()
}

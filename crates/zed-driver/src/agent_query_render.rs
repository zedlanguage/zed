//! Data model and deterministic plain-text / RFC 8259 JSON rendering for
//! [`crate::agent_query`].

use std::fmt::Write as _;

use zed_check::TypedUnit;
use zed_intern::Interner;
use zed_resolve::{DefKind, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Decl, DeclId, Expr, ExprId, Pat, PatId, PushTarget, Type, TypeId};
use zed_types::TypeNode;

use crate::agent_handles::{DeclEntry, unwrap_annotated};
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
    /// Type-directed search (`F <: Q`) with optional purity and no-writes filters.
    TypeSig {
        /// Surface type signature query `Q` (e.g. `int -> int`).
        sig: String,
        /// Require `!reads_external && !writes_external`.
        pure_only: bool,
        /// Require `!writes_external`.
        no_writes: bool,
    },
    /// Lookup declarations matching an α-invariant ZIR/AST BLAKE3 hex prefix.
    ByHash(String),
    /// Detect α-invariant structurally equivalent duplicate declarations in `O(N log N)`.
    Duplicates,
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

pub(crate) fn sort_hits(hits: &mut [QueryHit]) {
    hits.sort_by(|a, b| {
        (a.span_start, a.span_end, a.kind, a.name.as_str()).cmp(&(
            b.span_start,
            b.span_end,
            b.kind,
            b.name.as_str(),
        ))
    });
}

pub(crate) fn enclosing_decl_name(decls: &[DeclEntry], span: Span) -> Option<String> {
    let idx = decls.partition_point(|d| d.span.end.0 <= span.start.0);
    decls
        .get(idx)
        .filter(|d| d.span.start.0 <= span.start.0 && span.end.0 <= d.span.end.0)
        .map(|d| d.name.clone())
}

pub(crate) fn expr_name<'a>(arena: &AstArena, eid: ExprId, interner: &'a Interner) -> &'a str {
    match arena.expr(eid) {
        Some(Expr::Name(sym)) => interner.resolve_or_empty(*sym),
        Some(Expr::Field { field, .. } | Expr::SafeField { field, .. }) => {
            interner.resolve_or_empty(*field)
        }
        _ => "<expr>",
    }
}

pub(crate) fn type_name<'a>(arena: &AstArena, tid: TypeId, interner: &'a Interner) -> &'a str {
    match arena.ty(tid) {
        Some(Type::Name(path) | Type::Apply { path, .. }) => path
            .last()
            .map_or("<type>", |&s| interner.resolve_or_empty(s)),
        _ => "<type>",
    }
}

pub(crate) fn pat_name<'a>(arena: &AstArena, pid: PatId, interner: &'a Interner) -> &'a str {
    match arena.pat(pid) {
        Some(Pat::Name(sym)) => interner.resolve_or_empty(*sym),
        Some(Pat::Ctor { path, .. }) => path
            .last()
            .map_or("<pat>", |&s| interner.resolve_or_empty(s)),
        _ => "<pat>",
    }
}

pub(crate) fn push_target_matches(target: &PushTarget, interner: &Interner, port: &str) -> bool {
    target
        .port
        .is_some_and(|p| interner.resolve_or_empty(p) == port)
        || target
            .path
            .iter()
            .any(|&seg| interner.resolve_or_empty(seg) == port)
}

/// Semantic check that `eid` accesses port `port` (through `::facet` or a
/// port/ambient/unit receiver) rather than a pure record/struct field or UFCS call.
pub(crate) fn expr_matches_port_sem(
    arena: &AstArena,
    enclosing_decl: DeclId,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
    eid: ExprId,
    port: &str,
) -> bool {
    match arena.expr(eid) {
        Some(Expr::ReadFacet { facet, .. }) => interner.resolve_or_empty(*facet) == port,
        Some(Expr::Field { receiver, field } | Expr::SafeField { receiver, field }) => {
            if interner.resolve_or_empty(*field) != port || typed.selected_call(eid).is_some() {
                return false;
            }
            if let Some(ty) = typed.expr_type(*receiver)
                && !matches!(
                    typed.arena.get(ty),
                    Some(TypeNode::Any | TypeNode::Never) | None
                )
            {
                return false;
            }
            match resolved.expr_resolution(*receiver) {
                Some(Resolution::UnitQual(_)) => true,
                Some(Resolution::Single(def_id)) => {
                    let Some(info) = resolved.def(*def_id) else {
                        return false;
                    };
                    matches!(info.kind, DefKind::Prelude { .. })
                        || (info.kind == DefKind::Param
                            && !decl_param_is_any(arena, enclosing_decl, info.span, interner))
                }
                Some(Resolution::Error) | None => matches!(
                    arena.expr(*receiver),
                    Some(Expr::Name(sym)) if matches!(
                        interner.resolve_or_empty(*sym),
                        "io" | "sys" | "os" | "std" | "stdio" | "fs" | "net" | "env" | "port"
                    )
                ),
                _ => false,
            }
        }
        _ => false,
    }
}

fn decl_param_is_any(
    arena: &AstArena,
    decl_id: DeclId,
    param_span: Span,
    interner: &Interner,
) -> bool {
    let inner = unwrap_annotated(arena, decl_id);
    let params = match arena.decl(inner) {
        Some(Decl::Function { params, .. } | Decl::Method { params, .. }) => params.as_slice(),
        _ => return false,
    };
    params.iter().any(|p| {
        p.span == param_span
            && p.ty.is_some_and(|tid| {
                matches!(
                    arena.ty(tid),
                    Some(Type::Name(path)) if path.len() == 1
                        && matches!(
                            interner.resolve_or_empty(path[0]),
                            "any" | "Any" | "never" | "Never"
                        )
                )
            })
    })
}

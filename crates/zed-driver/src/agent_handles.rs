//! Canonical top-level declaration indexing, `O(n log n)` shortest-unique-prefix
//! BLAKE3 structural handles (`#a3f1`), and per-declaration interface fingerprints.

use std::fmt::Write as _;

use zed_hash::{Domain, Hasher};
use zed_intern::Interner;
use zed_span::{SourceFile, Span};
use zed_syntax::ast::{
    AstArena, BindTarget, Decl, DeclId, ImportKind, Param, StructField, TypeParamDecl,
};
use zed_syntax::format::{format_expr, format_module, format_type};

use crate::DriverError;
use crate::agent_json::hash_framed_str;

/// Minimum lowercase hex prefix length displayed for structural handles (`#a3f1`).
pub const MIN_HANDLE_HEX_LEN: usize = 4;

/// Structural summary and content-addressed identity for one top-level declaration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeclEntry {
    /// Arena handle inside the parsed [`AstArena`].
    pub decl_id: DeclId,
    /// Stable declaration kind tag (`function`, `method`, `struct`, `type`, `bind`, etc.).
    pub kind: &'static str,
    /// Surface item name (`foo`, `Point.norm`, or `<expr>` for unnamed statements).
    pub name: String,
    /// `true` when marked `local` (private to the unit).
    pub local: bool,
    /// Full source span of the declaration (including any attached annotations).
    pub span: Span,
    /// 1-based starting line in the canonical `.zed` file.
    pub line_start: usize,
    /// 1-based ending line in the canonical `.zed` file.
    pub line_end: usize,
    /// Concise single-line signature without function body.
    pub signature: String,
    /// First line of an immediately preceding `///` doc comment, if any.
    pub doc_first_line: Option<String>,
    /// Full 64-character lowercase BLAKE3 digest of this declaration's canonical AST text.
    pub full_hash: String,
    /// Shortest unique `#<hex>` handle computed across the unit in `O(n log n)` time.
    pub short_handle: String,
    /// Per-declaration BLAKE3 interface fingerprint (signature + visibility + kind).
    pub interface_fingerprint: String,
}

/// Extracts all top-level user declarations within `user_byte_len` and assigns
/// deterministic `O(n log n)` shortest-unique-prefix BLAKE3 handles.
#[must_use]
pub fn extract_decl_entries(
    arena: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
    file: &SourceFile,
    user_byte_len: usize,
) -> Vec<DeclEntry> {
    let raw_lines: Vec<&str> = file.text().lines().collect();
    let mut entries = Vec::with_capacity(top_decls.len());
    for (ordinal, &decl_id) in top_decls.iter().enumerate() {
        let span = arena.decl_span(decl_id).unwrap_or_else(Span::synthetic);
        if !span.is_synthetic() && (span.start.0 as usize) >= user_byte_len {
            continue;
        }
        let inner = unwrap_annotated(arena, decl_id);
        let (kind, name, local, signature) = describe_decl(arena, inner, interner);
        let (line_start, line_end) = span_line_range(file, span);
        let doc_first_line = preceding_doc_line(&raw_lines, line_start);
        let canonical = format_module(arena, interner, &[decl_id]);
        let full_hash = hash_decl_payload(kind, &name, ordinal, &canonical);
        let iface_detail = format_decl_interface_detail(arena, inner, interner);
        let iface_payload = format!("{kind}:{local}:{name}:{signature}{iface_detail}");
        let interface_fingerprint = hash_framed_str(Domain::Ast, "iface", &iface_payload).to_hex();
        entries.push(DeclEntry {
            decl_id,
            kind,
            name,
            local,
            span,
            line_start,
            line_end,
            signature,
            doc_first_line,
            full_hash,
            short_handle: String::new(),
            interface_fingerprint,
        });
    }
    assign_shortest_unique_handles(&mut entries);
    entries
}

/// Computes the shortest unique `#<hex>` prefix (`>= 4` hex digits) for every entry
/// in `O(n log n)` time by sorting indices by `full_hash` and inspecting adjacent LCPs.
pub fn assign_shortest_unique_handles(entries: &mut [DeclEntry]) {
    if entries.is_empty() {
        return;
    }
    let mut order: Vec<usize> = (0..entries.len()).collect();
    order.sort_by(|&a, &b| entries[a].full_hash.cmp(&entries[b].full_hash));

    for pos in 0..order.len() {
        let cur = order[pos];
        let prev_lcp = if pos > 0 {
            hex_lcp(&entries[order[pos - 1]].full_hash, &entries[cur].full_hash)
        } else {
            0
        };
        let next_lcp = if pos + 1 < order.len() {
            hex_lcp(&entries[cur].full_hash, &entries[order[pos + 1]].full_hash)
        } else {
            0
        };
        let need = prev_lcp
            .max(next_lcp)
            .saturating_add(1)
            .max(MIN_HANDLE_HEX_LEN)
            .min(entries[cur].full_hash.len());
        let mut handle = String::with_capacity(need + 1);
        handle.push('#');
        handle.push_str(&entries[cur].full_hash[..need]);
        entries[cur].short_handle = handle;
    }
}

/// Computes a deterministic combined BLAKE3 interface fingerprint over all exported
/// (non-`local`) declarations in canonical `(kind, name, interface_fingerprint)` order.
#[must_use]
pub fn module_interface_fingerprint(entries: &[DeclEntry]) -> String {
    let mut exported: Vec<(&str, &str, &str)> = entries
        .iter()
        .filter(|e| !e.local && e.kind != "import" && e.kind != "expr")
        .map(|e| (e.kind, e.name.as_str(), e.interface_fingerprint.as_str()))
        .collect();
    exported.sort_unstable();
    let mut hasher = Hasher::new(Domain::Module);
    hasher.write_str("module_interface_v1");
    hasher.write_u64(exported.len() as u64);
    for (kind, name, fp) in exported {
        hasher.write_str(kind);
        hasher.write_str(name);
        hasher.write_str(fp);
    }
    hasher.finish().to_hex()
}

/// Resolves a short or full handle (`#a3f1` or `a3f1`) against `entries`, rejecting
/// unknown or ambiguous prefixes cleanly.
pub fn resolve_handle<'a>(
    entries: &'a [DeclEntry],
    raw: &str,
) -> Result<&'a DeclEntry, DriverError> {
    let prefix = raw.trim().trim_start_matches('#').to_ascii_lowercase();
    if prefix.is_empty() || !prefix.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(DriverError::Runtime(format!(
            "invalid handle `{raw}`: expected hexadecimal prefix such as `#a3f1`"
        )));
    }
    let matches: Vec<&DeclEntry> = entries
        .iter()
        .filter(|e| e.full_hash.starts_with(&prefix))
        .collect();
    match matches.as_slice() {
        [only] => Ok(only),
        [] => Err(DriverError::Runtime(format!(
            "no declaration matches handle `#{prefix}`"
        ))),
        many => {
            let candidates: Vec<&str> = many.iter().map(|e| e.short_handle.as_str()).collect();
            Err(DriverError::Runtime(format!(
                "ambiguous handle `#{prefix}` matches {} declarations: {}",
                many.len(),
                candidates.join(", ")
            )))
        }
    }
}

/// Unwraps outer [`Decl::Annotated`] wrappers to reach the inner declaration id.
#[must_use]
pub fn unwrap_annotated(arena: &AstArena, mut id: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = arena.decl(id) {
        id = *decl;
    }
    id
}

fn hash_decl_payload(kind: &str, name: &str, ordinal: usize, canonical: &str) -> String {
    let mut hasher = Hasher::new(Domain::Ast);
    hasher.write_str("decl_handle_v1");
    hasher.write_str(kind);
    hasher.write_str(name);
    hasher.write_u64(ordinal as u64);
    hasher.write_str(canonical);
    hasher.finish().to_hex()
}

fn hex_lcp(a: &str, b: &str) -> usize {
    a.bytes().zip(b.bytes()).take_while(|(x, y)| x == y).count()
}

fn span_line_range(file: &SourceFile, span: Span) -> (usize, usize) {
    if span.is_synthetic() {
        return (1, 1);
    }
    let start_lc = file.line_col(span.start);
    let end_pos = if span.end.0 > span.start.0 {
        zed_span::BytePos(span.end.0 - 1)
    } else {
        span.end
    };
    let end_lc = file.line_col(end_pos);
    (start_lc.line as usize, end_lc.line as usize)
}

fn preceding_doc_line(lines: &[&str], line_start: usize) -> Option<String> {
    if line_start <= 1 {
        return None;
    }
    let mut idx = line_start.saturating_sub(2);
    let mut first_doc: Option<&str> = None;
    while let Some(raw) = lines.get(idx) {
        let trimmed = raw.trim();
        if let Some(doc) = trimmed.strip_prefix("///") {
            first_doc = Some(doc.trim());
        } else {
            break;
        }
        if idx == 0 {
            break;
        }
        idx -= 1;
    }
    first_doc.filter(|s| !s.is_empty()).map(str::to_owned)
}

fn describe_decl(
    arena: &AstArena,
    decl_id: DeclId,
    interner: &Interner,
) -> (&'static str, String, bool, String) {
    let Some(decl) = arena.decl(decl_id) else {
        return ("error", "<error>".to_owned(), false, "<error>".to_owned());
    };
    match decl {
        Decl::Function {
            local,
            name,
            params,
            ret_ty,
            ..
        } => {
            let n = interner.resolve_or_empty(*name).to_owned();
            let sig = format_fn_sig(*local, None, &n, params, *ret_ty, arena, interner);
            ("function", n, *local, sig)
        }
        Decl::Method {
            local,
            receiver,
            name,
            params,
            ret_ty,
            ..
        } => {
            let r = interner.resolve_or_empty(*receiver);
            let m = interner.resolve_or_empty(*name);
            let full = format!("{r}.{m}");
            let sig = format_fn_sig(*local, Some(r), m, params, *ret_ty, arena, interner);
            ("method", full, *local, sig)
        }
        Decl::Struct {
            local,
            name,
            type_params,
            ..
        } => {
            let n = interner.resolve_or_empty(*name).to_owned();
            let tp = format_type_params(type_params, interner);
            let vis = if *local { "local " } else { "" };
            ("struct", n.clone(), *local, format!("{vis}struct {n}{tp}"))
        }
        Decl::TypeAlias {
            local,
            name,
            type_params,
            ty,
        } => {
            let n = interner.resolve_or_empty(*name).to_owned();
            let tp = format_type_params(type_params, interner);
            let vis = if *local { "local " } else { "" };
            let rhs = format_type(arena, interner, *ty);
            (
                "type",
                n.clone(),
                *local,
                format!("{vis}type {n}{tp} = {rhs}"),
            )
        }
        other => describe_misc_decl(other, arena, interner),
    }
}

fn describe_misc_decl(
    decl: &Decl,
    arena: &AstArena,
    interner: &Interner,
) -> (&'static str, String, bool, String) {
    match decl {
        Decl::Bind {
            local, targets, ty, ..
        } => {
            let names: Vec<&str> = targets
                .iter()
                .map(|t| match t {
                    BindTarget::Name(sym) => interner.resolve_or_empty(*sym),
                    BindTarget::Wild => "_",
                })
                .collect();
            let joined = names.join(", ");
            let vis = if *local { "local " } else { "" };
            let sig = match ty {
                Some(tid) => format!("{vis}{joined}: {}", format_type(arena, interner, *tid)),
                None => format!("{vis}{joined}"),
            };
            ("bind", joined, *local, sig)
        }
        Decl::Signature { local, name, ty } => {
            let n = interner.resolve_or_empty(*name).to_owned();
            let vis = if *local { "local " } else { "" };
            let t = format_type(arena, interner, *ty);
            ("signature", n.clone(), *local, format!("{vis}{n}: {t}"))
        }
        Decl::Import { path, kind, .. } => describe_import(path, kind, interner),
        Decl::Push { .. } => ("push", "<push>".to_owned(), true, "push".to_owned()),
        Decl::UnitAnnot(a) => {
            let n = interner.resolve_or_empty(a.name).to_owned();
            ("annot", format!("@{n}"), true, format!("@{n}"))
        }
        Decl::Expr(_) => ("expr", "<expr>".to_owned(), true, "<expr>".to_owned()),
        _ => ("error", "<error>".to_owned(), true, "<error>".to_owned()),
    }
}

fn describe_import(
    path: &[zed_intern::SymId],
    kind: &ImportKind,
    interner: &Interner,
) -> (&'static str, String, bool, String) {
    let joined = path
        .iter()
        .map(|&s| interner.resolve_or_empty(s))
        .collect::<Vec<_>>()
        .join(".");
    let sig = match kind {
        ImportKind::Unit { alias: Some(a) } => {
            format!("import {joined} as {}", interner.resolve_or_empty(*a))
        }
        ImportKind::Unit { alias: None } => format!("import {joined}"),
        ImportKind::Selective { names } => {
            let list = names
                .iter()
                .map(|&s| interner.resolve_or_empty(s))
                .collect::<Vec<_>>()
                .join(", ");
            format!("import {joined}.{{{list}}}")
        }
    };
    ("import", joined, true, sig)
}

fn format_type_params(params: &[TypeParamDecl], interner: &Interner) -> String {
    if params.is_empty() {
        return String::new();
    }
    let mut out = String::from("(");
    for (idx, p) in params.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        if p.positional {
            out.push_str("positional ");
        }
        out.push_str(interner.resolve_or_empty(p.name));
    }
    out.push(')');
    out
}

fn format_fn_sig(
    local: bool,
    receiver: Option<&str>,
    name: &str,
    params: &[Param],
    ret_ty: Option<zed_syntax::ast::TypeId>,
    arena: &AstArena,
    interner: &Interner,
) -> String {
    let mut out = String::new();
    if local {
        out.push_str("local ");
    }
    if let Some(recv) = receiver {
        let _ = write!(out, "{recv}.");
    }
    out.push_str(name);
    out.push('(');
    for (idx, p) in params.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        if p.positional {
            out.push_str("positional ");
        }
        out.push_str(interner.resolve_or_empty(p.name));
        if let Some(tid) = p.ty {
            let _ = write!(out, ": {}", format_type(arena, interner, tid));
        }
    }
    out.push(')');
    if let Some(ret) = ret_ty {
        let _ = write!(out, " -> {}", format_type(arena, interner, ret));
    }
    out
}

fn format_decl_interface_detail(arena: &AstArena, decl_id: DeclId, interner: &Interner) -> String {
    match arena.decl(decl_id) {
        Some(Decl::Struct { fields, .. }) => format_struct_fields_iface(arena, fields, interner),
        Some(Decl::Function { params, .. } | Decl::Method { params, .. }) => params
            .iter()
            .enumerate()
            .filter_map(|(i, p)| {
                p.default
                    .map(|e| format!("|d{i}={}", format_expr(arena, interner, e)))
            })
            .collect(),
        _ => String::new(),
    }
}

fn format_struct_fields_iface(
    arena: &AstArena,
    fields: &[StructField],
    interner: &Interner,
) -> String {
    let mut out = String::from("{");
    for (idx, field) in fields.iter().enumerate() {
        if idx > 0 {
            out.push(';');
        }
        match field {
            StructField::Typed {
                local,
                name,
                ty,
                default,
                ..
            } => {
                if *local {
                    out.push_str("local ");
                }
                let _ = write!(
                    out,
                    "{}:{}",
                    interner.resolve_or_empty(*name),
                    format_type(arena, interner, *ty)
                );
                if let Some(def_e) = default {
                    let _ = write!(out, "={}", format_expr(arena, interner, *def_e));
                }
            }
            StructField::Import { path, args, .. } => {
                out.push_str("import ");
                let joined: Vec<&str> =
                    path.iter().map(|&s| interner.resolve_or_empty(s)).collect();
                out.push_str(&joined.join("."));
                if !args.is_empty() {
                    let parts: Vec<String> = args
                        .iter()
                        .map(|a| {
                            let ty = format_type(arena, interner, a.ty);
                            match a.name {
                                Some(l) => format!("{}:{ty}", interner.resolve_or_empty(l)),
                                None => ty,
                            }
                        })
                        .collect();
                    let _ = write!(out, "({})", parts.join(","));
                }
            }
        }
    }
    out.push('}');
    out
}

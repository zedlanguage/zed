//! Per-module and per-function **Trust-Boundary Summary Box** extraction and
//! HTML/Markdown rendering for `zedc doc` (`O(n log n)` deterministic).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::fmt::Write as _;

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{Annot, AstArena, Decl, DeclId, Expr, ExprId, Stmt};

use super::extract::{DocItem, DocItemKind, DocModule};
use super::latex_tables::push_xml_escaped;
use crate::agent_ast_walk::{WalkItem, push_expr_children, push_stmt_children};
use crate::gardel::compat_diff::port_name_from_field;

/// Concise trust-boundary summary computed for a module or declaration.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DocTrustBoundary {
    /// Required host port capabilities (`Stdio`, `Fs`, `Net`, `Clock`, `Random`, `Proc`, ...).
    pub required_ports: Vec<String>,
    /// `@foreign("lib", "sym")` boundaries declared on or called by this scope.
    pub foreign_boundaries: Vec<String>,
    /// `true` when `@cryptosafe` constant-time discipline is active.
    pub cryptosafe: bool,
    /// Unhandled failure atoms escaping in return type(s) (`#divByZero`, `#lost`, ...).
    pub unhandled_failure_atoms: Vec<String>,
}

impl DocTrustBoundary {
    /// Returns `true` when the scope is pure with zero ports, zero FFI, and zero escaping atoms.
    #[must_use]
    pub fn is_pure_closed(&self) -> bool {
        self.required_ports.is_empty()
            && self.foreign_boundaries.is_empty()
            && self.unhandled_failure_atoms.is_empty()
    }
}

/// Indexes all module-level `@foreign("lib", "sym")` declarations once in `O(D)`.
pub(super) fn index_module_foreigns(
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
) -> FastHashMap<SymId, String> {
    let mut map = FastHashMap::default();
    for &raw_id in top_decls {
        let (annots, inner) = collect_annots(ast, raw_id);
        let Some(target) = foreign_target_label(ast, &annots, interner) else {
            continue;
        };
        match ast.decl(inner) {
            Some(Decl::Signature { name, .. } | Decl::Function { name, .. }) => {
                map.insert(*name, target);
            }
            Some(Decl::Struct { name, .. }) => {
                map.insert(*name, format!("struct:{target}"));
            }
            _ => {}
        }
    }
    map
}

/// Computes the deterministic [`DocTrustBoundary`] for one declaration.
pub(super) fn extract_item_trust_boundary(
    ast: &AstArena,
    raw_id: DeclId,
    inner_id: DeclId,
    failure_atoms: &[String],
    foreign_index: &FastHashMap<SymId, String>,
    interner: &Interner,
) -> DocTrustBoundary {
    let (annots, _) = collect_annots(ast, raw_id);
    let mut ports = BTreeSet::new();
    let mut foreigns = BTreeSet::new();
    let mut cryptosafe = false;
    for a in &annots {
        match interner.resolve(a.name).unwrap_or("") {
            "cryptosafe" => cryptosafe = true,
            "foreign" => {
                if let Some(lbl) = foreign_target_label(ast, std::slice::from_ref(a), interner) {
                    foreigns.insert(lbl);
                } else {
                    foreigns.insert("foreign".to_owned());
                }
            }
            "requires" | "ports" | "cap" => {
                for arg in &a.args {
                    if let Some(eid) = arg.value {
                        match ast.expr(eid) {
                            Some(Expr::Name(s) | Expr::Atom(s)) => {
                                ports.insert(interner.resolve_or_empty(*s).to_owned());
                            }
                            Some(Expr::String(s)) => {
                                ports.insert(
                                    interner.resolve_or_empty(*s).trim_matches('"').to_owned(),
                                );
                            }
                            _ => {}
                        }
                    }
                }
            }
            _ => {}
        }
    }
    match ast.decl(inner_id) {
        Some(Decl::Function { params, body, .. } | Decl::Method { params, body, .. }) => {
            for p in params {
                if p.ty
                    .is_some_and(|t| zed_syntax::format_type(ast, interner, t) == "MainArgs")
                {
                    ports.insert("MainArgs".to_owned());
                }
            }
            scan_expr_trust(
                ast,
                *body,
                foreign_index,
                interner,
                &mut ports,
                &mut foreigns,
            );
        }
        Some(Decl::Struct { name, .. }) => {
            if foreigns.is_empty()
                && let Some(lbl) = foreign_index.get(name)
            {
                foreigns.insert(lbl.clone());
            }
        }
        _ => {}
    }
    let atoms: BTreeSet<String> = failure_atoms.iter().cloned().collect();
    DocTrustBoundary {
        required_ports: ports.into_iter().collect(),
        foreign_boundaries: foreigns.into_iter().collect(),
        cryptosafe,
        unhandled_failure_atoms: atoms.into_iter().collect(),
    }
}

/// Aggregates a module-level [`DocTrustBoundary`] across all declarations and `@foreign` entries.
pub(super) fn aggregate_module_trust_boundary(
    items: &[DocItem],
    foreign_index: &FastHashMap<SymId, String>,
) -> DocTrustBoundary {
    let mut ports = BTreeSet::new();
    let mut foreigns = BTreeSet::new();
    let mut atoms = BTreeSet::new();
    let mut cryptosafe = false;
    for target in foreign_index.values() {
        foreigns.insert(target.clone());
    }
    for it in items {
        ports.extend(it.trust_boundary.required_ports.iter().cloned());
        foreigns.extend(it.trust_boundary.foreign_boundaries.iter().cloned());
        atoms.extend(it.trust_boundary.unhandled_failure_atoms.iter().cloned());
        cryptosafe |= it.trust_boundary.cryptosafe;
    }
    DocTrustBoundary {
        required_ports: ports.into_iter().collect(),
        foreign_boundaries: foreigns.into_iter().collect(),
        cryptosafe,
        unhandled_failure_atoms: atoms.into_iter().collect(),
    }
}

fn collect_annots(ast: &AstArena, mut id: DeclId) -> (Vec<Annot>, DeclId) {
    let mut annots = Vec::new();
    while let Some(Decl::Annotated { annots: a, decl }) = ast.decl(id) {
        annots.extend(a.iter().cloned());
        id = *decl;
    }
    (annots, id)
}

fn foreign_target_label(ast: &AstArena, annots: &[Annot], interner: &Interner) -> Option<String> {
    let a = annots
        .iter()
        .find(|a| interner.resolve(a.name) == Some("foreign"))?;
    let s0 = a
        .args
        .first()
        .and_then(|x| x.value)
        .and_then(|e| match ast.expr(e) {
            Some(Expr::String(sym)) => Some(interner.resolve(*sym)?.trim_matches('"').to_owned()),
            _ => None,
        });
    let s1 = a
        .args
        .get(1)
        .and_then(|x| x.value)
        .and_then(|e| match ast.expr(e) {
            Some(Expr::String(sym)) => Some(interner.resolve(*sym)?.trim_matches('"').to_owned()),
            _ => None,
        });
    match (s0, s1) {
        (Some(lib), Some(sym)) => Some(format!("{lib}::{sym}")),
        (Some(lib), None) => Some(lib),
        _ => None,
    }
}

fn scan_expr_trust(
    ast: &AstArena,
    root: ExprId,
    foreign_index: &FastHashMap<SymId, String>,
    interner: &Interner,
    ports: &mut BTreeSet<String>,
    foreigns: &mut BTreeSet<String>,
) {
    let mut stack = vec![WalkItem::Expr(root)];
    while let Some(item) = stack.pop() {
        match item {
            WalkItem::Expr(eid) => {
                match ast.expr(eid) {
                    Some(Expr::Name(sym)) => {
                        if let Some(lbl) = foreign_index.get(sym) {
                            foreigns.insert(lbl.clone());
                        }
                        if let Some(p) = port_name_from_field(interner.resolve_or_empty(*sym)) {
                            ports.insert(p.to_owned());
                        }
                    }
                    Some(Expr::Field { field, .. }) => {
                        if let Some(p) = port_name_from_field(interner.resolve_or_empty(*field)) {
                            ports.insert(p.to_owned());
                        }
                    }
                    _ => {}
                }
                push_expr_children(ast, eid, &mut stack);
            }
            WalkItem::Stmt(sid) => {
                if let Some(Stmt::Push { target, .. }) = ast.stmt(sid) {
                    if let Some(psym) = target.port
                        && let Some(p) = port_name_from_field(interner.resolve_or_empty(psym))
                    {
                        ports.insert(p.to_owned());
                    }
                    for &seg in &target.path {
                        if let Some(p) = port_name_from_field(interner.resolve_or_empty(seg)) {
                            ports.insert(p.to_owned());
                        }
                    }
                }
                push_stmt_children(ast, sid, &mut stack);
            }
            WalkItem::Decl(_) => {}
        }
    }
}

fn format_list_or_none(items: &[String], empty: &str) -> String {
    if items.is_empty() {
        empty.to_owned()
    } else {
        items.join(", ")
    }
}

/// Renders a concise HTML `<aside class="trust-boundary-box">` summary box.
pub fn render_trust_boundary_html(out: &mut String, scope_label: &str, tb: &DocTrustBoundary) {
    let ports = format_list_or_none(&tb.required_ports, "none (pure)");
    let foreign = format_list_or_none(&tb.foreign_boundaries, "none");
    let crypto = if tb.cryptosafe {
        "yes (@cryptosafe)"
    } else {
        "no"
    };
    let atoms = format_list_or_none(&tb.unhandled_failure_atoms, "none (total)");
    out.push_str("<aside class=\"trust-boundary-box\">\n<div class=\"trust-boundary-title\">Trust-Boundary Summary (");
    push_xml_escaped(out, scope_label);
    out.push_str(")</div>\n<dl class=\"trust-boundary-grid\">");
    for (k, v) in [
        ("Required Ports", ports.as_str()),
        ("@foreign Boundaries", foreign.as_str()),
        ("@cryptosafe", crypto),
        ("Unhandled Failure Atoms", atoms.as_str()),
    ] {
        let _ = write!(out, "<dt>{k}</dt><dd><code>");
        push_xml_escaped(out, v);
        out.push_str("</code></dd>");
    }
    out.push_str("</dl>\n</aside>\n");
}

/// Renders a concise CommonMark **Trust-Boundary Summary Box** blockquote.
pub fn render_trust_boundary_markdown(out: &mut String, scope_label: &str, tb: &DocTrustBoundary) {
    let ports = format_list_or_none(&tb.required_ports, "none (pure)");
    let foreign = format_list_or_none(&tb.foreign_boundaries, "none");
    let crypto = if tb.cryptosafe {
        "yes (`@cryptosafe`)"
    } else {
        "no"
    };
    let atoms = format_list_or_none(&tb.unhandled_failure_atoms, "none (total)");
    let _ = writeln!(out, "> **Trust-Boundary Summary ({scope_label})**");
    let _ = writeln!(out, "> - **Required Ports:** `{ports}`");
    let _ = writeln!(out, "> - **`@foreign` Boundaries:** `{foreign}`");
    let _ = writeln!(out, "> - **`@cryptosafe`:** {crypto}");
    let _ = writeln!(out, "> - **Unhandled Failure Atoms:** `{atoms}`\n");
}

/// Renders a complete deterministic Markdown document for `module`, including
/// module-level and per-function **Trust-Boundary Summary Boxes**.
#[must_use]
pub fn render_module_markdown(module: &DocModule) -> String {
    let mut out = String::with_capacity(1024 + module.items.len() * 256);
    let _ = writeln!(out, "# Module `{}.{}`\n", module.pkg, module.mod_path);
    if !module.module_doc.summary_text.is_empty() {
        let _ = writeln!(out, "{}\n", module.module_doc.summary_text);
    }
    render_trust_boundary_markdown(&mut out, "module", &module.trust_boundary);
    for item in &module.items {
        let _ = writeln!(out, "## {} `{}`\n", item.kind.as_str(), item.qualified_name);
        let _ = writeln!(out, "```zed\n{}\n```\n", item.signature);
        if !item.doc.summary_text.is_empty() {
            let _ = writeln!(out, "{}\n", item.doc.summary_text);
        }
        if matches!(item.kind, DocItemKind::Function | DocItemKind::Method) {
            render_trust_boundary_markdown(&mut out, &item.qualified_name, &item.trust_boundary);
        }
    }
    out
}

//! Demand-driven hygienic prelude linker for the browser playground.

use std::collections::BTreeSet;

use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_resolve::{
    EMBEDDED_PRELUDE_UNITS, PreludeDeclKind, PreludeInterface, build_embedded_prelude_interface,
    is_embedded_prelude_export, visit_code_ident_tokens,
};
use zed_span::FileId;
use zed_syntax::ast::{BindTarget, Decl};
use zed_syntax::{SyntaxMode, parse_module_with_mode};

const PRELUDE_MANGLE_PREFIX: &str = "__zed_prel_";

/// Prepared playground source with optional demand-driven embedded prelude appended.
pub struct PreparedSource {
    pub effective: String,
    pub trusted_prelude_start: Option<u32>,
}

/// Appends only the transitively referenced embedded prelude declarations after
/// `source` so user byte spans, line numbers, and diagnostics never shift.
pub fn prepare_with_prelude(source: &str) -> PreparedSource {
    let mut seeds = BTreeSet::new();
    visit_code_ident_tokens(source, |ident, _, _| {
        if is_embedded_prelude_export(ident) {
            seeds.insert(ident.to_owned());
        }
    });
    if seeds.is_empty() {
        return PreparedSource {
            effective: source.to_owned(),
            trusted_prelude_start: None,
        };
    }

    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), source, &mut interner, SyntaxMode::DotAssign);
    let (user_vals, user_types) =
        collect_user_top_names(&parsed.arena, &parsed.top_decls, &interner);

    let iface = build_embedded_prelude_interface();
    let mut selected = Vec::new();
    iface.collect_transitive_decls(seeds.iter().map(String::as_str), &mut selected);
    if selected.is_empty() {
        return PreparedSource {
            effective: source.to_owned(),
            trusted_prelude_start: None,
        };
    }

    let mangled = compute_mangled(&iface, &selected, &user_vals, &user_types);
    let unit_sources: Vec<&str> = EMBEDDED_PRELUDE_UNITS.iter().map(|u| u.source).collect();
    let mut appended = String::new();
    let mut emitted: FastHashSet<(u16, u32, u32)> = FastHashSet::default();
    for &idx in &selected {
        let Some(item) = iface.decl(idx) else {
            continue;
        };
        if !emitted.insert((item.unit_idx, item.span_start, item.span_end)) {
            continue;
        }
        let Some(&unit_src) = unit_sources.get(usize::from(item.unit_idx)) else {
            continue;
        };
        let raw = unit_src
            .get(item.span_start as usize..item.span_end as usize)
            .unwrap_or("");
        if raw.is_empty() {
            continue;
        }
        if !appended.is_empty() {
            appended.push('\n');
        }
        push_rewritten_decl(&mut appended, raw, &mangled);
    }

    if appended.is_empty() {
        return PreparedSource {
            effective: source.to_owned(),
            trusted_prelude_start: None,
        };
    }

    let mut effective = String::with_capacity(source.len() + appended.len() + 2);
    effective.push_str(source);
    if !effective.ends_with('\n') {
        effective.push('\n');
    }
    let prelude_start = u32::try_from(effective.len()).unwrap_or(u32::MAX);
    effective.push_str(&appended);
    effective.push('\n');
    PreparedSource {
        effective,
        trusted_prelude_start: Some(prelude_start),
    }
}

fn collect_user_top_names(
    arena: &zed_syntax::ast::AstArena,
    top_decls: &[zed_syntax::ast::DeclId],
    interner: &Interner,
) -> (BTreeSet<String>, BTreeSet<String>) {
    let mut vals = BTreeSet::new();
    let mut types = BTreeSet::new();
    for &raw in top_decls {
        let mut id = raw;
        while let Some(Decl::Annotated { decl, .. }) = arena.decl(id) {
            id = *decl;
        }
        match arena.decl(id) {
            Some(
                Decl::Function { name, .. }
                | Decl::Method { name, .. }
                | Decl::Signature { name, .. },
            ) => {
                vals.insert(interner.resolve_or_empty(*name).to_owned());
            }
            Some(Decl::Bind { targets, .. }) => {
                for t in targets {
                    if let BindTarget::Name(sym) = *t {
                        vals.insert(interner.resolve_or_empty(sym).to_owned());
                    }
                }
            }
            Some(Decl::Struct { name, .. } | Decl::TypeAlias { name, .. }) => {
                types.insert(interner.resolve_or_empty(*name).to_owned());
            }
            _ => {}
        }
    }
    (vals, types)
}

fn compute_mangled<'a>(
    iface: &'a PreludeInterface,
    selected: &[u32],
    user_vals: &BTreeSet<String>,
    user_types: &BTreeSet<String>,
) -> FastHashSet<&'a str> {
    let mut out = FastHashSet::default();
    for &idx in selected {
        let Some(item) = iface.decl(idx) else {
            continue;
        };
        let collide = match item.kind {
            PreludeDeclKind::Value => item.is_local || user_vals.contains(&item.name),
            PreludeDeclKind::TypeAlias => item.is_local || user_types.contains(&item.name),
            PreludeDeclKind::Struct => {
                item.is_local || user_types.contains(&item.name) || user_vals.contains(&item.name)
            }
        };
        if collide {
            out.insert(item.name.as_str());
        }
    }
    out
}

fn push_rewritten_decl(out: &mut String, raw: &str, mangled: &FastHashSet<&str>) {
    let body = raw
        .strip_prefix("local ")
        .or_else(|| raw.strip_prefix("local\t"))
        .unwrap_or(raw);
    if mangled.is_empty() {
        out.push_str(body);
        return;
    }
    let mut last = 0usize;
    visit_code_ident_tokens(body, |ident, start, end| {
        if mangled.contains(ident) {
            out.push_str(&body[last..start]);
            out.push_str(PRELUDE_MANGLE_PREFIX);
            out.push_str(ident);
            last = end;
        }
    });
    out.push_str(&body[last..]);
}

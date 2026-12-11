//! Zero-allocation lexer-faithful prelude fast-path scanner and mode-aware
//! declaration rewriter (`R2-04` `prelude-load`).
//!
//! Delegates token scanning to [`zed_resolve::visit_code_ident_tokens`] so
//! comments, nested block comments, strings, triple-quoted strings, `${...}`
//! interpolation holes, `#atom` tags, and `@annotation` names stay identical
//! across prelude indexing and hygienic source linking.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_resolve::{
    EMBEDDED_PRELUDE_EXPORT_NAMES, PreludeDeclKind, PreludeInterface, visit_code_ident_tokens,
};
use zed_syntax::SyntaxMode;
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId};

use crate::prelude::{ForcedMangled, PRELUDE_MANGLE_PREFIX};

/// Fast-path zero-allocation `O(|source| log |exports|)` scan checking whether
/// `source` contains any identifier that could reference an embedded prelude export.
#[must_use]
pub fn might_reference_embedded_prelude(source: &str) -> bool {
    let mut found = false;
    visit_code_ident_tokens(source, |ident, _, _| {
        if found {
            return;
        }
        let lookup = ident.strip_prefix(PRELUDE_MANGLE_PREFIX).unwrap_or(ident);
        if EMBEDDED_PRELUDE_EXPORT_NAMES.binary_search(&lookup).is_ok() {
            found = true;
        }
    });
    found
}

/// Fast-path zero-allocation `O(|source|)` scan checking whether `source`
/// contains any code-position identifier exported by a precompiled
/// [`PreludeInterface`] (using its `O(1)` lookup table).
#[must_use]
pub fn might_reference_prelude_interface(source: &str, interface: &PreludeInterface) -> bool {
    let mut found = false;
    visit_code_ident_tokens(source, |ident, _, _| {
        if found {
            return;
        }
        let lookup = ident.strip_prefix(PRELUDE_MANGLE_PREFIX).unwrap_or(ident);
        if interface.contains_public_export(lookup) {
            found = true;
        }
    });
    found
}

pub(crate) fn slice_bounds(source: &str, start: u32, end: u32) -> &str {
    source.get(start as usize..end as usize).unwrap_or("")
}

/// Appends one hygienically rewritten prelude declaration directly into `out`
/// in `O(|raw|)` time with zero per-declaration heap allocation:
/// - strips leading top-level `local `;
/// - prefixes every identifier in `mangled_names` with [`PRELUDE_MANGLE_PREFIX`].
fn push_rewritten_prelude_decl(out: &mut String, raw: &str, mangled_names: &FastHashSet<&str>) {
    let trimmed = raw.trim();
    let stripped = trimmed.strip_prefix("local ").unwrap_or(trimmed).trim();
    // `parse_module_with_prelude` parses the appended prelude tail in `DotAssign` mode
    // starting at `trusted_prelude_start`, matching the migrated `zed/prelude/*.zed` sources.
    if mangled_names.is_empty() {
        out.push_str(stripped);
        return;
    }
    let mut cursor = 0usize;
    visit_code_ident_tokens(stripped, |tok, start, end| {
        if mangled_names.contains(tok) {
            out.push_str(&stripped[cursor..start]);
            out.push_str(PRELUDE_MANGLE_PREFIX);
            out.push_str(tok);
            cursor = end;
        }
    });
    out.push_str(&stripped[cursor..]);
}

/// Emits the transitively required declarations from `interface` in canonical
/// order directly into `out` with `O(1)` hash lookups and linear memory growth.
pub(crate) fn emit_transitive_from_interface(
    interface: &PreludeInterface,
    unit_sources: &[&str],
    needed_public: &BTreeSet<String>,
    forced: &ForcedMangled,
    user_top_vals: &BTreeSet<String>,
    user_top_types: &BTreeSet<String>,
    _mode: SyntaxMode,
) -> (String, usize) {
    let mut selected_indices = Vec::new();
    interface.collect_transitive_decls(
        needed_public.iter().map(String::as_str),
        &mut selected_indices,
    );
    let mangled_names = collect_mangled_names(
        interface,
        &selected_indices,
        forced,
        user_top_vals,
        user_top_types,
    );
    render_selected_decls(
        interface,
        unit_sources,
        &selected_indices,
        &mangled_names,
        user_top_types,
    )
}

fn collect_mangled_names<'a>(
    interface: &'a PreludeInterface,
    selected_indices: &[u32],
    forced: &ForcedMangled,
    user_top_vals: &BTreeSet<String>,
    user_top_types: &BTreeSet<String>,
) -> FastHashSet<&'a str> {
    let mut mangled_names =
        FastHashSet::with_capacity_and_hasher(selected_indices.len().min(64), Default::default());
    for &idx in selected_indices {
        let Some(item) = interface.decl(idx) else {
            continue;
        };
        let should_mangle = item.is_local
            || match item.kind {
                PreludeDeclKind::Value => {
                    user_top_vals.contains(&item.name) || forced.vals.contains(&item.name)
                }
                PreludeDeclKind::TypeAlias => {
                    user_top_types.contains(&item.name) || forced.types.contains(&item.name)
                }
                PreludeDeclKind::Struct => {
                    user_top_types.contains(&item.name)
                        || user_top_vals.contains(&item.name)
                        || forced.types.contains(&item.name)
                        || forced.vals.contains(&item.name)
                }
            };
        if should_mangle {
            mangled_names.insert(item.name.as_str());
        }
    }
    mangled_names
}

fn render_selected_decls(
    interface: &PreludeInterface,
    unit_sources: &[&str],
    selected_indices: &[u32],
    mangled_names: &FastHashSet<&str>,
    user_top_types: &BTreeSet<String>,
) -> (String, usize) {
    let mut total_bytes = selected_indices.len().saturating_add(16);
    for &idx in selected_indices {
        if let Some(item) = interface.decl(idx) {
            total_bytes =
                total_bytes.saturating_add(item.span_end.saturating_sub(item.span_start) as usize);
        }
    }
    if !mangled_names.is_empty() {
        total_bytes = total_bytes.saturating_add(selected_indices.len().saturating_mul(24));
    }
    let mut out = String::with_capacity(total_bytes);
    let mut emitted_spans: FastHashSet<(u16, u32, u32)> =
        FastHashSet::with_capacity_and_hasher(selected_indices.len(), Default::default());
    let mut included = 0usize;
    for &idx in selected_indices {
        let Some(item) = interface.decl(idx) else {
            continue;
        };
        if !emitted_spans.insert((item.unit_idx, item.span_start, item.span_end)) {
            continue;
        }
        let Some(&unit_src) = unit_sources.get(usize::from(item.unit_idx)) else {
            continue;
        };
        let raw_slice = slice_bounds(unit_src, item.span_start, item.span_end);
        if !out.is_empty() {
            out.push('\n');
        }
        push_rewritten_prelude_decl(&mut out, raw_slice, mangled_names);
        included += 1;
        // Preserve unshadowed prelude struct type name when only value namespace shadowed it.
        if item.kind == PreludeDeclKind::Struct
            && !item.is_local
            && mangled_names.contains(item.name.as_str())
            && !user_top_types.contains(&item.name)
        {
            let _ = write!(
                out,
                "\ntype {} = {PRELUDE_MANGLE_PREFIX}{};",
                item.name, item.name
            );
        }
    }
    out.push('\n');
    (out, included)
}

pub(crate) fn collect_user_top_names(
    arena: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
) -> (BTreeSet<String>, BTreeSet<String>) {
    let mut vals = BTreeSet::new();
    let mut tys = BTreeSet::new();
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
                for target in targets {
                    if let BindTarget::Name(sym) = *target {
                        vals.insert(interner.resolve_or_empty(sym).to_owned());
                    }
                }
            }
            Some(Decl::Struct { name, .. } | Decl::TypeAlias { name, .. }) => {
                tys.insert(interner.resolve_or_empty(*name).to_owned());
            }
            _ => {}
        }
    }
    (vals, tys)
}

//! Pure, zero-global-state embedded prelude loader, demand-driven transitive
//! dependency extractor, and hygienic source linker (`R2-04` `prelude-load`).
//!
//! Appends only the transitively referenced declarations from the compile-time
//! embedded standard prelude (`zed/prelude/core.zed`, `zed/prelude/math.zed`)
//! AFTER user source text so user byte spans, line numbers, and DWARF5 tables
//! never shift, while hygienically mangling `local` prelude helpers and any
//! internal prelude dependency shadowed by user declarations in its own
//! namespace.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;

use zed_hash::Digest;
use zed_intern::{Interner, SymId};
use zed_resolve::{
    DefKind, EMBEDDED_PRELUDE_EXPORT_NAMES, EMBEDDED_PRELUDE_STRUCT_NAMES, LoadedPrelude,
    Resolution, ResolvedUnit, compute_embedded_prelude_hash, load_embedded_prelude, resolve_unit,
};
use zed_span::{FileId, Span};
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId, Expr, ExprId, Pat, PatId, Type, TypeId};
use zed_syntax::{SyntaxMode, parse_module_with_mode};

pub use crate::prelude_scan::might_reference_embedded_prelude;
use crate::prelude_scan::{rewrite_prelude_decl, slice_span, visit_ident_tokens};

/// Hygienic identifier prefix reserved for mangled internal or shadowed prelude items.
pub const PRELUDE_MANGLE_PREFIX: &str = "__zed_prel_";

/// Result of preparing a Zed source string with the embedded standard prelude.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PreparedPreludeSource<'a> {
    /// Effective source passed to downstream compilation (borrowed unchanged on fast path).
    pub source: Cow<'a, str>,
    /// `true` when at least one embedded prelude declaration was linked.
    pub prelude_used: bool,
    /// Number of embedded prelude declarations appended.
    pub included_decls: usize,
    /// Byte offset where compiler-linked embedded prelude declarations begin (`None` if unused).
    pub trusted_prelude_start: Option<u32>,
}

/// Returns the deterministic framed BLAKE3 content hash (`Domain::Module`) of
/// the compile-time embedded standard Zed prelude.
#[must_use]
pub fn embedded_prelude_hash() -> Digest {
    compute_embedded_prelude_hash()
}

/// Returns the sorted canonical public export names exposed by the embedded
/// standard Zed prelude (`zed/prelude/core.zed`, `zed/prelude/math.zed`).
#[must_use]
pub const fn embedded_prelude_exports() -> &'static [&'static str] {
    EMBEDDED_PRELUDE_EXPORT_NAMES
}

struct ForcedMangled {
    vals: BTreeSet<String>,
    types: BTreeSet<String>,
}

/// Demand-driven hygienic prelude preparation for a Zed source string.
///
/// When `!use_prelude` or when `source` references no embedded prelude exports,
/// returns `Cow::Borrowed(source)` with zero AST allocations. Otherwise,
/// appends only the transitively required declarations from `zed/prelude/*.zed`
/// after `source`, preserving exact user byte offsets and user shadowing.
#[must_use]
pub fn prepare_source_with_prelude<'a>(
    source: &'a str,
    use_prelude: bool,
) -> PreparedPreludeSource<'a> {
    prepare_source_with_mode(source, use_prelude, SyntaxMode::Legacy)
}

pub(crate) fn prepare_source_with_mode(
    source: &str,
    use_prelude: bool,
    mode: SyntaxMode,
) -> PreparedPreludeSource<'_> {
    if !use_prelude || !might_reference_embedded_prelude(source) {
        return PreparedPreludeSource {
            source: Cow::Borrowed(source),
            prelude_used: false,
            included_decls: 0,
            trusted_prelude_start: None,
        };
    }

    let mut interner = Interner::new();
    let user_parsed = parse_module_with_mode(FileId(0), source, &mut interner, mode);
    let loaded = load_embedded_prelude(&mut interner, 1);
    let cfg = loaded.to_prelude_config(&mut interner);
    let user_res = resolve_unit(&user_parsed.arena, &user_parsed.top_decls, &interner, &cfg);

    let (user_top_vals, user_top_types) =
        collect_user_top_names(&user_parsed.arena, &user_parsed.top_decls, &interner);
    let (needed_public, forced) = collect_referenced_prelude_names(
        &user_parsed.arena,
        &user_res,
        &loaded,
        &interner,
        &user_top_vals,
        &user_top_types,
    );

    if needed_public.is_empty() {
        return PreparedPreludeSource {
            source: Cow::Borrowed(source),
            prelude_used: false,
            included_decls: 0,
            trusted_prelude_start: None,
        };
    }

    let (emitted, included_decls) = emit_transitive_prelude(
        &loaded,
        &interner,
        &needed_public,
        &forced,
        &user_top_vals,
        &user_top_types,
    );
    let mut combined =
        String::with_capacity(source.len().saturating_add(emitted.len()).saturating_add(3));
    combined.push_str(source);
    if !source.ends_with('\n') {
        combined.push('\n');
    }
    combined.push('\n');
    combined.push_str(&emitted);
    PreparedPreludeSource {
        source: Cow::Owned(combined),
        prelude_used: true,
        included_decls,
        trusted_prelude_start: Some(u32::try_from(source.len()).unwrap_or(u32::MAX)),
    }
}

fn unwrap_annotated_decl(arena: &AstArena, mut id: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = arena.decl(id) {
        id = *decl;
    }
    id
}

fn collect_user_top_names(
    arena: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
) -> (BTreeSet<String>, BTreeSet<String>) {
    let mut vals = BTreeSet::new();
    let mut tys = BTreeSet::new();
    for &raw in top_decls {
        let id = unwrap_annotated_decl(arena, raw);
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

fn collect_referenced_prelude_names(
    arena: &AstArena,
    resolved: &ResolvedUnit,
    loaded: &LoadedPrelude,
    interner: &Interner,
    user_vals: &BTreeSet<String>,
    user_types: &BTreeSet<String>,
) -> (BTreeSet<String>, ForcedMangled) {
    let mut needed = BTreeSet::new();
    let mut forced = ForcedMangled {
        vals: BTreeSet::new(),
        types: BTreeSet::new(),
    };

    for (expr_id, res) in resolved.expr_resolutions() {
        let field_ufcs = match (arena.expr(expr_id), res) {
            (Some(Expr::SafeField { .. }), Resolution::Ufcs { .. }) => continue,
            (Some(Expr::Field { .. }), Resolution::Ufcs { .. }) => true,
            _ => false,
        };
        record_resolution_prelude_refs(res, resolved, loaded, interner, field_ufcs, &mut needed);
    }
    for (_, res) in resolved.type_resolutions() {
        record_resolution_prelude_refs(res, resolved, loaded, interner, false, &mut needed);
    }
    for (_, res) in resolved.pat_resolutions() {
        record_resolution_prelude_refs(res, resolved, loaded, interner, false, &mut needed);
    }
    scan_forced_mangled_refs(
        arena,
        interner,
        user_vals,
        user_types,
        &mut needed,
        &mut forced,
    );
    (needed, forced)
}

fn record_resolution_prelude_refs(
    res: &Resolution,
    resolved: &ResolvedUnit,
    loaded: &LoadedPrelude,
    interner: &Interner,
    field_ufcs: bool,
    needed: &mut BTreeSet<String>,
) {
    match res {
        Resolution::Single(def_id) => {
            maybe_record_prelude_def(*def_id, resolved, loaded, interner, false, needed);
        }
        Resolution::Overload(set_id)
        | Resolution::Ufcs {
            candidates: set_id, ..
        } => {
            if let Some(set) = resolved.overload_set(*set_id) {
                for &def_id in &set.candidates {
                    maybe_record_prelude_def(
                        def_id, resolved, loaded, interner, field_ufcs, needed,
                    );
                }
            }
        }
        Resolution::UnitQual(_) | Resolution::Error => {}
    }
}

fn maybe_record_prelude_def(
    def_id: zed_resolve::DefId,
    resolved: &ResolvedUnit,
    loaded: &LoadedPrelude,
    interner: &Interner,
    field_ufcs: bool,
    needed: &mut BTreeSet<String>,
) {
    let Some(info) = resolved.def(def_id) else {
        return;
    };
    if matches!(info.kind, DefKind::Prelude { .. })
        && (loaded.contains_public_value(info.name) || loaded.contains_public_type(info.name))
        && (!field_ufcs || prelude_has_unary_ufcs(loaded, info.name))
    {
        needed.insert(interner.resolve_or_empty(info.name).to_owned());
    }
}

fn prelude_has_unary_ufcs(loaded: &LoadedPrelude, sym: SymId) -> bool {
    loaded.units.iter().any(|u| {
        u.parsed.top_decls.iter().any(|&raw_id| {
            let id = unwrap_annotated_decl(&u.parsed.arena, raw_id);
            matches!(
                u.parsed.arena.decl(id),
                Some(Decl::Function {
                    local: false,
                    name,
                    params,
                    ..
                }) if *name == sym
                    && !params.is_empty()
                    && params.iter().skip(1).all(|p| p.default.is_some())
            )
        })
    })
}

fn scan_forced_mangled_refs(
    arena: &AstArena,
    interner: &Interner,
    user_vals: &BTreeSet<String>,
    user_types: &BTreeSet<String>,
    needed: &mut BTreeSet<String>,
    forced: &mut ForcedMangled,
) {
    let mut record = |sym: SymId, is_type: bool| {
        let name = interner.resolve_or_empty(sym);
        if (is_type && user_types.contains(name)) || (!is_type && user_vals.contains(name)) {
            return;
        }
        if let Some(orig) = name.strip_prefix(PRELUDE_MANGLE_PREFIX)
            && EMBEDDED_PRELUDE_EXPORT_NAMES.binary_search(&orig).is_ok()
        {
            needed.insert(orig.to_owned());
            if is_type || EMBEDDED_PRELUDE_STRUCT_NAMES.binary_search(&orig).is_ok() {
                forced.types.insert(orig.to_owned());
            }
            if !is_type {
                forced.vals.insert(orig.to_owned());
            }
        }
    };
    for raw in 0..u32::try_from(arena.expr_count()).unwrap_or(u32::MAX) {
        if let Some(
            Expr::Name(sym)
            | Expr::MethodCall { method: sym, .. }
            | Expr::InfixCall { op: sym, .. }
            | Expr::Field { field: sym, .. },
        ) = arena.expr(ExprId(raw))
        {
            record(*sym, false);
        }
    }
    for raw in 0..u32::try_from(arena.type_count()).unwrap_or(u32::MAX) {
        if let Some(Type::Name(path) | Type::Apply { path, .. }) = arena.ty(TypeId(raw))
            && let [sym] = path.as_slice()
        {
            record(*sym, true);
        }
    }
    for raw in 0..u32::try_from(arena.pat_count()).unwrap_or(u32::MAX) {
        if let Some(Pat::Ctor { path, .. }) = arena.pat(PatId(raw))
            && let [sym] = path.as_slice()
        {
            record(*sym, true);
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PreludeDeclKind {
    Value,
    TypeAlias,
    Struct,
}

struct PreludeDeclItem {
    unit_idx: usize,
    name: String,
    kind: PreludeDeclKind,
    is_local: bool,
    span: Span,
}

fn index_prelude_decls(
    loaded: &LoadedPrelude,
    interner: &Interner,
) -> (Vec<PreludeDeclItem>, BTreeMap<String, Vec<usize>>) {
    let mut items = Vec::new();
    let mut by_name: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (unit_idx, unit) in loaded.units.iter().enumerate() {
        for &raw_id in &unit.parsed.top_decls {
            if let Some((name, kind, is_local)) =
                prelude_decl_identity(&unit.parsed.arena, raw_id, interner)
                && let Some(span) = unit.parsed.arena.decl_span(raw_id)
            {
                let idx = items.len();
                by_name.entry(name.clone()).or_default().push(idx);
                items.push(PreludeDeclItem {
                    unit_idx,
                    name,
                    kind,
                    is_local,
                    span,
                });
            }
        }
    }
    (items, by_name)
}

fn emit_transitive_prelude(
    loaded: &LoadedPrelude,
    interner: &Interner,
    needed_public: &BTreeSet<String>,
    forced: &ForcedMangled,
    user_top_vals: &BTreeSet<String>,
    user_top_types: &BTreeSet<String>,
) -> (String, usize) {
    let (items, by_name) = index_prelude_decls(loaded, interner);

    let mut visited_names: BTreeSet<String> = needed_public.clone();
    let mut queue: VecDeque<String> = needed_public.iter().cloned().collect();
    let mut selected_indices: BTreeSet<usize> = BTreeSet::new();
    while let Some(name) = queue.pop_front() {
        let Some(indices) = by_name.get(&name) else {
            continue;
        };
        for &idx in indices {
            selected_indices.insert(idx);
            let item = &items[idx];
            let slice = slice_span(&loaded.units[item.unit_idx].source, item.span);
            visit_ident_tokens(slice, |tok, _, _| {
                if by_name.contains_key(tok) && visited_names.insert(tok.to_owned()) {
                    queue.push_back(tok.to_owned());
                }
            });
        }
    }

    let mut mangled_names: BTreeSet<String> = BTreeSet::new();
    for &idx in &selected_indices {
        let item = &items[idx];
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
            mangled_names.insert(item.name.clone());
        }
    }

    let mut out = String::new();
    for &idx in &selected_indices {
        let item = &items[idx];
        let raw_slice = slice_span(&loaded.units[item.unit_idx].source, item.span);
        let rewritten = rewrite_prelude_decl(raw_slice, &mangled_names);
        if !out.is_empty() {
            out.push('\n');
        }
        out.push_str(rewritten.trim());
        // Preserve unshadowed prelude struct type name when only value namespace shadowed it.
        if item.kind == PreludeDeclKind::Struct
            && !item.is_local
            && mangled_names.contains(&item.name)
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
    (out, selected_indices.len())
}

fn prelude_decl_identity(
    arena: &AstArena,
    raw_id: DeclId,
    interner: &Interner,
) -> Option<(String, PreludeDeclKind, bool)> {
    let id = unwrap_annotated_decl(arena, raw_id);
    match arena.decl(id)? {
        Decl::Function { local, name, .. }
        | Decl::Method { local, name, .. }
        | Decl::Signature { local, name, .. } => Some((
            interner.resolve_or_empty(*name).to_owned(),
            PreludeDeclKind::Value,
            *local,
        )),
        Decl::Struct { local, name, .. } => Some((
            interner.resolve_or_empty(*name).to_owned(),
            PreludeDeclKind::Struct,
            *local,
        )),
        Decl::TypeAlias { local, name, .. } => Some((
            interner.resolve_or_empty(*name).to_owned(),
            PreludeDeclKind::TypeAlias,
            *local,
        )),
        _ => None,
    }
}

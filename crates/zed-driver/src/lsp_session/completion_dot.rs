//! Dot-member (`expr.<cursor>`) and cross-unit imported symbol completion helpers
//! for [`super::completion`].

#![forbid(unsafe_code)]

use zed_check::TypedUnit;
use zed_hash::{FastHashMap, FastHashSet};
use zed_resolve::{DefKind, Namespace, ResolvedUnit, ScopeId, ScopeKind};
use zed_syntax::ast::{Decl, ExprId, ImportKind};
use zed_types::{SubtypeChecker, TypeArena, TypeId, TypeNode};

use crate::pipeline::CompiledUnit;

use super::completion::{
    CompletionItemKind, LspCompletionItem, UpstreamUnitView, decl_kind_tag_to_completion,
    extract_ident_prefix,
};
use super::member_spans::expr_member_receiver_sym;

pub(super) fn complete_dot_member(
    unit: &CompiledUnit,
    source: &str,
    scope: ScopeId,
    dot_pos: usize,
    prefix: &str,
    expected_ty: Option<TypeId>,
    upstream: &[UpstreamUnitView<'_>],
) -> Vec<LspCompletionItem> {
    if let Some(unit_items) =
        try_complete_unit_qualifier_members(unit, source, dot_pos, prefix, upstream)
    {
        return unit_items;
    }

    let Some(recv_ty) = resolve_dot_receiver_type(unit, source, scope, dot_pos) else {
        return Vec::new();
    };
    let resolved = &unit.staged.resolved;
    let typed = &unit.staged.typed;
    let interner = &unit.interner;
    let pure_recv = peel_receiver_pure(&typed.arena, recv_ty);
    let mut items = Vec::new();

    collect_record_field_completions(typed, interner, pure_recv, prefix, expected_ty, &mut items);
    collect_ufcs_method_completions(
        resolved,
        typed,
        interner,
        scope,
        pure_recv,
        prefix,
        expected_ty,
        &mut items,
    );
    items
}

fn collect_record_field_completions(
    typed: &TypedUnit,
    interner: &zed_intern::Interner,
    pure_recv: TypeId,
    prefix: &str,
    expected_ty: Option<TypeId>,
    items: &mut Vec<LspCompletionItem>,
) {
    let Some(TypeNode::Record(rec)) = typed.arena.get(pure_recv) else {
        return;
    };
    let mut checker = SubtypeChecker::new(&typed.arena);
    for f in &rec.fields {
        let fname = interner.resolve_or_empty(f.name);
        if !fname.starts_with(prefix) {
            continue;
        }
        let compat = expected_ty.is_none_or(|exp| {
            exp == typed.arena.any || checker.is_subtype(f.ty, exp).unwrap_or(false)
        });
        items.push(LspCompletionItem {
            label: fname.to_owned(),
            kind: CompletionItemKind::Field,
            detail: Some(typed.arena.format_type(f.ty, interner)),
            subtype_compatible: compat,
            sort_priority: if compat { 0 } else { 50 },
            insert_text: fname.to_owned(),
        });
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "collects receiver-compatible UFCS methods and functions against immutable scope graph"
)]
fn collect_ufcs_method_completions(
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &zed_intern::Interner,
    scope: ScopeId,
    pure_recv: TypeId,
    prefix: &str,
    expected_ty: Option<TypeId>,
    items: &mut Vec<LspCompletionItem>,
) {
    let mut checker = SubtypeChecker::new(&typed.arena);
    for vis in resolved
        .scope_graph()
        .visible_defs_in_scope(scope, Namespace::Value)
    {
        let Some(info) = resolved.def(vis.def_id) else {
            continue;
        };
        if !matches!(
            info.kind,
            DefKind::Method { .. } | DefKind::Func | DefKind::Prelude { is_func: true }
        ) {
            continue;
        }
        let label = interner.resolve_or_empty(vis.name);
        if label.starts_with("__zed_") || !label.starts_with(prefix) {
            continue;
        }
        let Some(fty) = typed.def_type(vis.def_id) else {
            continue;
        };
        let Some(TypeNode::Fn { params, ret }) = typed.arena.get(fty) else {
            continue;
        };
        let Some(&p0) = params.first() else {
            continue;
        };
        if !checker.is_subtype(pure_recv, p0).unwrap_or(false) {
            continue;
        }
        let ret_compat = expected_ty.is_none_or(|exp| {
            exp == typed.arena.any || checker.is_subtype(*ret, exp).unwrap_or(false)
        });
        let (kind, base) = match info.kind {
            DefKind::Method { .. } => (CompletionItemKind::Method, 10),
            _ => (CompletionItemKind::Function, 20),
        };
        items.push(LspCompletionItem {
            label: label.to_owned(),
            kind,
            detail: Some(typed.arena.format_type(fty, interner)),
            subtype_compatible: ret_compat,
            sort_priority: if ret_compat { base } else { 80 + base },
            insert_text: if params.len() == 1 {
                format!("{label}()")
            } else {
                label.to_owned()
            },
        });
    }
}

fn try_complete_unit_qualifier_members(
    unit: &CompiledUnit,
    source: &str,
    dot_pos: usize,
    prefix: &str,
    upstream: &[UpstreamUnitView<'_>],
) -> Option<Vec<LspCompletionItem>> {
    let (_, recv_ident) = extract_ident_prefix(source, dot_pos);
    if recv_ident.is_empty() {
        return None;
    }
    let mut alias_targets: FastHashMap<String, String> = FastHashMap::default();
    for &did in &unit.staged.parsed.top_decls {
        let mut cur = did;
        while let Some(Decl::Annotated { decl, .. }) = unit.staged.parsed.arena.decl(cur) {
            cur = *decl;
        }
        if let Some(Decl::Import {
            path,
            kind: ImportKind::Unit { alias },
            ..
        }) = unit.staged.parsed.arena.decl(cur)
        {
            let target_last = path
                .last()
                .map_or("", |&s| unit.interner.resolve_or_empty(s));
            let qual = alias.map_or(target_last, |s| unit.interner.resolve_or_empty(s));
            alias_targets.insert(qual.to_owned(), target_last.to_owned());
        }
    }
    let target_stem = alias_targets.get(recv_ident)?;
    let mut items = Vec::new();
    for up in upstream {
        if !uri_matches_stem(up.uri, target_stem) {
            continue;
        }
        for d in up.decls {
            if d.local || !d.name.starts_with(prefix) {
                continue;
            }
            let ty_str = up
                .compiled
                .staged
                .resolved
                .decl_def(d.decl_id)
                .and_then(|def_id| up.compiled.staged.typed.def_type(def_id))
                .map(|t| {
                    up.compiled
                        .staged
                        .typed
                        .arena
                        .format_type(t, &up.compiled.interner)
                });
            items.push(LspCompletionItem {
                label: d.name.clone(),
                kind: decl_kind_tag_to_completion(d.kind),
                detail: ty_str,
                subtype_compatible: true,
                sort_priority: 5,
                insert_text: d.name.clone(),
            });
        }
    }
    Some(items)
}

pub(super) fn append_imported_upstream_completions(
    unit: &CompiledUnit,
    prefix: &str,
    ns: Namespace,
    exp_ty_str: Option<&str>,
    upstream: &[UpstreamUnitView<'_>],
    items: &mut Vec<LspCompletionItem>,
) {
    if upstream.is_empty() {
        return;
    }
    let (unit_aliases, selective) = collect_import_selectors(unit);
    if ns == Namespace::Value {
        for (qual, stem) in &unit_aliases {
            if qual.starts_with(prefix) && upstream.iter().any(|u| uri_matches_stem(u.uri, stem)) {
                items.push(LspCompletionItem {
                    label: qual.clone(),
                    kind: CompletionItemKind::Unit,
                    detail: Some("unit".to_owned()),
                    subtype_compatible: false,
                    sort_priority: 180,
                    insert_text: qual.clone(),
                });
            }
        }
    }
    for up in upstream {
        for (stem, allowed) in &selective {
            if !uri_matches_stem(up.uri, stem) {
                continue;
            }
            for d in up.decls {
                if d.local || !allowed.contains(&d.name) || !d.name.starts_with(prefix) {
                    continue;
                }
                let kind = decl_kind_tag_to_completion(d.kind);
                let is_type = matches!(
                    kind,
                    CompletionItemKind::Struct | CompletionItemKind::TypeAlias
                );
                if (ns == Namespace::Type) != is_type {
                    continue;
                }
                let detail = up
                    .compiled
                    .staged
                    .resolved
                    .decl_def(d.decl_id)
                    .and_then(|id| up.compiled.staged.typed.def_type(id))
                    .map(|t| {
                        up.compiled
                            .staged
                            .typed
                            .arena
                            .format_type(t, &up.compiled.interner)
                    });
                let compat = exp_ty_str.is_some_and(|exp| detail.as_deref() == Some(exp));
                items.push(LspCompletionItem {
                    label: d.name.clone(),
                    kind,
                    detail,
                    subtype_compatible: compat,
                    sort_priority: if compat { 16 } else { 116 },
                    insert_text: d.name.clone(),
                });
            }
        }
    }
}

type ImportSelectors = (
    Vec<(String, String)>,
    FastHashMap<String, FastHashSet<String>>,
);

fn collect_import_selectors(unit: &CompiledUnit) -> ImportSelectors {
    let mut unit_aliases = Vec::new();
    let mut selective: FastHashMap<String, FastHashSet<String>> = FastHashMap::default();
    for &did in &unit.staged.parsed.top_decls {
        let mut cur = did;
        while let Some(Decl::Annotated { decl, .. }) = unit.staged.parsed.arena.decl(cur) {
            cur = *decl;
        }
        if let Some(Decl::Import { path, kind, .. }) = unit.staged.parsed.arena.decl(cur)
            && let Some(&last) = path.last()
        {
            let stem = unit.interner.resolve_or_empty(last).to_owned();
            match kind {
                ImportKind::Unit { alias } => {
                    let qual = match alias {
                        Some(a) => unit.interner.resolve_or_empty(*a).to_owned(),
                        None => stem.clone(),
                    };
                    unit_aliases.push((qual, stem));
                }
                ImportKind::Selective { names } => {
                    let set = selective.entry(stem).or_default();
                    for &n in names {
                        set.insert(unit.interner.resolve_or_empty(n).to_owned());
                    }
                }
            }
        }
    }
    (unit_aliases, selective)
}

fn resolve_dot_receiver_type(
    unit: &CompiledUnit,
    source: &str,
    scope: ScopeId,
    dot_pos: usize,
) -> Option<TypeId> {
    let ast = &unit.staged.parsed.arena;
    let typed = &unit.staged.typed;
    let resolved = &unit.staged.resolved;
    let dot_u32 = dot_pos as u32;

    let mut best_recv: Option<(u32, TypeId)> = None;
    for raw in 0..ast.expr_count() {
        let eid = ExprId(u32::try_from(raw).unwrap_or(u32::MAX));
        let Some(sp) = ast.expr_span(eid) else {
            continue;
        };
        if !sp.is_synthetic()
            && sp.start.0 < dot_u32
            && dot_u32 < sp.end.0
            && let Some((recv, _)) = expr_member_receiver_sym(ast, eid)
            && let Some(rty) = typed.expr_type(recv)
        {
            let len = sp.end.0.saturating_sub(sp.start.0);
            if best_recv.is_none_or(|(bl, _)| len < bl) {
                best_recv = Some((len, rty));
            }
        }
    }
    if let Some((_, ty)) = best_recv {
        return Some(ty);
    }

    let (_, recv_ident) = extract_ident_prefix(source, dot_pos);
    if recv_ident.is_empty() {
        return None;
    }
    if recv_ident == "this" {
        return find_enclosing_method_receiver_ty(resolved, typed, scope);
    }
    let sym = unit.interner.get(recv_ident)?;
    let vis = resolved
        .scope_graph()
        .lookup_in_scope(scope, Namespace::Value, sym)?;
    typed.def_type(vis.def_id)
}

fn find_enclosing_method_receiver_ty(
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    scope: ScopeId,
) -> Option<TypeId> {
    let sg = resolved.scope_graph();
    let mut cur = Some(scope);
    while let Some(sid) = cur {
        if let Some(sc) = resolved.scope(sid)
            && sc.kind == ScopeKind::Method
        {
            for (_, info) in resolved.defs.iter_enumerated() {
                if let DefKind::Method { receiver } = info.kind
                    && info.span == sc.span
                    && let Some(ty_vis) = sg.lookup_in_scope(sid, Namespace::Type, receiver)
                    && let Some(rty) = typed.def_type(ty_vis.def_id)
                {
                    return Some(rty);
                }
            }
            break;
        }
        cur = sg.parent(sid);
    }
    None
}

fn peel_receiver_pure(arena: &TypeArena, mut ty: TypeId) -> TypeId {
    for _ in 0..8 {
        match arena.get(ty) {
            Some(TypeNode::Mu { body, .. }) => ty = *body,
            Some(TypeNode::Union(members)) => {
                let non_atom = members.iter().copied().find(|&m| {
                    !matches!(
                        arena.get(m),
                        Some(TypeNode::Atom(_) | TypeNode::AtomPayload { .. } | TypeNode::AnyAtom)
                    )
                });
                match non_atom {
                    Some(next) if next != ty => ty = next,
                    _ => break,
                }
            }
            _ => break,
        }
    }
    ty
}

fn uri_matches_stem(uri: &str, stem: &str) -> bool {
    let tail = uri.rsplit('/').next().unwrap_or(uri);
    let base = tail.strip_suffix(".zed").unwrap_or(tail);
    base == stem
}

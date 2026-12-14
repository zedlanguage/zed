//! Type-directed LSP `textDocument/completion` powered by [`zed_resolve::ScopeGraphView`]
//! and [`zed_check::TypedUnit`] (`R9-02c/scope-graph-resolver`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use zed_check::{TypedHoleKind, TypedUnit};
use zed_hash::FastHashSet;
use zed_resolve::{DefKind, Namespace, ScopeId};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Expr, ExprId, TypeId as AstTypeId};
use zed_types::{SubtypeChecker, TypeArena, TypeId, TypeNode};

use crate::agent_handles::DeclEntry;
use crate::pipeline::CompiledUnit;

use super::completion_dot::{append_imported_upstream_completions, complete_dot_member};

/// LSP `CompletionItemKind` classification for Zed completions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CompletionItemKind {
    /// Struct or structural record field (`5`).
    Field,
    /// Type-attached method (`2`).
    Method,
    /// Free or UFCS function (`3`).
    Function,
    /// Local or top-level value binding (`6`).
    Variable,
    /// Function, method, or lambda parameter (`6`).
    Parameter,
    /// `struct` declaration (`22`).
    Struct,
    /// `type` alias or built-in type (`25`).
    TypeAlias,
    /// Imported compilation unit qualifier (`9`).
    Unit,
}

impl CompletionItemKind {
    /// Standard LSP 3.17 integer code for `CompletionItemKind`.
    #[must_use]
    pub const fn lsp_code(self) -> u32 {
        match self {
            Self::Field => 5,
            Self::Method => 2,
            Self::Function => 3,
            Self::Variable | Self::Parameter => 6,
            Self::Struct => 22,
            Self::TypeAlias => 25,
            Self::Unit => 9,
        }
    }

    /// Lowercase stable tag name.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Field => "field",
            Self::Method => "method",
            Self::Function => "function",
            Self::Variable => "variable",
            Self::Parameter => "parameter",
            Self::Struct => "struct",
            Self::TypeAlias => "type",
            Self::Unit => "unit",
        }
    }
}

/// Single ranked completion candidate returned by [`super::LspWorkspaceSession::complete`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LspCompletionItem {
    /// Surface symbol label (e.g. `foo`, `x`, `len`).
    pub label: String,
    /// LSP item category.
    pub kind: CompletionItemKind,
    /// Formatted semantic type detail from `TypedUnit`, if available.
    pub detail: Option<String>,
    /// `true` when this candidate is subtype-compatible with the expected cursor type
    /// (or receiver-compatible for dot-member completion).
    pub subtype_compatible: bool,
    /// Deterministic ranking score (`0` = highest priority).
    pub sort_priority: u32,
    /// Text inserted when accepting the completion (`foo()` for zero-arg calls at holes).
    pub insert_text: String,
}

/// Borrowed upstream open unit view supplying public exports for cross-unit completion.
pub(super) struct UpstreamUnitView<'a> {
    pub(super) uri: &'a str,
    pub(super) compiled: &'a CompiledUnit,
    pub(super) decls: &'a [DeclEntry],
}

/// Computes ranked, type-directed completions at UTF-8 `byte_offset` in `source`
/// using the immutable [`zed_resolve::ScopeGraphView`] and [`TypedUnit`] without re-parsing.
#[must_use]
pub(super) fn complete_at_offset(
    unit: &CompiledUnit,
    source: &str,
    byte_offset: u32,
    upstream: &[UpstreamUnitView<'_>],
) -> Vec<LspCompletionItem> {
    let off = (byte_offset as usize).min(source.len());
    let (prefix_start, prefix) = extract_ident_prefix(source, off);
    let scope = unit
        .staged
        .resolved
        .scope_graph()
        .scope_at_offset(byte_offset);
    let expected = find_expected_type_at(unit, byte_offset);

    let mut items = if let Some(dot_pos) = detect_dot_before(source, prefix_start) {
        complete_dot_member(unit, source, scope, dot_pos, prefix, expected.0, upstream)
    } else {
        complete_lexical_scope(unit, scope, prefix, expected, upstream)
    };

    dedup_and_rank(&mut items);
    items
}

fn complete_lexical_scope(
    unit: &CompiledUnit,
    scope: ScopeId,
    prefix: &str,
    expected: (Option<TypeId>, Namespace, BTreeSet<String>, Option<String>),
    upstream: &[UpstreamUnitView<'_>],
) -> Vec<LspCompletionItem> {
    let (exp_ty, ns, hole_cands, exp_ty_str) = expected;
    let resolved = &unit.staged.resolved;
    let typed = &unit.staged.typed;
    let interner = &unit.interner;
    let sg = resolved.scope_graph();

    let mut items = Vec::new();
    for vis in sg.visible_defs_in_scope(scope, ns) {
        let Some(info) = resolved.def(vis.def_id) else {
            continue;
        };
        let label = interner.resolve_or_empty(vis.name);
        if label.is_empty() || label.starts_with("__zed_") || !label.starts_with(prefix) {
            continue;
        }
        let kind = def_kind_to_completion(info.kind);
        let cand_ty = typed.def_type(vis.def_id);
        let detail = cand_ty.map(|t| typed.arena.format_type(t, interner));
        let (compat, insert_text) =
            check_candidate_compat(&typed.arena, label, info.kind, cand_ty, exp_ty, &hole_cands);
        let base_rank = u32::from(vis.edge.specificity_rank()) * 8 + vis.depth_distance.min(7);
        items.push(LspCompletionItem {
            label: label.to_owned(),
            kind,
            detail,
            subtype_compatible: compat,
            sort_priority: if compat { base_rank } else { 100 + base_rank },
            insert_text,
        });
    }

    if ns == Namespace::Value {
        for (alias_sym, _) in sg.unit_aliases_in_scope(scope) {
            push_unit_alias_item(interner.resolve_or_empty(alias_sym), prefix, &mut items);
        }
    }

    append_imported_upstream_completions(
        unit,
        prefix,
        ns,
        exp_ty_str.as_deref(),
        upstream,
        &mut items,
    );
    items
}

fn find_expected_type_at(
    unit: &CompiledUnit,
    byte_offset: u32,
) -> (Option<TypeId>, Namespace, BTreeSet<String>, Option<String>) {
    let typed = &unit.staged.typed;
    let ast = &unit.staged.parsed.arena;

    for hole in &typed.typed_holes {
        if hole.span.start.0 <= byte_offset && byte_offset <= hole.span.end.0 {
            let ns = match hole.kind {
                TypedHoleKind::Expr => Namespace::Value,
                TypedHoleKind::Type => Namespace::Type,
            };
            let hole_cands: BTreeSet<String> = hole
                .in_scope_candidates
                .iter()
                .map(|c| c.name.clone())
                .collect();
            let hole_ty = find_expr_hole_type(ast, typed, hole.span);
            return (hole_ty, ns, hole_cands, Some(hole.expected_type.clone()));
        }
    }

    for raw in 0..ast.type_count() {
        let tid = AstTypeId(u32::try_from(raw).unwrap_or(u32::MAX));
        if let Some(sp) = ast.type_span(tid)
            && !sp.is_synthetic()
            && sp.start.0 <= byte_offset
            && byte_offset <= sp.end.0
        {
            return (None, Namespace::Type, BTreeSet::new(), None);
        }
    }

    let mut narrow_ty: Option<(u32, TypeId)> = None;
    for raw in 0..ast.expr_count() {
        let eid = ExprId(u32::try_from(raw).unwrap_or(u32::MAX));
        if let Some(sp) = ast.expr_span(eid)
            && !sp.is_synthetic()
            && sp.start.0 <= byte_offset
            && byte_offset <= sp.end.0
            && let Some(ty) = typed.expr_type(eid)
            && ty != typed.arena.any
            && ty != typed.arena.never
        {
            let len = sp.end.0.saturating_sub(sp.start.0);
            if narrow_ty.is_none_or(|(bl, _)| len < bl) {
                narrow_ty = Some((len, ty));
            }
        }
    }
    let exp_ty = narrow_ty.map(|(_, t)| t);
    let exp_str = exp_ty.map(|t| typed.arena.format_type(t, &unit.interner));
    (exp_ty, Namespace::Value, BTreeSet::new(), exp_str)
}

fn find_expr_hole_type(ast: &AstArena, typed: &TypedUnit, span: Span) -> Option<TypeId> {
    for raw in 0..ast.expr_count() {
        let eid = ExprId(u32::try_from(raw).unwrap_or(u32::MAX));
        if matches!(ast.expr(eid), Some(Expr::Hole)) && ast.expr_span(eid) == Some(span) {
            return typed.expr_type(eid);
        }
    }
    None
}

fn check_candidate_compat(
    arena: &TypeArena,
    label: &str,
    kind: DefKind,
    cand_ty: Option<TypeId>,
    expected_ty: Option<TypeId>,
    hole_cands: &BTreeSet<String>,
) -> (bool, String) {
    let call_label = format!("{label}()");
    if hole_cands.contains(&call_label) {
        return (true, call_label);
    }
    if hole_cands.contains(label) {
        return (true, label.to_owned());
    }
    let (Some(cty), Some(exp)) = (cand_ty, expected_ty) else {
        return (false, label.to_owned());
    };
    if exp == arena.any || exp == arena.never {
        return (false, label.to_owned());
    }
    let mut checker = SubtypeChecker::new(arena);
    if checker.is_subtype(cty, exp).unwrap_or(false) {
        return (true, label.to_owned());
    }
    if matches!(kind, DefKind::Func | DefKind::Prelude { is_func: true })
        && let Some(TypeNode::Fn { params, ret }) = arena.get(cty)
        && params.is_empty()
        && checker.is_subtype(*ret, exp).unwrap_or(false)
    {
        return (true, call_label);
    }
    (false, label.to_owned())
}

pub(super) fn extract_ident_prefix(source: &str, offset: usize) -> (usize, &str) {
    let bytes = source.as_bytes();
    let mut end = offset.min(bytes.len());
    while end > 0 && !source.is_char_boundary(end) {
        end -= 1;
    }
    let mut start = end;
    while start > 0 && is_ident_byte(bytes[start - 1]) {
        start -= 1;
    }
    (start, &source[start..end])
}

fn detect_dot_before(source: &str, prefix_start: usize) -> Option<usize> {
    let bytes = source.as_bytes();
    if prefix_start == 0 || bytes.get(prefix_start - 1) != Some(&b'.') {
        return None;
    }
    let dot_pos = prefix_start - 1;
    if dot_pos > 0 && bytes[dot_pos - 1] == b'.' {
        return None;
    }
    Some(dot_pos)
}

const fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

const fn def_kind_to_completion(kind: DefKind) -> CompletionItemKind {
    match kind {
        DefKind::Field { .. } => CompletionItemKind::Field,
        DefKind::Method { .. } => CompletionItemKind::Method,
        DefKind::Func | DefKind::Prelude { is_func: true } => CompletionItemKind::Function,
        DefKind::Param => CompletionItemKind::Parameter,
        DefKind::Struct => CompletionItemKind::Struct,
        DefKind::Type | DefKind::TypeParam | DefKind::Prelude { is_func: false } => {
            CompletionItemKind::TypeAlias
        }
        DefKind::Value | DefKind::Local | DefKind::Import { .. } => CompletionItemKind::Variable,
    }
}

pub(super) fn decl_kind_tag_to_completion(kind: &str) -> CompletionItemKind {
    match kind {
        "struct" => CompletionItemKind::Struct,
        "type" => CompletionItemKind::TypeAlias,
        "method" => CompletionItemKind::Method,
        "fn" | "function" => CompletionItemKind::Function,
        _ => CompletionItemKind::Variable,
    }
}

fn push_unit_alias_item(label: &str, prefix: &str, items: &mut Vec<LspCompletionItem>) {
    if label.starts_with(prefix) {
        items.push(LspCompletionItem {
            label: label.to_owned(),
            kind: CompletionItemKind::Unit,
            detail: Some("unit".to_owned()),
            subtype_compatible: false,
            sort_priority: 180,
            insert_text: label.to_owned(),
        });
    }
}

fn dedup_and_rank(items: &mut Vec<LspCompletionItem>) {
    items.sort_by(|a, b| {
        (!a.subtype_compatible)
            .cmp(&(!b.subtype_compatible))
            .then_with(|| a.sort_priority.cmp(&b.sort_priority))
            .then_with(|| a.label.cmp(&b.label))
            .then_with(|| a.kind.cmp(&b.kind))
    });
    let mut seen: FastHashSet<(String, CompletionItemKind)> = FastHashSet::default();
    items.retain(|it| seen.insert((it.label.clone(), it.kind)));
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_resolve::DefId;

    #[test]
    fn completion_helpers_cover_all_kinds_and_compat_branches() {
        let mut arena = TypeArena::new();
        let fn_int = arena.func(vec![], arena.int_ty);
        let empty_set = BTreeSet::new();
        assert_eq!(
            check_candidate_compat(
                &arena,
                "g",
                DefKind::Func,
                Some(fn_int),
                Some(arena.int_ty),
                &empty_set
            ),
            (true, "g()".to_owned())
        );
        assert_eq!(
            check_candidate_compat(
                &arena,
                "x",
                DefKind::Local,
                Some(arena.int_ty),
                Some(arena.any),
                &empty_set
            ),
            (false, "x".to_owned())
        );
        assert_eq!(
            def_kind_to_completion(DefKind::Field { owner: DefId(0) }),
            CompletionItemKind::Field
        );
        let mut items = Vec::new();
        push_unit_alias_item("math", "ma", &mut items);
        push_unit_alias_item("io", "ma", &mut items);
        assert_eq!(items.len(), 1);
        assert_eq!(items[0].kind, CompletionItemKind::Unit);
    }

    #[test]
    fn extract_ident_prefix_clamps_non_char_boundary_utf8() {
        let src = "let s = \"🚀é\"; foo";
        // Rocket emoji starts at byte 9 (4 bytes: 9..13), 'é' is 13..15.
        for mid in [10usize, 11, 12, 14, src.len() + 5] {
            let pfx = extract_ident_prefix(src, mid);
            if mid > src.len() {
                assert_eq!(pfx.1, "foo");
            } else {
                assert_eq!(pfx.1, "");
            }
        }
    }
}

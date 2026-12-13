//! Unified [`zed_check::MemberResTable`]-backed struct-field / method rename
//! planning and `O(depth)` [`zed_resolve::ScopeGraphView`] capture-avoiding
//! rename verification (`R9-02c/scope-graph-resolver`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use zed_check::MemberResolution;
use zed_intern::Interner;
use zed_resolve::{DefId, DefKind, Resolution, ResolvedUnit};
use zed_syntax::ast::{Expr, ExprId, Pat, PatId};

use crate::DriverError;
use crate::agent_edit_ops::EditPlanCtx;
use crate::agent_edit_verify::{RenameSite, expr_ident_span_exact};
use crate::workspace_fs::{find_ident_offset, push_valid_edit};

/// Returns `true` when `info` matches a query or rename selector (`name` or `Type.member`).
pub(crate) fn def_matches_selector(
    resolved: &ResolvedUnit,
    interner: &Interner,
    info: &zed_resolve::DefInfo,
    name: &str,
) -> bool {
    let resolved_name = interner.resolve_or_empty(info.name);
    match (name.split_once('.'), info.kind) {
        (Some((rq, mq)), DefKind::Method { receiver }) => {
            interner.resolve_or_empty(receiver) == rq && resolved_name == mq
        }
        (Some((sq, fq)), DefKind::Field { owner }) => {
            resolved_name == fq
                && resolved
                    .def(owner)
                    .is_some_and(|o| interner.resolve_or_empty(o.name) == sq)
        }
        (Some(_), _) | (None, DefKind::Field { .. }) => false,
        (None, _) => resolved_name == name,
    }
}

/// Collects resolved member rename edits using `TypedUnit::member_resolutions`:
/// - `Expr::Field` / `Expr::SafeField` matching a renamed `struct` field (`DefKind::Field`)
///   without touching unrelated structs' same-named fields or anonymous records;
/// - `Expr::MethodCall` / `Expr::MutMethodCall` matching a renamed method/UFCS `DefId`;
/// - `struct` constructor named/punned args (`Point(x: 1)`, `Point(x:)`), `with` updates
///   (`p with { x = 2 }`), and `Pat::Ctor` field patterns (`Point(x: a)`, `Point(x:)`)
///   targeting the renamed struct field.
pub(crate) fn collect_member_rename_edits(
    ctx: &EditPlanCtx<'_>,
    targets: &BTreeSet<DefId>,
    old_ident: &str,
    new: &str,
    edits: &mut Vec<(usize, usize, String)>,
    sites: &mut Vec<RenameSite>,
    seen: &mut BTreeSet<(usize, usize)>,
) {
    let field_owners = collect_target_field_owners(ctx.resolved, targets);

    for (eid, mres) in ctx.typed.member_resolutions.iter() {
        let matched = match *mres {
            MemberResolution::StructField {
                struct_def,
                field_def,
                field_name,
                ..
            } => {
                field_def.is_some_and(|d| targets.contains(&d))
                    || (field_owners.contains(&struct_def)
                        && ctx.interner.resolve_or_empty(field_name) == old_ident)
            }
            MemberResolution::Method { method_def, .. } => targets.contains(&method_def),
            MemberResolution::RecordField { .. } => false,
        };
        if !matched {
            continue;
        }
        if let Some((start, end)) =
            expr_ident_span_exact(ctx.source, ctx.arena, eid, ctx.interner, old_ident)
            && seen.insert((start, end))
        {
            push_valid_edit(ctx.source, start, end, new.to_owned(), edits);
            sites.push(RenameSite {
                start,
                end,
                is_def: false,
                is_pun: false,
            });
        }
    }

    if !field_owners.is_empty() {
        collect_struct_field_syntax_edits(ctx, &field_owners, old_ident, new, edits, sites, seen);
    }
}

/// Verifies capture-avoidance for `targets` renamed from `old` -> `new` using
/// `resolved`'s immutable [`zed_resolve::ScopeGraphView`] in `O(depth)` time
/// WITHOUT re-parsing.
pub(crate) fn check_scope_graph_capture_avoiding(
    resolved: &ResolvedUnit,
    interner: &Interner,
    targets: &BTreeSet<DefId>,
    sites: &[RenameSite],
    old: &str,
    new: &str,
) -> Result<(), DriverError> {
    let sg = resolved.scope_graph();
    for &target_def in targets {
        if sg.is_read_only_foreign(target_def) {
            let Some(info) = resolved.def(target_def) else {
                continue;
            };
            let conflict = zed_resolve::RenameCaptureConflict {
                kind: zed_resolve::CaptureConflictKind::ReadOnlyForeignSymbol,
                conflict_scope: info.scope,
                conflict_def: Some(target_def),
                conflict_span: info.span,
            };
            return Err(format_capture_error(old, new, conflict));
        }
    }
    let Some(new_sym) = interner.get(new) else {
        return Ok(());
    };
    for &target_def in targets {
        let Some(info) = resolved.def(target_def) else {
            continue;
        };
        if let Some(conflict) = sg.would_capture_rename(info.scope, target_def, new_sym) {
            return Err(format_capture_error(old, new, conflict));
        }
        for site in sites.iter().filter(|s| !s.is_def) {
            let ref_scope = sg.scope_at_offset(u32::try_from(site.start).unwrap_or(u32::MAX));
            if let Some(conflict) = sg.would_capture_rename(ref_scope, target_def, new_sym) {
                return Err(format_capture_error(old, new, conflict));
            }
        }
    }
    Ok(())
}

fn format_capture_error(
    old: &str,
    new: &str,
    conflict: zed_resolve::RenameCaptureConflict,
) -> DriverError {
    DriverError::Runtime(format!(
        "rename `{old}` -> `{new}` rejected ({}) at byte {}..{}",
        conflict.kind.as_str(),
        conflict.conflict_span.start.0,
        conflict.conflict_span.end.0,
    ))
}

fn collect_target_field_owners(
    resolved: &ResolvedUnit,
    targets: &BTreeSet<DefId>,
) -> BTreeSet<DefId> {
    let mut owners = BTreeSet::new();
    for &id in targets {
        if let Some(info) = resolved.def(id)
            && let DefKind::Field { owner } = info.kind
        {
            owners.insert(owner);
        }
    }
    owners
}

fn collect_struct_field_syntax_edits(
    ctx: &EditPlanCtx<'_>,
    field_owners: &BTreeSet<DefId>,
    old_ident: &str,
    new: &str,
    edits: &mut Vec<(usize, usize, String)>,
    sites: &mut Vec<RenameSite>,
    seen: &mut BTreeSet<(usize, usize)>,
) {
    for raw in 0..ctx.arena.expr_count() {
        let eid = ExprId(u32::try_from(raw).unwrap_or(u32::MAX));
        match ctx.arena.expr(eid) {
            Some(Expr::Call { callee, args }) => {
                if let Some(Resolution::Single(sdef)) = ctx.resolved.expr_resolution(*callee)
                    && field_owners.contains(sdef)
                {
                    for arg in args {
                        if let Some(lbl) = arg.label
                            && ctx.interner.resolve_or_empty(lbl) == old_ident
                        {
                            push_labeled_field_edit(
                                ctx.source,
                                arg.span,
                                arg.value.is_none(),
                                old_ident,
                                new,
                                edits,
                                sites,
                                seen,
                            );
                        }
                    }
                }
            }
            Some(Expr::With { base, updates }) => {
                if let Some(sdef) = ctx.typed.member_resolutions.expr_struct_owner(*base)
                    && field_owners.contains(&sdef)
                {
                    for upd in updates {
                        if let Some(&first_seg) = upd.path.first()
                            && ctx.interner.resolve_or_empty(first_seg) == old_ident
                            && let Some((start, end)) = find_leading_ident_span(
                                ctx.source,
                                upd.span.start.as_usize(),
                                upd.span.end.as_usize(),
                                old_ident,
                            )
                            && seen.insert((start, end))
                        {
                            push_valid_edit(ctx.source, start, end, new.to_owned(), edits);
                            sites.push(RenameSite {
                                start,
                                end,
                                is_def: false,
                                is_pun: false,
                            });
                        }
                    }
                }
            }
            _ => {}
        }
    }
    collect_struct_pat_field_edits(ctx, field_owners, old_ident, new, edits, sites, seen);
}

fn collect_struct_pat_field_edits(
    ctx: &EditPlanCtx<'_>,
    field_owners: &BTreeSet<DefId>,
    old_ident: &str,
    new: &str,
    edits: &mut Vec<(usize, usize, String)>,
    sites: &mut Vec<RenameSite>,
    seen: &mut BTreeSet<(usize, usize)>,
) {
    for raw in 0..ctx.arena.pat_count() {
        let pid = PatId(u32::try_from(raw).unwrap_or(u32::MAX));
        if let Some(Pat::Ctor { fields, .. }) = ctx.arena.pat(pid)
            && let Some(Resolution::Single(sdef)) = ctx.resolved.pat_resolution(pid)
            && field_owners.contains(sdef)
        {
            for field in fields {
                if ctx.interner.resolve_or_empty(field.name) == old_ident {
                    push_labeled_field_edit(
                        ctx.source,
                        field.span,
                        field.pat.is_none(),
                        old_ident,
                        new,
                        edits,
                        sites,
                        seen,
                    );
                }
            }
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "rewrites named or punned struct field label while preserving bound variable"
)]
fn push_labeled_field_edit(
    source: &str,
    span: zed_span::Span,
    is_pun: bool,
    old_ident: &str,
    new: &str,
    edits: &mut Vec<(usize, usize, String)>,
    sites: &mut Vec<RenameSite>,
    seen: &mut BTreeSet<(usize, usize)>,
) {
    let s = span.start.as_usize();
    let e = span.end.as_usize();
    let Some((id_s, id_e)) = find_leading_ident_span(source, s, e, old_ident) else {
        return;
    };
    if is_pun {
        let Some(slice) = source.get(id_e..e) else {
            return;
        };
        if let Some(colon_rel) = slice.find(':') {
            let replace_end = id_e + colon_rel + 1;
            if seen.insert((id_s, replace_end)) {
                push_valid_edit(
                    source,
                    id_s,
                    replace_end,
                    format!("{new}: {old_ident}"),
                    edits,
                );
                sites.push(RenameSite {
                    start: id_s,
                    end: replace_end,
                    is_def: false,
                    is_pun: true,
                });
            }
        }
    } else if seen.insert((id_s, id_e)) {
        push_valid_edit(source, id_s, id_e, new.to_owned(), edits);
        sites.push(RenameSite {
            start: id_s,
            end: id_e,
            is_def: false,
            is_pun: false,
        });
    }
}

fn find_leading_ident_span(
    source: &str,
    start: usize,
    end: usize,
    ident: &str,
) -> Option<(usize, usize)> {
    let slice = source.get(start..end)?;
    let rel = find_ident_offset(slice, ident)?;
    Some((start + rel, start + rel + ident.len()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_resolve::{PreludeConfig, resolve_unit};
    use zed_span::{BytePos, FileId, Span};
    use zed_syntax::{SyntaxMode, parse_module_with_mode};

    #[test]
    fn scope_graph_capture_and_labeled_edit_cover_ref_scope_and_bounds_guards() {
        // Ref site inside inner block that binds `y` triggers ref_scope capture error even when
        // target `x` is a synthetic outer def with no direct refs_by_def in inner block.
        let src = "f(x: int) -> int {\n  _ = x;\n  { y = 1; y }\n}\n";
        let mut interner = Interner::new();
        let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
        let prelude = PreludeConfig::standard(&mut interner);
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
        let x_def = resolved
            .defs
            .iter_enumerated()
            .find(|(_, d)| interner.resolve_or_empty(d.name) == "x")
            .map(|(id, _)| id)
            .expect("x def");
        let inner_y_pos = src.find("y = 1").expect("inner y");
        let targets = BTreeSet::from([x_def, DefId(9999)]);
        let sites = vec![RenameSite {
            start: inner_y_pos,
            end: inner_y_pos + 1,
            is_def: false,
            is_pun: false,
        }];
        let err =
            check_scope_graph_capture_avoiding(&resolved, &interner, &targets, &sites, "x", "y");
        assert!(err.is_err());

        // Out-of-bounds / missing-colon defensive guards in `push_labeled_field_edit`.
        let mut edits = Vec::new();
        let mut out_sites = Vec::new();
        let mut seen = BTreeSet::new();
        push_labeled_field_edit(
            "abc",
            Span::new(FileId(0), BytePos(0), BytePos(99)),
            false,
            "x",
            "px",
            &mut edits,
            &mut out_sites,
            &mut seen,
        );
        push_labeled_field_edit(
            "x y",
            Span::new(FileId(0), BytePos(0), BytePos(3)),
            true,
            "x",
            "px",
            &mut edits,
            &mut out_sites,
            &mut seen,
        );
        assert!(edits.is_empty());
    }
}

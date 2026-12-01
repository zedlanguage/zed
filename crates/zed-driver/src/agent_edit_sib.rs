//! Sibling-unit edit planners backing package-wide `--rename` and `--add-param`
//! in [`crate::agent_edit_ws`].

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use zed_intern::Interner;
use zed_resolve::{DefId, DefKind, Resolution, ResolvedWorkspace, UnitId, UnitResolution};
use zed_syntax::ast::{Decl, Expr, ExprId, ImportKind, PatId, StructField, TypeId};

use crate::DriverError;
use crate::agent_ast_walk::collect_decl_exprs_iter;
use crate::agent_edit_ops::find_closing_paren;
use crate::agent_edit_sel::{
    OrigDefSpan, build_callee_call_spans, build_orig_selected_map, collect_target_spans,
    filter_targets_by_span, find_exported_unit_defs, spans_match_orig, ws_res_matches,
};
use crate::agent_edit_verify::{expr_ident_span_exact, last_path_ident_span};
use crate::agent_handles::unwrap_annotated;
use crate::unit_link::compile_workspace_file_mapped;
use crate::workspace_fs::{find_ident_offset, push_valid_edit};
use crate::workspace_loader::{LoadedUnit, PackageConfig};

struct SiblingCtx<'a> {
    sib_u: &'a LoadedUnit,
    ures: &'a UnitResolution,
    resolved: &'a ResolvedWorkspace,
    interner: &'a Interner,
    target_uid: UnitId,
    targets: &'a BTreeSet<DefId>,
    target_spans: &'a [OrigDefSpan],
    selected_map: &'a BTreeMap<(usize, usize), Option<OrigDefSpan>>,
    callee_call_spans: &'a BTreeMap<ExprId, (usize, usize)>,
}

pub(crate) fn plan_sibling_rename(
    sib_path: &Path,
    target_dotted: &str,
    old: &str,
    new: &str,
) -> Result<Vec<(usize, usize, String)>, DriverError> {
    let (ws, span_map) = compile_workspace_file_mapped(sib_path, PackageConfig::default())?;
    let (Some(loaded), Some(resolved)) = (
        ws.workspace.as_ref(),
        ws.workspace.as_ref().and_then(|w| w.resolved.as_ref()),
    ) else {
        return Ok(Vec::new());
    };
    let sib_u = &loaded.units[loaded.entry_unit.index()];
    let (Some(target_u), Some(ures)) = (
        loaded.units.iter().find(|u| u.dotted == target_dotted),
        resolved.units.get(sib_u.id),
    ) else {
        return Ok(Vec::new());
    };
    let targets = find_exported_unit_defs(resolved, &loaded.interner, target_u.id, old);
    if targets.is_empty() {
        return Ok(Vec::new());
    }
    let old_ident = old.split_once('.').map_or(old, |(_, m)| m);
    let target_spans = collect_target_spans(resolved, target_u.file_id, &targets);
    let selected_map =
        build_orig_selected_map(ws.compiled.as_ref(), span_map.as_ref(), sib_u.file_id);
    let callee_call_spans = build_callee_call_spans(&sib_u.parsed.arena);
    let sctx = SiblingCtx {
        sib_u,
        ures,
        resolved,
        interner: &loaded.interner,
        target_uid: target_u.id,
        targets: &targets,
        target_spans: &target_spans,
        selected_map: &selected_map,
        callee_call_spans: &callee_call_spans,
    };
    let mut edits = Vec::new();
    let mut seen = BTreeSet::new();
    collect_selective_import_renames(&sctx, target_dotted, old_ident, new, &mut edits, &mut seen);
    collect_sibling_ref_renames(&sctx, old_ident, new, &mut edits, &mut seen);
    Ok(edits)
}

pub(crate) fn plan_sibling_add_param(
    sib_path: &Path,
    target_dotted: &str,
    func_name: &str,
    target_decl_span: Option<(usize, usize)>,
    default_expr: &str,
) -> Result<Vec<(usize, usize, String)>, DriverError> {
    let (ws, span_map) = compile_workspace_file_mapped(sib_path, PackageConfig::default())?;
    let (Some(loaded), Some(resolved)) = (
        ws.workspace.as_ref(),
        ws.workspace.as_ref().and_then(|w| w.resolved.as_ref()),
    ) else {
        return Ok(Vec::new());
    };
    let sib_u = &loaded.units[loaded.entry_unit.index()];
    let (Some(target_u), Some(ures)) = (
        loaded.units.iter().find(|u| u.dotted == target_dotted),
        resolved.units.get(sib_u.id),
    ) else {
        return Ok(Vec::new());
    };
    let mut targets = find_exported_unit_defs(resolved, &loaded.interner, target_u.id, func_name);
    if let Some((ds, de)) = target_decl_span {
        filter_targets_by_span(&mut targets, resolved, target_u.file_id, ds, de);
    }
    if targets.is_empty() {
        return Ok(Vec::new());
    }
    let target_spans = collect_target_spans(resolved, target_u.file_id, &targets);
    let selected_map =
        build_orig_selected_map(ws.compiled.as_ref(), span_map.as_ref(), sib_u.file_id);
    let callee_call_spans = build_callee_call_spans(&sib_u.parsed.arena);
    let sctx = SiblingCtx {
        sib_u,
        ures,
        resolved,
        interner: &loaded.interner,
        target_uid: target_u.id,
        targets: &targets,
        target_spans: &target_spans,
        selected_map: &selected_map,
        callee_call_spans: &callee_call_spans,
    };
    let trimmed = default_expr.trim();
    let mut edits = Vec::new();
    for &raw_id in &sib_u.parsed.top_decls {
        let mut exprs = Vec::new();
        collect_decl_exprs_iter(&sib_u.parsed.arena, raw_id, &mut exprs);
        for eid in exprs {
            plan_sib_call_default(&sctx, eid, trimmed, &mut edits)?;
        }
    }
    Ok(edits)
}

fn selected_matches_targets(sctx: &SiblingCtx<'_>, key: (usize, usize)) -> Option<bool> {
    sctx.selected_map.get(&key).map(|opt| {
        opt.is_some_and(|sel| sctx.target_spans.iter().any(|&t| spans_match_orig(sel, t)))
    })
}

fn collect_selective_import_renames(
    sctx: &SiblingCtx<'_>,
    target_dotted: &str,
    old_ident: &str,
    new: &str,
    edits: &mut Vec<(usize, usize, String)>,
    seen: &mut BTreeSet<(usize, usize)>,
) {
    let arena = &sctx.sib_u.parsed.arena;
    for &raw_id in &sctx.sib_u.parsed.top_decls {
        let id = unwrap_annotated(arena, raw_id);
        let Some(Decl::Import {
            path,
            kind: ImportKind::Selective { names },
            ..
        }) = arena.decl(id)
        else {
            continue;
        };
        let dotted: String = path
            .iter()
            .map(|&s| sctx.interner.resolve_or_empty(s))
            .collect::<Vec<_>>()
            .join(".");
        if dotted != target_dotted
            || !names
                .iter()
                .any(|&n| sctx.interner.resolve_or_empty(n) == old_ident)
        {
            continue;
        }
        if let Some(sp) = arena.decl_span(id)
            && let Some(slice) = sctx
                .sib_u
                .source
                .get(sp.start.as_usize()..sp.end.as_usize())
            && let Some(brace) = slice.find('{')
            && let Some(rel) = find_ident_offset(&slice[brace..], old_ident)
        {
            let start = sp.start.as_usize() + brace + rel;
            let end = start + old_ident.len();
            if seen.insert((start, end)) {
                push_valid_edit(&sctx.sib_u.source, start, end, new.to_owned(), edits);
            }
        }
    }
}

fn collect_sibling_ref_renames(
    sctx: &SiblingCtx<'_>,
    old_ident: &str,
    new: &str,
    edits: &mut Vec<(usize, usize, String)>,
    seen: &mut BTreeSet<(usize, usize)>,
) {
    let arena = &sctx.sib_u.parsed.arena;
    let src = &sctx.sib_u.source;
    for idx in 0..u32::try_from(arena.expr_count()).unwrap_or(u32::MAX) {
        let eid = ExprId(idx);
        let Some(res) = sctx.ures.expr_resolution(eid) else {
            continue;
        };
        if sib_expr_targets(sctx, eid, res)
            && let Some((s, e)) = expr_ident_span_exact(src, arena, eid, sctx.interner, old_ident)
            && seen.insert((s, e))
        {
            push_valid_edit(src, s, e, new.to_owned(), edits);
        }
    }
    for idx in 0..u32::try_from(arena.type_count()).unwrap_or(u32::MAX) {
        let tid = TypeId(idx);
        if let Some(res) = sctx.ures.type_resolution(tid)
            && ws_res_matches(res, sctx.resolved, sctx.targets)
            && let Some(sp) = arena.type_span(tid)
            && let Some((s, e)) =
                last_path_ident_span(src, sp.start.as_usize(), sp.end.as_usize(), old_ident)
            && seen.insert((s, e))
        {
            push_valid_edit(src, s, e, new.to_owned(), edits);
        }
    }
    for idx in 0..u32::try_from(arena.pat_count()).unwrap_or(u32::MAX) {
        let pid = PatId(idx);
        if let Some(res) = sctx.ures.pat_resolution(pid)
            && ws_res_matches(res, sctx.resolved, sctx.targets)
            && let Some(sp) = arena.pat_span(pid)
            && let Some((s, e)) =
                last_path_ident_span(src, sp.start.as_usize(), sp.end.as_usize(), old_ident)
            && seen.insert((s, e))
        {
            push_valid_edit(src, s, e, new.to_owned(), edits);
        }
    }
    collect_sibling_struct_and_pun_renames(sctx, old_ident, new, edits, seen);
}

fn sib_expr_targets(sctx: &SiblingCtx<'_>, eid: ExprId, res: &Resolution) -> bool {
    let arena = &sctx.sib_u.parsed.arena;
    let key = sctx.callee_call_spans.get(&eid).copied().or_else(|| {
        arena
            .expr_span(eid)
            .map(|sp| (sp.start.as_usize(), sp.end.as_usize()))
    });
    match arena.expr(eid) {
        Some(Expr::Field { receiver, .. } | Expr::SafeField { receiver, .. }) => {
            if matches!(
                sctx.ures.expr_resolution(*receiver),
                Some(Resolution::UnitQual(uid)) if *uid == sctx.target_uid
            ) {
                ws_res_matches(res, sctx.resolved, sctx.targets)
            } else {
                key.is_some_and(|k| selected_matches_targets(sctx, k) == Some(true))
                    && ws_res_matches(res, sctx.resolved, sctx.targets)
            }
        }
        _ => match key.and_then(|k| selected_matches_targets(sctx, k)) {
            Some(matched) => matched,
            None => ws_res_matches(res, sctx.resolved, sctx.targets),
        },
    }
}

fn collect_sibling_struct_and_pun_renames(
    sctx: &SiblingCtx<'_>,
    old_ident: &str,
    new: &str,
    edits: &mut Vec<(usize, usize, String)>,
    seen: &mut BTreeSet<(usize, usize)>,
) {
    let arena = &sctx.sib_u.parsed.arena;
    let src = &sctx.sib_u.source;
    let renaming_type = sctx.targets.iter().any(|&id| {
        sctx.resolved
            .defs
            .get(id)
            .is_some_and(|info| matches!(info.kind, DefKind::Struct | DefKind::Type))
    });
    for &raw_id in &sctx.sib_u.parsed.top_decls {
        let inner = unwrap_annotated(arena, raw_id);
        if renaming_type
            && let Some(Decl::Method { receiver, .. }) = arena.decl(inner)
            && sctx.interner.resolve_or_empty(*receiver) == old_ident
            && let Some(span) = arena.decl_span(inner)
            && let Some(slice) = src.get(span.start.as_usize()..span.end.as_usize())
            && let Some(dot) = slice.find('.')
            && let Some(rel) = find_ident_offset(&slice[..dot], old_ident)
        {
            let s = span.start.as_usize() + rel;
            let e = s + old_ident.len();
            if seen.insert((s, e)) {
                push_valid_edit(src, s, e, new.to_owned(), edits);
            }
        }
        if let Some(Decl::Struct { fields, .. }) = arena.decl(inner) {
            for (idx, f) in fields.iter().enumerate() {
                if let StructField::Import { span, .. } = f
                    && sctx
                        .ures
                        .struct_import_resolution(inner, idx)
                        .is_some_and(|r| ws_res_matches(r, sctx.resolved, sctx.targets))
                    && let Some((s, e)) = last_path_ident_span(
                        src,
                        span.start.as_usize(),
                        span.end.as_usize(),
                        old_ident,
                    )
                    && seen.insert((s, e))
                {
                    push_valid_edit(src, s, e, new.to_owned(), edits);
                }
            }
        }
        let mut exprs = Vec::new();
        collect_decl_exprs_iter(arena, raw_id, &mut exprs);
        for eid in exprs {
            collect_sib_pun_expr(sctx, eid, new, edits, seen);
        }
    }
}

fn push_pun_edit(
    src: &str,
    span: zed_span::Span,
    new: &str,
    edits: &mut Vec<(usize, usize, String)>,
    seen: &mut BTreeSet<(usize, usize)>,
) {
    if let Some(c) = src
        .get(span.start.as_usize()..span.end.as_usize())
        .and_then(|s| s.find(':'))
    {
        let pos = span.start.as_usize() + c + 1;
        if seen.insert((pos, pos)) {
            push_valid_edit(src, pos, pos, format!(" {new}"), edits);
        }
    }
}

fn collect_sib_pun_expr(
    sctx: &SiblingCtx<'_>,
    eid: ExprId,
    new: &str,
    edits: &mut Vec<(usize, usize, String)>,
    seen: &mut BTreeSet<(usize, usize)>,
) {
    let src = &sctx.sib_u.source;
    match sctx.sib_u.parsed.arena.expr(eid) {
        Some(Expr::Record(fields)) => {
            for (idx, f) in fields.iter().enumerate() {
                if f.value.is_none()
                    && sctx
                        .ures
                        .record_field_pun_resolution(eid, idx)
                        .is_some_and(|r| ws_res_matches(r, sctx.resolved, sctx.targets))
                {
                    push_pun_edit(src, f.span, new, edits, seen);
                }
            }
        }
        Some(Expr::Call { args, .. } | Expr::MethodCall { args, .. }) => {
            for (idx, a) in args.iter().enumerate() {
                if a.value.is_none()
                    && a.label.is_some()
                    && sctx
                        .ures
                        .call_arg_pun_resolution(eid, idx)
                        .is_some_and(|r| ws_res_matches(r, sctx.resolved, sctx.targets))
                {
                    push_pun_edit(src, a.span, new, edits, seen);
                }
            }
        }
        _ => {}
    }
}

fn push_paren_default(
    src: &str,
    sp: zed_span::Span,
    args_empty: bool,
    trimmed: &str,
    edits: &mut Vec<(usize, usize, String)>,
) {
    if let Some(close) = find_closing_paren(src, sp) {
        let arg = if args_empty {
            trimmed.to_owned()
        } else {
            format!(", {trimmed}")
        };
        push_valid_edit(src, close, close, arg, edits);
    }
}

fn plan_sib_call_default(
    sctx: &SiblingCtx<'_>,
    eid: ExprId,
    trimmed: &str,
    edits: &mut Vec<(usize, usize, String)>,
) -> Result<(), DriverError> {
    let arena = &sctx.sib_u.parsed.arena;
    let src = &sctx.sib_u.source;
    let Some(sp) = arena.expr_span(eid) else {
        return Ok(());
    };
    let key = (sp.start.as_usize(), sp.end.as_usize());
    match arena.expr(eid) {
        Some(Expr::Call { callee, args }) => {
            let matched = match selected_matches_targets(sctx, key) {
                Some(m) => m,
                None => matches!(
                    sctx.ures.expr_resolution(*callee),
                    Some(Resolution::Single(id)) if sctx.targets.contains(id)
                ),
            };
            if matched {
                push_paren_default(src, sp, args.is_empty(), trimmed, edits);
            }
        }
        Some(Expr::MethodCall { args, .. })
            if selected_matches_targets(sctx, key) == Some(true) =>
        {
            push_paren_default(src, sp, args.is_empty(), trimmed, edits);
        }
        Some(Expr::Field { .. }) if selected_matches_targets(sctx, key) == Some(true) => {
            push_valid_edit(
                src,
                sp.end.as_usize(),
                sp.end.as_usize(),
                format!("({trimmed})"),
                edits,
            );
        }
        Some(Expr::InfixCall { .. }) => {
            let matched = match selected_matches_targets(sctx, key) {
                Some(m) => m,
                None => match sctx.ures.expr_resolution(eid) {
                    Some(r) => ws_res_matches(r, sctx.resolved, sctx.targets),
                    None => false,
                },
            };
            if matched {
                return Err(DriverError::Runtime(
                    "cannot add a parameter to a function invoked with infix `~op~` syntax"
                        .to_owned(),
                ));
            }
        }
        _ => {}
    }
    Ok(())
}

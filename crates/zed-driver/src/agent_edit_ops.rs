//! Span-planning helpers for [`crate::agent_edit`] (`replace-decl`, capture-safe
//! `rename`, and UFCS/method-aware `add-param` with resolved call-site updates).

use std::collections::{BTreeMap, BTreeSet};

use zed_check::TypedUnit;
use zed_intern::Interner;
use zed_resolve::{DefId, DefKind, Resolution, ResolvedUnit, is_valid_zed_name};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Decl, Expr, ExprId, StructField};

use crate::DriverError;
use crate::agent_ast_walk::collect_decl_exprs_iter;
pub(crate) use crate::agent_edit_param::{find_closing_paren, plan_add_param};
use crate::agent_edit_verify::{
    RenameSite, RenameVerifyInput, expr_ident_span_exact, last_path_ident_span,
    verify_rename_capture_safe,
};
use crate::agent_handles::{DeclEntry, resolve_handle, unwrap_annotated};
use crate::agent_query::{find_defs_by_name, resolution_matches_defs};
use crate::workspace_fs::{find_ident_offset, push_valid_edit};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SelectedCallState {
    Local(DefId),
    External,
    Unresolved,
}

pub(crate) struct EditPlanCtx<'a> {
    pub(crate) source: &'a str,
    pub(crate) arena: &'a AstArena,
    pub(crate) decls: &'a [DeclEntry],
    pub(crate) resolved: &'a ResolvedUnit,
    pub(crate) typed: &'a TypedUnit,
    pub(crate) interner: &'a Interner,
    pub(crate) ws_selected: Option<&'a BTreeMap<(usize, usize), Option<DefId>>>,
    pub(crate) callee_call_spans: Option<&'a BTreeMap<ExprId, (usize, usize)>>,
}

impl EditPlanCtx<'_> {
    pub(crate) fn selected_call_state(&self, eid: ExprId) -> SelectedCallState {
        if let Some(ws_map) = self.ws_selected {
            let key = self
                .callee_call_spans
                .and_then(|m| m.get(&eid).copied())
                .or_else(|| {
                    self.arena
                        .expr_span(eid)
                        .map(|sp| (sp.start.as_usize(), sp.end.as_usize()))
                });
            if let Some(k) = key
                && let Some(&mapped) = ws_map.get(&k)
            {
                return match mapped {
                    Some(id) => SelectedCallState::Local(id),
                    None => SelectedCallState::External,
                };
            }
        }
        match self.typed.selected_call(eid) {
            Some(id) => SelectedCallState::Local(id),
            None => SelectedCallState::Unresolved,
        }
    }
}

pub(crate) fn plan_replace_decl(
    decls: &[DeclEntry],
    selector: &str,
    body: &str,
    source_len: usize,
) -> Result<Vec<(usize, usize, String)>, DriverError> {
    let target = select_decl_for_edit(decls, selector)?;
    if target.span.is_synthetic() || (target.span.end.0 as usize) > source_len {
        return Err(DriverError::Runtime(format!("invalid span `{selector}`")));
    }
    let trimmed = body.trim();
    if trimmed.is_empty() {
        return Err(DriverError::Runtime(
            "replacement declaration body cannot be empty".to_owned(),
        ));
    }
    Ok(vec![(
        target.span.start.0 as usize,
        target.span.end.0 as usize,
        trimmed.to_owned(),
    )])
}

pub(crate) fn plan_rename(
    ctx: &EditPlanCtx<'_>,
    old: &str,
    new: &str,
) -> Result<Vec<(usize, usize, String)>, DriverError> {
    let old_ident = validate_rename_names(old, new)?;
    let targets = find_defs_by_name(ctx.resolved, ctx.interner, old, ctx.source.len());
    if targets.is_empty() {
        return Err(DriverError::Runtime(format!(
            "symbol `{old}` not found in unit"
        )));
    }
    let mut edits = Vec::new();
    let mut sites = Vec::new();
    let mut seen: BTreeSet<(usize, usize)> = BTreeSet::new();

    collect_def_rename_edits(
        ctx, &targets, old_ident, new, &mut edits, &mut sites, &mut seen,
    );
    collect_ref_rename_edits(
        ctx, &targets, old_ident, new, &mut edits, &mut sites, &mut seen,
    );
    if edits.is_empty() {
        return Err(DriverError::Runtime(format!("no occurrences of `{old}`")));
    }
    verify_rename_capture_safe(&RenameVerifyInput {
        source: ctx.source,
        orig_resolved: ctx.resolved,
        orig_interner: ctx.interner,
        targets: &targets,
        old,
        new,
        edits: &edits,
        sites: &sites,
    })?;
    Ok(edits)
}

fn validate_rename_names<'a>(old: &'a str, new: &str) -> Result<&'a str, DriverError> {
    let old_ident = if let Some((recv, meth)) = old.split_once('.') {
        if !is_valid_zed_name(recv) || !is_valid_zed_name(meth) {
            return Err(DriverError::Runtime(format!("invalid source name `{old}`")));
        }
        meth
    } else if is_valid_zed_name(old) {
        old
    } else {
        return Err(DriverError::Runtime(format!("invalid source name `{old}`")));
    };
    if !is_valid_zed_name(new) {
        return Err(DriverError::Runtime(format!("invalid target name `{new}`")));
    }
    if old_ident == new {
        return Err(DriverError::Runtime(format!(
            "rename target `{new}` matches existing name"
        )));
    }
    Ok(old_ident)
}

fn collect_def_rename_edits(
    ctx: &EditPlanCtx<'_>,
    targets: &BTreeSet<DefId>,
    old_ident: &str,
    new: &str,
    edits: &mut Vec<(usize, usize, String)>,
    sites: &mut Vec<RenameSite>,
    seen: &mut BTreeSet<(usize, usize)>,
) {
    let (pun_pats, rec_puns) = crate::agent_edit_verify::collect_punned_binder_spans(ctx.arena);
    for &def_id in targets {
        let Some(info) = ctx.resolved.def(def_id) else {
            continue;
        };
        let pun_sp = rec_puns
            .get(&(info.span.start.0, info.span.end.0, info.name))
            .copied()
            .or_else(|| {
                pun_pats
                    .contains(&(info.span.start.0, info.span.end.0))
                    .then_some(info.span)
            });
        if let Some(psp) = pun_sp
            && crate::agent_edit_verify::push_pat_pun_def_edit(
                ctx.source, psp, old_ident, new, edits, sites, seen,
            )
        {
            continue;
        }
        let span = match info.kind {
            DefKind::Method { .. } => find_method_def_ident_span(ctx.source, info.span, old_ident),
            _ => find_ident_span_in(ctx.source, info.span, old_ident),
        };
        if let Some((start, end)) = span
            && seen.insert((start, end))
        {
            push_valid_edit(ctx.source, start, end, new.to_owned(), edits);
            sites.push(RenameSite {
                start,
                end,
                is_def: true,
                is_pun: false,
            });
        }
    }
}

fn collect_ref_rename_edits(
    ctx: &EditPlanCtx<'_>,
    targets: &BTreeSet<DefId>,
    old_ident: &str,
    new: &str,
    edits: &mut Vec<(usize, usize, String)>,
    sites: &mut Vec<RenameSite>,
    seen: &mut BTreeSet<(usize, usize)>,
) {
    for (eid, res) in ctx.resolved.expr_resolutions() {
        if !expr_ref_matches_targets(ctx, eid, res, targets) {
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
    crate::agent_edit_member::collect_member_rename_edits(
        ctx, targets, old_ident, new, edits, sites, seen,
    );
    collect_pun_and_struct_import_edits(ctx, targets, old_ident, new, edits, sites, seen);
    for (tid, res) in ctx.resolved.type_resolutions() {
        if resolution_matches_defs(res, ctx.resolved, targets)
            && let Some(sp) = ctx.arena.type_span(tid)
            && let Some((start, end)) = last_path_ident_span(
                ctx.source,
                sp.start.as_usize(),
                sp.end.as_usize(),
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
    for (pid, res) in ctx.resolved.pat_resolutions() {
        if resolution_matches_defs(res, ctx.resolved, targets)
            && let Some(sp) = ctx.arena.pat_span(pid)
            && let Some((start, end)) = last_path_ident_span(
                ctx.source,
                sp.start.as_usize(),
                sp.end.as_usize(),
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

fn expr_ref_matches_targets(
    ctx: &EditPlanCtx<'_>,
    eid: ExprId,
    res: &Resolution,
    targets: &BTreeSet<DefId>,
) -> bool {
    match ctx.arena.expr(eid) {
        Some(Expr::Field { receiver, .. } | Expr::SafeField { receiver, .. }) => {
            if matches!(
                ctx.resolved.expr_resolution(*receiver),
                Some(Resolution::UnitQual(_))
            ) {
                resolution_matches_defs(res, ctx.resolved, targets)
            } else {
                matches!(
                    ctx.selected_call_state(eid),
                    SelectedCallState::Local(sel) if targets.contains(&sel)
                )
            }
        }
        Some(
            Expr::MethodCall { .. }
            | Expr::MutMethodCall { .. }
            | Expr::InfixCall { .. }
            | Expr::Call { .. },
        ) => match ctx.selected_call_state(eid) {
            SelectedCallState::Local(sel) => targets.contains(&sel),
            SelectedCallState::External => false,
            SelectedCallState::Unresolved => resolution_matches_defs(res, ctx.resolved, targets),
        },
        _ => match ctx.selected_call_state(eid) {
            SelectedCallState::Local(sel) => targets.contains(&sel),
            SelectedCallState::External => false,
            SelectedCallState::Unresolved => resolution_matches_defs(res, ctx.resolved, targets),
        },
    }
}

fn collect_pun_and_struct_import_edits(
    ctx: &EditPlanCtx<'_>,
    targets: &BTreeSet<DefId>,
    old_ident: &str,
    new: &str,
    edits: &mut Vec<(usize, usize, String)>,
    sites: &mut Vec<RenameSite>,
    seen: &mut BTreeSet<(usize, usize)>,
) {
    let renaming_type = targets.iter().any(|&id| {
        ctx.resolved
            .def(id)
            .is_some_and(|info| matches!(info.kind, DefKind::Struct | DefKind::Type))
    });
    for d in ctx.decls {
        let inner = unwrap_annotated(ctx.arena, d.decl_id);
        if renaming_type
            && let Some(Decl::Method { receiver, .. }) = ctx.arena.decl(inner)
            && ctx.interner.resolve_or_empty(*receiver) == old_ident
            && let Some(span) = ctx.arena.decl_span(inner)
            && let Some(slice) = ctx.source.get(span.start.as_usize()..span.end.as_usize())
            && let Some(dot) = slice.find('.')
            && let Some(rel) = find_ident_offset(&slice[..dot], old_ident)
        {
            let start = span.start.as_usize() + rel;
            let end = start + old_ident.len();
            if seen.insert((start, end)) {
                push_valid_edit(ctx.source, start, end, new.to_owned(), edits);
                sites.push(RenameSite {
                    start,
                    end,
                    is_def: false,
                    is_pun: false,
                });
            }
        }
        if let Some(Decl::Struct { fields, .. }) = ctx.arena.decl(inner) {
            for (idx, field) in fields.iter().enumerate() {
                if let StructField::Import { span, .. } = field
                    && ctx
                        .resolved
                        .struct_import_resolution(inner, idx)
                        .is_some_and(|r| resolution_matches_defs(r, ctx.resolved, targets))
                    && let Some((start, end)) = last_path_ident_span(
                        ctx.source,
                        span.start.as_usize(),
                        span.end.as_usize(),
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
        let mut exprs = Vec::new();
        collect_decl_exprs_iter(ctx.arena, d.decl_id, &mut exprs);
        for eid in exprs {
            collect_expr_pun_renames(ctx, eid, targets, new, edits, sites, seen);
        }
    }
}

fn collect_expr_pun_renames(
    ctx: &EditPlanCtx<'_>,
    eid: ExprId,
    targets: &BTreeSet<DefId>,
    new: &str,
    edits: &mut Vec<(usize, usize, String)>,
    sites: &mut Vec<RenameSite>,
    seen: &mut BTreeSet<(usize, usize)>,
) {
    match ctx.arena.expr(eid) {
        Some(Expr::Record(fields)) => {
            for (idx, f) in fields.iter().enumerate() {
                if f.value.is_none()
                    && ctx
                        .resolved
                        .record_field_pun_resolution(eid, idx)
                        .is_some_and(|r| resolution_matches_defs(r, ctx.resolved, targets))
                {
                    push_pun_expand_edit(ctx.source, f.span, new, edits, sites, seen);
                }
            }
        }
        Some(
            Expr::Call { args, .. }
            | Expr::MethodCall { args, .. }
            | Expr::MutMethodCall { args, .. }
            | Expr::WithFacet { args, .. },
        ) => {
            for (idx, a) in args.iter().enumerate() {
                if a.value.is_none()
                    && a.label.is_some()
                    && ctx
                        .resolved
                        .call_arg_pun_resolution(eid, idx)
                        .is_some_and(|r| resolution_matches_defs(r, ctx.resolved, targets))
                {
                    push_pun_expand_edit(ctx.source, a.span, new, edits, sites, seen);
                }
            }
        }
        _ => {}
    }
}

fn push_pun_expand_edit(
    source: &str,
    span: Span,
    new: &str,
    edits: &mut Vec<(usize, usize, String)>,
    sites: &mut Vec<RenameSite>,
    seen: &mut BTreeSet<(usize, usize)>,
) {
    let Some(slice) = source.get(span.start.as_usize()..span.end.as_usize()) else {
        return;
    };
    let Some(colon_rel) = slice.find(':') else {
        return;
    };
    let pos = span.start.as_usize() + colon_rel + 1;
    if seen.insert((pos, pos)) {
        push_valid_edit(source, pos, pos, format!(" {new}"), edits);
        sites.push(RenameSite {
            start: pos,
            end: pos,
            is_def: false,
            is_pun: true,
        });
    }
}

pub(crate) fn select_decl_for_edit<'a>(
    decls: &'a [DeclEntry],
    selector: &str,
) -> Result<&'a DeclEntry, DriverError> {
    let trimmed = selector.trim();
    if trimmed.starts_with('#') {
        return resolve_handle(decls, trimmed);
    }
    let matches: Vec<&DeclEntry> = decls.iter().filter(|d| d.name == trimmed).collect();
    match matches.as_slice() {
        [only] => Ok(only),
        [] => Err(DriverError::Runtime(format!(
            "declaration `{trimmed}` not found"
        ))),
        many => {
            let handles: Vec<&str> = many.iter().map(|d| d.short_handle.as_str()).collect();
            Err(DriverError::Runtime(format!(
                "declaration `{trimmed}` is overloaded; specify handle: {}",
                handles.join(", ")
            )))
        }
    }
}

pub(crate) fn find_ident_span_in(source: &str, span: Span, ident: &str) -> Option<(usize, usize)> {
    let s = span.start.0 as usize;
    let e = span.end.0 as usize;
    if span.is_synthetic() || e > source.len() || s >= e {
        return None;
    }
    let slice = source.get(s..e)?;
    let rel = find_ident_offset(slice, ident)?;
    Some((s + rel, s + rel + ident.len()))
}

pub(crate) fn find_method_def_ident_span(
    source: &str,
    span: Span,
    method: &str,
) -> Option<(usize, usize)> {
    let s = span.start.0 as usize;
    let e = span.end.0 as usize;
    let slice = source.get(s..e)?;
    let dot_rel = slice.find('.')?;
    let rel = find_ident_offset(&slice[dot_rel + 1..], method)?;
    let start = s + dot_rel + 1 + rel;
    Some((start, start + method.len()))
}

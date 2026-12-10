//! Workspace-aware multi-unit query execution and semantic port-use scanning
//! backing [`crate::agent_query`].

use std::collections::BTreeSet;
use std::path::Path;

use zed_check::TypedUnit;
use zed_intern::Interner;
use zed_resolve::{DefId, DefKind, Resolution, ResolvedUnit};
use zed_span::{FileId, SourceFile, Span};
use zed_syntax::ast::{AstArena, Decl, Expr, ExprId, Stmt};

use crate::DriverError;
use crate::agent_ast_walk::{
    WalkItem, collect_decl_exprs_iter, push_decl_children, push_expr_children, push_stmt_children,
};
use crate::agent_handles::{DeclEntry, extract_decl_entries, resolve_handle, unwrap_annotated};
use crate::agent_json::hash_source_hex;
use crate::agent_query::{
    enclosing_decl_name, expr_name, pat_name, resolution_matches_defs, sort_hits, type_name,
};
use crate::agent_query_render::{
    QueryHit, QueryMode, QueryOutput, expr_matches_port_sem, push_target_matches,
};
use crate::pipeline::CompiledUnit;
use crate::unit_link::compile_workspace_file_mapped;
use crate::unit_link_map::LinkedSpanMap;
use crate::workspace_loader::PackageConfig;

/// Executes `mode` over a multi-unit workspace file `path`, translating spans
/// from the linked compilation back to `path`'s original line/column positions.
pub(crate) fn query_workspace_file(
    path: &Path,
    source: &str,
    mode: &QueryMode,
) -> Result<QueryOutput, DriverError> {
    let label = path.display().to_string();
    if matches!(
        mode,
        QueryMode::TypeSig { .. } | QueryMode::ByHash(_) | QueryMode::Duplicates
    ) {
        return crate::agent_query::query_source(&label, source, mode);
    }
    let (ws, span_map) = compile_workspace_file_mapped(path, PackageConfig::default())?;
    let (Some(loaded), Some(unit), Some(map)) = (
        ws.workspace.as_ref(),
        ws.compiled.as_ref(),
        span_map.as_ref(),
    ) else {
        return crate::agent_query::query_source(&label, source, mode);
    };
    let entry_u = &loaded.units[loaded.entry_unit.index()];
    let Some(entry_sf) = loaded.sources.get(entry_u.file_id) else {
        return Err(DriverError::Runtime("missing entry source file".to_owned()));
    };
    let decls = extract_decl_entries(
        &entry_u.parsed.arena,
        &entry_u.parsed.top_decls,
        &loaded.interner,
        entry_sf,
        entry_u.source.len(),
    );
    let raw_lines: Vec<&str> = entry_u.source.lines().collect();
    let wctx = WsQueryCtx {
        unit,
        map,
        entry_fid: entry_u.file_id,
        entry_sf,
        raw_lines: &raw_lines,
        decls: &decls,
    };
    let (mode_tag, target, matched_decl, hits) = match mode {
        QueryMode::Handle(raw) => build_ws_handle_result(&decls, &raw_lines, raw)?,
        QueryMode::Refs(name) => {
            let targets = find_linked_defs_by_name(unit, name);
            (
                "refs",
                name.clone(),
                None,
                collect_ws_ref_hits(&wctx, &targets),
            )
        }
        QueryMode::Calls(name) => {
            let targets = find_linked_defs_by_name(unit, name);
            (
                "calls",
                name.clone(),
                None,
                collect_ws_call_hits(&wctx, name, &targets),
            )
        }
        QueryMode::UsesPort(port) => (
            "uses-port",
            port.clone(),
            None,
            collect_ws_port_hits(&wctx, port),
        ),
        QueryMode::TypeSig { .. } | QueryMode::ByHash(_) | QueryMode::Duplicates => {
            return crate::agent_query::query_source(&label, source, mode);
        }
    };
    Ok(QueryOutput {
        file: label,
        unit_hash: hash_source_hex(source),
        mode: mode_tag,
        target,
        matched_decl,
        hits,
    })
}

type WsHandleResult = (&'static str, String, Option<DeclEntry>, Vec<QueryHit>);

fn build_ws_handle_result(
    decls: &[DeclEntry],
    raw_lines: &[&str],
    raw: &str,
) -> Result<WsHandleResult, DriverError> {
    let entry = resolve_handle(decls, raw)?.clone();
    let snippet = raw_lines
        .get(entry.line_start.saturating_sub(1))
        .map_or_else(String::new, |s| s.trim().to_owned());
    let hit = QueryHit {
        kind: "handle",
        name: entry.name.clone(),
        enclosing_decl: Some(entry.name.clone()),
        line: entry.line_start,
        col: 1,
        span_start: entry.span.start.0,
        span_end: entry.span.end.0,
        snippet,
    };
    Ok(("handle", raw.to_owned(), Some(entry), vec![hit]))
}

struct WsQueryCtx<'a> {
    unit: &'a CompiledUnit,
    map: &'a LinkedSpanMap,
    entry_fid: FileId,
    entry_sf: &'a SourceFile,
    raw_lines: &'a [&'a str],
    decls: &'a [DeclEntry],
}

impl WsQueryCtx<'_> {
    fn map_sp(&self, sp: Span) -> Span {
        self.map.map_linked_span(sp)
    }

    fn push_hit(
        &self,
        hits: &mut Vec<QueryHit>,
        seen: &mut BTreeSet<(u32, u32, &'static str)>,
        kind: &'static str,
        name: &str,
        enclosing_decl: Option<String>,
        span: Span,
    ) {
        if !seen.insert((span.start.0, span.end.0, kind)) {
            return;
        }
        let lc = self.entry_sf.line_col(span.start);
        let line = lc.line as usize;
        let snippet = self
            .raw_lines
            .get(line.saturating_sub(1))
            .map_or_else(String::new, |s| s.trim().to_owned());
        hits.push(QueryHit {
            kind,
            name: name.to_owned(),
            enclosing_decl,
            line,
            col: lc.col as usize,
            span_start: span.start.0,
            span_end: span.end.0,
            snippet,
        });
    }
}

fn find_linked_defs_by_name(unit: &CompiledUnit, name: &str) -> BTreeSet<DefId> {
    let method_parts = name.split_once('.');
    let mut out = BTreeSet::new();
    for (def_id, info) in unit.staged.resolved.defs.iter_enumerated() {
        let raw = unit.interner.resolve_or_empty(info.name);
        let unmangled = strip_unit_mangle(raw);
        let matched = match (method_parts, info.kind) {
            (Some((rq, mq)), DefKind::Method { receiver }) => {
                strip_unit_mangle(unit.interner.resolve_or_empty(receiver)) == rq && unmangled == mq
            }
            (Some(_), _) => false,
            (None, _) => raw == name || unmangled == name,
        };
        if matched {
            out.insert(def_id);
        }
    }
    out
}

pub(crate) fn strip_unit_mangle(raw: &str) -> &str {
    let Some(rest) = raw.strip_prefix("__zed_u") else {
        return raw;
    };
    let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
    let after = &rest[digits..];
    if let Some(s) = after.strip_prefix("_pub_") {
        s
    } else if let Some(s) = after.strip_prefix("_loc_") {
        s
    } else {
        raw
    }
}

fn collect_ws_ref_hits(wctx: &WsQueryCtx<'_>, targets: &BTreeSet<DefId>) -> Vec<QueryHit> {
    let arena = &wctx.unit.staged.parsed.arena;
    let resolved = &wctx.unit.staged.resolved;
    let typed = &wctx.unit.staged.typed;
    let mut hits = Vec::new();
    let mut seen = BTreeSet::new();
    let mut push_mapped = |kind: &'static str, raw_name: &str, raw_sp: Span| {
        let sp = wctx.map_sp(raw_sp);
        if sp.file == wctx.entry_fid && !sp.is_synthetic() {
            let n = strip_unit_mangle(raw_name);
            wctx.push_hit(
                &mut hits,
                &mut seen,
                kind,
                n,
                enclosing_decl_name(wctx.decls, sp),
                sp,
            );
        }
    };
    for &def_id in targets {
        if let Some(info) = resolved.def(def_id) {
            push_mapped(
                "def",
                wctx.unit.interner.resolve_or_empty(info.name),
                info.span,
            );
        }
    }
    for (eid, res) in resolved.expr_resolutions() {
        let matched = match arena.expr(eid) {
            Some(Expr::Field { .. } | Expr::SafeField { .. }) => typed
                .selected_call(eid)
                .is_some_and(|sel| targets.contains(&sel)),
            Some(Expr::MethodCall { .. } | Expr::InfixCall { .. }) => {
                match typed.selected_call(eid) {
                    Some(sel) => targets.contains(&sel),
                    None => resolution_matches_defs(res, resolved, targets),
                }
            }
            _ => resolution_matches_defs(res, resolved, targets),
        };
        if matched && let Some(raw_sp) = arena.expr_span(eid) {
            push_mapped(
                "expr_ref",
                expr_name(arena, eid, &wctx.unit.interner),
                raw_sp,
            );
        }
    }
    for (tid, res) in resolved.type_resolutions() {
        if resolution_matches_defs(res, resolved, targets)
            && let Some(raw_sp) = arena.type_span(tid)
        {
            push_mapped(
                "type_ref",
                type_name(arena, tid, &wctx.unit.interner),
                raw_sp,
            );
        }
    }
    for (pid, res) in resolved.pat_resolutions() {
        if resolution_matches_defs(res, resolved, targets)
            && let Some(raw_sp) = arena.pat_span(pid)
        {
            push_mapped("pat_ref", pat_name(arena, pid, &wctx.unit.interner), raw_sp);
        }
    }
    sort_hits(&mut hits);
    hits
}

fn collect_ws_call_hits(
    wctx: &WsQueryCtx<'_>,
    target_name: &str,
    targets: &BTreeSet<DefId>,
) -> Vec<QueryHit> {
    let arena = &wctx.unit.staged.parsed.arena;
    let resolved = &wctx.unit.staged.resolved;
    let typed = &wctx.unit.staged.typed;
    let mut hits = Vec::new();
    let mut seen = BTreeSet::new();
    for &did in &wctx.unit.staged.parsed.top_decls {
        let Some(dsp) = arena.decl_span(did).map(|s| wctx.map_sp(s)) else {
            continue;
        };
        if dsp.file != wctx.entry_fid {
            continue;
        }
        let enc_name = enclosing_decl_name(wctx.decls, dsp);
        let decl_def = resolved.decl_def(unwrap_annotated(arena, did));
        let in_target = enc_name.as_deref() == Some(target_name)
            || decl_def.is_some_and(|id| targets.contains(&id));
        let mut exprs = Vec::new();
        collect_decl_exprs_iter(arena, did, &mut exprs);
        for eid in exprs {
            let Some(sp) = arena.expr_span(eid).map(|s| wctx.map_sp(s)) else {
                continue;
            };
            if sp.file != wctx.entry_fid || sp.is_synthetic() {
                continue;
            }
            let Some((cname, cdef)) =
                resolve_ws_call(arena, resolved, typed, &wctx.unit.interner, eid)
            else {
                continue;
            };
            let clean = strip_unit_mangle(&cname).to_owned();
            let hits_target = cdef.is_some_and(|d| targets.contains(&d))
                || (cdef.is_none() && clean == target_name);
            if hits_target {
                wctx.push_hit(
                    &mut hits,
                    &mut seen,
                    "incoming_call",
                    &clean,
                    enc_name.clone(),
                    sp,
                );
            }
            if in_target {
                wctx.push_hit(
                    &mut hits,
                    &mut seen,
                    "outgoing_call",
                    &clean,
                    enc_name.clone(),
                    sp,
                );
            }
        }
    }
    sort_hits(&mut hits);
    hits
}

fn resolve_ws_call(
    arena: &AstArena,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
    eid: ExprId,
) -> Option<(String, Option<DefId>)> {
    let selected = typed.selected_call(eid);
    match arena.expr(eid)? {
        Expr::Call { callee, .. } => {
            let def = selected.or_else(|| match resolved.expr_resolution(*callee)? {
                Resolution::Single(id) => Some(*id),
                _ => None,
            });
            let name = match def.and_then(|d| resolved.def(d)) {
                Some(info) => interner.resolve_or_empty(info.name).to_owned(),
                None => expr_name(arena, *callee, interner).to_owned(),
            };
            Some((name, def))
        }
        Expr::MethodCall { method, .. } => {
            Some((interner.resolve_or_empty(*method).to_owned(), selected))
        }
        Expr::InfixCall { op, .. } => Some((interner.resolve_or_empty(*op).to_owned(), selected)),
        Expr::Field { field, .. } => {
            let sel = selected?;
            let name = match resolved.def(sel) {
                Some(info) => interner.resolve_or_empty(info.name).to_owned(),
                None => interner.resolve_or_empty(*field).to_owned(),
            };
            Some((name, Some(sel)))
        }
        _ => None,
    }
}

fn collect_ws_port_hits(wctx: &WsQueryCtx<'_>, port: &str) -> Vec<QueryHit> {
    let arena = &wctx.unit.staged.parsed.arena;
    let mut hits = Vec::new();
    let mut seen = BTreeSet::new();
    for &did in &wctx.unit.staged.parsed.top_decls {
        let Some(dsp) = arena.decl_span(did).map(|s| wctx.map_sp(s)) else {
            continue;
        };
        if dsp.file != wctx.entry_fid {
            continue;
        }
        let enc = enclosing_decl_name(wctx.decls, dsp);
        let mut work = vec![WalkItem::Decl(did)];
        while let Some(item) = work.pop() {
            match item {
                WalkItem::Decl(d) => {
                    if let Some(Decl::Push { target, value }) = arena.decl(d) {
                        if push_target_matches(target, &wctx.unit.interner, port)
                            && let Some(sp) = arena.decl_span(d).map(|s| wctx.map_sp(s))
                            && sp.file == wctx.entry_fid
                        {
                            wctx.push_hit(&mut hits, &mut seen, "port_push", port, enc.clone(), sp);
                        }
                        work.push(WalkItem::Expr(*value));
                    } else {
                        push_decl_children(arena, d, &mut work);
                    }
                }
                WalkItem::Stmt(sid) => {
                    if let Some(Stmt::Push { target, value }) = arena.stmt(sid) {
                        if push_target_matches(target, &wctx.unit.interner, port)
                            && let Some(sp) = arena.stmt_span(sid).map(|s| wctx.map_sp(s))
                            && sp.file == wctx.entry_fid
                        {
                            wctx.push_hit(&mut hits, &mut seen, "port_push", port, enc.clone(), sp);
                        }
                        work.push(WalkItem::Expr(*value));
                    } else {
                        push_stmt_children(arena, sid, &mut work);
                    }
                }
                WalkItem::Expr(eid) => {
                    if let Some(sp) = arena.expr_span(eid).map(|s| wctx.map_sp(s))
                        && sp.file == wctx.entry_fid
                        && expr_matches_port_sem(
                            arena,
                            did,
                            &wctx.unit.staged.resolved,
                            &wctx.unit.staged.typed,
                            &wctx.unit.interner,
                            eid,
                            port,
                        )
                    {
                        wctx.push_hit(&mut hits, &mut seen, "port_ref", port, enc.clone(), sp);
                    }
                    push_expr_children(arena, eid, &mut work);
                }
            }
        }
    }
    sort_hits(&mut hits);
    hits
}

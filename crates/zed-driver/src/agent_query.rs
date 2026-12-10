//! Iterative AST/resolver/checker structural query engine (`zedc query`)
//! supporting `--refs`, `--calls`, `--uses-port`, and `--handle` over canonical `.zed`.

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

use zed_check::TypedUnit;
use zed_intern::Interner;
use zed_resolve::{DefId, DefKind, Resolution, ResolvedUnit};
use zed_span::{SourceFile, Span};
use zed_syntax::ast::{AstArena, Decl, DeclId, Expr, ExprId, Stmt};

use crate::agent_ast_walk::{
    WalkItem, collect_decl_exprs_iter, push_decl_children, push_expr_children, push_stmt_children,
};
use crate::agent_handles::{DeclEntry, extract_decl_entries, resolve_handle, unwrap_annotated};
use crate::agent_json::hash_source_hex;
pub use crate::agent_query_render::{QueryHit, QueryMode, QueryOutput, render_query};
pub(crate) use crate::agent_query_render::{
    enclosing_decl_name, expr_matches_port_sem, expr_name, pat_name, push_target_matches,
    sort_hits, type_name,
};
use crate::agent_query_sem::try_query_semantic_source;
use crate::agent_query_ws::query_workspace_file;
use crate::pipeline::{CompileConfig, compile_source};
use crate::workspace_fs::{discover_package_root, source_has_imports};
use crate::{DriverError, io_err};

struct QueryCtx<'a> {
    arena: &'a AstArena,
    decls: &'a [DeclEntry],
    resolved: &'a ResolvedUnit,
    typed: &'a TypedUnit,
    interner: &'a Interner,
    sf: &'a SourceFile,
    raw_lines: &'a [&'a str],
    user_len: usize,
}

/// Executes a resolved structural query against `path`, automatically using
/// multi-unit workspace compilation when `path` belongs to a `zed.manifest`
/// package or contains `import` declarations.
pub fn query_file(path: &Path, mode: &QueryMode) -> Result<QueryOutput, DriverError> {
    let source = fs::read_to_string(path).map_err(io_err)?;
    if discover_package_root(path).is_some() || source_has_imports(&source) {
        return query_workspace_file(path, &source, mode);
    }
    query_source(&path.display().to_string(), &source, mode)
}

/// Executes a resolved structural query against canonical `.zed` `source`.
pub fn query_source(
    file_name: &str,
    source: &str,
    mode: &QueryMode,
) -> Result<QueryOutput, DriverError> {
    if let Some(res) = try_query_semantic_source(file_name, source, mode) {
        return res;
    }
    let unit = compile_source(file_name, source, CompileConfig::default())?;
    let Some(sf) = unit.sources.get(unit.file_id) else {
        return Err(DriverError::Runtime("missing source file entry".to_owned()));
    };
    let decls = extract_decl_entries(
        &unit.staged.parsed.arena,
        &unit.staged.parsed.top_decls,
        &unit.interner,
        sf,
        source.len(),
    );
    let raw_lines: Vec<&str> = source.lines().collect();
    let ctx = QueryCtx {
        arena: &unit.staged.parsed.arena,
        decls: &decls,
        resolved: &unit.staged.resolved,
        typed: &unit.staged.typed,
        interner: &unit.interner,
        sf,
        raw_lines: &raw_lines,
        user_len: source.len(),
    };
    let (mode_tag, target, matched_decl, hits) = run_query_mode(&ctx, &decls, &raw_lines, mode)?;
    Ok(QueryOutput {
        file: file_name.to_owned(),
        unit_hash: hash_source_hex(source),
        mode: mode_tag,
        target,
        matched_decl,
        hits,
    })
}

type QueryModeResult = (&'static str, String, Option<DeclEntry>, Vec<QueryHit>);

fn run_query_mode(
    ctx: &QueryCtx<'_>,
    decls: &[DeclEntry],
    raw_lines: &[&str],
    mode: &QueryMode,
) -> Result<QueryModeResult, DriverError> {
    match mode {
        QueryMode::Handle(raw) => {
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
            Ok(("handle", raw.clone(), Some(entry), vec![hit]))
        }
        QueryMode::Refs(name) => {
            let targets = find_defs_by_name(ctx.resolved, ctx.interner, name, ctx.user_len);
            Ok(("refs", name.clone(), None, collect_ref_hits(ctx, &targets)))
        }
        QueryMode::Calls(name) => {
            let targets = find_defs_by_name(ctx.resolved, ctx.interner, name, ctx.user_len);
            Ok((
                "calls",
                name.clone(),
                None,
                collect_call_hits(ctx, name, &targets),
            ))
        }
        QueryMode::UsesPort(port) => Ok((
            "uses-port",
            port.clone(),
            None,
            collect_port_hits(ctx, port),
        )),
        QueryMode::TypeSig { .. } | QueryMode::ByHash(_) | QueryMode::Duplicates => Err(
            DriverError::Runtime("semantic query handled earlier".to_owned()),
        ),
    }
}

pub(crate) fn find_defs_by_name(
    resolved: &ResolvedUnit,
    interner: &Interner,
    name: &str,
    user_byte_len: usize,
) -> BTreeSet<DefId> {
    let method_parts = name.split_once('.');
    let mut top = BTreeSet::new();
    let mut locals = BTreeSet::new();
    for (def_id, info) in resolved.defs.iter_enumerated() {
        let resolved_name = interner.resolve_or_empty(info.name);
        let in_user = info.span.is_synthetic() || (info.span.start.0 as usize) < user_byte_len;
        if !in_user {
            continue;
        }
        let matched = match (method_parts, info.kind) {
            (Some((rq, mq)), DefKind::Method { receiver }) => {
                interner.resolve_or_empty(receiver) == rq && resolved_name == mq
            }
            (Some(_), _) => false,
            (None, _) => resolved_name == name,
        };
        if matched {
            if info.is_top {
                top.insert(def_id);
            } else {
                locals.insert(def_id);
            }
        }
    }
    if top.is_empty() { locals } else { top }
}

pub(crate) fn resolution_matches_defs(
    res: &Resolution,
    resolved: &ResolvedUnit,
    targets: &BTreeSet<DefId>,
) -> bool {
    match res {
        Resolution::Single(id) => targets.contains(id),
        Resolution::Overload(os_id)
        | Resolution::Ufcs {
            candidates: os_id, ..
        } => resolved
            .overload_set(*os_id)
            .is_some_and(|os| os.candidates.iter().any(|c| targets.contains(c))),
        Resolution::UnitQual(_) | Resolution::Error => false,
    }
}

fn collect_ref_hits(ctx: &QueryCtx<'_>, targets: &BTreeSet<DefId>) -> Vec<QueryHit> {
    let mut hits = Vec::new();
    let mut seen: BTreeSet<(u32, u32, &'static str)> = BTreeSet::new();
    for &def_id in targets {
        if let Some(info) = ctx.resolved.def(def_id)
            && is_user_span(info.span, ctx.user_len)
        {
            let name = ctx.interner.resolve_or_empty(info.name);
            let enc = enclosing_decl_name(ctx.decls, info.span);
            push_hit(ctx, &mut hits, &mut seen, "def", name, enc, info.span);
        }
    }
    for (eid, res) in ctx.resolved.expr_resolutions() {
        if expr_ref_hit_matches(ctx, eid, res, targets)
            && let Some(span) = ctx.arena.expr_span(eid)
            && is_user_span(span, ctx.user_len)
        {
            let name = expr_name(ctx.arena, eid, ctx.interner);
            let enc = enclosing_decl_name(ctx.decls, span);
            push_hit(ctx, &mut hits, &mut seen, "expr_ref", name, enc, span);
        }
    }
    for (tid, res) in ctx.resolved.type_resolutions() {
        if resolution_matches_defs(res, ctx.resolved, targets)
            && let Some(span) = ctx.arena.type_span(tid)
            && is_user_span(span, ctx.user_len)
        {
            let name = type_name(ctx.arena, tid, ctx.interner);
            let enc = enclosing_decl_name(ctx.decls, span);
            push_hit(ctx, &mut hits, &mut seen, "type_ref", name, enc, span);
        }
    }
    for (pid, res) in ctx.resolved.pat_resolutions() {
        if resolution_matches_defs(res, ctx.resolved, targets)
            && let Some(span) = ctx.arena.pat_span(pid)
            && is_user_span(span, ctx.user_len)
        {
            let name = pat_name(ctx.arena, pid, ctx.interner);
            let enc = enclosing_decl_name(ctx.decls, span);
            push_hit(ctx, &mut hits, &mut seen, "pat_ref", name, enc, span);
        }
    }
    sort_hits(&mut hits);
    hits
}

fn collect_call_hits(
    ctx: &QueryCtx<'_>,
    target_name: &str,
    targets: &BTreeSet<DefId>,
) -> Vec<QueryHit> {
    let mut hits = Vec::new();
    let mut seen = BTreeSet::new();
    for d in ctx.decls {
        let mut exprs = Vec::new();
        collect_decl_exprs_iter(ctx.arena, d.decl_id, &mut exprs);
        let decl_def = ctx
            .resolved
            .decl_def(unwrap_annotated(ctx.arena, d.decl_id));
        let in_target_decl =
            d.name == target_name || decl_def.is_some_and(|id| targets.contains(&id));
        for eid in exprs {
            let Some(span) = ctx.arena.expr_span(eid) else {
                continue;
            };
            if !is_user_span(span, ctx.user_len) {
                continue;
            }
            let Some((callee_name, callee_def)) = resolve_call_site(ctx, eid) else {
                continue;
            };
            let hits_target = callee_def.is_some_and(|def| targets.contains(&def))
                || (callee_def.is_none() && callee_name == target_name);
            if hits_target {
                let enc = Some(d.name.clone());
                push_hit(
                    ctx,
                    &mut hits,
                    &mut seen,
                    "incoming_call",
                    &callee_name,
                    enc,
                    span,
                );
            }
            if in_target_decl {
                let enc = Some(d.name.clone());
                push_hit(
                    ctx,
                    &mut hits,
                    &mut seen,
                    "outgoing_call",
                    &callee_name,
                    enc,
                    span,
                );
            }
        }
    }
    sort_hits(&mut hits);
    hits
}

fn resolve_call_site(ctx: &QueryCtx<'_>, eid: ExprId) -> Option<(String, Option<DefId>)> {
    let selected = ctx.typed.selected_call(eid);
    match ctx.arena.expr(eid)? {
        Expr::Call { callee, .. } => {
            let def = selected.or_else(|| single_def(ctx.resolved.expr_resolution(*callee)));
            let name = match def.and_then(|d| ctx.resolved.def(d)) {
                Some(info) => ctx.interner.resolve_or_empty(info.name).to_owned(),
                None => expr_name(ctx.arena, *callee, ctx.interner).to_owned(),
            };
            Some((name, def))
        }
        Expr::MethodCall { method, .. } => {
            Some((ctx.interner.resolve_or_empty(*method).to_owned(), selected))
        }
        Expr::InfixCall { op, .. } => {
            Some((ctx.interner.resolve_or_empty(*op).to_owned(), selected))
        }
        Expr::Field { field, .. } => {
            let sel = selected?;
            let name = match ctx.resolved.def(sel) {
                Some(info) => ctx.interner.resolve_or_empty(info.name).to_owned(),
                None => ctx.interner.resolve_or_empty(*field).to_owned(),
            };
            Some((name, Some(sel)))
        }
        _ => None,
    }
}

fn single_def(res: Option<&Resolution>) -> Option<DefId> {
    match res? {
        Resolution::Single(id) => Some(*id),
        _ => None,
    }
}

fn collect_port_hits(ctx: &QueryCtx<'_>, port: &str) -> Vec<QueryHit> {
    let mut hits = Vec::new();
    let mut seen = BTreeSet::new();
    for d in ctx.decls {
        let tgt = PortWalkTarget {
            decl_id: d.decl_id,
            decl_name: &d.name,
            port,
        };
        let mut work = vec![WalkItem::Decl(d.decl_id)];
        while let Some(item) = work.pop() {
            step_port_item(ctx, &tgt, item, &mut work, &mut hits, &mut seen);
        }
    }
    sort_hits(&mut hits);
    hits
}

struct PortWalkTarget<'a> {
    decl_id: DeclId,
    decl_name: &'a str,
    port: &'a str,
}

fn step_port_item(
    ctx: &QueryCtx<'_>,
    tgt: &PortWalkTarget<'_>,
    item: WalkItem,
    work: &mut Vec<WalkItem>,
    hits: &mut Vec<QueryHit>,
    seen: &mut BTreeSet<(u32, u32, &'static str)>,
) {
    match item {
        WalkItem::Decl(did) => {
            if let Some(Decl::Push { target, value }) = ctx.arena.decl(did) {
                let span = ctx.arena.decl_span(did).unwrap_or_else(Span::synthetic);
                if push_target_matches(target, ctx.interner, tgt.port)
                    && is_user_span(span, ctx.user_len)
                {
                    push_hit(
                        ctx,
                        hits,
                        seen,
                        "port_push",
                        tgt.port,
                        Some(tgt.decl_name.to_owned()),
                        span,
                    );
                }
                work.push(WalkItem::Expr(*value));
            } else {
                push_decl_children(ctx.arena, did, work);
            }
        }
        WalkItem::Stmt(sid) => {
            if let Some(Stmt::Push { target, value }) = ctx.arena.stmt(sid) {
                let span = ctx.arena.stmt_span(sid).unwrap_or_else(Span::synthetic);
                if push_target_matches(target, ctx.interner, tgt.port)
                    && is_user_span(span, ctx.user_len)
                {
                    push_hit(
                        ctx,
                        hits,
                        seen,
                        "port_push",
                        tgt.port,
                        Some(tgt.decl_name.to_owned()),
                        span,
                    );
                }
                work.push(WalkItem::Expr(*value));
            } else {
                push_stmt_children(ctx.arena, sid, work);
            }
        }
        WalkItem::Expr(eid) => {
            if let Some(span) = ctx.arena.expr_span(eid)
                && is_user_span(span, ctx.user_len)
                && expr_matches_port_sem(
                    ctx.arena,
                    tgt.decl_id,
                    ctx.resolved,
                    ctx.typed,
                    ctx.interner,
                    eid,
                    tgt.port,
                )
            {
                push_hit(
                    ctx,
                    hits,
                    seen,
                    "port_ref",
                    tgt.port,
                    Some(tgt.decl_name.to_owned()),
                    span,
                );
            }
            push_expr_children(ctx.arena, eid, work);
        }
    }
}

fn expr_ref_hit_matches(
    ctx: &QueryCtx<'_>,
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
                ctx.typed
                    .selected_call(eid)
                    .is_some_and(|sel| targets.contains(&sel))
            }
        }
        Some(Expr::MethodCall { .. } | Expr::InfixCall { .. } | Expr::Call { .. }) => {
            match ctx.typed.selected_call(eid) {
                Some(sel) => targets.contains(&sel),
                None => resolution_matches_defs(res, ctx.resolved, targets),
            }
        }
        _ => resolution_matches_defs(res, ctx.resolved, targets),
    }
}

fn is_user_span(span: Span, user_len: usize) -> bool {
    !span.is_synthetic() && (span.start.0 as usize) < user_len
}

fn push_hit(
    ctx: &QueryCtx<'_>,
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
    let lc = ctx.sf.line_col(span.start);
    let line = lc.line as usize;
    let col = lc.col as usize;
    let snippet = ctx
        .raw_lines
        .get(line.saturating_sub(1))
        .map_or_else(String::new, |s| s.trim().to_owned());
    hits.push(QueryHit {
        kind,
        name: name.to_owned(),
        enclosing_decl,
        line,
        col,
        span_start: span.start.0,
        span_end: span.end.0,
        snippet,
    });
}

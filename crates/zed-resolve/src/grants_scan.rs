//! Iterative AST capability and call-edge scanner backing [`crate::grants`].

use zed_intern::{StringInterner, SymId};
use zed_span::Span;
use zed_syntax::ast::{
    Annot, AstArena, CallArg, Decl, DeclId, Expr, ExprId, Stmt, StmtId, StructField,
};

use crate::grants::DirectCapabilityUse;
use crate::lookup::{ResolvedWorkspace, UnitResolution};
use crate::manifest::Capability;
use crate::manifest_parse::unescape_zed_string;
use crate::model::{DefId, DefKind, Resolution};

enum ScanWork {
    Decl(DeclId),
    Stmt(StmtId),
    Expr(ExprId),
}

/// Scans a single unit's AST iteratively and returns all direct capability demands
/// keyed by top-level declaration name.
#[must_use]
pub fn scan_unit_direct_capabilities(
    arena: &AstArena,
    top_decls: &[DeclId],
    interner: &StringInterner,
) -> Vec<(String, DirectCapabilityUse)> {
    let mut out = Vec::new();
    for &raw_id in top_decls {
        let mut annots = Vec::new();
        let inner = unwrap_decl_annots(arena, raw_id, &mut annots);
        let decl_name = decl_display_name(arena, inner, interner);
        let mut caps = Vec::new();
        for annot in &annots {
            collect_annot_caps(annot, arena, interner, &mut caps);
        }
        collect_decl_subtree(
            arena,
            inner,
            interner,
            None,
            None,
            &mut caps,
            &mut Vec::new(),
        );
        for c in caps {
            out.push((decl_name.clone(), c));
        }
    }
    out
}

pub(crate) fn collect_decl_subtree(
    arena: &AstArena,
    root: DeclId,
    interner: &StringInterner,
    unit_res: Option<&UnitResolution>,
    workspace: Option<&ResolvedWorkspace>,
    caps: &mut Vec<DirectCapabilityUse>,
    callees: &mut Vec<DefId>,
) {
    let mut work = vec![ScanWork::Decl(root)];
    while let Some(item) = work.pop() {
        match item {
            ScanWork::Decl(id) => step_scan_decl(arena, id, interner, caps, &mut work),
            ScanWork::Stmt(id) => step_scan_stmt(arena, id, interner, caps, &mut work),
            ScanWork::Expr(id) => {
                step_scan_expr(
                    arena, id, interner, unit_res, workspace, caps, callees, &mut work,
                );
            }
        }
    }
}

fn step_scan_decl(
    arena: &AstArena,
    id: DeclId,
    interner: &StringInterner,
    caps: &mut Vec<DirectCapabilityUse>,
    work: &mut Vec<ScanWork>,
) {
    let Some(decl) = arena.decl(id) else {
        return;
    };
    let span = arena.decl_span(id).unwrap_or_else(Span::synthetic);
    match decl {
        Decl::Annotated { annots, decl } => {
            for a in annots {
                collect_annot_caps(a, arena, interner, caps);
            }
            work.push(ScanWork::Decl(*decl));
        }
        Decl::UnitAnnot(a) => collect_annot_caps(a, arena, interner, caps),
        Decl::Function { params, body, .. } | Decl::Method { params, body, .. } => {
            work.push(ScanWork::Expr(*body));
            for p in params {
                if let Some(d) = p.default {
                    work.push(ScanWork::Expr(d));
                }
            }
        }
        Decl::Bind { value, .. } | Decl::Expr(value) => work.push(ScanWork::Expr(*value)),
        Decl::Push { target, value } => {
            check_push_target_cap(&target.path, target.port, span, interner, caps);
            work.push(ScanWork::Expr(*value));
        }
        Decl::Struct { fields, .. } => {
            for field in fields {
                if let StructField::Typed {
                    default: Some(expr_id),
                    ..
                } = field
                {
                    work.push(ScanWork::Expr(*expr_id));
                }
            }
        }
        Decl::TypeAlias { .. } | Decl::Import { .. } | Decl::Signature { .. } | Decl::Error => {}
    }
}

fn step_scan_stmt(
    arena: &AstArena,
    id: StmtId,
    interner: &StringInterner,
    caps: &mut Vec<DirectCapabilityUse>,
    work: &mut Vec<ScanWork>,
) {
    let Some(stmt) = arena.stmt(id) else {
        return;
    };
    let span = arena.stmt_span(id).unwrap_or_else(Span::synthetic);
    match stmt {
        Stmt::Bind { value, .. } | Stmt::Expr(value) => work.push(ScanWork::Expr(*value)),
        Stmt::Return(exprs) => {
            for &e in exprs {
                work.push(ScanWork::Expr(e));
            }
        }
        Stmt::Push { target, value } => {
            check_push_target_cap(&target.path, target.port, span, interner, caps);
            work.push(ScanWork::Expr(*value));
        }
        Stmt::Decl(d) => work.push(ScanWork::Decl(*d)),
        Stmt::Error => {}
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "iterative expression scanner records capability demands, call edges, and child work items"
)]
fn step_scan_expr(
    arena: &AstArena,
    id: ExprId,
    interner: &StringInterner,
    unit_res: Option<&UnitResolution>,
    workspace: Option<&ResolvedWorkspace>,
    caps: &mut Vec<DirectCapabilityUse>,
    callees: &mut Vec<DefId>,
    work: &mut Vec<ScanWork>,
) {
    let Some(expr) = arena.expr(id) else {
        return;
    };
    let span = arena.expr_span(id).unwrap_or_else(Span::synthetic);
    let mut shadowed_by_user = false;
    if let (Some(ures), Some(ws)) = (unit_res, workspace)
        && let Some(res) = ures.expr_resolution(id)
    {
        record_resolution_callees(res, ws, callees);
        let allow_method = matches!(expr, Expr::MethodCall { .. });
        shadowed_by_user = is_shadowed_by_user(res, ws, allow_method);
    }
    match expr {
        Expr::Name(sym) => {
            maybe_record_builtin_cap(*sym, shadowed_by_user, span, interner, caps);
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
        } => {
            maybe_record_builtin_cap(*method, shadowed_by_user, span, interner, caps);
            push_args(args, work);
            work.push(ScanWork::Expr(*receiver));
        }
        Expr::InfixCall { op, lhs, rhs } => {
            maybe_record_builtin_cap(*op, shadowed_by_user, span, interner, caps);
            work.push(ScanWork::Expr(*rhs));
            work.push(ScanWork::Expr(*lhs));
        }
        Expr::Field { receiver, field } | Expr::SafeField { receiver, field } => {
            if let Some(cap) = port_member_capability(interner.resolve_or_empty(*field)) {
                caps.push(DirectCapabilityUse {
                    capability: cap,
                    span,
                });
            }
            work.push(ScanWork::Expr(*receiver));
        }
        Expr::ReadFacet { receiver, facet } => {
            if let Some(cap) = facet_port_capability(interner.resolve_or_empty(*facet)) {
                caps.push(DirectCapabilityUse {
                    capability: cap,
                    span,
                });
            }
            work.push(ScanWork::Expr(*receiver));
        }
        other => push_expr_children(other, work),
    }
}

fn maybe_record_builtin_cap(
    sym: SymId,
    shadowed_by_user: bool,
    span: Span,
    interner: &StringInterner,
    caps: &mut Vec<DirectCapabilityUse>,
) {
    if !shadowed_by_user && let Some(cap) = builtin_call_capability(interner.resolve_or_empty(sym))
    {
        caps.push(DirectCapabilityUse {
            capability: cap,
            span,
        });
    }
}

fn is_shadowed_by_user(res: &Resolution, ws: &ResolvedWorkspace, allow_method: bool) -> bool {
    let is_user_def = |d: &DefId| {
        ws.defs.get(*d).is_some_and(|info| {
            !matches!(info.kind, DefKind::Prelude { .. })
                && (allow_method || !matches!(info.kind, DefKind::Method { .. }))
        })
    };
    match res {
        Resolution::Single(def_id) => is_user_def(def_id),
        Resolution::Overload(set_id) => ws.overloads.get(*set_id).is_some_and(|set| {
            !set.candidates.is_empty() && set.candidates.iter().all(is_user_def)
        }),
        Resolution::Ufcs { candidates, .. } => {
            !candidates.is_empty() && candidates.iter().all(is_user_def)
        }
        Resolution::UnitQual(_) | Resolution::Error => false,
    }
}

fn push_expr_children(expr: &Expr, work: &mut Vec<ScanWork>) {
    match expr {
        Expr::Call { callee, args } => {
            push_args(args, work);
            work.push(ScanWork::Expr(*callee));
        }
        Expr::Unary { operand, .. } | Expr::Is { expr: operand, .. } => {
            work.push(ScanWork::Expr(*operand));
        }
        Expr::Binary { lhs, rhs, .. }
        | Expr::Index {
            receiver: lhs,
            index: rhs,
        } => {
            work.push(ScanWork::Expr(*rhs));
            work.push(ScanWork::Expr(*lhs));
        }
        Expr::Range { start, end, .. } => {
            if let Some(e) = end {
                work.push(ScanWork::Expr(*e));
            }
            work.push(ScanWork::Expr(*start));
        }
        Expr::Tuple(items) | Expr::Array(items) => {
            for &e in items {
                work.push(ScanWork::Expr(e));
            }
        }
        Expr::Record(fields) => {
            for f in fields {
                if let Some(v) = f.value {
                    work.push(ScanWork::Expr(v));
                }
            }
        }
        other => push_expr_ctrl_children(other, work),
    }
}

fn push_expr_ctrl_children(expr: &Expr, work: &mut Vec<ScanWork>) {
    match expr {
        Expr::Block { stmts, tail } => {
            if let Some(t) = tail {
                work.push(ScanWork::Expr(*t));
            }
            work.extend(stmts.iter().copied().map(ScanWork::Stmt));
        }
        Expr::Lambda { params, body } => {
            work.push(ScanWork::Expr(*body));
            work.extend(params.iter().filter_map(|p| p.default).map(ScanWork::Expr));
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(e) = else_branch {
                work.push(ScanWork::Expr(*e));
            }
            work.push(ScanWork::Expr(*then_branch));
            work.push(ScanWork::Expr(*cond));
        }
        Expr::With { base, updates } => {
            work.extend(updates.iter().map(|u| ScanWork::Expr(u.value)));
            work.push(ScanWork::Expr(*base));
        }
        Expr::Else { expr, arms } => {
            work.extend(arms.iter().map(|a| ScanWork::Expr(a.body)));
            work.push(ScanWork::Expr(*expr));
        }
        Expr::Match { scrutinee, arms } => {
            for a in arms {
                work.push(ScanWork::Expr(a.body));
                if let Some(g) = a.guard {
                    work.push(ScanWork::Expr(g));
                }
            }
            work.push(ScanWork::Expr(*scrutinee));
        }
        Expr::For { gens, guard, body } => {
            work.push(ScanWork::Expr(*body));
            if let Some(g) = guard {
                work.push(ScanWork::Expr(*g));
            }
            work.extend(gens.iter().map(|g| ScanWork::Expr(g.iter)));
        }
        _ => {}
    }
}

fn push_args(args: &[CallArg], work: &mut Vec<ScanWork>) {
    for arg in args {
        if let Some(v) = arg.value {
            work.push(ScanWork::Expr(v));
        }
    }
}

fn record_resolution_callees(
    res: &Resolution,
    workspace: &ResolvedWorkspace,
    callees: &mut Vec<DefId>,
) {
    match res {
        Resolution::Single(d) => callees.push(*d),
        Resolution::Overload(set_id) => {
            if let Some(set) = workspace.overloads.get(*set_id) {
                callees.extend_from_slice(&set.candidates);
            }
        }
        Resolution::Ufcs { candidates, .. } => callees.extend_from_slice(candidates),
        Resolution::UnitQual(_) | Resolution::Error => {}
    }
}

pub(crate) fn collect_annot_caps(
    annot: &Annot,
    arena: &AstArena,
    interner: &StringInterner,
    caps: &mut Vec<DirectCapabilityUse>,
) {
    let name = interner.resolve_or_empty(annot.name);
    let first_str = annot
        .args
        .first()
        .and_then(|a| a.value)
        .and_then(|eid| arena.expr(eid))
        .and_then(|expr| match expr {
            Expr::String(sym) => unescape_zed_string(interner.resolve_or_empty(*sym)).ok(),
            _ => None,
        });
    let cap = match (name, first_str) {
        ("foreign", Some(lib)) => Some(Capability::Foreign(lib)),
        ("store", Some(backend)) => Some(Capability::Store(backend)),
        ("port", Some(kind)) => Some(Capability::Port(kind)),
        ("capability" | "requires", Some(raw)) => Capability::parse(&raw).ok(),
        _ => None,
    };
    if let Some(capability) = cap {
        caps.push(DirectCapabilityUse {
            capability,
            span: annot.span,
        });
    }
}

fn check_push_target_cap(
    path: &[SymId],
    port: Option<SymId>,
    span: Span,
    interner: &StringInterner,
    caps: &mut Vec<DirectCapabilityUse>,
) {
    for &seg in path.iter().chain(port.iter()) {
        if let Some(cap) = port_member_capability(interner.resolve_or_empty(seg)) {
            caps.push(DirectCapabilityUse {
                capability: cap,
                span,
            });
            return;
        }
    }
}

fn port_member_capability(name: &str) -> Option<Capability> {
    match name {
        "stdout" | "stderr" | "stdin" => Some(Capability::Named("stdio".to_owned())),
        "files" | "fs" => Some(Capability::Named("fs".to_owned())),
        "socket" | "net" => Some(Capability::Named("net".to_owned())),
        _ => None,
    }
}

fn facet_port_capability(facet: &str) -> Option<Capability> {
    match facet {
        "files" => Some(Capability::Named("fs".to_owned())),
        "args" => Some(Capability::Port("MainArgs".to_owned())),
        _ => None,
    }
}

fn builtin_call_capability(name: &str) -> Option<Capability> {
    match name {
        "print" | "println" | "eprintln" | "readLine" => {
            Some(Capability::Named("stdio".to_owned()))
        }
        "readFile" | "writeFile" | "openFile" => Some(Capability::Named("fs".to_owned())),
        "now" | "wallTime" | "monotonicNow" | "systemZone" | "sleep" => {
            Some(Capability::Named("clock".to_owned()))
        }
        "randomBytes" => Some(Capability::Named("rand".to_owned())),
        "connect" | "listen" => Some(Capability::Named("net".to_owned())),
        "spawn" | "osSpawn" => Some(Capability::Named("proc".to_owned())),
        "getEnv" => Some(Capability::Named("env".to_owned())),
        _ => None,
    }
}

pub(crate) fn unwrap_decl_annots(arena: &AstArena, mut id: DeclId, out: &mut Vec<Annot>) -> DeclId {
    while let Some(Decl::Annotated { annots, decl }) = arena.decl(id) {
        out.extend(annots.iter().cloned());
        id = *decl;
    }
    id
}

pub(crate) fn decl_display_name(arena: &AstArena, id: DeclId, interner: &StringInterner) -> String {
    match arena.decl(id) {
        Some(
            Decl::Function { name, .. }
            | Decl::Method { name, .. }
            | Decl::Struct { name, .. }
            | Decl::TypeAlias { name, .. }
            | Decl::Signature { name, .. },
        ) => interner.resolve_or_empty(*name).to_owned(),
        Some(Decl::Bind { targets, .. }) => targets
            .first()
            .and_then(|t| match t {
                zed_syntax::ast::BindTarget::Name(s) => {
                    Some(interner.resolve_or_empty(*s).to_owned())
                }
                zed_syntax::ast::BindTarget::Wild => None,
            })
            .unwrap_or_else(|| "<bind>".to_owned()),
        _ => "<unit>".to_owned(),
    }
}

pub(crate) fn decl_is_local(arena: &AstArena, id: DeclId) -> bool {
    matches!(
        arena.decl(id),
        Some(
            Decl::Function { local: true, .. }
                | Decl::Method { local: true, .. }
                | Decl::Struct { local: true, .. }
                | Decl::TypeAlias { local: true, .. }
                | Decl::Bind { local: true, .. }
                | Decl::Signature { local: true, .. }
        )
    )
}

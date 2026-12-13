//! Iterative `@cryptosafe` scope and secret-taint scanner for call-site
//! specialization (`design/04-04 §7.2`, `design/05-02 §2.5(4)`).
//!
//! Ensures specialization NEVER prunes a secret-conditioned branch inside a
//! `@cryptosafe` function or `with cryptosafe()` expression while preserving
//! static pruning of public compile-time constants (`if false`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{
    Annot, AstArena, BindTarget, CallArg, Decl, DeclId, Expr, ExprId, InitTarget, Param, Pat,
    PatId, Stmt, Type as AstType, TypeId as AstTypeId,
};

use crate::ast_walk::{collect_expr_def_refs, push_expr_children};

/// Pre-scanned `@cryptosafe` function set and secret-tainted definitions.
#[derive(Clone, Debug, Default)]
pub(crate) struct CryptoInfo {
    /// Top-level callable definitions annotated with `@cryptosafe`.
    pub(crate) cryptosafe_defs: FastHashSet<DefId>,
    /// Definitions carrying or transitively derived from `#secret` taint.
    pub(crate) secret_defs: FastHashSet<DefId>,
}

impl CryptoInfo {
    /// Returns `true` when `expr` directly mentions a secret-tainted definition
    /// or wraps a value in `with secret()` / `with taint(#secret)`.
    #[must_use]
    pub(crate) fn expr_is_secret(
        &self,
        ast: &AstArena,
        resolved: &ResolvedUnit,
        interner: &Interner,
        root: ExprId,
    ) -> bool {
        let mut stack = vec![root];
        while let Some(eid) = stack.pop() {
            if let Some(Resolution::Single(d)) = resolved.expr_resolution(eid)
                && self.secret_defs.contains(d)
            {
                return true;
            }
            if let Some(Expr::WithFacet { facet, args, .. }) = ast.expr(eid)
                && facet_is_secret(ast, *facet, args, interner)
            {
                return true;
            }
            push_expr_children(ast, eid, &mut stack);
        }
        false
    }
}

pub(crate) fn scan_crypto_info(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
    binders: &FastHashMap<(SymId, Span), DefId>,
) -> CryptoInfo {
    let mut info = CryptoInfo::default();
    let mut bind_rhss: Vec<(DefId, ExprId)> = Vec::new();
    let mut expr_work: Vec<ExprId> = Vec::new();

    for &raw_id in top_decls {
        scan_decl(
            ast,
            raw_id,
            resolved,
            interner,
            binders,
            &mut info,
            &mut bind_rhss,
            &mut expr_work,
        );
    }
    while let Some(eid) = expr_work.pop() {
        scan_expr(
            ast,
            eid,
            resolved,
            interner,
            binders,
            &mut info,
            &mut bind_rhss,
            &mut expr_work,
        );
    }
    propagate_secret_bindings(ast, resolved, interner, &bind_rhss, &mut info);
    info
}

#[expect(
    clippy::too_many_arguments,
    reason = "declaration crypto scan threads AST, decl, resolved, interner, binders, output, bind edges, and expr worklist"
)]
fn scan_decl(
    ast: &AstArena,
    raw_id: DeclId,
    resolved: &ResolvedUnit,
    interner: &Interner,
    binders: &FastHashMap<(SymId, Span), DefId>,
    info: &mut CryptoInfo,
    bind_rhss: &mut Vec<(DefId, ExprId)>,
    expr_work: &mut Vec<ExprId>,
) {
    let mut cur = raw_id;
    let mut is_cs = false;
    let mut is_sec = false;
    while let Some(Decl::Annotated { annots, decl }) = ast.decl(cur) {
        is_cs |= annots_has(annots, interner, "cryptosafe");
        is_sec |= annots
            .iter()
            .any(|a| facet_is_secret(ast, a.name, &a.args, interner));
        cur = *decl;
    }
    let decl_def = resolved.decl_def(cur);
    let span = ast.decl_span(cur).unwrap_or_else(Span::synthetic);
    if is_cs && let Some(d) = decl_def {
        info.cryptosafe_defs.insert(d);
    }
    if is_sec && let Some(d) = decl_def {
        info.secret_defs.insert(d);
    }
    match ast.decl(cur) {
        Some(
            Decl::Function {
                params,
                ret_ty,
                body,
                ..
            }
            | Decl::Method {
                params,
                ret_ty,
                body,
                ..
            },
        ) => {
            if let Some(d) = decl_def {
                if let Some(rt) = ret_ty
                    && ast_type_is_secret(ast, *rt, interner)
                {
                    info.secret_defs.insert(d);
                }
                bind_rhss.push((d, *body));
            }
            scan_params(ast, params, interner, binders, info, expr_work);
            expr_work.push(*body);
        }
        Some(Decl::Signature { ty, .. }) => {
            if ast_type_is_secret(ast, *ty, interner)
                && let Some(d) = decl_def
            {
                info.secret_defs.insert(d);
            }
        }
        Some(Decl::Bind {
            targets, ty, value, ..
        }) => {
            record_bind_targets(
                ast, targets, *ty, *value, decl_def, span, interner, binders, info, bind_rhss,
            );
            expr_work.push(*value);
        }
        Some(Decl::Expr(e) | Decl::Push { value: e, .. }) => expr_work.push(*e),
        _ => {}
    }
}

fn scan_params(
    ast: &AstArena,
    params: &[Param],
    interner: &Interner,
    binders: &FastHashMap<(SymId, Span), DefId>,
    info: &mut CryptoInfo,
    expr_work: &mut Vec<ExprId>,
) {
    for p in params {
        if let Some(tid) = p.ty
            && ast_type_is_secret(ast, tid, interner)
            && let Some(&d) = binders.get(&(p.name, p.span))
        {
            info.secret_defs.insert(d);
        }
        if let Some(d) = p.default {
            expr_work.push(d);
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "expression crypto scan threads AST, expr, resolved, interner, binders, output, bind edges, and worklist"
)]
fn scan_expr(
    ast: &AstArena,
    eid: ExprId,
    resolved: &ResolvedUnit,
    interner: &Interner,
    binders: &FastHashMap<(SymId, Span), DefId>,
    info: &mut CryptoInfo,
    bind_rhss: &mut Vec<(DefId, ExprId)>,
    expr_work: &mut Vec<ExprId>,
) {
    let Some(expr) = ast.expr(eid) else {
        return;
    };
    match expr {
        Expr::Block { stmts, .. } => {
            for &sid in stmts {
                let sp = ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
                match ast.stmt(sid) {
                    Some(Stmt::Bind {
                        targets, ty, value, ..
                    }) => record_bind_targets(
                        ast, targets, *ty, *value, None, sp, interner, binders, info, bind_rhss,
                    ),
                    Some(Stmt::Initial { target, value, .. }) => {
                        record_init(ast, target, *value, sp, interner, binders, info, bind_rhss);
                    }
                    Some(Stmt::Decl(did)) => {
                        scan_decl(
                            ast, *did, resolved, interner, binders, info, bind_rhss, expr_work,
                        );
                    }
                    _ => {}
                }
            }
        }
        Expr::Match { scrutinee, arms } => {
            for arm in arms {
                record_pat_binds(ast, resolved, binders, arm.pat, *scrutinee, bind_rhss);
            }
        }
        Expr::Else { expr: base, arms } => {
            for arm in arms {
                if let Some(pat) = arm.pat {
                    record_pat_binds(ast, resolved, binders, pat, *base, bind_rhss);
                }
            }
        }
        Expr::For { gens, .. } => {
            for g in gens {
                record_bind_targets(
                    ast, &g.binders, None, g.iter, None, g.span, interner, binders, info, bind_rhss,
                );
            }
        }
        Expr::Lambda { params, .. } => {
            scan_params(ast, params, interner, binders, info, expr_work);
        }
        _ => {}
    }
    push_expr_children(ast, eid, expr_work);
}

#[expect(
    clippy::too_many_arguments,
    reason = "binding helper threads AST, targets, optional type, value, decl def, span, interner, binders, info, and edges"
)]
fn record_bind_targets(
    ast: &AstArena,
    targets: &[BindTarget],
    ty: Option<AstTypeId>,
    value: ExprId,
    decl_def: Option<DefId>,
    span: Span,
    interner: &Interner,
    binders: &FastHashMap<(SymId, Span), DefId>,
    info: &mut CryptoInfo,
    bind_rhss: &mut Vec<(DefId, ExprId)>,
) {
    let ty_sec = ty.is_some_and(|t| ast_type_is_secret(ast, t, interner));
    for (idx, t) in targets.iter().enumerate() {
        let BindTarget::Name(sym) = *t else {
            continue;
        };
        let def = if idx == 0 && targets.len() == 1 && decl_def.is_some() {
            decl_def
        } else {
            binders.get(&(sym, span)).copied()
        };
        if let Some(d) = def {
            if ty_sec {
                info.secret_defs.insert(d);
            }
            bind_rhss.push((d, value));
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "init helper threads AST, target, value, span, interner, binders, info, and bind edges"
)]
fn record_init(
    ast: &AstArena,
    target: &InitTarget,
    value: ExprId,
    span: Span,
    interner: &Interner,
    binders: &FastHashMap<(SymId, Span), DefId>,
    info: &mut CryptoInfo,
    bind_rhss: &mut Vec<(DefId, ExprId)>,
) {
    let syms: &[SymId] = match target {
        InitTarget::Typed { name, ty } => {
            if ast_type_is_secret(ast, *ty, interner)
                && let Some(&d) = binders.get(&(*name, span))
            {
                info.secret_defs.insert(d);
            }
            std::slice::from_ref(name)
        }
        InitTarget::Names(s) => s,
        InitTarget::Indexed { name, .. } => std::slice::from_ref(name),
        InitTarget::FrameBoundary { .. } => &[],
    };
    for &sym in syms {
        if let Some(&d) = binders.get(&(sym, span)) {
            bind_rhss.push((d, value));
        }
    }
}

fn record_pat_binds(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    binders: &FastHashMap<(SymId, Span), DefId>,
    root: PatId,
    src: ExprId,
    bind_rhss: &mut Vec<(DefId, ExprId)>,
) {
    let mut stack = vec![root];
    while let Some(pid) = stack.pop() {
        let Some(pat) = ast.pat(pid) else {
            continue;
        };
        match pat {
            Pat::Name(_)
            | Pat::Is {
                binder: Some(_), ..
            } => {
                if let Some(Resolution::Single(d)) = resolved.pat_resolution(pid) {
                    bind_rhss.push((*d, src));
                }
            }
            Pat::Atom {
                fields, positional, ..
            } => {
                push_pat_fields(fields, binders, src, &mut stack, bind_rhss);
                stack.extend(positional.iter().copied());
            }
            Pat::Record(fields) | Pat::Ctor { fields, .. } => {
                push_pat_fields(fields, binders, src, &mut stack, bind_rhss);
            }
            Pat::List { items, rest } => {
                if let Some(sym) = rest {
                    let sp = ast.pat_span(pid).unwrap_or_else(Span::synthetic);
                    let rsp = if items.is_empty() {
                        sp
                    } else {
                        Span::new(sp.file, sp.end, sp.end)
                    };
                    if let Some(&d) = binders.get(&(*sym, rsp)) {
                        bind_rhss.push((d, src));
                    }
                }
                stack.extend(items.iter().copied());
            }
            Pat::Tuple(xs) | Pat::Or(xs) => stack.extend(xs.iter().copied()),
            _ => {}
        }
    }
}

fn push_pat_fields(
    fields: &[zed_syntax::ast::PatField],
    binders: &FastHashMap<(SymId, Span), DefId>,
    src: ExprId,
    stack: &mut Vec<PatId>,
    bind_rhss: &mut Vec<(DefId, ExprId)>,
) {
    for f in fields {
        if let Some(sub) = f.pat {
            stack.push(sub);
        } else if let Some(&d) = binders.get(&(f.name, f.span)) {
            bind_rhss.push((d, src));
        }
    }
}

fn propagate_secret_bindings(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    bind_rhss: &[(DefId, ExprId)],
    info: &mut CryptoInfo,
) {
    let mut rev: FastHashMap<DefId, Vec<DefId>> = FastHashMap::default();
    let mut refs = Vec::new();
    for &(dst, rhs) in bind_rhss {
        if info.expr_is_secret(ast, resolved, interner, rhs) {
            info.secret_defs.insert(dst);
        }
        refs.clear();
        collect_expr_def_refs(ast, resolved, rhs, &mut refs);
        for &src in &refs {
            rev.entry(src).or_default().push(dst);
        }
    }
    let mut work: Vec<DefId> = info.secret_defs.iter().copied().collect();
    while let Some(d) = work.pop() {
        if let Some(dsts) = rev.get(&d) {
            for &dst in dsts {
                if info.secret_defs.insert(dst) {
                    work.push(dst);
                }
            }
        }
    }
}

pub(crate) fn annots_has(annots: &[Annot], interner: &Interner, target: &str) -> bool {
    annots
        .iter()
        .any(|a| interner.resolve(a.name) == Some(target))
}

fn ast_type_is_secret(ast: &AstArena, root: AstTypeId, interner: &Interner) -> bool {
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        if let Some(fs) = ast.type_facets(tid)
            && fs
                .iter()
                .any(|f| facet_is_secret(ast, f.facet, &f.args, interner))
        {
            return true;
        }
        match ast.ty(tid) {
            Some(AstType::Arrow { ret, .. }) => stack.push(*ret),
            Some(AstType::Tuple(xs) | AstType::And(xs) | AstType::Or(xs)) => {
                stack.extend(xs.iter().copied());
            }
            Some(AstType::Diff { base, without }) => stack.extend([*base, *without]),
            Some(AstType::Array(t) | AstType::Not(t) | AstType::Range { base: t, .. }) => {
                stack.push(*t);
            }
            Some(AstType::Record(fs)) => stack.extend(fs.iter().map(|f| f.ty)),
            Some(AstType::Apply { args, .. } | AstType::AtomApply { args, .. }) => {
                stack.extend(args.iter().map(|a| a.ty));
            }
            _ => {}
        }
    }
    false
}

fn facet_is_secret(ast: &AstArena, facet: SymId, args: &[CallArg], interner: &Interner) -> bool {
    match interner.resolve(facet) {
        Some("secret" | "untrusted") => true,
        Some("taint") => args.iter().any(|a| {
            a.value.is_some_and(|v| match ast.expr(v) {
                Some(Expr::Atom(s) | Expr::Name(s)) => {
                    matches!(interner.resolve(*s), Some("secret" | "untrusted"))
                }
                Some(Expr::String(s)) => interner
                    .resolve(*s)
                    .is_some_and(|raw| matches!(raw.trim_matches('"'), "secret" | "untrusted")),
                _ => false,
            })
        }),
        _ => false,
    }
}

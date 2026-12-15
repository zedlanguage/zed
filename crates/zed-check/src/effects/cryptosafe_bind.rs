//! Binding, pattern, initializer, annotation, and AST-type secret-taint helpers
//! for [`super::cryptosafe`] (`design/04-04 §7.2`, `design/05-02 §2.5(4)`).

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{
    Annot, AstArena, BindTarget, CallArg, Decl, DeclId, Expr, ExprId, InitTarget, Param, Pat,
    PatField, PatId, StructField, Type as AstType, TypeFacet, TypeId as AstTypeId,
};

use super::cryptosafe::{CryptoCtx, CryptoScan};
use super::facts::push_ast_type_children;

pub(super) fn scan_params_crypto(
    ctx: &CryptoCtx<'_>,
    params: &[Param],
    in_cs: bool,
    scan: &mut CryptoScan,
    expr_work: &mut Vec<(ExprId, bool, Option<ExprId>)>,
) {
    for p in params {
        if let Some(tid) = p.ty
            && ast_type_has_secret(ctx, tid, scan)
            && let Some(pdef) = ctx.env.binder_def(p.name, p.span)
        {
            scan.secret_defs.insert(pdef);
        }
        if let Some(d) = p.default {
            expr_work.push((d, in_cs, None));
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal cryptosafe AST walker threads enclosing loop scope"
)]
pub(super) fn record_bind_secret(
    ctx: &CryptoCtx<'_>,
    targets: &[BindTarget],
    ty: Option<AstTypeId>,
    value: ExprId,
    decl_def: Option<DefId>,
    span: Option<Span>,
    loop_id: Option<ExprId>,
    scan: &mut CryptoScan,
) {
    let type_is_secret = ty.is_some_and(|tid| ast_type_has_secret(ctx, tid, scan));
    for (idx, target) in targets.iter().enumerate() {
        let BindTarget::Name(sym) = *target else {
            continue;
        };
        let def_id = if idx == 0 && targets.len() == 1 && decl_def.is_some() {
            decl_def
        } else {
            span.and_then(|sp| ctx.env.binder_def(sym, sp))
        };
        if let Some(def_id) = def_id {
            if type_is_secret {
                scan.secret_defs.insert(def_id);
            }
            scan.bind_rhss.push((def_id, value));
        }
        if let Some(lid) = loop_id
            && let Some(base_sym) = ctx
                .interner
                .resolve(sym)
                .and_then(|n| n.strip_suffix('\''))
                .and_then(|b| ctx.interner.get(b))
        {
            scan.primed_binds
                .push((lid, base_sym, type_is_secret, value));
        }
    }
}

fn push_binder_rhs(
    ctx: &CryptoCtx<'_>,
    sym: SymId,
    sp: Span,
    value: ExprId,
    scan: &mut CryptoScan,
) {
    if let Some(def_id) = ctx.env.binder_def(sym, sp) {
        scan.bind_rhss.push((def_id, value));
    }
}

pub(super) fn record_init_secret(
    ctx: &CryptoCtx<'_>,
    target: &InitTarget,
    value: ExprId,
    span: Option<Span>,
    loop_id: Option<ExprId>,
    scan: &mut CryptoScan,
) {
    let Some(sp) = span else {
        return;
    };
    let syms: &[SymId] = match target {
        InitTarget::Typed { name, ty } => {
            if ast_type_has_secret(ctx, *ty, scan)
                && let Some(def_id) = ctx.env.binder_def(*name, sp)
            {
                scan.secret_defs.insert(def_id);
            }
            std::slice::from_ref(name)
        }
        InitTarget::Names(syms) => syms,
        InitTarget::Indexed { name, .. } => std::slice::from_ref(name),
        InitTarget::FrameBoundary { .. } => &[],
    };
    for &sym in syms {
        if let Some(def_id) = ctx.env.binder_def(sym, sp) {
            if let Some(lid) = loop_id {
                scan.init_defs_by_loop.insert((lid, sym), def_id);
            }
            scan.bind_rhss.push((def_id, value));
        }
    }
}

pub(super) fn collect_pat_secret_binds(
    ctx: &CryptoCtx<'_>,
    root_pat: PatId,
    source_expr: ExprId,
    scan: &mut CryptoScan,
) {
    let mut stack = vec![root_pat];
    while let Some(pid) = stack.pop() {
        let Some(pat) = ctx.ast.pat(pid) else {
            continue;
        };
        match pat {
            Pat::Name(_)
            | Pat::Is {
                binder: Some(_), ..
            } => {
                if let Some(Resolution::Single(def_id)) = ctx.resolved.pat_resolution(pid) {
                    scan.bind_rhss.push((*def_id, source_expr));
                }
            }
            Pat::Atom {
                fields, positional, ..
            } => {
                collect_pat_field_binds(ctx, fields, source_expr, &mut stack, scan);
                stack.extend(positional.iter().copied());
            }
            Pat::Record(fields) | Pat::Ctor { fields, .. } => {
                collect_pat_field_binds(ctx, fields, source_expr, &mut stack, scan);
            }
            Pat::List { items, rest } => {
                if let Some(sym) = rest {
                    let sp = ctx.ast.pat_span(pid).unwrap_or_else(Span::synthetic);
                    let rest_sp = if items.is_empty() {
                        sp
                    } else {
                        Span::new(sp.file, sp.end, sp.end)
                    };
                    push_binder_rhs(ctx, *sym, rest_sp, source_expr, scan);
                }
                stack.extend(items.iter().copied());
            }
            Pat::Tuple(items) | Pat::Or(items) => stack.extend(items.iter().copied()),
            _ => {}
        }
    }
}

fn collect_pat_field_binds(
    ctx: &CryptoCtx<'_>,
    fields: &[PatField],
    source_expr: ExprId,
    stack: &mut Vec<PatId>,
    scan: &mut CryptoScan,
) {
    for f in fields {
        if let Some(sub) = f.pat {
            stack.push(sub);
        } else {
            push_binder_rhs(ctx, f.name, f.span, source_expr, scan);
        }
    }
}

pub(super) fn annots_have_name(annots: &[Annot], interner: &Interner, target: &str) -> bool {
    annots
        .iter()
        .any(|a| interner.resolve(a.name) == Some(target))
}

pub(super) fn annots_have_secret(ast: &AstArena, annots: &[Annot], interner: &Interner) -> bool {
    annots
        .iter()
        .any(|a| facet_call_is_secret(ast, a.name, &a.args, interner))
}

pub(super) fn index_struct_field_types(
    ctx: &CryptoCtx<'_>,
    top_decls: &[DeclId],
    scan: &mut CryptoScan,
) {
    for &raw_did in top_decls {
        let mut did = raw_did;
        while let Some(Decl::Annotated { decl, .. }) = ctx.ast.decl(did) {
            did = *decl;
        }
        if let Some(Decl::Struct { fields, .. }) = ctx.ast.decl(did)
            && let Some(def_id) = ctx.resolved.decl_def(did)
        {
            scan.struct_field_tids.insert(
                def_id,
                fields
                    .iter()
                    .filter_map(|f| match f {
                        StructField::Typed { ty, .. } => Some(*ty),
                        _ => None,
                    })
                    .collect(),
            );
        }
    }
}

pub(super) fn ast_type_has_secret(ctx: &CryptoCtx<'_>, root: AstTypeId, scan: &CryptoScan) -> bool {
    let mut stack = vec![root];
    let mut visited_defs: FastHashSet<DefId> = FastHashSet::default();
    while let Some(tid) = stack.pop() {
        if let Some(facets) = ctx.ast.type_facets(tid)
            && facets
                .iter()
                .any(|f: &TypeFacet| facet_call_is_secret(ctx.ast, f.facet, &f.args, ctx.interner))
        {
            return true;
        }
        let Some(ty) = ctx.ast.ty(tid) else {
            continue;
        };
        if matches!(ty, AstType::Name(_) | AstType::Apply { .. })
            && let Some(Resolution::Single(def_id)) = ctx.resolved.type_resolution(tid)
            && visited_defs.insert(*def_id)
        {
            if let Some(&body_tid) = ctx.env.type_aliases.get(def_id) {
                stack.push(body_tid);
            }
            if let Some(field_tids) = scan.struct_field_tids.get(def_id) {
                stack.extend(field_tids.iter().copied());
            }
        }
        if let AstType::Arrow { ret, .. } = ty {
            stack.push(*ret);
        } else {
            push_ast_type_children(ty, &mut stack);
        }
    }
    false
}

pub(super) fn facet_call_is_secret(
    ast: &AstArena,
    facet: SymId,
    args: &[CallArg],
    interner: &Interner,
) -> bool {
    match interner.resolve(facet) {
        Some("secret") => true,
        Some("taint") => args.iter().any(|arg| {
            arg.value.is_some_and(|v| match ast.expr(v) {
                Some(Expr::Atom(s) | Expr::Name(s)) => interner.resolve(*s) == Some("secret"),
                Some(Expr::String(s)) => interner
                    .resolve(*s)
                    .is_some_and(|raw| raw.trim_matches('"') == "secret"),
                _ => false,
            })
        }),
        _ => false,
    }
}

pub(super) fn push_non_lambda_children(ast: &AstArena, eid: ExprId, out: &mut Vec<ExprId>) {
    let Some(expr) = ast.expr(eid) else {
        return;
    };
    if matches!(expr, Expr::Lambda { .. }) {
        return;
    }
    if let Expr::Block { stmts, tail } = expr {
        if let Some(t) = tail {
            out.push(*t);
        }
        for &sid in stmts {
            super::walk::push_stmt_body_exprs(ast, sid, out);
        }
    } else {
        super::walk::push_non_block_children(expr, out);
    }
}

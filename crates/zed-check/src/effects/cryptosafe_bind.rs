//! Binding, pattern, initializer, annotation, label-bitmask, and AST-type
//! secret-taint helpers for [`super::cryptosafe`] (`design/04-04 §7.1–§7.3`).

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{
    Annot, AstArena, BindTarget, CallArg, Decl, DeclId, Expr, ExprId, InitTarget, Param, Pat,
    PatField, PatId, PushTarget, RemapClause, StructField, Type as AstType, TypeFacet,
    TypeId as AstTypeId,
};

use super::cryptosafe::{CryptoCtx, CryptoScan, ExprWorkItem, PrimedBind, or_secret_def};
use super::facts::push_ast_type_children;

/// Allocates or looks up the bitmask (`1 << k`, `k <= 61`) for a taint/secret label.
pub(super) fn intern_crypto_label(scan: &mut CryptoScan, raw_name: &str) -> u64 {
    if raw_name.is_empty() || raw_name == "clean" {
        return 0;
    }
    if let Some(&bit) = scan.label_bits.get(raw_name) {
        return bit;
    }
    let shift = scan.next_label_bit.min(61);
    let bit = 1u64 << shift;
    if scan.next_label_bit < 61 {
        scan.next_label_bit += 1;
    }
    scan.label_bits.insert(raw_name.to_owned(), bit);
    bit
}

fn extract_arg_label_mask(
    ast: &AstArena,
    args: &[CallArg],
    interner: &Interner,
    scan: &mut CryptoScan,
) -> u64 {
    let mut mask = 0u64;
    for arg in args {
        let Some(v) = arg.value else {
            continue;
        };
        let label = match ast.expr(v) {
            Some(Expr::Atom(s) | Expr::Name(s)) => interner.resolve(*s),
            Some(Expr::String(s)) => interner.resolve(*s).map(|raw| raw.trim_matches('"')),
            _ => None,
        };
        if let Some(name) = label {
            mask |= intern_crypto_label(scan, name);
        }
    }
    mask
}

/// Computes the protected secret-label bitmask for `@cryptosafe(...)` or `with cryptosafe(...)`.
/// Bare `@cryptosafe` defaults to `#secret` (`1`).
pub(super) fn cryptosafe_call_mask(
    ast: &AstArena,
    args: &[CallArg],
    interner: &Interner,
    scan: &mut CryptoScan,
) -> u64 {
    if args.is_empty() {
        return 1;
    }
    let mask = extract_arg_label_mask(ast, args, interner, scan);
    if mask == 0 { 1 } else { mask }
}

/// Computes the combined protected secret-label bitmask across all `@cryptosafe` annotations.
pub(super) fn annots_cryptosafe_mask(
    ast: &AstArena,
    annots: &[Annot],
    interner: &Interner,
    scan: &mut CryptoScan,
) -> u64 {
    let mut mask = 0u64;
    for a in annots {
        if interner.resolve(a.name) == Some("cryptosafe") {
            mask |= cryptosafe_call_mask(ast, &a.args, interner, scan);
        }
    }
    mask
}

pub(super) fn scan_params_crypto(
    ctx: &CryptoCtx<'_>,
    params: &[Param],
    cs_mask: u64,
    is_lambda: bool,
    scan: &mut CryptoScan,
    expr_work: &mut Vec<ExprWorkItem>,
) -> Vec<(SymId, Option<DefId>)> {
    let mut out = Vec::with_capacity(params.len());
    for p in params {
        let pdef = ctx.env.binder_def(p.name, p.span);
        if is_lambda && let Some(d) = pdef {
            scan.lambda_param_defs.insert(d);
        }
        if let Some(tid) = p.ty {
            let sm = ast_type_secret_mask(ctx, tid, scan);
            if sm != 0
                && let Some(d) = pdef
            {
                or_secret_def(scan, d, sm);
            }
        }
        if let Some(d) = p.default {
            expr_work.push((d, cs_mask, None, None));
        }
        out.push((p.name, pdef));
    }
    out
}

#[expect(
    clippy::too_many_arguments,
    reason = "binding recorder handles declared types, lambda aliases, and loop-scoped primed updates"
)]
pub(super) fn record_bind_secret(
    ctx: &CryptoCtx<'_>,
    targets: &[BindTarget],
    ty: Option<AstTypeId>,
    value: ExprId,
    decl_def: Option<DefId>,
    span: Option<Span>,
    pc_guard: Option<u32>,
    loop_id: Option<ExprId>,
    scan: &mut CryptoScan,
) {
    let type_mask = ty.map_or(0, |tid| ast_type_secret_mask(ctx, tid, scan));
    let peeled_lam = peel_lambda_expr(ctx.ast, value);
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
            if type_mask != 0 {
                or_secret_def(scan, def_id, type_mask);
            }
            if targets.len() == 1
                && let Some(lam_eid) = peeled_lam
            {
                scan.def_lambdas.insert(def_id, lam_eid);
            }
            scan.bind_rhss.push((def_id, value));
        }
        link_primed_loop_sym(ctx, sym, type_mask, &[value], pc_guard, loop_id, scan);
    }
}

pub(super) fn record_push_secret(
    ctx: &CryptoCtx<'_>,
    target: &PushTarget,
    value: ExprId,
    pc_guard: Option<u32>,
    loop_id: Option<ExprId>,
    scan: &mut CryptoScan,
) {
    let Some(&sym) = target.path.first() else {
        return;
    };
    let mut sources = Vec::with_capacity(1 + target.keys.len());
    sources.push(value);
    sources.extend(target.keys.iter().copied());
    link_primed_loop_sym(ctx, sym, 0, &sources, pc_guard, loop_id, scan);
}

fn link_primed_loop_sym(
    ctx: &CryptoCtx<'_>,
    sym: SymId,
    type_mask: u64,
    sources: &[ExprId],
    pc_guard: Option<u32>,
    loop_id: Option<ExprId>,
    scan: &mut CryptoScan,
) {
    let Some(lid) = loop_id else {
        return;
    };
    let Some(base_sym) = ctx
        .interner
        .resolve(sym)
        .and_then(|r| r.strip_suffix('\''))
        .and_then(|b| ctx.interner.get(b))
    else {
        return;
    };
    let mut all_sources = sources.to_vec();
    let mut cur = pc_guard;
    while let Some(idx) = cur {
        let (guard, parent) = scan.guard_arena[idx as usize];
        all_sources.push(guard);
        cur = parent;
    }
    scan.primed_binds.push(PrimedBind {
        loop_id: lid,
        base_sym,
        type_mask,
        sources: all_sources,
    });
}

fn peel_lambda_expr(ast: &AstArena, mut eid: ExprId) -> Option<ExprId> {
    loop {
        match ast.expr(eid) {
            Some(Expr::Lambda { .. }) => return Some(eid),
            Some(
                Expr::Annotated { expr: inner, .. }
                | Expr::WithFacet { base: inner, .. }
                | Expr::Without { base: inner, .. }
                | Expr::Block {
                    tail: Some(inner), ..
                },
            ) => eid = *inner,
            _ => return None,
        }
    }
}

pub(super) fn record_remap_secret(ctx: &CryptoCtx<'_>, r: &RemapClause, scan: &mut CryptoScan) {
    for b in r.key_binders.iter().chain(std::iter::once(&r.val_binder)) {
        if let Some(sym) = b.name {
            push_binder_rhs(ctx, sym, b.span, r.source, scan);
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
            let sm = ast_type_secret_mask(ctx, *ty, scan);
            if sm != 0
                && let Some(def_id) = ctx.env.binder_def(*name, sp)
            {
                or_secret_def(scan, def_id, sm);
            }
            std::slice::from_ref(name)
        }
        InitTarget::Names(syms) => syms,
        InitTarget::Indexed { name, .. } => std::slice::from_ref(name),
        InitTarget::FrameBoundary { .. } => &[],
    };
    for &sym in syms {
        if let Some(def_id) = ctx.env.binder_def(sym, sp) {
            scan.loop_defs.insert(def_id);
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

pub(super) fn annots_secret_mask(
    ast: &AstArena,
    annots: &[Annot],
    interner: &Interner,
    scan: &mut CryptoScan,
) -> u64 {
    let mut mask = 0u64;
    for a in annots {
        mask |= facet_call_secret_mask(ast, a.name, &a.args, interner, scan);
    }
    mask
}

pub(super) fn index_struct_field_types(ctx: &CryptoCtx<'_>, scan: &mut CryptoScan) {
    for raw in 0..ctx.ast.decl_count() {
        let did = DeclId(u32::try_from(raw).unwrap_or(u32::MAX));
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

pub(super) fn ast_type_secret_mask(
    ctx: &CryptoCtx<'_>,
    root: AstTypeId,
    scan: &mut CryptoScan,
) -> u64 {
    let mut mask = 0u64;
    let mut stack = vec![root];
    let mut visited_defs: FastHashSet<DefId> = FastHashSet::default();
    while let Some(tid) = stack.pop() {
        if let Some(facets) = ctx.ast.type_facets(tid) {
            for f in facets {
                let _: &TypeFacet = f;
                mask |= facet_call_secret_mask(ctx.ast, f.facet, &f.args, ctx.interner, scan);
            }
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
    mask
}

pub(super) fn facet_call_secret_mask(
    ast: &AstArena,
    facet: SymId,
    args: &[CallArg],
    interner: &Interner,
    scan: &mut CryptoScan,
) -> u64 {
    match interner.resolve(facet) {
        Some("secret") => 1,
        Some("taint") => extract_arg_label_mask(ast, args, interner, scan),
        _ => 0,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "callable scanner records return-type secrets, parameter slots, and body worklist"
)]
pub(super) fn scan_callable_decl_crypto(
    ctx: &CryptoCtx<'_>,
    did: zed_syntax::ast::DeclId,
    is_method: bool,
    params: &[Param],
    ret_ty: Option<AstTypeId>,
    body: ExprId,
    cs_mask: u64,
    scan: &mut CryptoScan,
    expr_work: &mut Vec<ExprWorkItem>,
) {
    if let Some(rt) = ret_ty {
        let sm = ast_type_secret_mask(ctx, rt, scan);
        if sm != 0
            && let Some(def_id) = ctx.resolved.decl_def(did)
        {
            or_secret_def(scan, def_id, sm);
        }
    }
    let pslots = scan_params_crypto(ctx, params, cs_mask, false, scan, expr_work);
    if let Some(def_id) = ctx.resolved.decl_def(did) {
        scan.fn_infos.insert(
            def_id,
            super::cryptosafe::CryptoFnInfo {
                is_method,
                params: pslots,
                body,
                active_cs_mask: cs_mask,
            },
        );
    }
    expr_work.push((body, cs_mask, None, None));
}

impl CryptoScan {
    pub(super) fn push_guard(
        &mut self,
        parent: Option<u32>,
        guard: ExprId,
        loop_id: Option<ExprId>,
    ) -> Option<u32> {
        loop_id?;
        let idx = u32::try_from(self.guard_arena.len()).ok()?;
        self.guard_arena.push((guard, parent));
        Some(idx)
    }
}

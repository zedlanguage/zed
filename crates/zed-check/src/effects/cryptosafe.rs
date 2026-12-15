//! Strictly `O(|AST|)` `@cryptosafe` secret-condition exception pass
//! (`design/04-04 §7.2`, `design/05-02 §2.5(4)`).
//!
//! Inside a `@cryptosafe` scope, any branch whose controlling guard depends on
//! secret-tainted data (`taint(#secret)` / `secret`) MUST remain live for
//! branchless `ctselect` and full-scan evaluation, whereas non-secret
//! compile-time constant branches still prune normally.
#![forbid(unsafe_code)]

#[path = "cryptosafe_leak.rs"]
mod leak;
#[path = "cryptosafe_sec73.rs"]
mod sec73;
#[path = "cryptosafe_width.rs"]
mod width;
pub(super) use self::leak::check_cryptosafe_secret_leaks;
use self::leak::propagate_secret_defs;
pub use self::leak::{E_CRYPTOSAFE_SECRET_INDEX, E_CRYPTOSAFE_SECRET_LOOP};
pub(super) use self::sec73::check_cryptosafe_sec73;
pub use self::sec73::{
    E_CRYPTOSAFE_SECRET_ALLOC, E_CRYPTOSAFE_SECRET_DIV, E_CRYPTOSAFE_SECRET_FLOAT,
    E_CRYPTOSAFE_SECRET_FOREIGN, E_CRYPTOSAFE_SECRET_PORT,
};
pub use self::width::E_CRYPTOSAFE_UNBOUNDED_INT;
pub(super) use self::width::check_cryptosafe_int_width;

use zed_ds::DenseMap;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_syntax::ast::{AstArena, BinOp, Decl, DeclId, Expr, ExprId, InitTarget, Stmt, StmtId};

use crate::env::TypeEnv;

use super::cryptosafe_bind::{
    annots_have_name, annots_have_secret, ast_type_has_secret, collect_pat_secret_binds,
    facet_call_is_secret, record_bind_secret, record_init_secret, scan_params_crypto,
};
use super::dead_branch::DeadBranchTable;
use super::walk::{push_non_block_children, push_stmt_body_exprs};
pub(super) struct CryptoCtx<'a> {
    pub(super) env: &'a TypeEnv,
    pub(super) ast: &'a AstArena,
    pub(super) resolved: &'a ResolvedUnit,
    pub(super) interner: &'a Interner,
}
pub(super) struct CryptoScan {
    pub(super) cryptosafe_exprs: FastHashSet<ExprId>,
    pub(super) secret_defs: FastHashSet<DefId>,
    pub(super) direct_secret_exprs: FastHashSet<ExprId>,
    pub(super) def_rev_deps: FastHashMap<DefId, Vec<DefId>>,
    pub(super) bind_rhss: Vec<(DefId, ExprId)>,
    pub(super) loop_defs: FastHashSet<DefId>,
    pub(super) ct_candidates: Vec<(ExprId, ExprId)>,
    pub(super) struct_field_tids: FastHashMap<DefId, Vec<zed_syntax::ast::TypeId>>,
    pub(super) init_defs_by_loop: FastHashMap<(ExprId, zed_intern::SymId), DefId>,
    pub(super) primed_binds: Vec<(ExprId, zed_intern::SymId, bool, ExprId)>,
}

impl CryptoScan {
    fn new() -> Self {
        Self {
            cryptosafe_exprs: FastHashSet::default(),
            secret_defs: FastHashSet::default(),
            direct_secret_exprs: FastHashSet::default(),
            def_rev_deps: FastHashMap::default(),
            bind_rhss: Vec::new(),
            loop_defs: FastHashSet::default(),
            ct_candidates: Vec::new(),
            struct_field_tids: FastHashMap::default(),
            init_defs_by_loop: FastHashMap::default(),
            primed_binds: Vec::new(),
        }
    }
}

/// Removes dead-branch entries inside `@cryptosafe` scopes whose controlling
/// guard depends on secret-tainted data (`design/05-02 §2.5(4)`), and returns
/// all `@cryptosafe` `Expr::ParBool` nodes whose live operands depend on secret
/// data and must therefore lower to branch-free full-scan evaluation
/// (`design/03-02 §2.6`).
pub(super) fn unprune_cryptosafe_secret_branches(
    env: &TypeEnv,
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
    dead: &mut DeadBranchTable,
) -> FastHashSet<ExprId> {
    let ctx = CryptoCtx {
        env,
        ast,
        resolved,
        interner,
    };
    let mut scan = CryptoScan::new();
    collect_cryptosafe_and_secrets(&ctx, top_decls, &mut scan);
    if scan.cryptosafe_exprs.is_empty()
        && scan.secret_defs.is_empty()
        && scan.direct_secret_exprs.is_empty()
    {
        return FastHashSet::default();
    }
    propagate_secret_defs(ast, resolved, &mut scan);
    let mut memo: DenseMap<u32, bool> = DenseMap::new();
    dead.cryptosafe_exprs
        .extend(scan.cryptosafe_exprs.iter().copied());
    for &(site, scrut) in &scan.ct_candidates {
        if scan.cryptosafe_exprs.contains(&site)
            || expr_depends_on_secret(ast, resolved, &scan, scrut, &mut memo)
        {
            dead.mark_constant_time_site(ast, site);
        }
    }
    if scan.cryptosafe_exprs.is_empty() {
        return FastHashSet::default();
    }
    let mut to_unprune = Vec::new();
    for (&branch, entry) in &dead.entries {
        if !scan.cryptosafe_exprs.contains(&branch) {
            continue;
        }
        if let Some(guard) = entry.guard_expr
            && expr_depends_on_secret(ast, resolved, &scan, guard, &mut memo)
        {
            to_unprune.push(branch);
        }
    }
    for branch in to_unprune {
        dead.entries.remove(&branch);
    }
    collect_cryptosafe_full_scan_par_bools(ast, resolved, &scan, dead, &mut memo)
}

fn collect_cryptosafe_full_scan_par_bools(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    scan: &CryptoScan,
    dead: &DeadBranchTable,
    memo: &mut DenseMap<u32, bool>,
) -> FastHashSet<ExprId> {
    let mut full_scan = FastHashSet::default();
    for &eid in &scan.cryptosafe_exprs {
        let Some(Expr::ParBool { operands, .. }) = ast.expr(eid) else {
            continue;
        };
        // Non-secret compile-time constant folds remain statically folded.
        let non_secret_folded = operands.iter().any(|op| {
            dead.entries.get(op).is_some_and(|e| {
                e.guard_expr
                    .is_some_and(|g| !expr_depends_on_secret(ast, resolved, scan, g, memo))
            })
        });
        if non_secret_folded {
            continue;
        }
        if operands
            .iter()
            .any(|&op| expr_depends_on_secret(ast, resolved, scan, op, memo))
        {
            full_scan.insert(eid);
        }
    }
    full_scan
}

fn collect_cryptosafe_and_secrets(
    ctx: &CryptoCtx<'_>,
    top_decls: &[DeclId],
    scan: &mut CryptoScan,
) {
    super::cryptosafe_bind::index_struct_field_types(ctx, top_decls, scan);
    let mut decl_work: Vec<(DeclId, bool, Option<ExprId>)> =
        top_decls.iter().rev().map(|&d| (d, false, None)).collect();
    let mut expr_work: Vec<(ExprId, bool, Option<ExprId>)> = Vec::new();
    let mut kids: Vec<ExprId> = Vec::new();
    while !decl_work.is_empty() || !expr_work.is_empty() {
        while let Some((did, in_cs, loop_id)) = decl_work.pop() {
            scan_decl_crypto(ctx, did, in_cs, loop_id, scan, &mut expr_work);
        }
        while let Some((eid, in_cs, loop_id)) = expr_work.pop() {
            scan_expr_crypto(
                ctx,
                eid,
                in_cs,
                loop_id,
                scan,
                &mut decl_work,
                &mut expr_work,
                &mut kids,
            );
        }
    }
    for (lid, base_sym, type_is_secret, value) in std::mem::take(&mut scan.primed_binds) {
        if let Some(&init_def) = scan.init_defs_by_loop.get(&(lid, base_sym)) {
            if type_is_secret {
                scan.secret_defs.insert(init_def);
            }
            scan.bind_rhss.push((init_def, value));
        }
    }
}

fn scan_decl_crypto(
    ctx: &CryptoCtx<'_>,
    mut did: DeclId,
    mut in_cs: bool,
    loop_id: Option<ExprId>,
    scan: &mut CryptoScan,
    expr_work: &mut Vec<(ExprId, bool, Option<ExprId>)>,
) {
    while let Some(Decl::Annotated { annots, decl }) = ctx.ast.decl(did) {
        if annots_have_name(annots, ctx.interner, "cryptosafe") {
            in_cs = true;
        }
        if annots_have_secret(ctx.ast, annots, ctx.interner)
            && let Some(def_id) = ctx.resolved.decl_def(*decl)
        {
            scan.secret_defs.insert(def_id);
        }
        did = *decl;
    }
    let Some(decl) = ctx.ast.decl(did) else {
        return;
    };
    match decl {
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
        } => {
            if let Some(rt) = ret_ty
                && ast_type_has_secret(ctx, *rt, scan)
                && let Some(def_id) = ctx.resolved.decl_def(did)
            {
                scan.secret_defs.insert(def_id);
            }
            scan_params_crypto(ctx, params, in_cs, scan, expr_work);
            expr_work.push((*body, in_cs, None));
        }
        Decl::Signature { ty, .. } => {
            if ast_type_has_secret(ctx, *ty, scan)
                && let Some(def_id) = ctx.resolved.decl_def(did)
            {
                scan.secret_defs.insert(def_id);
            }
        }
        Decl::Bind {
            targets, ty, value, ..
        } => {
            record_bind_secret(
                ctx,
                targets,
                *ty,
                *value,
                ctx.resolved.decl_def(did),
                ctx.ast.decl_span(did),
                loop_id,
                scan,
            );
            expr_work.push((*value, in_cs, loop_id));
        }
        Decl::Expr(e) | Decl::IndexedDef { value: e, .. } => expr_work.push((*e, in_cs, loop_id)),
        Decl::Push { target, value } => {
            expr_work.push((*value, in_cs, loop_id));
            for &k in &target.keys {
                expr_work.push((k, in_cs, loop_id));
            }
        }
        _ => {}
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal cryptosafe AST walker threads enclosing loop scope"
)]
fn scan_expr_crypto(
    ctx: &CryptoCtx<'_>,
    eid: ExprId,
    mut in_cs: bool,
    loop_id: Option<ExprId>,
    scan: &mut CryptoScan,
    decl_work: &mut Vec<(DeclId, bool, Option<ExprId>)>,
    expr_work: &mut Vec<(ExprId, bool, Option<ExprId>)>,
    kids: &mut Vec<ExprId>,
) {
    let Some(expr) = ctx.ast.expr(eid) else {
        return;
    };
    if let Expr::WithFacet { facet, args, .. } = expr {
        if ctx.interner.resolve(*facet) == Some("cryptosafe") {
            in_cs = true;
        }
        if facet_call_is_secret(ctx.ast, *facet, args, ctx.interner) {
            scan.direct_secret_exprs.insert(eid);
        }
    } else if let Expr::Annotated { annots, .. } = expr
        && annots_have_name(annots, ctx.interner, "cryptosafe")
    {
        in_cs = true;
    }
    if in_cs {
        scan.cryptosafe_exprs.insert(eid);
    }
    match expr {
        Expr::Lambda { params, body } => {
            scan_params_crypto(ctx, params, in_cs, scan, expr_work);
            expr_work.push((*body, in_cs, None));
        }
        Expr::Block { stmts, tail } => {
            if let Some(t) = tail {
                expr_work.push((*t, in_cs, loop_id));
            }
            for &sid in stmts {
                scan_stmt_crypto(ctx, sid, in_cs, loop_id, scan, decl_work, expr_work, kids);
            }
        }
        Expr::Match { scrutinee, arms } => {
            scan.ct_candidates.push((eid, *scrutinee));
            for arm in arms {
                collect_pat_secret_binds(ctx, arm.pat, *scrutinee, scan);
            }
        }
        Expr::Is { expr: scrut, .. } => scan.ct_candidates.push((eid, *scrut)),
        Expr::Binary {
            op: BinOp::In | BinOp::NotIn,
            lhs,
            rhs,
        } => scan.ct_candidates.extend([(eid, *lhs), (eid, *rhs)]),
        Expr::MethodCall { receiver, args, .. } => {
            if let [arg] = args.as_slice()
                && let Some(v) = arg.value
            {
                scan.ct_candidates.extend([(eid, *receiver), (eid, v)]);
            }
        }
        Expr::Else { expr: base, arms } => {
            for arm in arms {
                if let Some(pat) = arm.pat {
                    collect_pat_secret_binds(ctx, pat, *base, scan);
                }
            }
        }
        Expr::For { gens, .. } => {
            for g in gens {
                record_bind_secret(
                    ctx,
                    &g.binders,
                    None,
                    g.iter,
                    None,
                    Some(g.span),
                    loop_id,
                    scan,
                );
            }
        }
        _ => {}
    }
    if !matches!(expr, Expr::Lambda { .. } | Expr::Block { .. }) {
        let child_loop = if matches!(expr, Expr::Loop { .. }) {
            Some(eid)
        } else {
            loop_id
        };
        push_non_block_flagged(expr, in_cs, child_loop, expr_work, kids);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal cryptosafe AST walker threads enclosing loop scope"
)]
fn scan_stmt_crypto(
    ctx: &CryptoCtx<'_>,
    sid: StmtId,
    in_cs: bool,
    loop_id: Option<ExprId>,
    scan: &mut CryptoScan,
    decl_work: &mut Vec<(DeclId, bool, Option<ExprId>)>,
    expr_work: &mut Vec<(ExprId, bool, Option<ExprId>)>,
    kids: &mut Vec<ExprId>,
) {
    match ctx.ast.stmt(sid) {
        Some(Stmt::Bind {
            targets, ty, value, ..
        }) => record_bind_secret(
            ctx,
            targets,
            *ty,
            *value,
            None,
            ctx.ast.stmt_span(sid),
            loop_id,
            scan,
        ),
        Some(Stmt::Initial { target, value, .. }) => {
            let sp = ctx.ast.stmt_span(sid);
            record_init_secret(ctx, target, *value, sp, loop_id, scan);
            if let Some(span) = sp {
                let syms: &[zed_intern::SymId] = match target {
                    InitTarget::Typed { name, .. } | InitTarget::Indexed { name, .. } => {
                        std::slice::from_ref(name)
                    }
                    InitTarget::Names(syms) => syms,
                    InitTarget::FrameBoundary { .. } => &[],
                };
                for &s in syms {
                    if let Some(d) = ctx.env.binder_def(s, span) {
                        scan.loop_defs.insert(d);
                    }
                }
            }
        }
        _ => {}
    }
    if let Some(Stmt::Decl(did)) = ctx.ast.stmt(sid) {
        decl_work.push((*did, in_cs, loop_id));
    } else {
        kids.clear();
        push_stmt_body_exprs(ctx.ast, sid, kids);
        for &k in kids.iter() {
            expr_work.push((k, in_cs, loop_id));
        }
    }
}

fn push_non_block_flagged(
    expr: &Expr,
    in_cs: bool,
    loop_id: Option<ExprId>,
    expr_work: &mut Vec<(ExprId, bool, Option<ExprId>)>,
    kids: &mut Vec<ExprId>,
) {
    kids.clear();
    push_non_block_children(expr, kids);
    for &k in kids.iter() {
        expr_work.push((k, in_cs, loop_id));
    }
}

fn expr_depends_on_secret(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    scan: &CryptoScan,
    root: ExprId,
    memo: &mut DenseMap<u32, bool>,
) -> bool {
    let mut stack = vec![(root, false)];
    let mut kids = Vec::new();
    while let Some((eid, expanded)) = stack.pop() {
        if !expanded {
            if memo.contains_key(eid.0) {
                continue;
            }
            stack.push((eid, true));
            kids.clear();
            push_non_lambda_children(ast, eid, &mut kids);
            for &k in &kids {
                stack.push((k, false));
            }
            continue;
        }
        let mut is_sec = scan.direct_secret_exprs.contains(&eid);
        if !is_sec
            && let Some(Resolution::Single(def_id)) = resolved.expr_resolution(eid)
            && scan.secret_defs.contains(def_id)
        {
            is_sec = true;
        }
        if !is_sec {
            kids.clear();
            push_non_lambda_children(ast, eid, &mut kids);
            is_sec = kids.iter().any(|k| memo.get(k.0).copied().unwrap_or(false));
        }
        let _ = memo.insert(eid.0, is_sec);
    }
    memo.get(root.0).copied().unwrap_or(false)
}

fn push_non_lambda_children(ast: &AstArena, eid: ExprId, out: &mut Vec<ExprId>) {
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
            push_stmt_body_exprs(ast, sid, out);
        }
    } else {
        push_non_block_children(expr, out);
    }
}

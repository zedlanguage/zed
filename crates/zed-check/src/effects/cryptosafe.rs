//! Strictly `O(|AST| + V + E)` `@cryptosafe` secret-condition exception pass
//! (`design/04-04 §7.1–§7.3`, `design/05-02 §2.5(4)`).
//!
//! Inside a `@cryptosafe` scope (including custom `@cryptosafe(#label, ...)`
//! labels and context-sensitive transitive callees), any branch whose
//! controlling guard depends on protected secret data MUST remain live for
//! branchless `ctselect` and full-scan evaluation, whereas non-secret
//! compile-time constant branches still prune normally.
#![forbid(unsafe_code)]

#[path = "cryptosafe_callee.rs"]
mod callee;
#[path = "cryptosafe_leak.rs"]
mod leak;
#[path = "cryptosafe_sec73.rs"]
mod sec73;
#[path = "cryptosafe_width.rs"]
mod width;
use self::callee::{or_secret_def_raw, propagate_secret_defs};
pub use self::leak::{E_CRYPTOSAFE_SECRET_INDEX, E_CRYPTOSAFE_SECRET_LOOP};
pub(super) use self::leak::{check_cryptosafe_secret_leaks, expr_secret_mask};
use self::leak::{push_crypto_expr_children, record_expr_crypto_sites};
pub(super) use self::sec73::check_cryptosafe_sec73;
pub use self::sec73::{
    E_CRYPTOSAFE_SECRET_ALLOC, E_CRYPTOSAFE_SECRET_DIV, E_CRYPTOSAFE_SECRET_FLOAT,
    E_CRYPTOSAFE_SECRET_FOREIGN, E_CRYPTOSAFE_SECRET_PORT,
};
pub use self::width::E_CRYPTOSAFE_UNBOUNDED_INT;
pub(super) use self::width::check_cryptosafe_int_width;

use zed_ds::DenseMap;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, ResolvedUnit};
use zed_syntax::ast::{AstArena, Decl, DeclId, Expr, ExprId, Stmt, StmtId};

use crate::env::TypeEnv;

use super::cryptosafe_bind::{
    annots_cryptosafe_mask, annots_secret_mask, ast_type_secret_mask, cryptosafe_call_mask,
    facet_call_secret_mask, index_struct_field_types, record_bind_secret, record_init_secret,
    record_push_secret, scan_callable_decl_crypto, scan_params_crypto,
};
use super::dead_branch::DeadBranchTable;
use super::walk::{push_non_block_children, push_stmt_body_exprs};
pub(super) struct CryptoCtx<'a> {
    pub(super) env: &'a TypeEnv,
    pub(super) ast: &'a AstArena,
    pub(super) resolved: &'a ResolvedUnit,
    pub(super) interner: &'a Interner,
}
#[derive(Clone)]
pub(super) struct CryptoFnInfo {
    pub(super) is_method: bool,
    pub(super) params: Vec<(SymId, Option<DefId>)>,
    pub(super) body: ExprId,
    pub(super) active_cs_mask: u64,
}

pub(super) struct PrimedBind {
    pub(super) loop_id: ExprId,
    pub(super) base_sym: SymId,
    pub(super) type_mask: u64,
    pub(super) sources: Vec<ExprId>,
}

pub(super) type ExprWorkItem = (ExprId, u64, Option<u32>, Option<ExprId>);

pub(super) struct CryptoScan {
    pub(super) label_bits: FastHashMap<String, u64>,
    pub(super) next_label_bit: u32,
    pub(super) cryptosafe_exprs: FastHashMap<ExprId, u64>,
    pub(super) secret_defs: FastHashMap<DefId, u64>,
    pub(super) direct_secret_exprs: FastHashMap<ExprId, u64>,
    pub(super) def_rev_deps: FastHashMap<DefId, Vec<DefId>>,
    pub(super) bind_rhss: Vec<(DefId, ExprId)>,
    pub(super) loop_defs: FastHashSet<DefId>,
    pub(super) init_defs_by_loop: FastHashMap<(ExprId, SymId), DefId>,
    pub(super) primed_binds: Vec<PrimedBind>,
    pub(super) lambda_param_defs: FastHashSet<DefId>,
    pub(super) fn_infos: FastHashMap<DefId, CryptoFnInfo>,
    pub(super) lambda_infos: FastHashMap<ExprId, CryptoFnInfo>,
    pub(super) def_lambdas: FastHashMap<DefId, ExprId>,
    pub(super) call_sites: Vec<ExprId>,
    pub(super) ct_candidates: Vec<(ExprId, ExprId)>,
    pub(super) struct_field_tids: FastHashMap<DefId, Vec<zed_syntax::ast::TypeId>>,
    pub(super) guard_arena: Vec<(ExprId, Option<u32>)>,
}

impl CryptoScan {
    fn new() -> Self {
        let mut label_bits = FastHashMap::default();
        label_bits.insert("secret".to_owned(), 1);
        Self {
            label_bits,
            next_label_bit: 1,
            cryptosafe_exprs: FastHashMap::default(),
            secret_defs: FastHashMap::default(),
            direct_secret_exprs: FastHashMap::default(),
            def_rev_deps: FastHashMap::default(),
            bind_rhss: Vec::new(),
            loop_defs: FastHashSet::default(),
            init_defs_by_loop: FastHashMap::default(),
            primed_binds: Vec::new(),
            lambda_param_defs: FastHashSet::default(),
            fn_infos: FastHashMap::default(),
            lambda_infos: FastHashMap::default(),
            def_lambdas: FastHashMap::default(),
            call_sites: Vec::new(),
            ct_candidates: Vec::new(),
            struct_field_tids: FastHashMap::default(),
            guard_arena: Vec::new(),
        }
    }
}

pub(super) fn or_secret_def(scan: &mut CryptoScan, def_id: DefId, mask: u64) {
    let _ = or_secret_def_raw(&mut scan.secret_defs, def_id, mask);
}

/// Removes dead-branch entries inside `@cryptosafe` scopes whose controlling
/// guard depends on protected secret data (`design/05-02 §2.5(4)`), and returns
/// all `@cryptosafe` `Expr::ParBool` nodes whose live operands depend on secret
/// data and must lower to branch-free full-scan evaluation (`design/03-02 §2.6`).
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
    propagate_secret_defs(&ctx, dead, &mut scan);

    let mut memo: DenseMap<u32, u64> = DenseMap::new();
    dead.cryptosafe_exprs
        .extend(scan.cryptosafe_exprs.keys().copied());
    for &(site, scrut) in &scan.ct_candidates {
        if scan.cryptosafe_exprs.contains_key(&site)
            || expr_secret_mask(ast, resolved, &scan, scrut, &mut memo) != 0
        {
            dead.mark_constant_time_site(ast, site);
        }
    }
    if scan.cryptosafe_exprs.is_empty() {
        return FastHashSet::default();
    }
    let mut to_unprune = Vec::new();
    for (&branch, entry) in &dead.entries {
        let Some(&cs_mask) = scan.cryptosafe_exprs.get(&branch) else {
            continue;
        };
        if let Some(guard) = entry.guard_expr
            && (expr_secret_mask(ast, resolved, &scan, guard, &mut memo) & cs_mask) != 0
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
    memo: &mut DenseMap<u32, u64>,
) -> FastHashSet<ExprId> {
    let mut full_scan = FastHashSet::default();
    for (&eid, &cs_mask) in &scan.cryptosafe_exprs {
        let Some(Expr::ParBool { operands, .. }) = ast.expr(eid) else {
            continue;
        };
        let non_secret_folded = operands.iter().any(|op| {
            dead.entries.get(op).is_some_and(|e| {
                e.guard_expr.is_some_and(|g| {
                    (expr_secret_mask(ast, resolved, scan, g, memo) & cs_mask) == 0
                })
            })
        });
        if non_secret_folded {
            continue;
        }
        if operands
            .iter()
            .any(|&op| (expr_secret_mask(ast, resolved, scan, op, memo) & cs_mask) != 0)
        {
            full_scan.insert(eid);
        }
    }
    super::coll_quant_effects::quant_full_scans(ast, resolved, scan, memo, &mut full_scan);
    full_scan
}

fn collect_cryptosafe_and_secrets(
    ctx: &CryptoCtx<'_>,
    top_decls: &[DeclId],
    scan: &mut CryptoScan,
) {
    index_struct_field_types(ctx, scan);
    let mut decl_work: Vec<(DeclId, u64, Option<ExprId>)> =
        top_decls.iter().rev().map(|&d| (d, 0, None)).collect();
    let mut expr_work: Vec<ExprWorkItem> = Vec::new();
    let mut kids: Vec<ExprId> = Vec::new();
    while !decl_work.is_empty() || !expr_work.is_empty() {
        while let Some((did, cs_mask, loop_id)) = decl_work.pop() {
            scan_decl_crypto(ctx, did, cs_mask, loop_id, scan, &mut expr_work);
        }
        while let Some((eid, cs_mask, pc_guard, loop_id)) = expr_work.pop() {
            scan_expr_crypto(
                ctx,
                eid,
                cs_mask,
                pc_guard,
                loop_id,
                scan,
                &mut decl_work,
                &mut expr_work,
                &mut kids,
            );
        }
    }
    for pb in std::mem::take(&mut scan.primed_binds) {
        if let Some(&init_def) = scan.init_defs_by_loop.get(&(pb.loop_id, pb.base_sym)) {
            if pb.type_mask != 0 {
                or_secret_def(scan, init_def, pb.type_mask);
            }
            for src in pb.sources {
                scan.bind_rhss.push((init_def, src));
            }
        }
    }
}

fn scan_decl_crypto(
    ctx: &CryptoCtx<'_>,
    mut did: DeclId,
    mut cs_mask: u64,
    loop_id: Option<ExprId>,
    scan: &mut CryptoScan,
    expr_work: &mut Vec<ExprWorkItem>,
) {
    let mut sm_acc = 0u64;
    while let Some(Decl::Annotated { annots, decl }) = ctx.ast.decl(did) {
        cs_mask |= annots_cryptosafe_mask(ctx.ast, annots, ctx.interner, scan);
        sm_acc |= annots_secret_mask(ctx.ast, annots, ctx.interner, scan);
        did = *decl;
    }
    if sm_acc != 0
        && let Some(def_id) = ctx.resolved.decl_def(did)
    {
        or_secret_def(scan, def_id, sm_acc);
    }
    let Some(decl) = ctx.ast.decl(did) else {
        return;
    };
    let is_method = matches!(decl, Decl::Method { .. });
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
            scan_callable_decl_crypto(
                ctx, did, is_method, params, *ret_ty, *body, cs_mask, scan, expr_work,
            );
        }
        Decl::Signature { ty, .. } => {
            let sm = ast_type_secret_mask(ctx, *ty, scan);
            if sm != 0
                && let Some(def_id) = ctx.resolved.decl_def(did)
            {
                or_secret_def(scan, def_id, sm);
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
                None,
                loop_id,
                scan,
            );
            expr_work.push((*value, cs_mask, None, loop_id));
        }
        Decl::Expr(e) | Decl::IndexedDef { value: e, .. } => {
            expr_work.push((*e, cs_mask, None, loop_id));
        }
        Decl::Push { target, value } => {
            record_push_secret(ctx, target, *value, None, loop_id, scan);
            expr_work.push((*value, cs_mask, None, loop_id));
            for &k in &target.keys {
                expr_work.push((k, cs_mask, None, loop_id));
            }
        }
        _ => {}
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "expression scanner tracks cryptosafe bitmask, branch guards, enclosing loop, and worklists"
)]
fn scan_expr_crypto(
    ctx: &CryptoCtx<'_>,
    eid: ExprId,
    mut cs_mask: u64,
    pc_guard: Option<u32>,
    loop_id: Option<ExprId>,
    scan: &mut CryptoScan,
    decl_work: &mut Vec<(DeclId, u64, Option<ExprId>)>,
    expr_work: &mut Vec<ExprWorkItem>,
    kids: &mut Vec<ExprId>,
) {
    let Some(expr) = ctx.ast.expr(eid) else {
        return;
    };
    scan_expr_crypto_facets(ctx, eid, expr, &mut cs_mask, scan);
    match expr {
        Expr::Lambda { params, body } => {
            let pslots = scan_params_crypto(ctx, params, cs_mask, true, scan, expr_work);
            scan.lambda_infos.insert(
                eid,
                CryptoFnInfo {
                    is_method: false,
                    params: pslots,
                    body: *body,
                    active_cs_mask: cs_mask,
                },
            );
            expr_work.push((*body, cs_mask, None, None));
        }
        Expr::Block { stmts, tail } => {
            if let Some(t) = tail {
                expr_work.push((*t, cs_mask, pc_guard, loop_id));
            }
            for &sid in stmts {
                scan_stmt_crypto(
                    ctx, sid, cs_mask, pc_guard, loop_id, scan, decl_work, expr_work, kids,
                );
            }
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let next_g = scan.push_guard(pc_guard, *cond, loop_id);
            expr_work.push((*cond, cs_mask, pc_guard, loop_id));
            expr_work.push((*then_branch, cs_mask, next_g, loop_id));
            if let Some(eb) = else_branch {
                expr_work.push((*eb, cs_mask, next_g, loop_id));
            }
        }
        Expr::Loop { body, .. } => {
            expr_work.push((*body, cs_mask, None, Some(eid)));
        }
        _ => {
            record_expr_crypto_sites(ctx, eid, expr, scan);
            push_expr_crypto_children(expr, cs_mask, pc_guard, loop_id, scan, expr_work, kids);
        }
    }
}

fn scan_expr_crypto_facets(
    ctx: &CryptoCtx<'_>,
    eid: ExprId,
    expr: &Expr,
    cs_mask: &mut u64,
    scan: &mut CryptoScan,
) {
    if let Expr::WithFacet { facet, args, .. } = expr {
        if ctx.interner.resolve(*facet) == Some("cryptosafe") {
            *cs_mask |= cryptosafe_call_mask(ctx.ast, args, ctx.interner, scan);
        }
        let sm = facet_call_secret_mask(ctx.ast, *facet, args, ctx.interner, scan);
        if sm != 0 {
            *scan.direct_secret_exprs.entry(eid).or_insert(0) |= sm;
        }
    } else if let Expr::Annotated { annots, .. } = expr {
        *cs_mask |= annots_cryptosafe_mask(ctx.ast, annots, ctx.interner, scan);
    }
    if *cs_mask != 0 {
        *scan.cryptosafe_exprs.entry(eid).or_insert(0) |= *cs_mask;
    }
    if matches!(
        expr,
        Expr::Call { .. }
            | Expr::MethodCall { .. }
            | Expr::MutMethodCall { .. }
            | Expr::InfixCall { .. }
    ) {
        scan.call_sites.push(eid);
    }
}

fn push_expr_crypto_children(
    expr: &Expr,
    cs_mask: u64,
    pc_guard: Option<u32>,
    loop_id: Option<ExprId>,
    scan: &mut CryptoScan,
    expr_work: &mut Vec<ExprWorkItem>,
    kids: &mut Vec<ExprId>,
) {
    kids.clear();
    push_non_block_children(expr, kids);
    let branch_guard = match expr {
        Expr::Match { scrutinee, .. }
        | Expr::Else {
            expr: scrutinee, ..
        } => Some((*scrutinee, scan.push_guard(pc_guard, *scrutinee, loop_id))),
        _ => None,
    };
    for &k in kids.iter() {
        let next_g = match branch_guard {
            Some((scrutinee, guarded)) if k != scrutinee => guarded,
            _ => pc_guard,
        };
        expr_work.push((k, cs_mask, next_g, loop_id));
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "statement scanner tracks cryptosafe bitmask, branch guards, enclosing loop, and worklists"
)]
fn scan_stmt_crypto(
    ctx: &CryptoCtx<'_>,
    sid: StmtId,
    cs_mask: u64,
    pc_guard: Option<u32>,
    loop_id: Option<ExprId>,
    scan: &mut CryptoScan,
    decl_work: &mut Vec<(DeclId, u64, Option<ExprId>)>,
    expr_work: &mut Vec<ExprWorkItem>,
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
            pc_guard,
            loop_id,
            scan,
        ),
        Some(Stmt::Push { target, value }) => {
            record_push_secret(ctx, target, *value, pc_guard, loop_id, scan);
        }
        Some(Stmt::Initial { target, value, .. }) => {
            record_init_secret(ctx, target, *value, ctx.ast.stmt_span(sid), loop_id, scan);
        }
        _ => {}
    }
    if let Some(Stmt::Decl(did)) = ctx.ast.stmt(sid) {
        decl_work.push((*did, cs_mask, loop_id));
    } else {
        kids.clear();
        push_stmt_body_exprs(ctx.ast, sid, kids);
        for &k in kids.iter() {
            expr_work.push((k, cs_mask, pc_guard, loop_id));
        }
    }
}

//! Rejected secret operations inside `@cryptosafe` scopes (`design/04-04 §7.3`).
//!
//! Secret-dependent `if`/`match` selectors stay legal (they lower branch-free
//! through `ctselect`, `§7.2`), but two leakage vectors have no branch-free
//! rewrite and fail closed:
//! - a lookup `xs[k]` whose index `k` depends on a protected secret
//!   ([`E_CRYPTOSAFE_SECRET_INDEX`]), because the address read leaks `k`;
//! - a loop guard `while c;` whose condition depends on a protected secret
//!   ([`E_CRYPTOSAFE_SECRET_LOOP`]), because the trip count leaks `c`.
//!
//! Strictly iterative `O(|AST| + V + E)` with memoized secret-label masks.

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_ds::DenseMap;
use zed_intern::Interner;
use zed_resolve::{Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BinOp, DeclId, Expr, ExprId, Stmt};

use crate::env::TypeEnv;

use super::super::DeadBranchTable;
use super::super::cryptosafe_bind::{
    collect_pat_secret_binds, record_bind_secret, record_remap_secret,
};
use super::super::walk::{push_non_block_children, push_stmt_body_exprs};
use super::{CryptoCtx, CryptoScan, collect_cryptosafe_and_secrets, propagate_secret_defs};

/// Permanent diagnostic code for a secret-dependent index inside `@cryptosafe`.
pub const E_CRYPTOSAFE_SECRET_INDEX: &str = "E_CRYPTOSAFE_SECRET_INDEX";
/// Permanent diagnostic code for a secret-dependent `while` guard inside `@cryptosafe`.
pub const E_CRYPTOSAFE_SECRET_LOOP: &str = "E_CRYPTOSAFE_SECRET_LOOP";

/// Emits [`E_CRYPTOSAFE_SECRET_INDEX`] and [`E_CRYPTOSAFE_SECRET_LOOP`] for every
/// live `@cryptosafe` lookup or `while` guard that depends on protected secret data.
pub(in super::super) fn check_cryptosafe_secret_leaks(
    env: &mut TypeEnv,
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
) {
    let mut scan = CryptoScan::new();
    let found = {
        let ctx = CryptoCtx {
            env,
            ast,
            resolved,
            interner,
        };
        collect_cryptosafe_and_secrets(&ctx, top_decls, &mut scan);
        if scan.cryptosafe_exprs.is_empty() {
            return;
        }
        propagate_secret_defs(&ctx, &ctx.env.effects.dead_branches, &mut scan);
        collect_leaks(ast, resolved, &ctx.env.effects.dead_branches, &scan)
    };
    for (code, span, msg) in found {
        env.diags.push(DiagDoc::error(code, span, msg).with_note(
            "`@cryptosafe` code must not let a secret choose a memory address or a loop trip count \
                (`design/04-04 §7.3`)",
        ));
    }
}

/// Statically dead branches never execute, so they leak nothing and are
/// skipped (`design/05-02 §2.5`).
fn collect_leaks(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    dead: &DeadBranchTable,
    scan: &CryptoScan,
) -> Vec<(&'static str, Span, &'static str)> {
    let mut memo: DenseMap<u32, u64> = DenseMap::new();
    let mut out = Vec::new();
    for raw in 0..ast.expr_count() {
        let eid = ExprId(u32::try_from(raw).unwrap_or(u32::MAX));
        let Some(&cs_mask) = scan.cryptosafe_exprs.get(&eid) else {
            continue;
        };
        if cs_mask == 0 || dead.is_branch_dead(eid) {
            continue;
        }
        match ast.expr(eid) {
            Some(Expr::Index { index, .. })
                if (expr_secret_mask(ast, resolved, scan, *index, &mut memo) & cs_mask) != 0 =>
            {
                let span = ast.expr_span(*index).unwrap_or_else(Span::synthetic);
                out.push((
                    E_CRYPTOSAFE_SECRET_INDEX,
                    span,
                    "secret-dependent index inside `@cryptosafe`; replace the lookup with an explicit \
                        full scan selecting by `ctselect`",
                ));
            }
            Some(Expr::Block { stmts, .. }) => {
                for &sid in stmts {
                    if let Some(Stmt::While(cond) | Stmt::Until(cond)) = ast.stmt(sid)
                        && !dead.is_branch_dead(*cond)
                        && (expr_secret_mask(ast, resolved, scan, *cond, &mut memo) & cs_mask) != 0
                    {
                        let span = ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
                        out.push((
                            E_CRYPTOSAFE_SECRET_LOOP,
                            span,
                            "secret-dependent `while` guard inside `@cryptosafe`; use a public `while` \
                                bound with a top-level secret `if c { break; };`",
                        ));
                    }
                }
            }
            _ => {}
        }
    }
    out
}

pub(super) fn record_expr_crypto_sites(
    ctx: &CryptoCtx<'_>,
    eid: ExprId,
    expr: &Expr,
    scan: &mut CryptoScan,
) {
    match expr {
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
                    None,
                    None,
                    scan,
                );
            }
        }
        Expr::Remap(r) => record_remap_secret(ctx, r, scan),
        _ => {}
    }
}

pub(in crate::effects) fn expr_secret_mask(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    scan: &CryptoScan,
    root: ExprId,
    memo: &mut DenseMap<u32, u64>,
) -> u64 {
    let mut stack = vec![(root, false)];
    let mut kids = Vec::new();
    while let Some((eid, expanded)) = stack.pop() {
        if !expanded {
            if memo.contains_key(eid.0) {
                continue;
            }
            stack.push((eid, true));
            kids.clear();
            push_crypto_expr_children(ast, eid, &mut kids);
            for &k in &kids {
                stack.push((k, false));
            }
            continue;
        }
        let mut mask = scan.direct_secret_exprs.get(&eid).copied().unwrap_or(0);
        if let Some(Resolution::Single(def_id)) = resolved.expr_resolution(eid) {
            mask |= scan.secret_defs.get(def_id).copied().unwrap_or(0);
        }
        kids.clear();
        push_crypto_expr_children(ast, eid, &mut kids);
        for k in &kids {
            mask |= memo.get(k.0).copied().unwrap_or(0);
        }
        let _ = memo.insert(eid.0, mask);
    }
    memo.get(root.0).copied().unwrap_or(0)
}

pub(super) fn push_crypto_expr_children(ast: &AstArena, eid: ExprId, out: &mut Vec<ExprId>) {
    let Some(expr) = ast.expr(eid) else {
        return;
    };
    match expr {
        Expr::Lambda { params, body } => {
            for p in params {
                if let Some(d) = p.default {
                    out.push(d);
                }
            }
            out.push(*body);
        }
        Expr::Block { stmts, tail } => {
            if let Some(t) = tail {
                out.push(*t);
            }
            for &sid in stmts {
                push_stmt_body_exprs(ast, sid, out);
            }
        }
        _ => push_non_block_children(expr, out),
    }
}

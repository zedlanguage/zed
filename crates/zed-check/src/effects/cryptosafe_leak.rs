//! Rejected secret operations inside `@cryptosafe` scopes (`design/04-04 §7.3`).
//!
//! Secret-dependent `if`/`match` selectors stay legal (they lower branch-free
//! through `ctselect`, `§7.2`), but two leakage vectors have no branch-free
//! rewrite and fail closed:
//! - a lookup `xs[k]` whose index `k` depends on a secret
//!   ([`E_CRYPTOSAFE_SECRET_INDEX`]), because the address read leaks `k`;
//! - a loop guard `while c;` whose condition depends on a secret
//!   ([`E_CRYPTOSAFE_SECRET_LOOP`]), because the trip count leaks `c`.
//!
//! Strictly iterative `O(|AST|)` with memoized secret dependence.

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_ds::DenseMap;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, DeclId, Expr, ExprId, Stmt};

use crate::env::TypeEnv;

use super::super::DeadBranchTable;
use super::{
    CryptoCtx, CryptoScan, collect_cryptosafe_and_secrets, expr_depends_on_secret,
    push_non_lambda_children,
};

/// Permanent diagnostic code for a secret-dependent index inside `@cryptosafe`.
pub const E_CRYPTOSAFE_SECRET_INDEX: &str = "E_CRYPTOSAFE_SECRET_INDEX";
/// Permanent diagnostic code for a secret-dependent `while` guard inside `@cryptosafe`.
pub const E_CRYPTOSAFE_SECRET_LOOP: &str = "E_CRYPTOSAFE_SECRET_LOOP";

/// Emits [`E_CRYPTOSAFE_SECRET_INDEX`] and [`E_CRYPTOSAFE_SECRET_LOOP`] for every
/// live `@cryptosafe` lookup or `while` guard that depends on secret data.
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
        propagate_secret_defs(ast, resolved, &mut scan);
        collect_leaks(ast, resolved, &ctx.env.effects.dead_branches, &scan)
    };
    for (code, span, msg) in found {
        env.diags.push(DiagDoc::error(code, span, msg).with_note(
            "`@cryptosafe` code must not let a secret choose a memory address or a loop trip count (`design/04-04 §7.3`)",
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
    let mut memo: DenseMap<u32, bool> = DenseMap::new();
    let mut out = Vec::new();
    for raw in 0..ast.expr_count() {
        let eid = ExprId(u32::try_from(raw).unwrap_or(u32::MAX));
        if !scan.cryptosafe_exprs.contains(&eid) || dead.is_branch_dead(eid) {
            continue;
        }
        match ast.expr(eid) {
            Some(Expr::Index { index, .. })
                if expr_depends_on_secret(ast, resolved, scan, *index, &mut memo) =>
            {
                let span = ast.expr_span(*index).unwrap_or_else(Span::synthetic);
                out.push((
                    E_CRYPTOSAFE_SECRET_INDEX,
                    span,
                    "secret-dependent index inside `@cryptosafe`; replace the lookup with an explicit full scan selecting by `ctselect`",
                ));
            }
            Some(Expr::Block { stmts, .. }) => {
                for &sid in stmts {
                    if let Some(Stmt::While(cond) | Stmt::Until(cond)) = ast.stmt(sid)
                        && !dead.is_branch_dead(*cond)
                        && expr_depends_on_secret(ast, resolved, scan, *cond, &mut memo)
                    {
                        let span = ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
                        out.push((
                            E_CRYPTOSAFE_SECRET_LOOP,
                            span,
                            "secret-dependent `while` guard inside `@cryptosafe`; use a public `while` bound with a top-level secret `if c { break; };`",
                        ));
                    }
                }
            }
            _ => {}
        }
    }
    out
}

/// Propagates secret dependence across bindings in strictly `O(|AST|)` time:
/// nested binding RHS subtrees link `inner_def -> outer_def` rather than
/// re-traversing nested RHSes, and multi-target bindings sharing an RHS share
/// one traversal.
pub(super) fn propagate_secret_defs(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    scan: &mut CryptoScan,
) {
    let mut rhs_owners: FastHashMap<ExprId, Vec<DefId>> = FastHashMap::default();
    for &(def_id, rhs) in &scan.bind_rhss {
        rhs_owners.entry(rhs).or_default().push(def_id);
    }
    let (mut stack, mut visited) = (Vec::new(), FastHashSet::default());
    for &(def_id, rhs) in &scan.bind_rhss {
        if let Some(owners) = rhs_owners.get(&rhs)
            && owners[0] != def_id
        {
            scan.def_rev_deps.entry(owners[0]).or_default().push(def_id);
            continue;
        }
        stack.clear();
        stack.push(rhs);
        while let Some(eid) = stack.pop() {
            if eid != rhs
                && let Some(inners) = rhs_owners.get(&eid)
            {
                for &inner in inners {
                    scan.def_rev_deps.entry(inner).or_default().push(def_id);
                }
                continue;
            }
            if !visited.insert(eid) {
                continue;
            }
            if scan.direct_secret_exprs.contains(&eid) {
                scan.secret_defs.insert(def_id);
            }
            if let Some(Resolution::Single(used)) = resolved.expr_resolution(eid) {
                scan.def_rev_deps.entry(*used).or_default().push(def_id);
            }
            push_non_lambda_children(ast, eid, &mut stack);
        }
    }
    let mut queue: Vec<DefId> = scan.secret_defs.iter().copied().collect();
    while let Some(d) = queue.pop() {
        for &dep in scan.def_rev_deps.get(&d).into_iter().flatten() {
            if scan.secret_defs.insert(dep) {
                queue.push(dep);
            }
        }
    }
}

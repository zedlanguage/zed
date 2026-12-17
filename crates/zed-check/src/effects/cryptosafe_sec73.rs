//! Extended `@cryptosafe` rejected secret operations (`design/04-04 §7.3`, `CHK-S-08`).
//!
//! Complements [`super::leak`] (`E_CRYPTOSAFE_SECRET_INDEX` / `while` guards) with
//! the remaining §7.3 non-DIT / leakage categories:
//! - non-constant `div`/`mod`, `/` (float/`rat`), and `^` with secret exponent
//!   ([`E_CRYPTOSAFE_SECRET_DIV`]; constant-divisor `div`/`mod` stays legal per §7.4(2));
//! - floating-point arithmetic and float conversions on secrets ([`E_CRYPTOSAFE_SECRET_FLOAT`]);
//! - calls to `@foreign` functions (not annotated `@cryptosafe`) with secret arguments
//!   ([`E_CRYPTOSAFE_SECRET_FOREIGN`]);
//! - port operations carrying secrets ([`E_CRYPTOSAFE_SECRET_PORT`]);
//! - secret-dependent `for` generator bounds or `where` guards ([`E_CRYPTOSAFE_SECRET_LOOP`]);
//! - secret-keyed map/set displays and dynamic `patch`/`splice`/`rekey`/`group`
//!   ([`E_CRYPTOSAFE_SECRET_ALLOC`]).
//!
//! Strictly `O(|AST|)` iterative pass with memoized secret dependence.

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_ds::DenseMap;
use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{
    Annot, AstArena, BinOp, CallArg, Decl, DeclId, DisplayExpr, Expr, ExprId, Stmt, UnaryOp,
};
use zed_types::TypeNode;

use crate::env::TypeEnv;

use super::leak::{E_CRYPTOSAFE_SECRET_LOOP, expr_secret_mask};
use super::{CryptoCtx, CryptoScan, collect_cryptosafe_and_secrets, propagate_secret_defs};

/// Permanent diagnostic code for non-DIT division/modulo/exponentiation on secrets.
pub const E_CRYPTOSAFE_SECRET_DIV: &str = "E_CRYPTOSAFE_SECRET_DIV";
/// Permanent diagnostic code for variable-time float arithmetic/conversions on secrets.
pub const E_CRYPTOSAFE_SECRET_FLOAT: &str = "E_CRYPTOSAFE_SECRET_FLOAT";
/// Permanent diagnostic code for secret arguments passed to non-`@cryptosafe` `@foreign` calls.
pub const E_CRYPTOSAFE_SECRET_FOREIGN: &str = "E_CRYPTOSAFE_SECRET_FOREIGN";
/// Permanent diagnostic code for port I/O carrying secret values inside `@cryptosafe`.
pub const E_CRYPTOSAFE_SECRET_PORT: &str = "E_CRYPTOSAFE_SECRET_PORT";
/// Permanent diagnostic code for secret-keyed sets/maps or secret-indexed `patch`/`splice`.
pub const E_CRYPTOSAFE_SECRET_ALLOC: &str = "E_CRYPTOSAFE_SECRET_ALLOC";

const FLOAT_CONV_NAMES: &[&str] = &["f16", "f32", "f64", "f128", "bf16", "float"];
const PORT_METHOD_NAMES: &[&str] = &["send", "write", "writeln", "print", "println", "emit"];
const ALLOC_KEY_METHODS: &[&str] = &["patch", "splice", "rekey", "group"];

/// Runs the extended `design/04-04 §7.3` `@cryptosafe` leak check in `O(|AST|)` time.
pub(in super::super) fn check_cryptosafe_sec73(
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
        let foreign_defs = collect_non_cs_foreign_defs(ast, resolved, interner);
        scan_sec73_violations(&ctx, &scan, &foreign_defs)
    };
    for (code, span, msg) in found {
        env.diags.push(DiagDoc::error(code, span, msg).with_note(
            "`@cryptosafe` forbids variable-time or secret-dependent operations (`design/04-04 §7.3`)",
        ));
    }
}

fn annots_have_name(annots: &[Annot], interner: &Interner, name: &str) -> bool {
    annots
        .iter()
        .any(|a| interner.resolve(a.name) == Some(name))
}

fn collect_non_cs_foreign_defs(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
) -> FastHashSet<DefId> {
    let mut out = FastHashSet::default();
    let mut cs_defs = FastHashSet::default();
    for raw in 0..ast.decl_count() {
        let mut did = DeclId(raw as u32);
        let (mut is_foreign, mut is_cs) = (false, false);
        while let Some(Decl::Annotated { annots, decl }) = ast.decl(did) {
            if annots_have_name(annots, interner, "foreign") {
                is_foreign = true;
            }
            if annots_have_name(annots, interner, "cryptosafe") {
                is_cs = true;
            }
            did = *decl;
        }
        if let Some(def_id) = resolved.decl_def(did) {
            if is_cs {
                cs_defs.insert(def_id);
            } else if is_foreign {
                out.insert(def_id);
            }
        }
    }
    out.retain(|d| !cs_defs.contains(d));
    out
}

fn is_const_int_literal(ast: &AstArena, eid: ExprId) -> bool {
    match ast.expr(eid) {
        Some(Expr::Int(_)) => true,
        Some(Expr::Unary {
            op: UnaryOp::Neg,
            operand,
        }) => matches!(ast.expr(*operand), Some(Expr::Int(_))),
        _ => false,
    }
}

fn expr_is_float(env: &TypeEnv, eid: ExprId) -> bool {
    let Some(&ty) = env.expr_types.get(eid.0) else {
        return false;
    };
    matches!(env.arena.get(ty), Some(TypeNode::Float(_)))
}

fn expr_depends_on_secret(
    ctx: &CryptoCtx<'_>,
    scan: &CryptoScan,
    eid: ExprId,
    cs_mask: u64,
    memo: &mut DenseMap<u32, u64>,
) -> bool {
    (expr_secret_mask(ctx.ast, ctx.resolved, scan, eid, memo) & cs_mask) != 0
}

fn any_arg_secret(
    ctx: &CryptoCtx<'_>,
    scan: &CryptoScan,
    args: &[CallArg],
    cs_mask: u64,
    memo: &mut DenseMap<u32, u64>,
) -> bool {
    args.iter().any(|a| {
        a.value
            .is_some_and(|v| expr_depends_on_secret(ctx, scan, v, cs_mask, memo))
    })
}

fn scan_sec73_violations(
    ctx: &CryptoCtx<'_>,
    scan: &CryptoScan,
    foreign_defs: &FastHashSet<DefId>,
) -> Vec<(&'static str, Span, &'static str)> {
    let dead = &ctx.env.effects.dead_branches;
    let mut memo: DenseMap<u32, u64> = DenseMap::new();
    let mut out = Vec::new();
    for raw in 0..ctx.ast.expr_count() {
        let eid = ExprId(raw as u32);
        let Some(&cs_mask) = scan.cryptosafe_exprs.get(&eid) else {
            continue;
        };
        if cs_mask == 0 || dead.is_branch_dead(eid) {
            continue;
        }
        let span = ctx.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
        if let Some(expr) = ctx.ast.expr(eid) {
            check_expr_sec73(
                ctx,
                scan,
                foreign_defs,
                expr,
                cs_mask,
                span,
                &mut memo,
                &mut out,
            );
        }
    }
    out
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal AST pass state threaded without extra wrapper allocation"
)]
fn check_expr_sec73(
    ctx: &CryptoCtx<'_>,
    scan: &CryptoScan,
    foreign_defs: &FastHashSet<DefId>,
    expr: &Expr,
    cs_mask: u64,
    span: Span,
    memo: &mut DenseMap<u32, u64>,
    out: &mut Vec<(&'static str, Span, &'static str)>,
) {
    match expr {
        Expr::Binary { op, lhs, rhs } => {
            check_binary_sec73(ctx, scan, *op, *lhs, *rhs, cs_mask, span, memo, out);
        }
        Expr::Call { callee, args } => {
            check_call_sec73(
                ctx,
                scan,
                foreign_defs,
                *callee,
                args,
                cs_mask,
                span,
                memo,
                out,
            );
        }
        Expr::MethodCall { method, args, .. } | Expr::MutMethodCall { method, args, .. } => {
            check_method_sec73(ctx, scan, *method, args, cs_mask, span, memo, out);
        }
        Expr::For { gens, guard, .. } => {
            let gen_sec = gens.iter().any(|g| {
                !matches!(ctx.ast.expr(g.iter), Some(Expr::Array(_)))
                    && expr_depends_on_secret(ctx, scan, g.iter, cs_mask, memo)
            });
            let guard_sec =
                guard.is_some_and(|g| expr_depends_on_secret(ctx, scan, g, cs_mask, memo));
            if gen_sec || guard_sec {
                out.push((
                    E_CRYPTOSAFE_SECRET_LOOP,
                    span,
                    "secret-dependent `for` bound or filter inside `@cryptosafe`",
                ));
            }
        }
        Expr::Display(disp) => check_display_sec73(ctx, scan, disp, cs_mask, span, memo, out),
        Expr::Block { stmts, .. } => {
            for &sid in stmts {
                if let Some(Stmt::Push { value, .. }) = ctx.ast.stmt(sid)
                    && expr_depends_on_secret(ctx, scan, *value, cs_mask, memo)
                {
                    let sp = ctx.ast.stmt_span(sid).unwrap_or(span);
                    out.push((
                        E_CRYPTOSAFE_SECRET_PORT,
                        sp,
                        "secret value pushed to port inside `@cryptosafe`",
                    ));
                }
            }
        }
        _ => {}
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal AST pass state threaded without extra wrapper allocation"
)]
fn check_method_sec73(
    ctx: &CryptoCtx<'_>,
    scan: &CryptoScan,
    method: zed_intern::SymId,
    args: &[zed_syntax::ast::CallArg],
    cs_mask: u64,
    span: Span,
    memo: &mut DenseMap<u32, u64>,
    out: &mut Vec<(&'static str, Span, &'static str)>,
) {
    let name = ctx.interner.resolve(method).unwrap_or("");
    if PORT_METHOD_NAMES.contains(&name) && any_arg_secret(ctx, scan, args, cs_mask, memo) {
        out.push((
            E_CRYPTOSAFE_SECRET_PORT,
            span,
            "secret argument in port operation inside `@cryptosafe`",
        ));
    } else if ALLOC_KEY_METHODS.contains(&name) && any_arg_secret(ctx, scan, args, cs_mask, memo) {
        out.push((
            E_CRYPTOSAFE_SECRET_ALLOC,
            span,
            "secret-dependent key/index in collection operation inside `@cryptosafe`",
        ));
    }
}

fn check_display_sec73(
    ctx: &CryptoCtx<'_>,
    scan: &CryptoScan,
    disp: &DisplayExpr,
    cs_mask: u64,
    span: Span,
    memo: &mut DenseMap<u32, u64>,
    out: &mut Vec<(&'static str, Span, &'static str)>,
) {
    match disp {
        DisplayExpr::Set(items)
            if items
                .iter()
                .any(|&it| expr_depends_on_secret(ctx, scan, it, cs_mask, memo)) =>
        {
            out.push((
                E_CRYPTOSAFE_SECRET_ALLOC,
                span,
                "secret-keyed set display inside `@cryptosafe` leaks key order/hash",
            ));
        }
        DisplayExpr::Map(entries)
            if entries
                .iter()
                .any(|&(k, _)| expr_depends_on_secret(ctx, scan, k, cs_mask, memo)) =>
        {
            out.push((
                E_CRYPTOSAFE_SECRET_ALLOC,
                span,
                "secret-keyed map display inside `@cryptosafe` leaks key order/hash",
            ));
        }
        DisplayExpr::BiMap(entries)
            if entries.iter().any(|&(k, v)| {
                expr_depends_on_secret(ctx, scan, k, cs_mask, memo)
                    || expr_depends_on_secret(ctx, scan, v, cs_mask, memo)
            }) =>
        {
            out.push((
                E_CRYPTOSAFE_SECRET_ALLOC,
                span,
                "secret-keyed bimap display inside `@cryptosafe` leaks key/value order/hash",
            ));
        }
        _ => {}
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal AST pass state threaded without extra wrapper allocation"
)]
fn check_binary_sec73(
    ctx: &CryptoCtx<'_>,
    scan: &CryptoScan,
    op: BinOp,
    lhs: ExprId,
    rhs: ExprId,
    cs_mask: u64,
    span: Span,
    memo: &mut DenseMap<u32, u64>,
    out: &mut Vec<(&'static str, Span, &'static str)>,
) {
    let lhs_s = expr_depends_on_secret(ctx, scan, lhs, cs_mask, memo);
    let rhs_s = expr_depends_on_secret(ctx, scan, rhs, cs_mask, memo);
    if !lhs_s && !rhs_s {
        return;
    }
    match op {
        BinOp::IntDiv | BinOp::Mod if !is_const_int_literal(ctx.ast, rhs) => {
            out.push((
                E_CRYPTOSAFE_SECRET_DIV,
                span,
                "non-constant `div`/`mod` on secret inside `@cryptosafe`; use constant divisor or `ctDivRem`",
            ));
        }
        BinOp::Div => {
            out.push((
                E_CRYPTOSAFE_SECRET_DIV,
                span,
                "variable-time `/` division on secret inside `@cryptosafe`",
            ));
        }
        BinOp::Pow if rhs_s => {
            out.push((
                E_CRYPTOSAFE_SECRET_DIV,
                span,
                "secret exponent in `^` inside `@cryptosafe` leaks exponent bits",
            ));
        }
        BinOp::Add | BinOp::Sub | BinOp::Mul
            if expr_is_float(ctx.env, lhs) || expr_is_float(ctx.env, rhs) =>
        {
            out.push((
                E_CRYPTOSAFE_SECRET_FLOAT,
                span,
                "floating-point arithmetic on secret inside `@cryptosafe` is not data-independent time",
            ));
        }
        _ => {}
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal AST pass state threaded without extra wrapper allocation"
)]
fn check_call_sec73(
    ctx: &CryptoCtx<'_>,
    scan: &CryptoScan,
    foreign_defs: &FastHashSet<DefId>,
    callee: ExprId,
    args: &[CallArg],
    cs_mask: u64,
    span: Span,
    memo: &mut DenseMap<u32, u64>,
    out: &mut Vec<(&'static str, Span, &'static str)>,
) {
    if !any_arg_secret(ctx, scan, args, cs_mask, memo) {
        return;
    }
    if let Some(Expr::Name(sym)) = ctx.ast.expr(callee)
        && ctx
            .interner
            .resolve(*sym)
            .is_some_and(|s| FLOAT_CONV_NAMES.contains(&s))
    {
        out.push((
            E_CRYPTOSAFE_SECRET_FLOAT,
            span,
            "floating-point conversion of secret inside `@cryptosafe`",
        ));
    }
    if let Some(Resolution::Single(def_id)) = ctx.resolved.expr_resolution(callee)
        && foreign_defs.contains(def_id)
    {
        out.push((
            E_CRYPTOSAFE_SECRET_FOREIGN,
            span,
            "secret argument passed to non-`@cryptosafe` `@foreign` function",
        ));
    }
}

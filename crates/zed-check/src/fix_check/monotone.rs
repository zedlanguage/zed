//! Sound `DefId`-resolved `@monotone` body monotonicity verification and
//! clamped-branch monotonicity helpers backing [`super::polarity`].

use zed_diag::DiagDoc;
use zed_ds::{DenseMap, DiGraphBuilder, NodeId as DsNodeId, tarjan_scc};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, DefKind, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BinOp, Decl, DeclId, Expr, ExprId, Param};

use super::E_FIX_NON_MONOTONE;
use super::guards::unwrap_single_expr_block;
use super::orders::VarOrder;
use super::polarity::{
    Polarity, PolarityCtx, any_expr_resolution_def, eval_expr_polarity, eval_in_pol,
};
use crate::env::TypeEnv;
use crate::gen_check::boundary_expr::extract_const_i64;
use crate::rec::push_expr_children_with_owner;

/// Unit-wide precomputed `O(1)` lookup set of verified top-level `@monotone`
/// callables.
pub(super) struct MonotoneInfo {
    pub(super) monotone_defs: FastHashSet<DefId>,
}

struct MonotoneDecl<'a> {
    def_id: DefId,
    name: SymId,
    params: &'a [Param],
    body: ExprId,
    is_method: bool,
    span: Span,
}

/// Collects all `@monotone`-annotated callables in `O(D)` and statically
/// verifies acyclic top-level `@monotone` callables once in callee-first Tarjan
/// SCC order (`O(V + E)`).
///
/// Unverified, non-top-level (potentially capturing), or cyclic `@monotone`
/// declarations are excluded from `monotone_defs` and reported via `diags_out`
/// when supplied (`R5-U4`).
#[must_use]
pub(super) fn collect_monotone_info(
    env: &TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    diags_out: Option<&mut Vec<DiagDoc>>,
) -> MonotoneInfo {
    let cands = collect_monotone_decls(ast, resolved, interner);
    if cands.is_empty() {
        return MonotoneInfo {
            monotone_defs: FastHashSet::default(),
        };
    }
    let graph = build_monotone_call_graph(env, ast, resolved, &cands);
    let sccs = tarjan_scc(&graph);
    let empty_locals: FastHashSet<SymId> = FastHashSet::default();
    let mut verified: FastHashSet<DefId> = FastHashSet::default();

    for comp in &sccs.components {
        if comp.len() != 1 || graph.successors(comp[0]).contains(&comp[0]) {
            continue;
        }
        let cand = &cands[comp[0].index()];
        if verify_single_monotone_decl(env, ast, resolved, interner, cand, &empty_locals, &verified)
        {
            verified.insert(cand.def_id);
        }
    }

    if let Some(diags) = diags_out {
        for cand in &cands {
            if !verified.contains(&cand.def_id) {
                let fname = interner.resolve(cand.name).unwrap_or("?");
                let msg = format!(
                    "`@monotone` callable `{fname}` could not be verified monotone in its parameters"
                );
                let note = "body must be top-level (non-capturing) and provably order-preserving under the whitelist monotonicity rules (or remove `@monotone`)";
                diags.push(DiagDoc::error(E_FIX_NON_MONOTONE, cand.span, msg).with_note(note));
            }
        }
    }
    MonotoneInfo {
        monotone_defs: verified,
    }
}

fn collect_monotone_decls<'a>(
    ast: &'a AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
) -> Vec<MonotoneDecl<'a>> {
    let mut seen_inner: FastHashSet<DeclId> = FastHashSet::default();
    let mut cands = Vec::new();
    for raw in 0..ast.decl_count() {
        let id = DeclId(u32::try_from(raw).unwrap_or(u32::MAX));
        let Some(Decl::Annotated { annots, decl }) = ast.decl(id) else {
            continue;
        };
        if !annots
            .iter()
            .any(|a| interner.resolve(a.name) == Some("monotone"))
        {
            continue;
        }
        let mut inner = *decl;
        while let Some(Decl::Annotated { decl: next, .. }) = ast.decl(inner) {
            inner = *next;
        }
        if !seen_inner.insert(inner) {
            continue;
        }
        let Some(def_id) = resolved.decl_def(inner) else {
            continue;
        };
        let span = ast.decl_span(inner).unwrap_or_else(Span::synthetic);
        let (name, params, body, is_method) = match ast.decl(inner) {
            Some(Decl::Function {
                name, params, body, ..
            }) => (*name, params, *body, false),
            Some(Decl::Method {
                name, params, body, ..
            }) => (*name, params, *body, true),
            _ => continue,
        };
        cands.push(MonotoneDecl {
            def_id,
            name,
            params,
            body,
            is_method,
            span,
        });
    }
    cands
}

fn build_monotone_call_graph(
    env: &TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    cands: &[MonotoneDecl<'_>],
) -> zed_ds::DiGraph {
    let def_to_cand: FastHashMap<DefId, usize> = cands
        .iter()
        .enumerate()
        .map(|(i, c)| (c.def_id, i))
        .collect();
    let mut builder = DiGraphBuilder::with_nodes(cands.len());
    let mut work: Vec<(ExprId, Option<DefId>)> = Vec::new();
    for (idx, cand) in cands.iter().enumerate() {
        let u = DsNodeId(u32::try_from(idx).unwrap_or(u32::MAX));
        work.clear();
        work.push((cand.body, None));
        while let Some((eid, owner)) = work.pop() {
            let target = match ast.expr(eid) {
                Some(Expr::Call { callee, .. }) => {
                    resolve_call_def_raw(&env.selected_calls, resolved, eid, Some(*callee))
                }
                Some(Expr::MethodCall { .. }) => {
                    resolve_call_def_raw(&env.selected_calls, resolved, eid, None)
                }
                _ => None,
            };
            if let Some(def_id) = target
                && let Some(&callee_idx) = def_to_cand.get(&def_id)
            {
                builder.add_edge(u, DsNodeId(u32::try_from(callee_idx).unwrap_or(u32::MAX)));
            }
            push_expr_children_with_owner(ast, eid, owner, &mut work);
        }
    }
    builder.build()
}

fn verify_single_monotone_decl(
    env: &TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    cand: &MonotoneDecl<'_>,
    empty_locals: &FastHashSet<SymId>,
    verified: &FastHashSet<DefId>,
) -> bool {
    // Only top-level declarations are guaranteed free of enclosing-loop captures.
    if !resolved.def(cand.def_id).is_some_and(|info| info.is_top) {
        return false;
    }
    let mut gen_vars: FastHashSet<SymId> = FastHashSet::default();
    let mut var_orders: FastHashMap<SymId, VarOrder> = FastHashMap::default();
    for p in cand.params {
        gen_vars.insert(p.name);
        var_orders.insert(p.name, VarOrder::Asc);
    }
    let this_polarity = if cand.is_method {
        Polarity::Monotone
    } else {
        Polarity::Invariant
    };
    let ctx = PolarityCtx {
        ast,
        resolved,
        selected_calls: &env.selected_calls,
        interner,
        gen_vars: &gen_vars,
        var_orders: &var_orders,
        step_locals: empty_locals,
        monotone_defs: verified,
        this_polarity,
        // Sound on `(Z, <=)`: `verify_finite_height_acc` enforces bounded
        // `int[lo..=hi]` carriers at the loop update site and `VarOrder`
        // isolation rejects feeding `Asc` outputs into `BitAsc`/`Desc`.
        disallow_arith_shift: false,
    };
    eval_expr_polarity(&ctx, cand.body).is_monotone_or_inv()
}

/// Evaluates whitelist polarity for a method call (`recv.method(args...)`),
/// resolving user-defined `@monotone` methods strictly by [`DefId`].
#[must_use]
pub(super) fn eval_method_pol(
    ctx: &PolarityCtx<'_>,
    call_id: ExprId,
    method: SymId,
    recv: Polarity,
    args: &[Polarity],
) -> Polarity {
    if recv == Polarity::Invariant && args.iter().all(|&a| a == Polarity::Invariant) {
        return if is_local_selected_method(ctx, call_id) {
            Polarity::Unknown
        } else {
            Polarity::Invariant
        };
    }
    if resolve_call_def(ctx, call_id, None).is_some_and(|d| ctx.monotone_defs.contains(&d)) {
        return fold_monotone_operands(recv, args);
    }
    if is_user_selected_method(ctx, call_id) {
        return Polarity::Unknown;
    }
    match (ctx.interner.resolve(method).unwrap_or(""), args) {
        ("union", [a]) if recv.is_monotone_or_inv() && a.is_monotone_or_inv() => recv.join(*a),
        ("insert", [Polarity::Invariant]) if recv.is_monotone_or_inv() => recv,
        ("max" | "min", [a]) if recv.is_natural_ordered() && a.is_natural_ordered() => {
            recv.join(*a)
        }
        ("contains", [a]) => eval_in_pol(*a, recv),
        _ => Polarity::Unknown,
    }
}

/// Evaluates whitelist polarity for a named function call (`callee(args...)`),
/// resolving `@monotone` callees strictly by [`DefId`].
#[must_use]
pub(super) fn eval_call_pol(
    ctx: &PolarityCtx<'_>,
    call_id: ExprId,
    callee_expr: ExprId,
    callee: SymId,
    args: &[Polarity],
) -> Polarity {
    if args.iter().all(|&a| a == Polarity::Invariant) {
        return if is_non_capturing_static_callee(ctx, call_id, callee_expr, callee) {
            Polarity::Invariant
        } else {
            Polarity::Unknown
        };
    }
    if resolve_call_def(ctx, call_id, Some(callee_expr))
        .is_some_and(|d| ctx.monotone_defs.contains(&d))
    {
        return fold_monotone_operands(Polarity::Invariant, args);
    }
    match (ctx.interner.resolve(callee).unwrap_or(""), args) {
        ("max" | "min", [a, b])
            if a.is_natural_ordered()
                && b.is_natural_ordered()
                && is_prelude_builtin_call(ctx, call_id, callee_expr) =>
        {
            a.join(*b)
        }
        ("bitOr" | "bitAnd", [a, b])
            if a.is_bit_ordered()
                && b.is_bit_ordered()
                && is_prelude_builtin_call(ctx, call_id, callee_expr) =>
        {
            a.join(*b)
        }
        _ => Polarity::Unknown,
    }
}

pub(super) fn fold_monotone_operands(init: Polarity, args: &[Polarity]) -> Polarity {
    if !init.is_monotone_or_inv() {
        return Polarity::Unknown;
    }
    let mut acc = init;
    for &p in args {
        if !p.is_monotone_or_inv() {
            return Polarity::Unknown;
        }
        acc = acc.join(p);
    }
    acc
}

fn resolve_call_def_raw(
    selected_calls: &DenseMap<u32, DefId>,
    resolved: &ResolvedUnit,
    call_id: ExprId,
    callee_expr: Option<ExprId>,
) -> Option<DefId> {
    if let Some(&def_id) = selected_calls.get(call_id.0) {
        return Some(def_id);
    }
    if let Some(ce) = callee_expr
        && let Some(Resolution::Single(def_id)) = resolved.expr_resolution(ce)
    {
        return Some(*def_id);
    }
    None
}

fn resolve_call_def(
    ctx: &PolarityCtx<'_>,
    call_id: ExprId,
    callee_expr: Option<ExprId>,
) -> Option<DefId> {
    resolve_call_def_raw(ctx.selected_calls, ctx.resolved, call_id, callee_expr)
}

fn is_non_capturing_static_callee(
    ctx: &PolarityCtx<'_>,
    call_id: ExprId,
    callee_expr: ExprId,
    callee: SymId,
) -> bool {
    if ctx.step_locals.contains(&callee) || ctx.gen_vars.contains(&callee) {
        return false;
    }
    let Some(def_id) = resolve_call_def(ctx, call_id, Some(callee_expr)) else {
        return false;
    };
    ctx.resolved.def(def_id).is_some_and(|info| {
        matches!(info.kind, DefKind::Prelude { .. } | DefKind::Import { .. }) || info.is_top
    })
}

fn any_method_def(
    selected_calls: &DenseMap<u32, DefId>,
    resolved: &ResolvedUnit,
    call_id: ExprId,
    mut pred: impl FnMut(DefId) -> bool,
) -> bool {
    if let Some(&d) = selected_calls.get(call_id.0) {
        return pred(d);
    }
    any_expr_resolution_def(resolved, call_id, pred)
}

fn is_local_selected_method(ctx: &PolarityCtx<'_>, call_id: ExprId) -> bool {
    any_method_def(ctx.selected_calls, ctx.resolved, call_id, |d| {
        ctx.resolved
            .def(d)
            .is_none_or(|info| !matches!(info.kind, DefKind::Prelude { .. }) && !info.is_top)
    })
}

pub(super) fn is_prelude_builtin_call(
    ctx: &PolarityCtx<'_>,
    call_id: ExprId,
    callee_expr: ExprId,
) -> bool {
    is_prelude_builtin_call_raw(ctx.selected_calls, ctx.resolved, call_id, callee_expr)
}

pub(super) fn is_prelude_builtin_call_raw(
    selected_calls: &DenseMap<u32, DefId>,
    resolved: &ResolvedUnit,
    call_id: ExprId,
    callee_expr: ExprId,
) -> bool {
    let Some(def_id) = resolve_call_def_raw(selected_calls, resolved, call_id, Some(callee_expr))
    else {
        return false;
    };
    resolved
        .def(def_id)
        .is_some_and(|info| matches!(info.kind, DefKind::Prelude { .. }))
}

pub(super) fn is_user_selected_method(ctx: &PolarityCtx<'_>, call_id: ExprId) -> bool {
    is_user_selected_method_raw(ctx.selected_calls, ctx.resolved, call_id)
}

pub(super) fn is_user_selected_method_raw(
    selected_calls: &DenseMap<u32, DefId>,
    resolved: &ResolvedUnit,
    call_id: ExprId,
) -> bool {
    any_method_def(selected_calls, resolved, call_id, |d| {
        resolved
            .def(d)
            .is_none_or(|info| !matches!(info.kind, DefKind::Prelude { .. }))
    })
}

/// Recognizes provably monotone clamped integer branches such as
/// `if n < 100 { n + 1 } else { 100 }` (`n + offset <= c_else` at the cut).
#[must_use]
pub(super) fn eval_clamped_if_pol(
    ctx: &PolarityCtx<'_>,
    cond: ExprId,
    then_br: ExprId,
    else_br: ExprId,
) -> Option<Polarity> {
    let Expr::Binary { op, lhs, rhs } = ctx.ast.expr(cond)? else {
        return None;
    };
    let (var, cmp_op, bound) = match (ctx.ast.expr(*lhs), ctx.ast.expr(*rhs)) {
        (Some(Expr::Name(v)), _) => (*v, *op, extract_const_i64(ctx.ast, ctx.interner, *rhs)?),
        (_, Some(Expr::Name(v))) => (
            *v,
            flip_cmp(*op)?,
            extract_const_i64(ctx.ast, ctx.interner, *lhs)?,
        ),
        _ => return None,
    };
    if !matches!(cmp_op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)
        || ctx.var_polarity(&var) != Polarity::Monotone
    {
        return None;
    }
    let t_inner = unwrap_single_expr_block(ctx.ast, then_br)?;
    let e_inner = unwrap_single_expr_block(ctx.ast, else_br)?;
    let (is_upper_cut, offset, const_val) = match (
        extract_var_plus_const(ctx.ast, ctx.interner, t_inner, var),
        extract_const_i64(ctx.ast, ctx.interner, e_inner),
    ) {
        (Some(off), Some(c)) => (matches!(cmp_op, BinOp::Lt | BinOp::Le), off, c),
        _ => {
            let c = extract_const_i64(ctx.ast, ctx.interner, t_inner)?;
            let off = extract_var_plus_const(ctx.ast, ctx.interner, e_inner, var)?;
            (matches!(cmp_op, BinOp::Gt | BinOp::Ge), off, c)
        }
    };
    if ctx.disallow_arith_shift && offset != 0 {
        return None;
    }
    let (b128, o128, c128) = (i128::from(bound), i128::from(offset), i128::from(const_val));
    let ok = if is_upper_cut {
        let x_max = b128 - i128::from(matches!(cmp_op, BinOp::Lt | BinOp::Ge));
        x_max + o128 <= c128
    } else {
        let x_min = b128 + i128::from(matches!(cmp_op, BinOp::Gt | BinOp::Le));
        c128 <= x_min + o128
    };
    ok.then_some(Polarity::Monotone)
}

const fn flip_cmp(op: BinOp) -> Option<BinOp> {
    match op {
        BinOp::Lt => Some(BinOp::Gt),
        BinOp::Le => Some(BinOp::Ge),
        BinOp::Gt => Some(BinOp::Lt),
        BinOp::Ge => Some(BinOp::Le),
        _ => None,
    }
}

fn extract_var_plus_const(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
    var: SymId,
) -> Option<i64> {
    let is_var = |e| matches!(ast.expr(e), Some(Expr::Name(s)) if *s == var);
    match ast.expr(eid)? {
        Expr::Name(s) if *s == var => Some(0),
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } if is_var(*lhs) => extract_const_i64(ast, interner, *rhs),
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } if is_var(*rhs) => extract_const_i64(ast, interner, *lhs),
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } if is_var(*lhs) => extract_const_i64(ast, interner, *rhs)?.checked_neg(),
        _ => None,
    }
}

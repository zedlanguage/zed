//! Strictly iterative post-order AST surface checker for `jvp(f)` and
//! `jvp(f, x..., dx...)` calls inside a checked [`TypedUnit`], integrating
//! directly with [`crate::effects::EffectTable`] and AST kink analysis.

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Decl, DeclId, Expr, ExprId, Stmt};
use zed_types::TypeId;

use crate::effects::{ExternalEffects, push_non_block_children, push_stmt_body_exprs};
use crate::env::TypedUnit;

use super::check::check_jvp_call;
use super::{CheckedJvpSite, E_AD_ARITY_MISMATCH, JvpCheckRequest, JvpUnitReport};

enum WalkStep {
    Enter(ExprId),
    Check(ExprId),
}

/// Walks every declaration and expression in `ast` in iterative post-order
/// (zero native recursion) so nested higher-order calls like `jvp(jvp(f))`
/// populate inner result types before checking outer calls.
#[must_use]
pub fn check_unit_jvp_calls(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &mut TypedUnit,
    interner: &Interner,
    not_diff_atom: Option<SymId>,
) -> JvpUnitReport {
    let mut report = JvpUnitReport::default();
    let mut def_to_decl = build_def_decl_map(ast, top_decls, resolved);
    let mut roots: Vec<ExprId> = Vec::new();
    for &did in top_decls {
        push_decl_roots(ast, did, &mut roots);
    }
    let mut stack: Vec<WalkStep> = roots.into_iter().map(WalkStep::Enter).collect();

    while let Some(step) = stack.pop() {
        match step {
            WalkStep::Enter(eid) => {
                stack.push(WalkStep::Check(eid));
                let mut children = Vec::new();
                push_expr_children(ast, eid, &mut children);
                stack.extend(children.into_iter().map(WalkStep::Enter));
            }
            WalkStep::Check(eid) => {
                if let Some(Expr::Call { callee, args }) = ast.expr(eid)
                    && is_jvp_callee(ast, *callee, interner)
                {
                    let span = ast.expr_span(eid).unwrap_or_else(Span::synthetic);
                    let arg_exprs: Vec<ExprId> = args.iter().filter_map(|a| a.value).collect();
                    check_surface_jvp_site(
                        ast,
                        resolved,
                        &mut def_to_decl,
                        typed,
                        interner,
                        not_diff_atom,
                        eid,
                        &arg_exprs,
                        span,
                        &mut report,
                    );
                }
            }
        }
    }

    report
}

fn build_def_decl_map(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
) -> zed_hash::FastHashMap<DefId, DeclId> {
    let mut map = zed_hash::FastHashMap::default();
    let mut stack: Vec<DeclId> = top_decls.to_vec();
    let mut expr_stack: Vec<ExprId> = Vec::new();
    while let Some(mut did) = stack.pop() {
        while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
            did = *decl;
        }
        if let Some(def) = resolved.decl_def(did) {
            map.insert(def, did);
        }
        push_decl_roots(ast, did, &mut expr_stack);
        while let Some(eid) = expr_stack.pop() {
            if let Some(Expr::Block { stmts, tail }) = ast.expr(eid) {
                if let Some(t) = tail {
                    expr_stack.push(*t);
                }
                for &sid in stmts {
                    if let Some(Stmt::Decl(inner)) = ast.stmt(sid) {
                        stack.push(*inner);
                    } else {
                        push_stmt_body_exprs(ast, sid, &mut expr_stack);
                    }
                }
            } else {
                push_expr_children(ast, eid, &mut expr_stack);
            }
        }
    }
    map
}

fn is_jvp_callee(ast: &AstArena, callee: ExprId, interner: &Interner) -> bool {
    matches!(
        ast.expr(callee),
        Some(Expr::Name(sym)) if interner.resolve(*sym) == Some("jvp")
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "surface jvp site checker bridges AST, resolver, typed unit, effects, kink analysis, and report"
)]
fn check_surface_jvp_site(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    def_to_decl: &mut zed_hash::FastHashMap<DefId, DeclId>,
    typed: &mut TypedUnit,
    interner: &Interner,
    not_diff_atom: Option<SymId>,
    call_expr: ExprId,
    arg_exprs: &[ExprId],
    span: Span,
    report: &mut JvpUnitReport,
) {
    let Some((&fn_expr, rest)) = arg_exprs.split_first() else {
        report.diagnostics.push(DiagDoc::error(
            E_AD_ARITY_MISMATCH,
            span,
            "jvp requires at least 1 argument: jvp(f) or jvp(f, x..., dx...)",
        ));
        return;
    };

    let Some(callee_ty) = resolve_expr_type(resolved, typed, fn_expr) else {
        return;
    };
    let callee_effects = resolve_callable_effects(ast, resolved, typed, fn_expr);
    let may_kink = not_diff_atom.is_some()
        && callee_ast_may_kink(ast, resolved, def_to_decl, fn_expr, interner);

    let verdict = if rest.is_empty() {
        let mut req = JvpCheckRequest::curried(callee_ty, callee_effects, span);
        req.not_diff_atom = not_diff_atom;
        req.may_kink = may_kink;
        check_jvp_call(&mut typed.arena, &req, interner)
    } else if !rest.len().is_multiple_of(2) {
        Err(Box::new(DiagDoc::error(
            E_AD_ARITY_MISMATCH,
            span,
            format!(
                "applied jvp(f, x..., dx...) requires an equal number of primal and tangent arguments \
                    (found {} trailing arguments)",
                rest.len()
            ),
        )))
    } else {
        let (p_slice, t_slice) = rest.split_at(rest.len() / 2);
        let Some(p_tys) = collect_arg_types(resolved, typed, p_slice) else {
            return;
        };
        let Some(t_tys) = collect_arg_types(resolved, typed, t_slice) else {
            return;
        };
        let mut req = JvpCheckRequest::applied(callee_ty, callee_effects, &p_tys, &t_tys, span);
        req.not_diff_atom = not_diff_atom;
        req.may_kink = may_kink;
        check_jvp_call(&mut typed.arena, &req, interner)
    };

    match verdict {
        Ok(checked) => {
            typed.expr_types.insert(call_expr.0, checked.result_ty);
            report.checked_calls.push(CheckedJvpSite {
                expr: call_expr,
                span,
                typed: checked,
            });
        }
        Err(diag) => report.diagnostics.push(*diag),
    }
}

/// Strictly iterative AST + local call-graph scan detecting non-differentiable kinks
/// (`design/04-05 §9.3`: branches, comparisons, piecewise ops, integer casts, and opaque callees).
fn callee_ast_may_kink(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    def_to_decl: &zed_hash::FastHashMap<DefId, DeclId>,
    fn_expr: ExprId,
    interner: &Interner,
) -> bool {
    let mut visited_defs: FastHashSet<DefId> = FastHashSet::default();
    let mut expr_stack: Vec<ExprId> = Vec::new();
    let mut cur = fn_expr;
    while let Some(Expr::Call { callee, args }) = ast.expr(cur) {
        if !is_jvp_callee(ast, *callee, interner) {
            break;
        }
        let Some(inner_fn) = args.first().and_then(|a| a.value) else {
            return false;
        };
        cur = inner_fn;
    }
    match ast.expr(cur) {
        Some(Expr::Lambda { body, .. }) => expr_stack.push(*body),
        _ => {
            if let Some(def) = single_def_ref(resolved, cur)
                && let Some(&did) = def_to_decl.get(&def)
            {
                if visited_defs.insert(def) {
                    push_decl_roots(ast, did, &mut expr_stack);
                }
            } else if !is_smooth_callee_name(ast, cur, interner) {
                return true;
            }
        }
    }
    while let Some(eid) = expr_stack.pop() {
        if expr_is_kink(ast, eid, interner) {
            return true;
        }
        if let Some(Expr::Call { callee, .. }) = ast.expr(eid) {
            if let Some(def) = single_def_ref(resolved, *callee)
                && let Some(&did) = def_to_decl.get(&def)
            {
                if visited_defs.insert(def) {
                    push_decl_roots(ast, did, &mut expr_stack);
                }
            } else if !is_smooth_callee_name(ast, *callee, interner) {
                return true;
            }
        }
        push_expr_children(ast, eid, &mut expr_stack);
    }
    false
}

fn is_smooth_builtin_name(name: &str) -> bool {
    matches!(
        name,
        "exp" | "log" | "sqrt" | "sin" | "cos" | "tan" | "tanh" | "sinh" | "cosh" | "atan"
    )
}

fn is_smooth_callee_name(ast: &AstArena, eid: ExprId, interner: &Interner) -> bool {
    matches!(
        ast.expr(eid),
        Some(Expr::Name(sym)) if interner.resolve(*sym).is_some_and(is_smooth_builtin_name)
    )
}

fn is_kink_builtin_name(name: &str) -> bool {
    matches!(
        name,
        "abs" | "min" | "max" | "floor" | "ceil" | "round" | "trunc" | "sign" | "clamp" | "toInt"
    )
}

fn expr_is_kink(ast: &AstArena, eid: ExprId, interner: &Interner) -> bool {
    match ast.expr(eid) {
        Some(Expr::If { .. } | Expr::Match { .. }) => true,
        Some(Expr::Binary { op, .. }) => matches!(
            op,
            zed_syntax::ast::BinOp::Eq
                | zed_syntax::ast::BinOp::Ne
                | zed_syntax::ast::BinOp::Lt
                | zed_syntax::ast::BinOp::Le
                | zed_syntax::ast::BinOp::Gt
                | zed_syntax::ast::BinOp::Ge
        ),
        Some(Expr::Call { callee, .. }) => matches!(
            ast.expr(*callee),
            Some(Expr::Name(sym)) if interner.resolve(*sym).is_some_and(is_kink_builtin_name)
        ),
        Some(Expr::MethodCall { method, .. }) => {
            interner.resolve(*method).is_some_and(is_kink_builtin_name)
        }
        _ => false,
    }
}

fn collect_arg_types(
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    exprs: &[ExprId],
) -> Option<Vec<TypeId>> {
    exprs
        .iter()
        .map(|&e| resolve_expr_type(resolved, typed, e))
        .collect()
}

fn single_def_ref(resolved: &ResolvedUnit, eid: ExprId) -> Option<DefId> {
    match resolved.expr_resolution(eid) {
        Some(Resolution::Single(def)) => Some(*def),
        _ => None,
    }
}

fn resolve_expr_type(resolved: &ResolvedUnit, typed: &TypedUnit, eid: ExprId) -> Option<TypeId> {
    if let Some(ty) = typed.expr_type(eid) {
        return Some(ty);
    }
    if let Some(def) = single_def_ref(resolved, eid) {
        return typed.def_type(def);
    }
    None
}

fn resolve_callable_effects(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    fn_expr: ExprId,
) -> ExternalEffects {
    let mut eff = typed.expr_effects(fn_expr);
    if matches!(ast.expr(fn_expr), Some(Expr::Lambda { .. })) {
        eff |= typed.lambda_effects(fn_expr);
    }
    if let Some(def) = single_def_ref(resolved, fn_expr) {
        eff |= typed.def_effects(def);
    }
    eff
}

fn push_decl_roots(ast: &AstArena, mut did: DeclId, stack: &mut Vec<ExprId>) {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
        did = *decl;
    }
    match ast.decl(did) {
        Some(Decl::Function { params, body, .. } | Decl::Method { params, body, .. }) => {
            for p in params {
                if let Some(d) = p.default {
                    stack.push(d);
                }
            }
            stack.push(*body);
        }
        Some(Decl::Bind { value, .. } | Decl::Expr(value) | Decl::IndexedDef { value, .. }) => {
            stack.push(*value);
        }
        Some(Decl::Push { target, value }) => {
            stack.push(*value);
            stack.extend(target.keys.iter().copied());
        }
        _ => {}
    }
}

fn push_expr_children(ast: &AstArena, eid: ExprId, stack: &mut Vec<ExprId>) {
    let Some(expr) = ast.expr(eid) else {
        return;
    };
    match expr {
        Expr::Lambda { params, body } => {
            for p in params {
                if let Some(d) = p.default {
                    stack.push(d);
                }
            }
            stack.push(*body);
        }
        Expr::Block { stmts, tail } => {
            if let Some(t) = tail {
                stack.push(*t);
            }
            for &sid in stmts {
                if let Some(Stmt::Decl(did)) = ast.stmt(sid) {
                    push_decl_roots(ast, *did, stack);
                } else {
                    push_stmt_body_exprs(ast, sid, stack);
                }
            }
        }
        other => push_non_block_children(other, stack),
    }
}

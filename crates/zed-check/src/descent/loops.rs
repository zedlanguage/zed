//! Entry 5 bounded loop & generation verifier (`design/05-02 §4.2`):
//! classifies `Expr::Loop` (via finite-height `IterationOrder::Fix` or
//! decreasing numeric variant / step-clock bound) and `Expr::For` (finite domain).

use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BinOp, DisplayExpr, Expr, ExprId, InitTarget, LoopSyntaxSummary, RangeKind, Stmt,
    analyze_loop_syntax, is_primed_name,
};
use zed_types::{TypeArena, TypeId, TypeNode, is_finite_type};

use crate::descent::annots::const_eval_int;
use crate::descent::facts::FnBodyAnalysis;
use crate::descent::facts_pat::is_finite_collection_ty;
use crate::descent::numeric_expr::{AffineExpr, extract_affine_expr};
use crate::env::TypeEnv;
use crate::fix_check::{FixDomainKind, IterationOrder};
use crate::infer::CheckInputs;

/// Loop verification summary for one callable (Entry 5).
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct LoopBoundSummary {
    pub(crate) bounded_loops: usize,
    pub(crate) fix_loops: usize,
    pub(crate) has_log_loop: bool,
    pub(crate) unbounded: Option<(ExprId, Span)>,
}

struct LoopMeta {
    summary: LoopSyntaxSummary,
    initialized: FastHashSet<SymId>,
    step_locals: FastHashSet<SymId>,
    variant_syms: FastHashSet<SymId>,
}

/// Verifies every `Expr::Loop` and `Expr::For` inside one function body.
pub(crate) fn verify_member_loops(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    analysis: &FnBodyAnalysis,
) -> LoopBoundSummary {
    let mut out = LoopBoundSummary::default();
    for &loop_eid in &analysis.loop_exprs {
        let span = inputs
            .ast
            .expr_span(loop_eid)
            .unwrap_or_else(Span::synthetic);
        let meta = collect_loop_meta(inputs.ast, inputs.interner, loop_eid);
        if let Some(cls) = env.rec.fix_classifications.get(&loop_eid)
            && let IterationOrder::Fix(domain) = cls.order
            && is_finite_height_fix_loop(env, inputs.ast, inputs.interner, &meta, domain)
        {
            out.bounded_loops += 1;
            out.fix_loops += 1;
            continue;
        }
        match check_gen_loop_variant(inputs.ast, inputs.interner, loop_eid, &meta) {
            Some(is_log) => {
                out.bounded_loops += 1;
                out.has_log_loop |= is_log;
            }
            None => {
                out.unbounded = Some((loop_eid, span));
                return out;
            }
        }
    }
    for &for_eid in &analysis.for_exprs {
        let span = inputs
            .ast
            .expr_span(for_eid)
            .unwrap_or_else(Span::synthetic);
        if is_finite_for_loop(env, inputs.ast, for_eid) {
            out.bounded_loops += 1;
        } else {
            out.unbounded = Some((for_eid, span));
            return out;
        }
    }
    out
}

fn collect_loop_meta(ast: &AstArena, interner: &Interner, loop_eid: ExprId) -> LoopMeta {
    let summary = analyze_loop_syntax(ast, interner, loop_eid);
    let mut initialized = FastHashSet::default();
    for init in &summary.initials {
        if let Some(Stmt::Initial { target, .. }) = ast.stmt(init.stmt) {
            match target {
                InitTarget::Typed { name, .. } => {
                    initialized.insert(*name);
                }
                InitTarget::Names(names) => initialized.extend(names.iter().copied()),
                InitTarget::FrameBoundary { .. } | InitTarget::Indexed { .. } => {}
            }
        }
    }
    let step_locals: FastHashSet<SymId> = summary.step_locals.iter().map(|l| l.name).collect();
    let mut variant_syms: FastHashSet<SymId> = FastHashSet::default();
    if let Some(Expr::Loop {
        step_var: Some(t), ..
    }) = ast.expr(loop_eid)
    {
        variant_syms.insert(*t);
    }
    variant_syms.extend(summary.gen_vars.iter().copied());
    variant_syms.extend(step_locals.iter().copied());
    LoopMeta {
        summary,
        initialized,
        step_locals,
        variant_syms,
    }
}

/// Verifies that an `IterationOrder::Fix` loop ascends a provably finite-height
/// lattice (finite carrier/element/key type or idempotent join with loop-invariant
/// operands) and has no step-local shadowing of its generation variables.
fn is_finite_height_fix_loop(
    env: &TypeEnv,
    ast: &AstArena,
    interner: &Interner,
    meta: &LoopMeta,
    domain: FixDomainKind,
) -> bool {
    !meta.summary.gen_updates.is_empty()
        && meta.summary.gen_updates.iter().all(|upd| {
            let Some(base_sym) = upd.base_sym else {
                return false;
            };
            if !meta.initialized.contains(&base_sym) || meta.step_locals.contains(&base_sym) {
                return false;
            }
            let Some(Stmt::Bind { value, .. }) = upd.stmt.and_then(|s| ast.stmt(s)) else {
                return false;
            };
            if env
                .expr_types
                .get(value.0)
                .is_some_and(|&ty| is_finite_lattice_ty(&env.arena, ty, domain))
            {
                return true;
            }
            fix_rhs_is_invariant_join(ast, interner, *value, base_sym, &meta.variant_syms)
        })
}

fn is_finite_lattice_ty(arena: &TypeArena, ty: TypeId, domain: FixDomainKind) -> bool {
    match arena.get(ty) {
        Some(TypeNode::Union(items)) if !items.is_empty() => items
            .iter()
            .all(|&m| is_finite_lattice_atom(arena, m, domain)),
        _ => is_finite_lattice_atom(arena, ty, domain),
    }
}

fn is_finite_lattice_atom(arena: &TypeArena, ty: TypeId, domain: FixDomainKind) -> bool {
    if is_finite_type(arena, ty) {
        return true;
    }
    match arena.get(ty) {
        Some(TypeNode::Set(elem)) => is_finite_type(arena, *elem),
        Some(TypeNode::Morphism {
            permission, val, ..
        }) => {
            is_finite_type(arena, *permission)
                && (domain == FixDomainKind::Definedness || is_finite_type(arena, *val))
        }
        _ => false,
    }
}

fn fix_rhs_is_invariant_join(
    ast: &AstArena,
    interner: &Interner,
    rhs: ExprId,
    base_sym: SymId,
    variant_syms: &FastHashSet<SymId>,
) -> bool {
    match ast.expr(rhs) {
        Some(Expr::MethodCall {
            receiver,
            method,
            args,
        }) => {
            matches!(ast.expr(*receiver), Some(Expr::Name(s)) if *s == base_sym)
                && matches!(
                    interner.resolve(*method),
                    Some("union" | "insert" | "max" | "min")
                )
                && !args.is_empty()
                && args.iter().all(|a| {
                    a.value
                        .is_some_and(|e| expr_is_loop_invariant(ast, interner, e, variant_syms))
                })
        }
        Some(Expr::Call { callee, args }) => {
            let (Some(Expr::Name(fn_sym)), [a0, a1]) = (ast.expr(*callee), args.as_slice()) else {
                return false;
            };
            let (Some(fname), Some(e0), Some(e1)) = (interner.resolve(*fn_sym), a0.value, a1.value)
            else {
                return false;
            };
            if !matches!(fname, "max" | "min" | "bitOr" | "bitAnd") {
                return false;
            }
            let other = if matches!(ast.expr(e0), Some(Expr::Name(s)) if *s == base_sym) {
                e1
            } else if matches!(ast.expr(e1), Some(Expr::Name(s)) if *s == base_sym) {
                e0
            } else {
                return false;
            };
            expr_is_loop_invariant(ast, interner, other, variant_syms)
        }
        _ => false,
    }
}

fn is_finite_for_loop(env: &TypeEnv, ast: &AstArena, for_eid: ExprId) -> bool {
    let Some(Expr::For { gens, .. }) = ast.expr(for_eid) else {
        return false;
    };
    !gens.is_empty()
        && gens.iter().all(|g| match ast.expr(g.iter) {
            Some(Expr::Range { kind, .. }) => {
                matches!(kind, RangeKind::Below | RangeKind::Through)
            }
            Some(Expr::Array(_) | Expr::Display(DisplayExpr::Set(_) | DisplayExpr::Map(_))) => true,
            _ => env
                .expr_types
                .get(g.iter.0)
                .is_some_and(|&t| is_finite_collection_ty(&env.arena, t)),
        })
}

#[derive(Clone, Copy)]
enum TopStopKind {
    While,
    Until,
}

/// Checks whether a time-ordered `Gen` loop carries a verified Entry 5 variant:
/// returns `Some(true)` for halving `div d` (`O(log n)`), `Some(false)` for
/// linear step/countdown/countup (`O(n)`), or `None` when no variant is proved.
fn check_gen_loop_variant(
    ast: &AstArena,
    interner: &Interner,
    loop_eid: ExprId,
    meta: &LoopMeta,
) -> Option<bool> {
    let Expr::Loop { step_var, body } = ast.expr(loop_eid)? else {
        return None;
    };
    let top_stmts = match ast.expr(*body) {
        Some(Expr::Block { stmts, .. }) => stmts.as_slice(),
        _ => &[],
    };
    let top_stops = collect_top_stops(ast, top_stmts);

    if let Some(t_sym) = *step_var
        && !meta.step_locals.contains(&t_sym)
        && top_stops.iter().any(|&(kind, cond)| {
            stop_bounds_dir(ast, interner, cond, kind, t_sym, &meta.variant_syms, true)
        })
    {
        return Some(false);
    }

    for upd in &meta.summary.gen_updates {
        let (Some(base_sym), Some(sid)) = (upd.base_sym, upd.stmt) else {
            continue;
        };
        if !meta.initialized.contains(&base_sym) || meta.step_locals.contains(&base_sym) {
            continue;
        }
        let unique_top = top_stmts.contains(&sid)
            && meta
                .summary
                .gen_updates
                .iter()
                .filter(|u| u.base_sym == Some(base_sym))
                .count()
                == 1;
        if !unique_top {
            continue;
        }
        let Some(Stmt::Bind { value, .. }) = ast.stmt(sid) else {
            continue;
        };
        let Some(aff) = extract_affine_expr(ast, interner, *value) else {
            continue;
        };
        match aff {
            AffineExpr::VarOffset { var, offset }
                if var == base_sym
                    && offset != Int::zero()
                    && top_stops.iter().any(|&(kind, cond)| {
                        stop_bounds_dir(
                            ast,
                            interner,
                            cond,
                            kind,
                            base_sym,
                            &meta.variant_syms,
                            offset > Int::zero(),
                        )
                    }) =>
            {
                return Some(false);
            }
            AffineExpr::IntDiv { var, divisor }
                if var == base_sym
                    && divisor >= 2
                    && top_stops.iter().any(|&(kind, cond)| {
                        stop_bounds_positive_floor(ast, interner, cond, kind, base_sym)
                    }) =>
            {
                return Some(true);
            }
            _ => {}
        }
    }
    None
}

fn collect_top_stops(
    ast: &AstArena,
    stmts: &[zed_syntax::ast::StmtId],
) -> Vec<(TopStopKind, ExprId)> {
    let mut out = Vec::new();
    for &sid in stmts {
        match ast.stmt(sid) {
            Some(Stmt::While(c)) => out.push((TopStopKind::While, *c)),
            Some(Stmt::Until(c)) => out.push((TopStopKind::Until, *c)),
            _ => {}
        }
    }
    out
}

fn stop_bounds_dir(
    ast: &AstArena,
    interner: &Interner,
    cond: ExprId,
    kind: TopStopKind,
    var: SymId,
    variant_syms: &FastHashSet<SymId>,
    upward: bool,
) -> bool {
    let Some(Expr::Binary { op, lhs, rhs }) = ast.expr(cond) else {
        return false;
    };
    let (var_on_lhs, other) = if expr_is_var_or_primed(ast, interner, *lhs, var) {
        (true, *rhs)
    } else if expr_is_var_or_primed(ast, interner, *rhs, var) {
        (false, *lhs)
    } else {
        return false;
    };
    if !expr_is_loop_invariant(ast, interner, other, variant_syms) {
        return false;
    }
    let want_upper = matches!(kind, TopStopKind::While) == upward;
    if want_upper == var_on_lhs {
        matches!(op, BinOp::Lt | BinOp::Le)
    } else {
        matches!(op, BinOp::Gt | BinOp::Ge)
    }
}

/// Halving `k' = k div d` (`d >= 2`) only strictly decreases when the loop stop
/// enforces a strictly positive floor (`while k > c` with `c >= 0`,
/// `while k >= c` with `c >= 1`, `until k <= c` with `c >= 0`, or `until k < c`
/// with `c >= 1`).
fn stop_bounds_positive_floor(
    ast: &AstArena,
    interner: &Interner,
    cond: ExprId,
    kind: TopStopKind,
    var: SymId,
) -> bool {
    let Some(Expr::Binary { op, lhs, rhs }) = ast.expr(cond) else {
        return false;
    };
    let (var_on_lhs, other) = if expr_is_var_or_primed(ast, interner, *lhs, var) {
        (true, *rhs)
    } else if expr_is_var_or_primed(ast, interner, *rhs, var) {
        (false, *lhs)
    } else {
        return false;
    };
    let Some(bound) = const_eval_int(ast, interner, other) else {
        return false;
    };
    let strict_op = match (kind, var_on_lhs, op) {
        (TopStopKind::While, true, BinOp::Gt)
        | (TopStopKind::While, false, BinOp::Lt)
        | (TopStopKind::Until, true, BinOp::Le)
        | (TopStopKind::Until, false, BinOp::Ge) => Some(true),
        (TopStopKind::While, true, BinOp::Ge)
        | (TopStopKind::While, false, BinOp::Le)
        | (TopStopKind::Until, true, BinOp::Lt)
        | (TopStopKind::Until, false, BinOp::Gt) => Some(false),
        _ => None,
    };
    match strict_op {
        Some(true) => bound >= Int::zero(),
        Some(false) => bound >= Int::one(),
        None => false,
    }
}

fn expr_is_var_or_primed(ast: &AstArena, interner: &Interner, eid: ExprId, base: SymId) -> bool {
    match ast.expr(eid) {
        Some(Expr::Name(s)) => *s == base || is_primed_name(interner, *s) == Some(base),
        _ => false,
    }
}

/// Iteratively checks whether `root` is loop-invariant (contains no reference to
/// loop-variant symbols or primed state names).
fn expr_is_loop_invariant(
    ast: &AstArena,
    interner: &Interner,
    root: ExprId,
    variant_syms: &FastHashSet<SymId>,
) -> bool {
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        let Some(expr) = ast.expr(eid) else {
            return false;
        };
        match expr {
            Expr::Int(_) | Expr::Bool(_) | Expr::Atom(_) | Expr::String(_) => {}
            Expr::Name(s) => {
                if variant_syms.contains(s) || is_primed_name(interner, *s).is_some() {
                    return false;
                }
            }
            Expr::Unary { operand, .. }
            | Expr::Field {
                receiver: operand, ..
            }
            | Expr::SafeField {
                receiver: operand, ..
            }
            | Expr::ReadFacet {
                receiver: operand, ..
            } => stack.push(*operand),
            Expr::Binary { lhs, rhs, .. }
            | Expr::Index {
                receiver: lhs,
                index: rhs,
            } => {
                stack.push(*lhs);
                stack.push(*rhs);
            }
            _ => return false,
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finite_lattice_ty_requires_finite_codomain_under_lattice_but_not_definedness() {
        let mut a = TypeArena::new();
        let (b, i) = (a.bool_ty, a.int_ty);
        let (mbi, mbb, mib) = (a.map(b, i), a.map(b, b), a.map(i, b));
        let (sb, si) = (a.set(b), a.set(i));
        assert!(is_finite_lattice_ty(&a, mbi, FixDomainKind::Definedness));
        assert!(!is_finite_lattice_ty(&a, mbi, FixDomainKind::Lattice));
        assert!(is_finite_lattice_ty(&a, mbb, FixDomainKind::Lattice));
        assert!(!is_finite_lattice_ty(&a, mib, FixDomainKind::Definedness));
        assert!(is_finite_lattice_ty(&a, sb, FixDomainKind::Lattice));
        assert!(!is_finite_lattice_ty(&a, si, FixDomainKind::Lattice));
        assert!(is_finite_lattice_ty(&a, b, FixDomainKind::Lattice));
        let (u_ok, u_bad) = (a.union([mbi, mbb]), a.union([mbi, mib]));
        assert!(is_finite_lattice_ty(&a, u_ok, FixDomainKind::Definedness));
        assert!(!is_finite_lattice_ty(&a, u_ok, FixDomainKind::Lattice));
        assert!(!is_finite_lattice_ty(&a, u_bad, FixDomainKind::Definedness));
    }
}

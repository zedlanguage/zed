//! Entry 5 bounded loop & generation verifier (`design/05-02 §4.2`):
//! classifies `Expr::Loop` (via finite-height `IterationOrder::Fix` or
//! decreasing numeric variant / step-clock bound) and `Expr::For` (finite domain).

mod bound_locals;
mod fix_height;
mod variant;
mod variant_extract;
mod variant_fp;
mod variant_linear;

use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BinOp, DisplayExpr, Expr, ExprId, InitTarget, LoopSyntaxSummary, RangeKind, Stmt,
    analyze_loop_syntax, is_primed_name,
};
use zed_types::is_subtype;

use self::bound_locals::collect_loop_bound_locals;
use self::fix_height::is_finite_height_fix_loop;
use self::variant::verify_multi_var_loop_variant;
use crate::descent::facts::FnBodyAnalysis;
use crate::descent::facts_pat::is_finite_collection_ty;
use crate::env::TypeEnv;
use crate::fix_check::IterationOrder;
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
    bound_locals: FastHashSet<SymId>,
    variant_syms: FastHashSet<SymId>,
}

/// Verifies every `Expr::Loop` and `Expr::For` inside one function body.
pub(crate) fn verify_member_loops(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    analysis: &FnBodyAnalysis,
    decl_measure: Option<ExprId>,
) -> LoopBoundSummary {
    let mut out = LoopBoundSummary::default();
    let single_loop_fallback = (analysis.loop_exprs.len() == 1)
        .then_some(decl_measure)
        .flatten();
    for &loop_eid in &analysis.loop_exprs {
        let span = inputs
            .ast
            .expr_span(loop_eid)
            .unwrap_or_else(Span::synthetic);
        let meta = collect_loop_meta(inputs.ast, inputs.interner, loop_eid);
        let explicit_measure = analysis
            .loop_measures
            .get(&loop_eid)
            .copied()
            .or(single_loop_fallback);
        if explicit_measure.is_none()
            && let Some(cls) = env.rec.fix_classifications.get(&loop_eid)
            && let IterationOrder::Fix(domain) = cls.order
            && is_finite_height_fix_loop(env, inputs.ast, inputs.interner, &meta, domain)
        {
            out.bounded_loops += 1;
            out.fix_loops += 1;
            continue;
        }
        match check_gen_loop_variant(
            env,
            inputs.ast,
            inputs.interner,
            loop_eid,
            &meta,
            explicit_measure,
        ) {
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

pub(super) fn expr_is_int(env: &TypeEnv, ast: &AstArena, eid: ExprId) -> bool {
    match env.expr_types.get(eid.0) {
        Some(&ty) => {
            ty != env.arena.never && is_subtype(&env.arena, ty, env.arena.int_ty).unwrap_or(false)
        }
        None => !expr_has_non_int_literal(ast, eid),
    }
}

fn expr_has_non_int_literal(ast: &AstArena, root: ExprId) -> bool {
    let mut work = vec![root];
    while let Some(eid) = work.pop() {
        match ast.expr(eid) {
            Some(
                Expr::Rat(_)
                | Expr::Float(_)
                | Expr::String(_)
                | Expr::StringInterp { .. }
                | Expr::Bool(_)
                | Expr::Atom(_),
            ) => return true,
            Some(Expr::Unary { operand, .. }) => work.push(*operand),
            Some(Expr::Binary { lhs, rhs, .. }) => {
                work.push(*lhs);
                work.push(*rhs);
            }
            Some(Expr::Block {
                stmts,
                tail: Some(t),
            }) if stmts.is_empty() => work.push(*t),
            _ => {}
        }
    }
    false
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
    let mut bound_locals = collect_loop_bound_locals(ast, interner, loop_eid);
    bound_locals.extend(step_locals.iter().copied());
    let mut variant_syms = bound_locals.clone();
    variant_syms.extend(summary.gen_vars.iter().copied());
    LoopMeta {
        summary,
        initialized,
        step_locals,
        bound_locals,
        variant_syms,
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
            Some(
                Expr::Array(_)
                | Expr::Display(DisplayExpr::Set(_) | DisplayExpr::Map(_) | DisplayExpr::BiMap(_)),
            ) => true,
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
    env: &TypeEnv,
    ast: &AstArena,
    interner: &Interner,
    loop_eid: ExprId,
    meta: &LoopMeta,
    explicit_measure: Option<ExprId>,
) -> Option<bool> {
    let Expr::Loop { step_var, body } = ast.expr(loop_eid)? else {
        return None;
    };
    let top_stmts = match ast.expr(*body) {
        Some(Expr::Block { stmts, .. }) => stmts.as_slice(),
        _ => &[],
    };
    let top_stops = collect_top_stops(ast, top_stmts);

    if explicit_measure.is_none()
        && let Some(t_sym) = *step_var
        && !meta.step_locals.contains(&t_sym)
        && top_stops.iter().any(|&(kind, cond)| {
            stop_bounds_dir(env, ast, interner, cond, kind, t_sym, &meta.variant_syms)
        })
    {
        return Some(false);
    }

    verify_multi_var_loop_variant(
        env,
        ast,
        interner,
        top_stmts,
        &top_stops,
        meta,
        explicit_measure,
    )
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
    env: &TypeEnv,
    ast: &AstArena,
    interner: &Interner,
    cond: ExprId,
    kind: TopStopKind,
    var: SymId,
    variant_syms: &FastHashSet<SymId>,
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
    if !expr_is_int(env, ast, other) || !expr_is_loop_invariant(ast, interner, other, variant_syms)
    {
        return false;
    }
    let want_upper = matches!(kind, TopStopKind::While);
    if want_upper == var_on_lhs {
        matches!(op, BinOp::Lt | BinOp::Le)
    } else {
        matches!(op, BinOp::Gt | BinOp::Ge)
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
pub(super) fn expr_is_loop_invariant(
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
            Expr::Else { expr, arms } => {
                stack.push(*expr);
                for arm in arms {
                    stack.push(arm.body);
                }
            }
            _ => return false,
        }
    }
    true
}

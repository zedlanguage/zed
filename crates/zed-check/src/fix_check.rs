//! Monotone `fix` vs time-ordered `gen` loop classification (`design/03-04 §4.6`,
//! `design/03-01` `T-Fix`, `R4-02a/rec-scc`).
//!
//! Strictly iterative `O(V + E)` analysis over [`zed_syntax::ast::analyze_loop_syntax`]
//! separating every `Expr::Loop` into either:
//! - [`IterationOrder::Fix`]`(`[`FixDomainKind::Lattice`]`)` — monotone inflationary
//!   join-semilattice ascent (ACC / `p`-stable) with no active stop or a
//!   convergence-only `until x' == x` guard;
//! - [`IterationOrder::Fix`]`(`[`FixDomainKind::Definedness`]`)` — monotone
//!   partial-map growth over `(K ⇀ V, ⊑, ∅)` without key deletion or overwriting
//!   committed entries;
//! - [`IterationOrder::Gen`] — time-ordered generation loop forced by an active
//!   `while`/`until`/`break;` stop, explicit step-clock / `k >= 2` history
//!   lookback, or non-monotone state update.

mod acc;
mod guards;
mod monotone;
mod orders;
mod polarity;
mod updates;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BinOp, DeclId, Expr, ExprId, LoopKind, LoopSyntaxSummary, StopKind,
    analyze_loop_syntax, is_primed_name,
};

use crate::env::{TypeEnv, TypedUnit};
use crate::infer::CheckInputs;
use crate::rec::{push_decl_exprs, push_expr_children_with_owner};

use self::monotone::{MonotoneInfo, collect_monotone_info};
use self::orders::VarDomainClass;
use self::updates::classify_all_updates;

/// Stable diagnostic code reserved for explicit `fix`-order violations in
/// downstream verification passes.
pub const E_FIX_NON_MONOTONE: &str = "E_FIX_NON_MONOTONE";

/// Information-ordered fixpoint domain kind (`design/03-01` `T-Fix`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FixDomainKind {
    /// Monotone inflationary step over a join-semilattice (`Set` union, `bool`
    /// `||`/`&&`, bounded `max`/`min`, `bitOr`/`bitAnd`).
    Lattice,
    /// Monotone partial-map growth over the definedness lattice `(K ⇀ V, ⊑, ∅)`.
    Definedness,
}

/// Kernel iteration order assigned to a `loop` expression (`design/03-04 §4.6`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum IterationOrder {
    /// Information-ordered least fixed point (`fix(init, step, kind)`).
    Fix(FixDomainKind),
    /// Time-ordered generation sequence (`gen(init, step, guard, guard_pos)`).
    Gen,
}

/// Structured reason explaining why a `loop` is forced onto time-ordered `gen`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum GenForceReason {
    /// Loop contains a pre-step `while` stop guard.
    ActiveWhileStop,
    /// Loop contains a non-convergence `until` stop guard.
    ActiveUntilStop,
    /// Loop contains a deterministic `break;` checkpoint.
    ActiveBreakStop,
    /// Loop explicitly reads its step clock variable `t` (`loop t`).
    StepClockDependence,
    /// Loop reads history `::frames` at lookback depth `>= 2` or dynamically.
    HistoryLookbackDepth {
        /// Static lookback depth (`i64::MAX` when dynamic or whole-history read).
        depth: i64,
    },
    /// Generation variable update is non-monotone or non-inflationary.
    NonMonotoneUpdate {
        /// Base generation variable symbol.
        var: SymId,
    },
    /// Partial-map update deletes keys or unconditionally overwrites committed entries.
    PartialMapOverwriteOrDelete {
        /// Base generation variable symbol.
        var: SymId,
    },
    /// Loop updates no generation variables.
    EmptyLoopBody,
}

/// Complete `fix` vs `gen` classification evidence stored on [`TypedUnit`] for
/// downstream `gen-zir`, `descent-table`, and `term-verify`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FixClassification {
    /// Expression handle of the classified `Expr::Loop`.
    pub loop_expr: ExprId,
    /// Source span of the loop expression.
    pub span: Span,
    /// Classified kernel iteration order (`Fix(Lattice|Definedness)` or `Gen`).
    pub order: IterationOrder,
    /// Fixpoint domain when `order == IterationOrder::Fix(d)`, else `None`.
    pub domain: Option<FixDomainKind>,
    /// Empty iff `order` is `Fix(_)`; otherwise every reason forcing `Gen`.
    pub reasons: Vec<GenForceReason>,
    /// True iff the loop carries a convergence-only `until` guard (`x' == x`).
    pub convergence_only_until: bool,
}

impl TypedUnit {
    /// Returns all per-loop `fix` vs `gen` classifications in the unit.
    #[must_use]
    pub const fn fix_classifications(&self) -> &FastHashMap<ExprId, FixClassification> {
        &self.rec_summary.fix_classifications
    }

    /// Returns the `fix` vs `gen` classification for `loop_expr`, if any.
    #[must_use]
    pub fn loop_classification(&self, loop_expr: ExprId) -> Option<&FixClassification> {
        self.rec_summary.fix_classifications.get(&loop_expr)
    }
}

/// Classifies a single `Expr::Loop` expression into `IterationOrder::Fix(Lattice)`,
/// `IterationOrder::Fix(Definedness)`, or `IterationOrder::Gen`.
#[must_use]
pub fn classify_loop_iteration_order(
    env: &TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    loop_expr: ExprId,
) -> FixClassification {
    let monotone = collect_monotone_info(env, ast, resolved, interner, None);
    classify_loop_with_monotone_info(env, ast, resolved, interner, loop_expr, &monotone)
}

fn classify_loop_with_monotone_info(
    env: &TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    loop_expr: ExprId,
    monotone: &MonotoneInfo,
) -> FixClassification {
    let span = ast.expr_span(loop_expr).unwrap_or_else(Span::synthetic);
    let summary = analyze_loop_syntax(ast, interner, loop_expr);
    let mut reasons = Vec::new();

    if summary.gen_vars.is_empty() {
        reasons.push(GenForceReason::EmptyLoopBody);
    }

    let convergence_only_until = check_stops(ast, interner, &summary, &mut reasons);
    check_clock_and_history(ast, interner, loop_expr, &summary, &mut reasons);
    let domain_class = classify_all_updates(
        env,
        ast,
        resolved,
        interner,
        loop_expr,
        &summary,
        monotone,
        &mut reasons,
    );

    if !reasons.is_empty() {
        return FixClassification {
            loop_expr,
            span,
            order: IterationOrder::Gen,
            domain: None,
            reasons,
            convergence_only_until,
        };
    }

    let domain = match domain_class {
        Some(VarDomainClass::Definedness) => FixDomainKind::Definedness,
        _ => FixDomainKind::Lattice,
    };
    FixClassification {
        loop_expr,
        span,
        order: IterationOrder::Fix(domain),
        domain: Some(domain),
        reasons,
        convergence_only_until,
    }
}

/// Iteratively walks every top-level declaration in `top_decls`, verifying
/// `@monotone` callables by `DefId` and classifying every `Expr::Loop`.
pub(crate) fn classify_unit_loops(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    top_decls: &[DeclId],
) {
    let mut mon_diags = Vec::new();
    let monotone = collect_monotone_info(
        env,
        inputs.ast,
        inputs.resolved,
        inputs.interner,
        Some(&mut mon_diags),
    );
    for d in mon_diags {
        env.push_diag(d);
    }
    let mut work: Vec<(ExprId, Option<DefId>)> = Vec::new();
    for &decl_id in top_decls {
        push_decl_exprs(inputs.ast, decl_id, None, &mut work);
    }
    let mut loops = Vec::new();
    while let Some((eid, owner)) = work.pop() {
        if matches!(inputs.ast.expr(eid), Some(Expr::Loop { .. })) {
            loops.push(eid);
        }
        push_expr_children_with_owner(inputs.ast, eid, owner, &mut work);
    }
    for loop_expr in loops {
        let info = classify_loop_with_monotone_info(
            env,
            inputs.ast,
            inputs.resolved,
            inputs.interner,
            loop_expr,
            &monotone,
        );
        env.rec.fix_classifications.insert(loop_expr, info);
    }
}

fn check_stops(
    ast: &AstArena,
    interner: &Interner,
    summary: &LoopSyntaxSummary,
    reasons: &mut Vec<GenForceReason>,
) -> bool {
    let mut has_while = false;
    let mut has_break = false;
    let mut has_until = false;
    let mut all_until_convergence = true;

    for stop in &summary.stops {
        match stop.kind {
            StopKind::While => {
                if !has_while {
                    has_while = true;
                    reasons.push(GenForceReason::ActiveWhileStop);
                }
            }
            StopKind::Break => {
                if !has_break {
                    has_break = true;
                    reasons.push(GenForceReason::ActiveBreakStop);
                }
            }
            StopKind::Until => {
                has_until = true;
                let ok = stop.cond.is_some_and(|c| {
                    is_convergence_until_guard(ast, interner, c, &summary.gen_vars)
                });
                if !ok {
                    all_until_convergence = false;
                }
            }
        }
    }

    if has_until && !all_until_convergence {
        reasons.push(GenForceReason::ActiveUntilStop);
    }
    has_until && all_until_convergence && !has_while && !has_break
}

/// Returns `true` iff `cond` is a pure convergence guard (`x' == x` or a
/// conjunction / tuple equality covering every generation variable in `gen_vars`).
fn is_convergence_until_guard(
    ast: &AstArena,
    interner: &Interner,
    cond: ExprId,
    gen_vars: &[SymId],
) -> bool {
    if gen_vars.is_empty() {
        return false;
    }
    let gen_set: FastHashSet<SymId> = gen_vars.iter().copied().collect();
    let mut covered: FastHashSet<SymId> = FastHashSet::default();
    let mut work = vec![cond];

    while let Some(eid) = work.pop() {
        match ast.expr(eid) {
            Some(Expr::Binary {
                op: BinOp::And,
                lhs,
                rhs,
            }) => {
                work.push(*lhs);
                work.push(*rhs);
            }
            Some(Expr::Binary {
                op: BinOp::Eq,
                lhs,
                rhs,
            }) => {
                if !match_convergence_eq(ast, interner, *lhs, *rhs, &gen_set, &mut covered) {
                    return false;
                }
            }
            _ => return false,
        }
    }
    covered.len() == gen_set.len()
}

fn match_convergence_eq(
    ast: &AstArena,
    interner: &Interner,
    lhs: ExprId,
    rhs: ExprId,
    gen_set: &FastHashSet<SymId>,
    covered: &mut FastHashSet<SymId>,
) -> bool {
    match (ast.expr(lhs), ast.expr(rhs)) {
        (Some(Expr::Name(a)), Some(Expr::Name(b))) => {
            if let Some(base) = pair_primed_and_base(interner, *a, *b)
                && gen_set.contains(&base)
            {
                covered.insert(base);
                return true;
            }
            false
        }
        (Some(Expr::Tuple(la)), Some(Expr::Tuple(rb)))
            if la.len() == rb.len() && !la.is_empty() =>
        {
            for (&le, &re) in la.iter().zip(rb.iter()) {
                match (ast.expr(le), ast.expr(re)) {
                    (Some(Expr::Name(a)), Some(Expr::Name(b))) => {
                        if let Some(base) = pair_primed_and_base(interner, *a, *b)
                            && gen_set.contains(&base)
                        {
                            covered.insert(base);
                            continue;
                        }
                        return false;
                    }
                    _ => return false,
                }
            }
            true
        }
        _ => false,
    }
}

fn pair_primed_and_base(interner: &Interner, a: SymId, b: SymId) -> Option<SymId> {
    if is_primed_name(interner, a) == Some(b) {
        Some(b)
    } else if is_primed_name(interner, b) == Some(a) {
        Some(a)
    } else {
        None
    }
}

fn check_clock_and_history(
    ast: &AstArena,
    interner: &Interner,
    loop_expr: ExprId,
    summary: &LoopSyntaxSummary,
    reasons: &mut Vec<GenForceReason>,
) {
    let step_var = match summary.kind {
        Some(LoopKind::Loop { step_var }) => step_var,
        _ => None,
    };
    let mut exempt_step_exprs: FastHashSet<ExprId> = FastHashSet::default();
    let mut max_bad_depth: Option<i64> = None;

    for site in &summary.frame_lookbacks {
        match site.index {
            None => max_bad_depth = Some(i64::MAX),
            Some(idx_expr) => match extract_step_lookback(ast, interner, idx_expr, step_var) {
                Some((1, Some(step_e))) => {
                    exempt_step_exprs.insert(step_e);
                }
                Some((depth, _)) if depth >= 2 => {
                    max_bad_depth = Some(max_bad_depth.map_or(depth, |prev| prev.max(depth)));
                }
                _ => max_bad_depth = Some(i64::MAX),
            },
        }
    }
    if let Some(depth) = max_bad_depth {
        reasons.push(GenForceReason::HistoryLookbackDepth { depth });
    }
    if let Some(t_sym) = step_var
        && loop_body_reads_step_var(ast, loop_expr, t_sym, &exempt_step_exprs)
    {
        reasons.push(GenForceReason::StepClockDependence);
    }
}

/// Parses `t - k` (returning `Some((k, Some(t_expr)))`) for a positive integer literal `k`.
fn extract_step_lookback(
    ast: &AstArena,
    interner: &Interner,
    idx_expr: ExprId,
    step_var: Option<SymId>,
) -> Option<(i64, Option<ExprId>)> {
    let t_sym = step_var?;
    let Some(Expr::Binary {
        op: BinOp::Sub,
        lhs,
        rhs,
    }) = ast.expr(idx_expr)
    else {
        return None;
    };
    if !matches!(ast.expr(*lhs), Some(Expr::Name(s)) if *s == t_sym) {
        return None;
    }
    let Some(Expr::Int(lit_sym)) = ast.expr(*rhs) else {
        return None;
    };
    let text = interner.resolve(*lit_sym)?;
    let k: i64 = text.replace('_', "").parse().ok()?;
    (k >= 1).then_some((k, Some(*lhs)))
}

fn loop_body_reads_step_var(
    ast: &AstArena,
    loop_expr: ExprId,
    t_sym: SymId,
    exempt_exprs: &FastHashSet<ExprId>,
) -> bool {
    let Some(Expr::Loop { body, .. }) = ast.expr(loop_expr) else {
        return false;
    };
    let mut work = vec![(*body, None)];
    while let Some((eid, owner)) = work.pop() {
        if exempt_exprs.contains(&eid) {
            continue;
        }
        match ast.expr(eid) {
            Some(Expr::Name(s)) if *s == t_sym => return true,
            Some(Expr::Loop {
                step_var: Some(inner),
                ..
            }) if *inner == t_sym => continue,
            Some(Expr::Loop {
                body: inner_body, ..
            }) => work.push((*inner_body, owner)),
            Some(Expr::Lambda { params, body }) => {
                for p in params {
                    if let Some(def_e) = p.default {
                        work.push((def_e, owner));
                    }
                }
                if !params.iter().any(|p| p.name == t_sym) {
                    work.push((*body, owner));
                }
            }
            _ => push_expr_children_with_owner(ast, eid, owner, &mut work),
        }
    }
    false
}

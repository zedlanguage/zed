//! Presburger closed-form `::len` step-count synthesis (`design/03-04 §4.4`).

#[path = "presburger_break.rs"]
mod presburger_break;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{
    AstArena, BinOp, BindTarget, Decl, Expr, ExprId, InitTarget, LoopSyntaxSummary, Stmt, StopKind,
    is_primed_name,
};

use crate::gen_check::boundary_expr::extract_const_i64;

use self::presburger_break::{body_has_return, collect_break_step_forms, match_cmp_var_bound};

/// Closed-form Presburger piecewise-linear expression for `sim::len` (`§4.4`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ClosedFormLen {
    /// Known exact compile-time step count `c >= 0`.
    ExactConst(u64),
    /// `max(bound, 0)` (e.g. `while t < n`).
    MaxZero {
        /// Loop-invariant upper bound expression `n`.
        bound: ExprId,
        /// Additive adjustment (`0` for `t < n`, `+1` for `t <= n`).
        delta: i64,
    },
    /// `max(min_steps, (bound - start + inclusive_adj + |step| - 1) div |step|)`
    /// for an affine induction variable (`k' = k + c` with constant `c != 0`).
    AffineCeilDiv {
        /// Initial value expression `a` (or `None` when starting at `0`).
        start: Option<ExprId>,
        /// Constant initial value when statically known.
        start_const: Option<i64>,
        /// Loop-invariant bound expression `b`.
        bound: ExprId,
        /// Constant bound value when statically known.
        bound_const: Option<i64>,
        /// Constant non-zero step `c` (`c > 0` ascending, `c < 0` descending).
        step: i64,
        /// Inclusive/unprimed adjustment in `i128` (`0` or `1`, plus `|step|` on unprimed `until`/`break`).
        inclusive_adj: i128,
        /// Minimum step count (`0` for `while`, `1` for `until` and `break`).
        min_steps: u64,
    },
    /// Exact length of a stop-free, guard-free `for` generator domain expression.
    DomainLen(ExprId),
    /// Minimum of multiple Presburger-bounded stop conditions.
    Min(Vec<ClosedFormLen>),
}

impl ClosedFormLen {
    /// Returns the exact compile-time constant length if statically evaluable
    /// and representable in `u64` (`None` if symbolic or `> u64::MAX`).
    #[must_use]
    pub fn exact_const(&self) -> Option<u64> {
        match self {
            Self::ExactConst(c) => Some(*c),
            Self::MaxZero { .. } | Self::DomainLen(_) => None,
            Self::AffineCeilDiv {
                start_const: Some(a),
                bound_const: Some(b),
                step,
                inclusive_adj,
                min_steps,
                ..
            } if *step != 0 => {
                let a128 = i128::from(*a);
                let b128 = i128::from(*b);
                let diff = if *step > 0 {
                    b128 - a128 + *inclusive_adj
                } else {
                    a128 - b128 + *inclusive_adj
                };
                let abs_step = i128::from(*step).abs();
                let raw = if diff <= 0 {
                    0u64
                } else {
                    u64::try_from((diff + abs_step - 1) / abs_step).ok()?
                };
                Some(raw.max(*min_steps))
            }
            Self::AffineCeilDiv { .. } => None,
            Self::Min(items) => {
                let mut best: Option<u64> = None;
                for item in items {
                    let c = item.exact_const()?;
                    best = Some(best.map_or(c, |prev| prev.min(c)));
                }
                best
            }
        }
    }
}

/// Classification of a loop's or `for`'s step count (`§4.4`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StepCountKind {
    /// Statically counted via Presburger quantifier elimination.
    Presburger(ClosedFormLen),
    /// Non-Presburger stop (e.g. `t * t < n`, `k' = 2 * k`, data-dependent) or
    /// unguarded loop requiring runtime stop testing.
    RuntimeTested,
}

/// Complete synthesized step-count plan for a `loop` or `for` expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StepCountPlan {
    /// Static Presburger closed form or runtime-tested classification.
    pub kind: StepCountKind,
    /// True when the loop has a statically proven upper step bound (permitting
    /// runtime `sim::frames` without an explicit `with bound(n)`).
    pub has_upper_bound: bool,
    /// True when `sim::len` may be `0` (forcing `#outOfBounds` on step-locals
    /// read as `sim.y` and requiring `-1` sentinels for exported generation vars).
    pub may_be_zero: bool,
    /// Exact constant step count when statically known (`0`, `10`, etc.).
    pub exact_const: Option<u64>,
}

impl StepCountPlan {
    /// Returns `true` when the loop is statically counted (enabling key-only
    /// parallel `fam` splitting per `§4.4`).
    #[must_use]
    pub const fn is_statically_counted(&self) -> bool {
        matches!(self.kind, StepCountKind::Presburger(_))
    }
}

/// Affine induction variable tracked by Presburger synthesis: `initial var = a; var' = var + step`.
#[derive(Clone, Copy, Debug)]
pub(super) struct InductionVar {
    pub(super) start: Option<ExprId>,
    pub(super) start_const: Option<i64>,
    pub(super) step: i64,
}

/// Synthesizes the Presburger closed-form `::len` (or `RuntimeTested`) for a
/// `loop` expression from its `initial`, primed updates, unconditional
/// `while`/`until` stops, and affine `break;` reach conditions.
#[must_use]
pub fn synthesize_loop_step_count(
    arena: &AstArena,
    interner: &Interner,
    summary: &LoopSyntaxSummary,
    step_var: Option<SymId>,
    body: ExprId,
) -> StepCountPlan {
    let has_any_while = summary.while_stops().next().is_some();
    let has_uncond_until = summary.until_stops().any(|s| s.unconditional);
    let has_any_break = summary.break_stops().next().is_some();

    let inductions = collect_affine_inductions(arena, interner, summary, step_var, body);
    let non_invariant = collect_loop_bound_names(arena, summary, step_var);
    let (break_forms, has_return) = if has_any_break {
        collect_break_step_forms(arena, interner, body, &inductions, &non_invariant)
    } else {
        (FastHashMap::default(), body_has_return(arena, body))
    };

    let mut forms: Vec<ClosedFormLen> = Vec::new();
    let mut all_stops_presburger = !summary.stops.is_empty() && !has_return;

    for stop in &summary.stops {
        match stop.kind {
            StopKind::While | StopKind::Until => {
                if !stop.unconditional {
                    all_stops_presburger = false;
                    continue;
                }
                let is_until = stop.kind == StopKind::Until;
                if let Some(cond) = stop.cond
                    && let Some(cf) = match_presburger_guard(
                        arena,
                        interner,
                        cond,
                        is_until,
                        &inductions,
                        &non_invariant,
                    )
                {
                    forms.push(cf);
                } else {
                    all_stops_presburger = false;
                }
            }
            StopKind::Break => {
                if let Some(Some(cf)) = break_forms.get(&stop.stmt).cloned() {
                    forms.push(cf);
                } else {
                    all_stops_presburger = false;
                }
            }
        }
    }

    finalize_step_count_plan(
        forms,
        all_stops_presburger,
        has_any_while,
        has_uncond_until,
        has_any_break,
    )
}

fn finalize_step_count_plan(
    mut forms: Vec<ClosedFormLen>,
    all_stops_presburger: bool,
    has_any_while: bool,
    has_uncond_until: bool,
    has_any_break: bool,
) -> StepCountPlan {
    let closed = match forms.len() {
        0 => None,
        1 => forms.pop(),
        _ => Some(ClosedFormLen::Min(forms)),
    };
    let exact_const = if all_stops_presburger {
        closed.as_ref().and_then(ClosedFormLen::exact_const)
    } else {
        None
    };
    let has_upper_bound = closed.is_some();
    let may_be_zero = match exact_const {
        Some(0) => true,
        Some(_) => false,
        None => has_any_while || (!has_uncond_until && !has_any_break),
    };
    let kind = match closed {
        Some(cf) if all_stops_presburger => StepCountKind::Presburger(cf),
        _ => StepCountKind::RuntimeTested,
    };

    StepCountPlan {
        kind,
        has_upper_bound,
        may_be_zero,
        exact_const,
    }
}

fn collect_loop_bound_names(
    arena: &AstArena,
    summary: &LoopSyntaxSummary,
    step_var: Option<SymId>,
) -> FastHashSet<SymId> {
    let mut names = FastHashSet::default();
    if let Some(t) = step_var {
        names.insert(t);
    }
    names.extend(summary.gen_vars.iter().copied());
    names.extend(summary.step_locals.iter().map(|sl| sl.name));
    for init in &summary.initials {
        if let Some(Stmt::Initial { target, .. }) = arena.stmt(init.stmt) {
            match target {
                InitTarget::Typed { name, .. } | InitTarget::Indexed { name, .. } => {
                    names.insert(*name);
                }
                InitTarget::Names(ns) => names.extend(ns.iter().copied()),
                InitTarget::FrameBoundary { field, .. } => {
                    names.insert(*field);
                }
            }
        }
    }
    names
}

fn collect_affine_inductions(
    arena: &AstArena,
    interner: &Interner,
    summary: &LoopSyntaxSummary,
    step_var: Option<SymId>,
    body: ExprId,
) -> FastHashMap<SymId, InductionVar> {
    let mut out = FastHashMap::default();
    if let Some(t) = step_var {
        out.insert(
            t,
            InductionVar {
                start: None,
                start_const: Some(0),
                step: 1,
            },
        );
    }
    let mut init_map: FastHashMap<SymId, ExprId> = FastHashMap::default();
    for init in &summary.initials {
        if let Some(Stmt::Initial { target, value, .. }) = arena.stmt(init.stmt) {
            match target {
                InitTarget::Typed { name, .. } => {
                    init_map.insert(*name, *value);
                }
                InitTarget::Names(names) if names.len() == 1 => {
                    init_map.insert(names[0], *value);
                }
                _ => {}
            }
        }
    }
    let mut update_counts: FastHashMap<SymId, u32> = FastHashMap::default();
    for upd in &summary.gen_updates {
        if let Some(base) = upd.base_sym {
            *update_counts.entry(base).or_insert(0) += 1;
        }
    }
    let Some(Expr::Block { stmts, .. }) = arena.expr(body) else {
        return out;
    };
    for &sid in stmts {
        let Some((sym, rhs)) = extract_top_primed_rhs(arena, interner, sid) else {
            continue;
        };
        if update_counts.get(&sym).copied().unwrap_or(0) != 1 {
            continue;
        }
        let Some(&start_expr) = init_map.get(&sym) else {
            continue;
        };
        if let Some(step) = extract_const_affine_step(arena, interner, sym, rhs) {
            let start_const = extract_const_i64(arena, interner, start_expr);
            out.insert(
                sym,
                InductionVar {
                    start: Some(start_expr),
                    start_const,
                    step,
                },
            );
        }
    }
    out
}

fn extract_top_primed_rhs(
    arena: &AstArena,
    interner: &Interner,
    sid: zed_syntax::ast::StmtId,
) -> Option<(SymId, ExprId)> {
    let (targets, value) = match arena.stmt(sid)? {
        Stmt::Bind { targets, value, .. } => (targets.as_slice(), *value),
        Stmt::Decl(did) => {
            let mut cur = *did;
            while let Some(Decl::Annotated { decl, .. }) = arena.decl(cur) {
                cur = *decl;
            }
            let Decl::Bind { targets, value, .. } = arena.decl(cur)? else {
                return None;
            };
            (targets.as_slice(), *value)
        }
        _ => return None,
    };
    let [BindTarget::Name(sym)] = targets else {
        return None;
    };
    Some((is_primed_name(interner, *sym)?, value))
}

fn extract_const_affine_step(
    arena: &AstArena,
    interner: &Interner,
    var: SymId,
    rhs: ExprId,
) -> Option<i64> {
    let Expr::Binary { op, lhs, rhs: r } = arena.expr(rhs)? else {
        return None;
    };
    let is_var = |id| matches!(arena.expr(id), Some(Expr::Name(s)) if *s == var);
    let step = match op {
        BinOp::Add if is_var(*lhs) => extract_const_i64(arena, interner, *r)?,
        BinOp::Add if is_var(*r) => extract_const_i64(arena, interner, *lhs)?,
        BinOp::Sub if is_var(*lhs) => extract_const_i64(arena, interner, *r)?.checked_neg()?,
        _ => return None,
    };
    (step != 0).then_some(step)
}

fn match_presburger_guard(
    arena: &AstArena,
    interner: &Interner,
    cond: ExprId,
    is_until: bool,
    inductions: &FastHashMap<SymId, InductionVar>,
    non_invariant: &FastHashSet<SymId>,
) -> Option<ClosedFormLen> {
    let Expr::Binary { op, lhs, rhs } = arena.expr(cond)? else {
        return None;
    };
    let (var_sym, is_primed_lhs, bound_expr, norm_op) =
        match_cmp_var_bound(arena, interner, *op, *lhs, *rhs, inductions, non_invariant)?;
    let ind = *inductions.get(&var_sym)?;
    let bound_const = extract_const_i64(arena, interner, bound_expr);
    match_presburger_stop_cmp(
        ind,
        is_primed_lhs,
        bound_expr,
        bound_const,
        norm_op,
        is_until,
    )
}

pub(super) fn match_presburger_stop_cmp(
    ind: InductionVar,
    is_primed_lhs: bool,
    bound_expr: ExprId,
    bound_const: Option<i64>,
    norm_op: BinOp,
    stop_when_true: bool,
) -> Option<ClosedFormLen> {
    if stop_when_true && norm_op == BinOp::Eq {
        return match_exact_eq_stop(ind, is_primed_lhs, bound_const);
    }

    // `while` (`!stop_when_true`): continues while condition holds; stops before step `t`.
    // `until` / `break` (`stop_when_true`): stops on first step `t` where condition holds (`::len >= 1`).
    let (valid_dir, inclusive_adj) = if !stop_when_true {
        match norm_op {
            BinOp::Lt if ind.step > 0 => (true, 0i128),
            BinOp::Le if ind.step > 0 => (true, 1i128),
            BinOp::Gt if ind.step < 0 => (true, 0i128),
            BinOp::Ge if ind.step < 0 => (true, 1i128),
            _ => (false, 0),
        }
    } else {
        match norm_op {
            BinOp::Ge if ind.step > 0 => (true, 0i128),
            BinOp::Gt if ind.step > 0 => (true, 1i128),
            BinOp::Le if ind.step < 0 => (true, 0i128),
            BinOp::Lt if ind.step < 0 => (true, 1i128),
            _ => (false, 0),
        }
    };
    if !valid_dir {
        return None;
    }
    let min_steps = u64::from(stop_when_true);
    let adj = if stop_when_true && !is_primed_lhs {
        inclusive_adj + i128::from(ind.step).abs()
    } else {
        inclusive_adj
    };

    if !stop_when_true && ind.start.is_none() && ind.start_const == Some(0) && ind.step == 1 {
        if let Some(bc) = bound_const {
            let total = (i128::from(bc) + adj).max(0);
            if let Ok(exact) = u64::try_from(total) {
                return Some(ClosedFormLen::ExactConst(exact));
            }
        } else if let Ok(delta64) = i64::try_from(adj) {
            return Some(ClosedFormLen::MaxZero {
                bound: bound_expr,
                delta: delta64,
            });
        }
    }
    let form = ClosedFormLen::AffineCeilDiv {
        start: ind.start,
        start_const: ind.start_const,
        bound: bound_expr,
        bound_const,
        step: ind.step,
        inclusive_adj: adj,
        min_steps,
    };
    if let Some(exact) = form.exact_const() {
        return Some(ClosedFormLen::ExactConst(exact));
    }
    Some(form)
}

fn match_exact_eq_stop(
    ind: InductionVar,
    is_primed_lhs: bool,
    bound_const: Option<i64>,
) -> Option<ClosedFormLen> {
    let a = i128::from(ind.start_const?);
    let b = i128::from(bound_const?);
    let step = i128::from(ind.step);
    let diff = b - a;
    if !is_primed_lhs && diff == 0 {
        return Some(ClosedFormLen::ExactConst(1));
    }
    let right_dir = (step > 0 && diff > 0) || (step < 0 && diff < 0);
    if !right_dir || diff % step != 0 {
        return None;
    }
    let steps = (diff / step) + i128::from(!is_primed_lhs);
    Some(ClosedFormLen::ExactConst(u64::try_from(steps).ok()?))
}

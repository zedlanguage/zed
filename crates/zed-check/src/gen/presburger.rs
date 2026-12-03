//! Presburger closed-form `::len` step-count synthesis (`design/03-04 §4.4`).

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{
    AstArena, BinOp, BindTarget, Decl, Expr, ExprId, InitTarget, LoopSyntaxSummary, Stmt, StopKind,
    is_primed_name, primed_base_name,
};

use crate::gen_check::boundary_expr::extract_const_i64;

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
    /// `max(min_steps, (bound - start + |step| - 1) div |step|)` for an affine
    /// induction variable (`k' = k + c` with constant `c != 0`).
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
        /// Extra inclusive adjustment (`0` for `<`/`>`, `1` for `<=`/`>=`).
        inclusive_adj: i64,
        /// Minimum step count (`0` for `while`, `1` for `until`).
        min_steps: u64,
    },
    /// Exact length of a stop-free, guard-free `for` generator domain expression.
    DomainLen(ExprId),
    /// Minimum of multiple Presburger-bounded stop conditions.
    Min(Vec<ClosedFormLen>),
}

impl ClosedFormLen {
    /// Returns the exact compile-time constant length if statically evaluable.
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
                let adj128 = i128::from(*inclusive_adj);
                let diff = if *step > 0 {
                    b128 - a128 + adj128
                } else {
                    a128 - b128 + adj128
                };
                let abs_step = i128::from(*step).abs();
                let raw = if diff <= 0 {
                    0u64
                } else {
                    u64::try_from((diff + abs_step - 1) / abs_step).unwrap_or(u64::MAX)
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
struct InductionVar {
    start: Option<ExprId>,
    start_const: Option<i64>,
    step: i64,
}

/// Synthesizes the Presburger closed-form `::len` (or `RuntimeTested`) for a
/// `loop` expression from its `initial`, primed updates, and `while`/`until` stops.
#[must_use]
pub fn synthesize_loop_step_count(
    arena: &AstArena,
    interner: &Interner,
    summary: &LoopSyntaxSummary,
    step_var: Option<SymId>,
    body: ExprId,
) -> StepCountPlan {
    let has_while = summary.while_stops().next().is_some();
    let has_until = summary.until_stops().next().is_some();
    let has_break = summary.break_stops().next().is_some();

    let inductions = collect_affine_inductions(arena, interner, summary, step_var, body);
    let non_invariant = collect_loop_bound_names(arena, summary, step_var);
    let mut forms: Vec<ClosedFormLen> = Vec::new();
    let mut all_stops_presburger = !summary.stops.is_empty() && !has_break;

    for stop in &summary.stops {
        let Some(cond) = stop.cond else {
            continue;
        };
        let is_until = stop.kind == StopKind::Until;
        if let Some(cf) =
            match_presburger_guard(arena, interner, cond, is_until, &inductions, &non_invariant)
        {
            forms.push(cf);
        } else {
            all_stops_presburger = false;
        }
    }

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
        None => has_while || (!has_until && !has_break),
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
    let ind = inductions.get(&var_sym)?;
    let bound_const = extract_const_i64(arena, interner, bound_expr);

    if is_until && norm_op == BinOp::Eq {
        return match_exact_eq_until(*ind, is_primed_lhs, bound_const);
    }

    // `while`: continues while condition holds; stops when negated.
    // `until`: stops as soon as condition holds (runs at least 1 step).
    let (valid_dir, inclusive_adj) = if !is_until {
        match norm_op {
            BinOp::Lt if ind.step > 0 => (true, 0i64),
            BinOp::Le if ind.step > 0 => (true, 1i64),
            BinOp::Gt if ind.step < 0 => (true, 0i64),
            BinOp::Ge if ind.step < 0 => (true, 1i64),
            _ => (false, 0),
        }
    } else {
        match norm_op {
            BinOp::Ge if ind.step > 0 => (true, 0i64),
            BinOp::Gt if ind.step > 0 => (true, 1i64),
            BinOp::Le if ind.step < 0 => (true, 0i64),
            BinOp::Lt if ind.step < 0 => (true, 1i64),
            _ => (false, 0),
        }
    };
    if !valid_dir {
        return None;
    }
    let min_steps = u64::from(is_until);
    // For `until x >= n` on unprimed `x` (pre-step value), one extra step occurs vs `x' >= n`.
    let adj = if is_until && !is_primed_lhs {
        inclusive_adj.saturating_add(ind.step.abs())
    } else {
        inclusive_adj
    };

    if !is_until && ind.start.is_none() && ind.start_const == Some(0) && ind.step == 1 {
        if let Some(bc) = bound_const {
            let total = bc.saturating_add(adj).max(0);
            return Some(ClosedFormLen::ExactConst(u64::try_from(total).unwrap_or(0)));
        }
        return Some(ClosedFormLen::MaxZero {
            bound: bound_expr,
            delta: adj,
        });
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

fn match_exact_eq_until(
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

fn match_cmp_var_bound(
    arena: &AstArena,
    interner: &Interner,
    op: BinOp,
    lhs: ExprId,
    rhs: ExprId,
    inductions: &FastHashMap<SymId, InductionVar>,
    non_invariant: &FastHashSet<SymId>,
) -> Option<(SymId, bool, ExprId, BinOp)> {
    if let Some((sym, primed)) = match_induction_expr(arena, interner, lhs, inductions)
        && is_loop_invariant_bound(arena, interner, rhs, non_invariant)
    {
        return Some((sym, primed, rhs, op));
    }
    let flipped = match op {
        BinOp::Lt => BinOp::Gt,
        BinOp::Le => BinOp::Ge,
        BinOp::Gt => BinOp::Lt,
        BinOp::Ge => BinOp::Le,
        BinOp::Eq => BinOp::Eq,
        _ => return None,
    };
    if let Some((sym, primed)) = match_induction_expr(arena, interner, rhs, inductions)
        && is_loop_invariant_bound(arena, interner, lhs, non_invariant)
    {
        return Some((sym, primed, lhs, flipped));
    }
    None
}

fn match_induction_expr(
    arena: &AstArena,
    interner: &Interner,
    eid: ExprId,
    inductions: &FastHashMap<SymId, InductionVar>,
) -> Option<(SymId, bool)> {
    let Expr::Name(sym) = arena.expr(eid)? else {
        return None;
    };
    if inductions.contains_key(sym) {
        return Some((*sym, false));
    }
    let base = is_primed_name(interner, *sym)?;
    inductions.contains_key(&base).then_some((base, true))
}

fn is_loop_invariant_bound(
    arena: &AstArena,
    interner: &Interner,
    eid: ExprId,
    non_invariant: &FastHashSet<SymId>,
) -> bool {
    if extract_const_i64(arena, interner, eid).is_some() {
        return true;
    }
    matches!(
        arena.expr(eid),
        Some(Expr::Name(s)) if !non_invariant.contains(s) && primed_base_name(interner, *s).is_none()
    )
}

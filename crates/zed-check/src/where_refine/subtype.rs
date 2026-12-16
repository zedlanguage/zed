//! Refined subtyping, disjointness, coverage, and non-blocking repair menu
//! synthesis (`design/04-01 §2.3`, `design/04-06 §9`).

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, Label};
use zed_domains::{Bound, IntDomain};
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::Resolution;
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId};
use zed_types::{TypeArena, TypeId, TypeRefusal, format_type, is_disjoint, is_empty, is_subtype};

use crate::env::TypeEnv;
use crate::infer::CheckInputs;

use super::container::eval_static_card;
use super::contract::eval_const_where_clause;
use super::normalize::RefinedType;
use super::normalize_cmp::extra_implies_scalar;
use super::normalize_float::eval_static_rat;
use super::opaque::{ImplicationStore, record_lit_field_proves};
use super::predicate::eval_static_len;
use super::{E_WHERE_REFINEMENT_UNPROVED, ExtraRefinement};

/// Actionable repair strategy offered whenever a refined subtype check cannot
/// be discharged statically (`design/04-06 §9`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RepairKind {
    /// Explicit runtime `if` guard narrowing the value in the taken branch.
    RuntimeGuard,
    /// Explicit checked coercion `x.refine(p)` surfacing `#invalid`.
    RefineCoercion,
    /// Optional opt-in `proof { ... }` block discharging an opaque obligation.
    ProofBlock,
}

/// Single structured repair menu item attached to a [`RefinementFailure`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RepairOption {
    /// Kind of repair.
    pub kind: RepairKind,
    /// Plain-English menu label.
    pub label: String,
    /// Concrete surface Zed snippet.
    pub snippet: String,
}

/// Structured failure returned when `sub <: sup` cannot be proved statically.
///
/// Never requires writing a `proof { ... }` block: `repairs` ALWAYS offers
/// explicit runtime guard and `.refine(...)` options alongside optional proof
/// alternatives (`design/04-06 §9`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RefinementFailure {
    /// Primary error diagnostic (`E_WHERE_REFINEMENT_UNPROVED`).
    pub diag: Box<DiagDoc>,
    /// Ordered repair menu items (always contains `RuntimeGuard`, `RefineCoercion`, and `ProofBlock`).
    pub repairs: Vec<RepairOption>,
}

/// Checks refined subtyping `sub <: sup` using `TypeArena` semantic subtyping,
/// length-domain containment, nominal grammar implications, and `ImplicationStore`
/// opaque implication (`design/04-01 §2.3`, `design/04-06 §9`).
pub fn check_refined_subtype(
    arena: &TypeArena,
    interner: &Interner,
    store: &ImplicationStore,
    sub: &RefinedType,
    sup: &RefinedType,
    span: Span,
) -> Result<(), RefinementFailure> {
    if sub.is_provably_empty(arena) {
        return Ok(());
    }
    let base_ok = is_subtype(arena, sub.base, sup.base).unwrap_or(false)
        || store.implies_nominal(sub.base, sup.base);
    if !base_ok {
        return Err(build_failure(
            arena,
            interner,
            sub,
            sup,
            "base domain does not entail target domain",
            span,
        ));
    }
    if let Some(ref sup_len) = sup.len_domain {
        let len_ok = sub
            .len_domain
            .as_ref()
            .is_some_and(|sub_len| sub_len.is_subset_of(sup_len));
        if !len_ok {
            return Err(build_failure(
                arena,
                interner,
                sub,
                sup,
                "length refinement does not entail target length constraint",
                span,
            ));
        }
    }
    if !sub.opaque.implies(&sup.opaque, store) {
        return Err(build_failure(
            arena,
            interner,
            sub,
            sup,
            "opaque `where` predicate is not statically entailed",
            span,
        ));
    }
    Ok(())
}

/// Returns `true` iff `a` and `b` are provably disjoint (no runtime value can
/// inhabit both) under `arena` and `store` (`design/04-02 §1.2`).
pub fn are_refined_disjoint(
    arena: &TypeArena,
    store: &ImplicationStore,
    a: &RefinedType,
    b: &RefinedType,
) -> Result<bool, TypeRefusal> {
    if a.is_provably_empty(arena) || b.is_provably_empty(arena) {
        return Ok(true);
    }
    if is_disjoint(arena, a.base, b.base)? {
        return Ok(true);
    }
    if let (Some(la), Some(lb)) = (&a.len_domain, &b.len_domain)
        && la
            .meet(lb, zed_num::DEFAULT_CRT_MAX_BITS)
            .is_ok_and(|m| m.is_none())
    {
        return Ok(true);
    }
    Ok(a.opaque.is_disjoint(&b.opaque, store))
}

/// Returns `true` iff `a | b` covers every inhabitant of `target`
/// (`design/04-02 §1.2`: e.g. `a != zero` and `a == zero` cover `T`, and `P`
/// and `!P` cover `T`).
pub fn refined_cover_base(
    arena: &mut TypeArena,
    a: &RefinedType,
    b: &RefinedType,
    target: TypeId,
) -> Result<bool, TypeRefusal> {
    if is_empty(arena, target)? {
        return Ok(true);
    }
    if a.opaque.is_top() && b.opaque.is_top() && a.len_domain.is_none() && b.len_domain.is_none() {
        let union_base = arena.union([a.base, b.base]);
        return is_subtype(arena, target, union_base);
    }
    let a_base_ok = is_subtype(arena, target, a.base)?;
    let b_base_ok = is_subtype(arena, target, b.base)?;
    let a_whole = a.opaque.is_top() && a.len_domain.is_none() && a_base_ok;
    let b_whole = b.opaque.is_top() && b.len_domain.is_none() && b_base_ok;
    if a_whole || b_whole {
        return Ok(true);
    }
    if !a_base_ok || !b_base_ok {
        return Ok(false);
    }
    if a.opaque.is_top() && b.opaque.is_top() {
        return Ok(matches!(
            (&a.len_domain, &b.len_domain),
            (Some(la), Some(lb)) if intervals_cover_nonneg(la, lb)
        ));
    }
    Ok(!a.opaque.is_top()
        && !b.opaque.is_top()
        && a.len_domain.is_none()
        && b.len_domain.is_none()
        && a.opaque.or(&b.opaque).is_top())
}

fn build_failure(
    arena: &TypeArena,
    interner: &Interner,
    sub: &RefinedType,
    sup: &RefinedType,
    reason: &str,
    span: Span,
) -> RefinementFailure {
    let sub_str = format_type(arena, interner, sub.base);
    let sup_str = format_type(arena, interner, sup.base);
    let repairs = vec![
        RepairOption {
            kind: RepairKind::RuntimeGuard,
            label: "add an explicit runtime guard".to_owned(),
            snippet: format!("if x is {sup_str} {{ ... }} else {{ ... }}"),
        },
        RepairOption {
            kind: RepairKind::RefineCoercion,
            label: "insert a checked `.refine(...)` coercion".to_owned(),
            snippet: "x.refine(p) else #invalid -> ...".to_owned(),
        },
        RepairOption {
            kind: RepairKind::ProofBlock,
            label: "discharge statically with an optional `proof { ... }` block".to_owned(),
            snippet: "proof { ... }".to_owned(),
        },
    ];
    let diag = DiagDoc::error(
        E_WHERE_REFINEMENT_UNPROVED,
        span,
        format!("cannot prove refined subtype `{sub_str}` <: `{sup_str}`: {reason}"),
    )
    .with_note("type checking never requires a proof block: use a runtime guard, `.refine(p)`, or an optional `proof { ... }`");
    RefinementFailure {
        diag: Box::new(diag),
        repairs,
    }
}

/// Exact gap-free check that two non-negative length domains cover `int[0..]`.
fn intervals_cover_nonneg(a: &IntDomain, b: &IntDomain) -> bool {
    if !is_unconstrained_interval(a) || !is_unconstrained_interval(b) {
        return false;
    }
    let (Some(lo_a), Some(hi_a), Some(lo_b), Some(hi_b)) = (
        a.interval().lo(),
        a.interval().hi(),
        b.interval().lo(),
        b.interval().hi(),
    ) else {
        return false;
    };
    let ((lo1, hi1), (lo2, hi2)) = if lo_a <= lo_b {
        ((lo_a, hi_a), (lo_b, hi_b))
    } else {
        ((lo_b, hi_b), (lo_a, hi_a))
    };
    let zero = Bound::Finite(Int::zero());
    if *lo1 > zero {
        return false;
    }
    if *hi1 == Bound::PosInf {
        return true;
    }
    if *hi2 != Bound::PosInf {
        return false;
    }
    matches!((hi1, lo2), (Bound::Finite(h1), Bound::Finite(l2)) if h1.add(&Int::one()) >= *l2)
}

fn is_unconstrained_interval(dom: &IntDomain) -> bool {
    (dom.finite_set().is_none() && dom.congruence().modulus == Int::one())
        || dom.interval().as_singleton().is_some()
}

/// Source of a value checked against an [`ExtraRefinement`]: either an explicit
/// AST expression or a label-punned argument resolved to its binder [`DefId`].
#[derive(Clone, Copy)]
pub(super) enum RefineValSource {
    Expr(ExprId),
    PunDef(Option<zed_resolve::DefId>),
}

/// Resolves any residual [`ExtraRefinement`] already proved for `expr` in `O(depth)`
/// directly from recorded expression/definition provenance (zero `struct_defs` scan).
pub(crate) fn resolve_expr_extra_refinement(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    mut expr: ExprId,
) -> Option<ExtraRefinement> {
    let mut path: Vec<zed_intern::SymId> = Vec::new();
    let base_ex = loop {
        if let Some(ex) = env.expr_refined.get(&expr) {
            break ex.clone();
        }
        match inputs.ast.expr(expr)? {
            Expr::Name(_) => match inputs.resolved.expr_resolution(expr)? {
                Resolution::Single(def_id) => break env.def_refined.get(def_id).cloned()?,
                _ => return None,
            },
            Expr::Field { receiver, field } => {
                path.push(*field);
                expr = *receiver;
            }
            Expr::Annotated { expr: inner, .. }
            | Expr::Block {
                tail: Some(inner), ..
            } => expr = *inner,
            _ => return None,
        }
    };
    if path.is_empty() {
        return Some(base_ex);
    }
    path.reverse();
    project_field_extra(&base_ex, &path)
}

fn project_field_extra(
    base: &ExtraRefinement,
    path: &[zed_intern::SymId],
) -> Option<ExtraRefinement> {
    let mut out = base.field_refines.get(path).cloned().unwrap_or_default();
    for (k, v) in &base.field_refines {
        if k.len() > path.len() && k.starts_with(path) {
            out.field_refines
                .insert(k[path.len()..].to_vec(), v.clone());
        }
    }
    (!out.is_empty()).then_some(out)
}

/// Enforces any recorded field refinement on a struct field's default expression.
pub(crate) fn check_struct_field_default_refinement(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    (def_id, field_name, ty_span): (zed_resolve::DefId, zed_intern::SymId, Option<Span>),
    (def_expr, dty, dspan): (ExprId, TypeId, Span),
) {
    if let Some(ex) = env.struct_field_refined.get(&(def_id, field_name)).cloned() {
        check_extra_refinement(env, inputs, &ex, def_expr, dty, dspan, ty_span);
    }
}

/// Enforces non-transparent measure (`len`, `card`, `num`, `den`), opaque `where`,
/// and struct field refinements against `val_expr`.
pub(crate) fn check_extra_refinement(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    expected: &ExtraRefinement,
    val_expr: ExprId,
    val_ty: TypeId,
    span: Span,
    ann_span: Option<Span>,
) {
    check_extra_refinement_src(
        env,
        inputs,
        expected,
        RefineValSource::Expr(val_expr),
        val_ty,
        span,
        ann_span,
    );
}

pub(super) fn check_extra_refinement_src(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    expected: &ExtraRefinement,
    src: RefineValSource,
    val_ty: TypeId,
    span: Span,
    ann_span: Option<Span>,
) {
    if expected.is_empty() || is_empty(&env.arena, val_ty).unwrap_or(false) {
        return;
    }
    let (actual, val_expr) = match src {
        RefineValSource::Expr(e) => (resolve_expr_extra_refinement(env, inputs, e), Some(e)),
        RefineValSource::PunDef(d) => (d.and_then(|id| env.def_refined.get(&id).cloned()), None),
    };
    if let Some(ref exp_len) = expected.len_domain {
        let stat = val_expr.and_then(|e| eval_static_len(inputs, e));
        let proved = actual
            .as_ref()
            .and_then(|a| a.len_domain.as_ref())
            .is_some_and(|d| d.is_subset_of(exp_len))
            || stat.is_some_and(|n| exp_len.contains(&Int::from(n)));
        if !proved {
            let detail = match stat {
                Some(n) => format!("value of length {n} violates `len` refinement constraint"),
                None => "cannot statically prove `len` refinement constraint".to_owned(),
            };
            push_unproved_extra(env, span, ann_span, &detail);
        }
    }
    if let Some(ref exp_card) = expected.card_domain {
        let proved = actual
            .as_ref()
            .and_then(|a| a.card_domain.as_ref())
            .is_some_and(|d| d.is_subset_of(exp_card))
            || val_expr
                .and_then(|e| eval_static_card(inputs, e))
                .is_some_and(|n| exp_card.contains(&Int::from(n)));
        if !proved {
            push_unproved_extra(
                env,
                span,
                ann_span,
                "value violates `card` refinement constraint",
            );
        }
    }
    let spans = (span, ann_span);
    check_rat_measure_extra(env, inputs, expected, actual.as_ref(), val_expr, spans);
    check_where_and_fields_extra(env, inputs, expected, actual.as_ref(), val_expr, spans);
    super::check_container_extra(env, inputs, expected, actual.as_ref(), val_expr, spans);
}

fn check_where_and_fields_extra(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    expected: &ExtraRefinement,
    actual: Option<&ExtraRefinement>,
    val_expr: Option<ExprId>,
    (span, ann_span): (Span, Option<Span>),
) {
    let store = ImplicationStore::new();
    for clause in &expected.where_clauses {
        let ev = val_expr.and_then(|e| eval_const_where_clause(inputs, clause, e));
        let proved = actual.is_some_and(|a| {
            a.where_clauses
                .iter()
                .any(|c| c.refined.opaque.implies(&clause.refined.opaque, &store))
        }) || ev == Some(true);
        if !proved {
            let detail = if ev == Some(false) {
                "value violates `where` refinement predicate"
            } else {
                "cannot statically prove `where` refinement predicate"
            };
            push_unproved_extra(env, span, ann_span, detail);
        }
    }
    for (path, exp_field) in &expected.field_refines {
        let proved = actual
            .and_then(|a| a.field_refines.get(path))
            .is_some_and(|act| extra_implies_scalar(act, exp_field))
            || (path.len() == 1
                && val_expr
                    .is_some_and(|e| record_lit_field_proves(env, inputs, e, path[0], exp_field)));
        if !proved {
            push_unproved_extra(
                env,
                span,
                ann_span,
                "field value violates struct refinement constraint",
            );
        }
    }
}

fn check_rat_measure_extra(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    expected: &ExtraRefinement,
    actual: Option<&ExtraRefinement>,
    val_expr: Option<ExprId>,
    (span, ann_span): (Span, Option<Span>),
) {
    if expected.num_domain.is_none() && expected.den_domain.is_none() {
        return;
    }
    let lit_rat = val_expr.and_then(|e| eval_static_rat(inputs, e));
    let checks = [
        (
            expected.num_domain.as_ref(),
            actual.and_then(|a| a.num_domain.as_ref()),
            lit_rat.as_ref().map(zed_num::Rat::num),
            "value violates `num` refinement constraint",
        ),
        (
            expected.den_domain.as_ref(),
            actual.and_then(|a| a.den_domain.as_ref()),
            lit_rat.as_ref().map(zed_num::Rat::den),
            "value violates `den` refinement constraint",
        ),
    ];
    for (exp_opt, act_opt, lit_opt, msg) in checks {
        if let Some(exp_dom) = exp_opt {
            let proved = act_opt.is_some_and(|d| d.is_subset_of(exp_dom))
                || lit_opt.as_ref().is_some_and(|v| exp_dom.contains(v));
            if !proved {
                push_unproved_extra(env, span, ann_span, msg);
            }
        }
    }
}

pub(super) fn push_unproved_extra(
    env: &mut TypeEnv,
    span: Span,
    ann_span: Option<Span>,
    msg: &str,
) {
    let mut diag = DiagDoc::error(E_WHERE_REFINEMENT_UNPROVED, span, msg);
    if let Some(sp) = ann_span {
        diag.labels.push(Label::secondary(
            sp,
            "refinement required by this annotation",
        ));
    }
    env.push_diag(diag);
}

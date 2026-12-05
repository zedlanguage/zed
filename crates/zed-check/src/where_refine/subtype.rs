//! Refined subtyping, disjointness, coverage, and non-blocking repair menu
//! synthesis (`design/04-01 §2.3`, `design/04-06 §9`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::{Bound, IntDomain};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_types::{TypeArena, TypeId, TypeRefusal, format_type, is_disjoint, is_empty, is_subtype};

use super::E_WHERE_REFINEMENT_UNPROVED;
use super::normalize::RefinedType;
use super::opaque::ImplicationStore;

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

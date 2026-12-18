//! Fast-path emptiness/subtyping checks and non-negative integer-bound
//! residual evaluation for [`crate::empty::EmptyEngine`].

use zed_domains::{Bound, Congruence, IntDomain, Interval};
use zed_num::Int;

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::arena_repr::{clip_int_domain_ge, nonneg_int_domain};
use crate::coll_rules::{is_finite_type, is_provably_infinite_domain};
use crate::dnf::{Dnf, IntSet, normalize_conj_diff_dnf, normalize_dnf, normalize_payload_dnf};
use crate::dnf_atom::PayloadExpr;
use crate::empty::EmptyGoal;
use crate::error::TypeRefusal;
use crate::int_set::int_diff_is_empty;

pub(crate) fn int_set_is_empty(set: &IntSet) -> Result<bool, TypeRefusal> {
    match set {
        IntSet::Pure(spans) => Ok(spans.is_empty()),
        IntSet::General(clauses) => {
            for c in clauses {
                if !int_diff_is_empty(&c.pos, &c.neg)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
    }
}

fn quick_empty_leaf(arena: &TypeArena, ty: TypeId) -> Option<bool> {
    match arena.get(ty)? {
        TypeNode::Never => Some(true),
        TypeNode::Any
        | TypeNode::Unit
        | TypeNode::Bool
        | TypeNode::BoolLit(_)
        | TypeNode::Int(_)
        | TypeNode::Rat
        | TypeNode::Float(_)
        | TypeNode::Utf8String
        | TypeNode::Bytes
        | TypeNode::AnyAtom
        | TypeNode::Atom(_)
        | TypeNode::Array { len: None, .. }
        | TypeNode::Set(_)
        | TypeNode::Range { .. } => Some(false),
        TypeNode::Morphism { guarantee, .. } if *guarantee == arena.never => Some(false),
        TypeNode::BiMap { total: false, .. } => Some(false),
        TypeNode::Record(rec) if rec.fields.is_empty() => Some(false),
        _ => None,
    }
}

pub(crate) fn quick_empty_check(arena: &TypeArena, ty: TypeId) -> Option<bool> {
    if let Some(TypeNode::Union(members)) = arena.get(ty) {
        return members
            .first()
            .and_then(|&m| quick_empty_leaf(arena, m))
            .filter(|&is_emp| !is_emp);
    }
    quick_empty_leaf(arena, ty)
}

pub(crate) fn quick_subtype_pair(arena: &TypeArena, sub: TypeId, sup: TypeId) -> Option<bool> {
    match (arena.get(sub)?, arena.get(sup)?) {
        (TypeNode::Int(a), TypeNode::Int(b)) => Some(a.is_subset_of(b)),
        (TypeNode::Float(a), TypeNode::Float(b)) => Some(a.is_subset_of(*b)),
        (TypeNode::BoolLit(a), TypeNode::BoolLit(b)) => Some(a == b),
        (TypeNode::Bool, TypeNode::BoolLit(_)) => Some(false),
        (TypeNode::Atom(a), TypeNode::Atom(b)) => Some(a == b),
        (TypeNode::Atom(_), TypeNode::AtomPayload { .. })
        | (TypeNode::AtomPayload { .. }, TypeNode::Atom(_)) => Some(false),
        (TypeNode::AnyAtom, TypeNode::Atom(_) | TypeNode::AtomPayload { .. }) => Some(false),
        (
            TypeNode::BiMap {
                key: k1,
                val: v1,
                total: t1,
            },
            TypeNode::BiMap {
                key: k2,
                val: v2,
                total: t2,
            },
        ) if k1 == k2 && v1 == v2 && (*t1 || !*t2) => Some(true),
        _ => None,
    }
}

/// Computes the residual DNF for `ty \ int[0..=hi]` (when `hi = Some(max)`) or
/// checks whether `ty` lies inside `int[0..<k]` for some finite `k` (when
/// `hi = None`, returning `Ok(None)` immediately if `ty` has an unbounded
/// positive integer tail).
pub(crate) fn int_sub_bound_dnf(
    arena: &TypeArena,
    ty: TypeId,
    hi: Option<&Int>,
) -> Result<Option<Dnf>, TypeRefusal> {
    let mut dnf = normalize_dnf(arena, ty)?;
    let bound_dom = match hi {
        Some(max_hi) => {
            let iv = Interval::closed(Bound::Finite(Int::zero()), Bound::Finite(max_hi.clone()));
            IntDomain::reduce(iv, Congruence::top(), None).unwrap_or_else(nonneg_int_domain)
        }
        None => {
            if has_unbounded_pos_tail(&dnf.int)? {
                return Ok(None);
            }
            nonneg_int_domain()
        }
    };
    let neg_bound = IntSet::from_domain(&bound_dom).complement()?;
    dnf.int = dnf.int.inter(neg_bound)?;
    Ok(Some(dnf))
}

fn has_unbounded_pos_tail(set: &IntSet) -> Result<bool, TypeRefusal> {
    match set {
        IntSet::Pure(spans) => Ok(spans.last().is_some_and(|sp| sp.hi == Bound::PosInf)),
        IntSet::General(clauses) => {
            for c in clauses {
                let mut cutoff = Int::zero();
                for dom in c.pos.iter().chain(c.neg.iter()) {
                    if let Some(Bound::Finite(v)) = dom.interval().lo()
                        && v > &cutoff
                    {
                        cutoff = v.clone();
                    }
                    if let Some(Bound::Finite(v)) = dom.interval().hi()
                        && v > &cutoff
                    {
                        cutoff = v.clone();
                    }
                }
                let start = cutoff.add(&Int::one());
                let clipped: Vec<IntDomain> = c
                    .pos
                    .iter()
                    .filter_map(|p| clip_int_domain_ge(p, start.clone()))
                    .collect();
                if !clipped.is_empty() && !int_diff_is_empty(&clipped, &c.neg)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
    }
}

/// Extracts inclusive `(lo, hi)` bounds for a pure contiguous integer interval
/// (`congruence().is_top() && finite_set().is_none()`).
pub(crate) fn pure_int_bounds(arena: &TypeArena, ty: TypeId) -> Option<(Bound, Bound)> {
    let Some(TypeNode::Int(dom)) = arena.get(ty) else {
        return None;
    };
    if !dom.congruence().is_top() || dom.finite_set().is_some() {
        return None;
    }
    match dom.interval() {
        Interval::Empty => None,
        Interval::Range { lo, hi } => Some((lo.clone(), hi.clone())),
    }
}

/// Static max-`hi` segment tree indexing pure integer intervals `(lo, hi, idx)`
/// sorted by `lo` so covering-interval queries run in `O(log N + k log N)`.
pub(crate) struct PureIntCoverIndex {
    entries: Vec<(Bound, Bound, usize)>,
    size: usize,
    max_hi: Vec<Bound>,
}

impl PureIntCoverIndex {
    pub(crate) fn new(mut entries: Vec<(Bound, Bound, usize)>) -> Self {
        if entries.is_empty() {
            return Self {
                entries,
                size: 0,
                max_hi: Vec::new(),
            };
        }
        entries.sort_by(|a, b| a.0.cmp(&b.0));
        let size = entries.len().next_power_of_two();
        let mut max_hi = vec![Bound::NegInf; 2 * size];
        for (i, e) in entries.iter().enumerate() {
            max_hi[size + i] = e.1.clone();
        }
        for i in (1..size).rev() {
            let (l, r) = (&max_hi[2 * i], &max_hi[2 * i + 1]);
            max_hi[i] = if l >= r { l.clone() } else { r.clone() };
        }
        Self {
            entries,
            size,
            max_hi,
        }
    }

    pub(crate) fn any_covering(&self, lo: &Bound, hi: &Bound) -> bool {
        if self.size == 0 {
            return false;
        }
        let upper = self.entries.partition_point(|e| e.0 <= *lo);
        if upper == 0 {
            return false;
        }
        let mut stack = [(0usize, 0usize, 0usize); 64];
        let mut sp = 1usize;
        stack[0] = (1, 0, self.size);
        while sp > 0 {
            sp -= 1;
            let (node, l, r) = stack[sp];
            if l >= upper || self.max_hi[node] < *hi {
                continue;
            }
            if r - l == 1 {
                return true;
            }
            let mid = (l + r) / 2;
            if mid < upper {
                stack[sp] = (2 * node + 1, mid, r);
                sp += 1;
            }
            stack[sp] = (2 * node, l, mid);
            sp += 1;
        }
        false
    }

    pub(crate) fn collect_covering(&self, lo: &Bound, hi: &Bound, out: &mut Vec<usize>) {
        out.clear();
        if self.size == 0 {
            return;
        }
        let upper = self.entries.partition_point(|e| e.0 <= *lo);
        if upper == 0 {
            return;
        }
        let mut stack = [(0usize, 0usize, 0usize); 64];
        let mut sp = 1usize;
        stack[0] = (1, 0, self.size);
        while sp > 0 {
            sp -= 1;
            let (node, l, r) = stack[sp];
            if l >= upper || self.max_hi[node] < *hi {
                continue;
            }
            if r - l == 1 {
                out.push(self.entries[l].2);
                continue;
            }
            let mid = (l + r) / 2;
            if mid < upper {
                stack[sp] = (2 * node + 1, mid, r);
                sp += 1;
            }
            stack[sp] = (2 * node, l, mid);
            sp += 1;
        }
    }
}

/// Three-valued finiteness classification of a type conjunction `⋂ us`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ConjFiniteness {
    ProvablyFinite,
    ProvablyInfinite,
    Unknown,
}

/// Classifies whether `⋂ us` (or an explicitly finite wrapper) is provably
/// finite, provably infinite, or undetermined.
pub(crate) fn classify_conj_finiteness(
    arena: &TypeArena,
    explicit_finite: bool,
    us: &[TypeId],
) -> ConjFiniteness {
    if explicit_finite || us.iter().any(|&u| is_finite_type(arena, u)) {
        return ConjFiniteness::ProvablyFinite;
    }
    if us.len() == 1 && is_provably_infinite_domain(arena, us[0]) {
        return ConjFiniteness::ProvablyInfinite;
    }
    let Ok(dnf) = normalize_conj_diff_dnf(arena, us, &[]) else {
        return ConjFiniteness::Unknown;
    };
    classify_dnf_finiteness(arena, &dnf)
}

fn classify_dnf_finiteness(arena: &TypeArena, dnf: &Dnf) -> ConjFiniteness {
    if dnf.rat || dnf.str_ty || dnf.bytes_ty || dnf.atoms.cofinite {
        return ConjFiniteness::ProvablyInfinite;
    }
    let int_fin = classify_int_set_finiteness(&dnf.int);
    if int_fin == ConjFiniteness::ProvablyInfinite {
        return ConjFiniteness::ProvablyInfinite;
    }
    let has_non_finite = int_fin != ConjFiniteness::ProvablyFinite
        || !dnf.f16.is_empty()
        || !dnf.bf16.is_empty()
        || !dnf.f32.is_empty()
        || !dnf.f64.is_empty()
        || !dnf.tuples.is_empty()
        || !dnf.structs.is_empty()
        || !dnf.fns.is_empty()
        || !dnf.arrays.is_empty()
        || !dnf.sets.is_empty()
        || !dnf.maps.is_empty()
        || !dnf.ranges.is_empty()
        || dnf.atoms.payloads.values().any(|pe| match pe {
            PayloadExpr::Empty => false,
            PayloadExpr::Pos(ty) => !is_finite_type(arena, *ty),
            _ => true,
        });
    if has_non_finite {
        ConjFiniteness::Unknown
    } else {
        ConjFiniteness::ProvablyFinite
    }
}

fn int_dom_is_finite(p: &IntDomain) -> bool {
    p.finite_set().is_some()
        || matches!(
            p.interval(),
            Interval::Empty
                | Interval::Range {
                    lo: Bound::Finite(_),
                    hi: Bound::Finite(_),
                }
        )
}

fn classify_int_set_finiteness(set: &IntSet) -> ConjFiniteness {
    match set {
        IntSet::Pure(spans) => {
            if spans.first().is_some_and(|s| s.lo == Bound::NegInf)
                || spans.last().is_some_and(|s| s.hi == Bound::PosInf)
            {
                ConjFiniteness::ProvablyInfinite
            } else {
                ConjFiniteness::ProvablyFinite
            }
        }
        IntSet::General(clauses) => {
            let mut all_finite = true;
            for c in clauses {
                if c.pos.iter().all(int_dom_is_finite) {
                    continue;
                }
                if c.neg.is_empty() {
                    return ConjFiniteness::ProvablyInfinite;
                }
                all_finite = false;
            }
            if all_finite {
                ConjFiniteness::ProvablyFinite
            } else {
                ConjFiniteness::Unknown
            }
        }
    }
}

/// Exact array-length requirement induced by a unary function parameter `param`
/// (`param <: int[0..<k]` for finite array length `k`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum FnParamLen {
    Empty,
    ExactMinLen(Int),
    Impossible,
    Inexact,
}

/// Classifies the array-length lower bound required for `param <: int[0..<k]`.
pub(crate) fn classify_fn_param_len(
    arena: &TypeArena,
    param: TypeId,
) -> Result<FnParamLen, TypeRefusal> {
    let dnf = normalize_dnf(arena, param)?;
    let provable_non_int = dnf.unit
        || dnf.bool_bits != 0
        || dnf.rat
        || !dnf.f16.is_empty()
        || !dnf.bf16.is_empty()
        || !dnf.f32.is_empty()
        || !dnf.f64.is_empty()
        || dnf.str_ty
        || dnf.bytes_ty
        || dnf.atoms.cofinite
        || !dnf.atoms.bare.is_empty();
    if provable_non_int {
        return Ok(FnParamLen::Impossible);
    }
    let non_int_empty = dnf.atoms.payloads.is_empty()
        && dnf.tuples.is_empty()
        && dnf.structs.is_empty()
        && dnf.fns.is_empty()
        && dnf.arrays.is_empty()
        && dnf.sets.is_empty()
        && dnf.maps.is_empty()
        && dnf.ranges.is_empty();
    match &dnf.int {
        IntSet::Pure(spans) => {
            if spans.is_empty() {
                return Ok(if non_int_empty {
                    FnParamLen::Empty
                } else {
                    FnParamLen::Inexact
                });
            }
            if spans[0].lo < Bound::Finite(Int::zero()) {
                return Ok(FnParamLen::Impossible);
            }
            if let Bound::Finite(hi) = &spans[spans.len() - 1].hi {
                return Ok(if non_int_empty {
                    FnParamLen::ExactMinLen(hi.add(&Int::one()))
                } else {
                    FnParamLen::Inexact
                });
            }
            Ok(FnParamLen::Impossible)
        }
        IntSet::General(_) => Ok(FnParamLen::Inexact),
    }
}

/// Dispatches an atom [`PayloadExpr`] through coinductive `EmptyType`, `Subtype`,
/// and `ConjDiff` goals so directly nested recursive atoms (`#a(Mu)`) never
/// bypass the coinductive hypothesis stack.
pub(crate) fn step_payload_goal(
    arena: &TypeArena,
    expr: &PayloadExpr,
    stack: &mut Vec<EmptyGoal>,
    vals: &mut Vec<bool>,
) -> Result<(), TypeRefusal> {
    match expr {
        PayloadExpr::Empty => vals.push(true),
        PayloadExpr::Any => vals.push(false),
        PayloadExpr::Pos(ty) => stack.push(EmptyGoal::EmptyType(*ty)),
        PayloadExpr::Not(inner) if matches!(inner.as_ref(), PayloadExpr::Pos(_)) => {
            if let PayloadExpr::Pos(ty) = inner.as_ref() {
                stack.push(EmptyGoal::Subtype(arena.any, *ty));
            }
        }
        PayloadExpr::Or(items) => {
            let pending: Vec<EmptyGoal> = items
                .iter()
                .rev()
                .cloned()
                .map(EmptyGoal::Payload)
                .collect();
            stack.push(EmptyGoal::All {
                pending,
                memo: None,
            });
        }
        PayloadExpr::And(items) => {
            if let Some((pos, neg)) = try_split_payload_conj(items) {
                stack.push(EmptyGoal::ConjDiff { pos, neg });
            } else {
                let dnf = normalize_payload_dnf(arena, expr)?;
                stack.push(EmptyGoal::Dnf(Box::new(dnf)));
            }
        }
        PayloadExpr::Not(_) => {
            let dnf = normalize_payload_dnf(arena, expr)?;
            stack.push(EmptyGoal::Dnf(Box::new(dnf)));
        }
    }
    Ok(())
}

fn try_split_payload_conj(items: &[PayloadExpr]) -> Option<(Vec<TypeId>, Vec<TypeId>)> {
    let mut pos = Vec::new();
    let mut neg = Vec::new();
    let mut work: Vec<&PayloadExpr> = items.iter().collect();
    while let Some(cur) = work.pop() {
        match cur {
            PayloadExpr::Pos(ty) => pos.push(*ty),
            PayloadExpr::And(sub) => work.extend(sub.iter()),
            PayloadExpr::Not(inner) => collect_neg_pos_union(inner, &mut neg)?,
            _ => return None,
        }
    }
    Some((pos, neg))
}

fn collect_neg_pos_union(root: &PayloadExpr, neg: &mut Vec<TypeId>) -> Option<()> {
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        match cur {
            PayloadExpr::Pos(ty) => neg.push(*ty),
            PayloadExpr::Or(sub) => stack.extend(sub.iter()),
            _ => return None,
        }
    }
    Some(())
}

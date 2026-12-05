//! Iterative transparent-vs-opaque `where` refinement normalizer and checked
//! `.refine(p)` coercion evaluator (`design/04-02 §1.2`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::{Bound, FiniteSet, IntDomain, Interval};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_types::{TypeArena, TypeId, TypeNode, is_empty, is_subtype};

use super::E_WHERE_ALWAYS_FAILING;
use super::normalize_cmp::{EvalCtx, try_eval_transparent_cmp};
use super::opaque::{OpaqueAtom, OpaqueFormula};
use super::opaque_hash::compute_opaque_atom_id;
use super::predicate::{WhereBinOp, WhereExpr, WhereUnaryOp};

/// Canonical normalized form of a refined type `t where p`.
///
/// Whenever `p` lies in the transparent fragment (`design/04-02 §1.2.1`),
/// `opaque` is [`OpaqueFormula::Top`] and `base` is the exact canonical
/// `zed-types` [`TypeId`] (so `(x: int where x >= 0 && x < 10).base` equals
/// `int[0..<10]` identically).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RefinedType {
    /// Canonical set-theoretic base type tightened with all transparent domain
    /// constraints and conservative outer bounds from positive opaque atoms.
    pub base: TypeId,
    /// Residual opaque predicate formula (`Top` when 100% transparent).
    pub opaque: OpaqueFormula,
    /// Optional non-negative length domain for `Utf8String` / `Bytes`
    /// (`Array` length refinements are stored directly inside `TypeNode::Array`).
    pub len_domain: Option<IntDomain>,
    /// Conservative outer bounds derived from positive nonlinear opaque atoms
    /// (recorded for diagnostic/comment printing alongside `base`).
    pub derived_outer_bounds: Vec<TypeId>,
}

impl RefinedType {
    /// Constructs an unrefined [`RefinedType`] wrapping `base`.
    #[must_use]
    pub const fn unrefined(base: TypeId) -> Self {
        Self {
            base,
            opaque: OpaqueFormula::Top,
            len_domain: None,
            derived_outer_bounds: Vec::new(),
        }
    }

    /// Returns `true` iff no opaque predicate remains.
    #[must_use]
    pub const fn is_transparent(&self) -> bool {
        self.opaque.is_top()
    }

    /// Returns `true` iff this refined type is provably empty (`never` or contradictory opaque).
    #[must_use]
    pub fn is_provably_empty(&self, arena: &TypeArena) -> bool {
        self.opaque.is_bottom() || is_empty(arena, self.base).unwrap_or(false)
    }
}

/// Compile-time outcome of `x.refine(p) : T | #invalid` (`design/04-02 §1.2`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RefineCoercionOutcome {
    /// Predicate is statically entailed by `x`'s type; runtime check is deleted (`result_ty = x`).
    StaticallyEntailed {
        /// Refined result type without `#invalid`.
        result_ty: RefinedType,
    },
    /// Predicate is statically refuted; rejected as always-failing (`E_WHERE_ALWAYS_FAILING`).
    AlwaysFailing {
        /// Structured always-failing diagnostic.
        diag: Box<DiagDoc>,
    },
    /// Predicate cannot be discharged statically; runtime check surfaces `#invalid`.
    RuntimeChecked {
        /// Narrowed refined type when the runtime check succeeds.
        narrowed: RefinedType,
        /// Full result type `narrowed.base | #invalid`.
        result_ty: TypeId,
    },
}

enum NormStep<'a> {
    Eval(&'a WhereExpr, bool),
    CombineAnd,
    CombineOr(&'a WhereExpr, bool),
}

/// Normalizes `(binder: base_ty where pred)` iteratively into a canonical
/// [`RefinedType`] (`design/04-02 §1.2`).
pub fn normalize_where_refinement(
    arena: &mut TypeArena,
    interner: &Interner,
    base_ty: TypeId,
    binder: SymId,
    pred: &WhereExpr,
    span: Span,
) -> Result<RefinedType, Box<DiagDoc>> {
    let mut work: Vec<NormStep<'_>> = vec![NormStep::Eval(pred, true)];
    let mut vals: Vec<RefinedType> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            NormStep::Eval(expr, pol) => match expr {
                WhereExpr::Unary(WhereUnaryOp::Not, inner) => {
                    work.push(NormStep::Eval(inner, !pol));
                }
                WhereExpr::Binary(WhereBinOp::And, lhs, rhs) => {
                    work.push(if pol {
                        NormStep::CombineAnd
                    } else {
                        NormStep::CombineOr(expr, pol)
                    });
                    work.push(NormStep::Eval(rhs, pol));
                    work.push(NormStep::Eval(lhs, pol));
                }
                WhereExpr::Binary(WhereBinOp::Or, lhs, rhs) => {
                    work.push(if pol {
                        NormStep::CombineOr(expr, pol)
                    } else {
                        NormStep::CombineAnd
                    });
                    work.push(NormStep::Eval(rhs, pol));
                    work.push(NormStep::Eval(lhs, pol));
                }
                leaf => {
                    let atom = eval_leaf(arena, interner, base_ty, binder, leaf, pol, span)?;
                    vals.push(atom);
                }
            },
            NormStep::CombineAnd => {
                if let (Some(rhs), Some(lhs)) = (vals.pop(), vals.pop()) {
                    vals.push(combine_and(arena, lhs, rhs));
                }
            }
            NormStep::CombineOr(orig, pol) => {
                if let (Some(rhs), Some(lhs)) = (vals.pop(), vals.pop()) {
                    vals.push(combine_or(arena, interner, (binder, orig, pol), lhs, rhs));
                }
            }
        }
    }
    match vals.pop() {
        Some(refined) => Ok(refined),
        None => Ok(RefinedType::unrefined(base_ty)),
    }
}

/// Evaluates checked coercion `x.refine(pred) : T | #invalid` (`design/04-02 §1.2`).
pub fn check_refine_coercion(
    arena: &mut TypeArena,
    interner: &mut Interner,
    source_ty: TypeId,
    binder: SymId,
    pred: &WhereExpr,
    span: Span,
) -> Result<RefineCoercionOutcome, Box<DiagDoc>> {
    let narrowed = normalize_where_refinement(arena, interner, source_ty, binder, pred, span)?;
    if narrowed.is_provably_empty(arena) {
        return Ok(RefineCoercionOutcome::AlwaysFailing {
            diag: Box::new(
                DiagDoc::error(
                    E_WHERE_ALWAYS_FAILING,
                    span,
                    "checked coercion `.refine(...)` is statically refuted for every inhabitant of the source type",
                )
                .with_note("remove the impossible refinement or widen the source value's type"),
            ),
        });
    }
    if narrowed.is_transparent()
        && narrowed.len_domain.is_none()
        && is_subtype(arena, source_ty, narrowed.base).unwrap_or(false)
    {
        return Ok(RefineCoercionOutcome::StaticallyEntailed {
            result_ty: narrowed,
        });
    }
    let invalid_sym = interner.intern("invalid");
    let invalid_ty = arena.atom(invalid_sym);
    let result_ty = arena.union([narrowed.base, invalid_ty]);
    Ok(RefineCoercionOutcome::RuntimeChecked {
        narrowed,
        result_ty,
    })
}

fn eval_leaf(
    arena: &mut TypeArena,
    interner: &Interner,
    base_ty: TypeId,
    binder: SymId,
    expr: &WhereExpr,
    pol: bool,
    span: Span,
) -> Result<RefinedType, Box<DiagDoc>> {
    match expr {
        WhereExpr::BoolLit(b) => {
            if *b == pol {
                Ok(RefinedType::unrefined(base_ty))
            } else {
                Ok(RefinedType {
                    base: arena.never,
                    opaque: OpaqueFormula::Bottom,
                    len_domain: None,
                    derived_outer_bounds: Vec::new(),
                })
            }
        }
        WhereExpr::IsType { target, ty } if is_var(target, binder) => {
            let base = apply_polarity(arena, base_ty, *ty, pol);
            Ok(RefinedType::unrefined(base))
        }
        WhereExpr::InRange {
            target,
            lo,
            hi,
            inclusive,
        } if is_var(target, binder) => {
            let hi_inc = if *inclusive {
                hi.clone()
            } else {
                hi.sub(&Int::one())
            };
            let iv_ty = arena.int_interval(Interval::closed(
                Bound::Finite(lo.clone()),
                Bound::Finite(hi_inc),
            ));
            let base = apply_polarity(arena, base_ty, iv_ty, pol);
            Ok(RefinedType::unrefined(base))
        }
        WhereExpr::InSet { target, elems } if is_var(target, binder) => {
            let set_ty = arena.int_set(FiniteSet::from_elements(elems.iter().cloned()));
            let base = apply_polarity(arena, base_ty, set_ty, pol);
            Ok(RefinedType::unrefined(base))
        }
        WhereExpr::Binary(op, lhs, rhs) => {
            let ctx = EvalCtx {
                base_ty,
                binder,
                pol,
                span,
            };
            if let Some(res) = try_eval_transparent_cmp(arena, ctx, *op, lhs, rhs)? {
                return Ok(res);
            }
            Ok(make_opaque_refined(
                arena, interner, base_ty, binder, expr, pol,
            ))
        }
        _ => Ok(make_opaque_refined(
            arena, interner, base_ty, binder, expr, pol,
        )),
    }
}

fn make_opaque_refined(
    arena: &mut TypeArena,
    interner: &Interner,
    base_ty: TypeId,
    binder: SymId,
    expr: &WhereExpr,
    pol: bool,
) -> RefinedType {
    let atom = OpaqueAtom::positive_for(arena, interner, binder, expr);
    let is_int_base = is_subtype(arena, base_ty, arena.int_ty).unwrap_or(false);
    let (base, derived_outer_bounds) = if pol
        && is_int_base
        && let Some(bound_ty) = atom.outer_bound
    {
        (arena.inter([base_ty, bound_ty]), vec![bound_ty])
    } else {
        (base_ty, Vec::new())
    };
    RefinedType {
        base,
        opaque: OpaqueFormula::atom(atom.id, pol),
        len_domain: None,
        derived_outer_bounds,
    }
}

pub(crate) fn apply_polarity(
    arena: &mut TypeArena,
    base_ty: TypeId,
    pos_ty: TypeId,
    pol: bool,
) -> TypeId {
    if let Some(TypeNode::Union(members)) = arena.get(base_ty) {
        let members_vec: Vec<TypeId> = members.to_vec();
        let mut kept = Vec::with_capacity(members_vec.len());
        for m in members_vec {
            if pol {
                if zed_types::is_disjoint(arena, m, pos_ty).unwrap_or(false) {
                    continue;
                }
                if m == pos_ty || is_subtype(arena, m, pos_ty).unwrap_or(false) {
                    kept.push(m);
                } else {
                    kept.push(arena.inter([m, pos_ty]));
                }
            } else if m == pos_ty || is_subtype(arena, m, pos_ty).unwrap_or(false) {
                continue;
            } else if zed_types::is_disjoint(arena, m, pos_ty).unwrap_or(false) {
                kept.push(m);
            } else {
                kept.push(arena.diff(m, pos_ty));
            }
        }
        return arena.union(kept);
    }
    if pol {
        arena.inter([base_ty, pos_ty])
    } else {
        arena.diff(base_ty, pos_ty)
    }
}

fn combine_and(arena: &mut TypeArena, lhs: RefinedType, rhs: RefinedType) -> RefinedType {
    let opaque = lhs.opaque.and(&rhs.opaque);
    let len_domain = match (lhs.len_domain, rhs.len_domain) {
        (Some(a), Some(b)) => match a.meet(&b, zed_num::DEFAULT_CRT_MAX_BITS) {
            Ok(Some(tight)) => Some(tight),
            Ok(None) => {
                return RefinedType {
                    base: arena.never,
                    opaque: OpaqueFormula::Bottom,
                    len_domain: None,
                    derived_outer_bounds: Vec::new(),
                };
            }
            Err(_) => Some(a),
        },
        (Some(a), None) => Some(a),
        (None, Some(b)) => Some(b),
        (None, None) => None,
    };
    let base = if opaque.is_bottom() {
        arena.never
    } else {
        inter_base_types(arena, lhs.base, rhs.base)
    };
    let mut derived = lhs.derived_outer_bounds;
    for b in rhs.derived_outer_bounds {
        if !derived.contains(&b) {
            derived.push(b);
        }
    }
    RefinedType {
        base,
        opaque,
        len_domain,
        derived_outer_bounds: derived,
    }
}

fn combine_or(
    arena: &mut TypeArena,
    interner: &Interner,
    ctx: (SymId, &WhereExpr, bool),
    lhs: RefinedType,
    rhs: RefinedType,
) -> RefinedType {
    if lhs.is_provably_empty(arena) {
        return rhs;
    }
    if rhs.is_provably_empty(arena) {
        return lhs;
    }
    if lhs.is_transparent()
        && rhs.is_transparent()
        && lhs.len_domain.is_none()
        && rhs.len_domain.is_none()
    {
        return RefinedType::unrefined(arena.union([lhs.base, rhs.base]));
    }
    if lhs.base == rhs.base && lhs.len_domain == rhs.len_domain {
        return RefinedType {
            base: lhs.base,
            opaque: lhs.opaque.or(&rhs.opaque),
            len_domain: lhs.len_domain,
            derived_outer_bounds: Vec::new(),
        };
    }
    let (binder, orig, pol) = ctx;
    let base = arena.union([lhs.base, rhs.base]);
    let len_domain = match (lhs.len_domain, rhs.len_domain) {
        (Some(a), Some(b)) => Some(a.join(&b)),
        _ => None,
    };
    let opaque = OpaqueFormula::atom(compute_opaque_atom_id(orig, binder, arena, interner), pol);
    RefinedType {
        base,
        opaque,
        len_domain,
        derived_outer_bounds: Vec::new(),
    }
}

pub(crate) fn is_var(expr: &WhereExpr, binder: SymId) -> bool {
    matches!(expr, WhereExpr::Var(s) if *s == binder)
}

fn inter_base_types(arena: &mut TypeArena, lhs: TypeId, rhs: TypeId) -> TypeId {
    if let (
        Some(TypeNode::Array { elem: e1, len: l1 }),
        Some(TypeNode::Array { elem: e2, len: l2 }),
    ) = (arena.get(lhs).cloned(), arena.get(rhs).cloned())
    {
        let elem = arena.inter([e1, e2]);
        let merged_len = match (l1, l2) {
            (Some(a), Some(b)) => match a.meet(&b, zed_num::DEFAULT_CRT_MAX_BITS) {
                Ok(Some(t)) => Some(t),
                Ok(None) => return arena.never,
                Err(_) => return arena.inter([lhs, rhs]),
            },
            (Some(a), None) => Some(a),
            (None, Some(b)) => Some(b),
            (None, None) => None,
        };
        return match merged_len {
            Some(dom) => arena.array_len(elem, dom),
            None => arena.array(elem),
        };
    }
    arena.inter([lhs, rhs])
}

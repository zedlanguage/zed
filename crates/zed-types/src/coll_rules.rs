//! First-class collection constructors (`Array` with length refinements, `Map`,
//! two-bound `Morphism`, `Set`, `Range`), key validity (IEEE NaN exclusion),
//! `finite()` classification, and lookup miss-atom rules (`#outOfBounds` vs `#notFound`).

use zed_domains::{Bound, Interval};
use zed_hash::{FastHashMap, FastHashSet};

use crate::arena::{TypeArena, TypeId, TypeNode};
pub use crate::coll_lookup::classify_lookup;
use crate::dnf::{Dnf, normalize_dnf};
use crate::dnf_atom::PayloadExpr;
use crate::dnf_compound::CompoundDnf;
use crate::float_domain::FloatKind;

/// Outcome of validating a candidate key type for `Map(K, V)` or `Set(T)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeyValidity {
    /// Key type admits deterministic canonical ordering and equality.
    Valid,
    /// Key type contains a floating-point component that may inhabit `NaN`.
    MayContainNan(FloatKind),
    /// Key type contains a first-class function carrier (undecidable equality).
    ContainsFunction,
}

/// Missing-key failure atom prescribed by Zed's lookup miss-atom law.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MissAtomKind {
    /// Exact contiguous integer-interval or rank-indexed lookup (`[T]`, `Bytes`, `Range`, `int[a..b] -> V`).
    OutOfBounds,
    /// Partial or general keyed map/set lookup (`Map(K, V)`, `K ->? V`, `L .. U -> V`, `Set(T)`).
    NotFound,
}

/// Static typing outcome for an indexing lookup `receiver[key]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LookupOutcome {
    /// Key is statically guaranteed present; lookup is total with value type `TypeId`.
    Total(TypeId),
    /// Key may miss at runtime, returning `val | #outOfBounds` or `val | #notFound`.
    Fallible {
        /// Element/value type on hit.
        val: TypeId,
        /// Exact miss atom on absence.
        miss: MissAtomKind,
    },
    /// Key is statically disjoint from the receiver's permitted key domain (compile error).
    AlwaysMiss,
    /// Receiver is not an indexable collection carrier.
    InvalidReceiver,
}

/// Validates whether `key_ty` is legal as a `Map(K, V)` key or `Set(T)` element
/// (rejecting NaN-bearing float domains, the field-less universal record `{..}`,
/// and first-class functions iteratively).
///
/// Open records with declared fields (including `struct` aliases, which lower to
/// structural open records) are validated through their declared field types.
#[must_use]
pub fn is_valid_key_type(arena: &TypeArena, key_ty: TypeId) -> KeyValidity {
    let mut stack = vec![key_ty];
    let mut visited = FastHashSet::default();
    while let Some(cur) = stack.pop() {
        if cur == arena.never || !visited.insert(cur) {
            continue;
        }
        let Some(node) = arena.get(cur) else {
            continue;
        };
        match node {
            TypeNode::Fn { .. } | TypeNode::Any | TypeNode::AnyAtom => {
                return KeyValidity::ContainsFunction;
            }
            TypeNode::Record(rec) if rec.is_any_struct() => {
                return KeyValidity::ContainsFunction;
            }
            TypeNode::Float(dom) if dom.may_nan() => return KeyValidity::MayContainNan(dom.kind()),
            TypeNode::Inter(_) | TypeNode::Diff(_, _) | TypeNode::Neg(_) => {
                let Ok(dnf) = normalize_dnf(arena, cur) else {
                    return fallback_refusal_key_validity(arena, cur);
                };
                if !dnf.fns.is_empty() {
                    return KeyValidity::ContainsFunction;
                }
                if let Some(kind) = first_nan_kind(&dnf) {
                    return KeyValidity::MayContainNan(kind);
                }
                if let Some(bad) = push_dnf_compound_children(arena, &dnf, &mut stack) {
                    return bad;
                }
            }
            _ => push_key_children(node, &mut stack),
        }
    }
    KeyValidity::Valid
}

fn fallback_refusal_key_validity(arena: &TypeArena, ty: TypeId) -> KeyValidity {
    let mut stack = vec![ty];
    let mut visited = FastHashSet::default();
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur) {
            continue;
        }
        let Some(node) = arena.get(cur) else {
            continue;
        };
        match node {
            TypeNode::Float(dom) if dom.may_nan() => return KeyValidity::MayContainNan(dom.kind()),
            TypeNode::Inter(items) => stack.extend(items.iter().copied()),
            TypeNode::Diff(lhs, _) => stack.push(*lhs),
            TypeNode::Neg(inner) => stack.push(*inner),
            _ => push_key_children(node, &mut stack),
        }
    }
    KeyValidity::ContainsFunction
}

fn first_nan_kind(dnf: &Dnf) -> Option<FloatKind> {
    [
        (dnf.f64.may_nan, FloatKind::F64),
        (dnf.f32.may_nan, FloatKind::F32),
        (dnf.f16.may_nan, FloatKind::F16),
        (dnf.bf16.may_nan, FloatKind::Bf16),
    ]
    .into_iter()
    .find_map(|(may_nan, kind)| may_nan.then_some(kind))
}

fn push_dnf_compound_children(
    arena: &TypeArena,
    dnf: &Dnf,
    stack: &mut Vec<TypeId>,
) -> Option<KeyValidity> {
    let carriers = [
        (&dnf.tuples, false),
        (&dnf.structs, false),
        (&dnf.arrays, true),
        (&dnf.sets, true),
        (&dnf.maps, true),
        (&dnf.ranges, false),
    ];
    for (c, allow_fn_bridge) in carriers {
        match c {
            CompoundDnf::Empty => {}
            CompoundDnf::UniverseMinus(_) => return Some(KeyValidity::ContainsFunction),
            CompoundDnf::Clauses(clauses) => {
                for cl in clauses {
                    if cl.pos_conj.is_empty() && cl.pos_disj.is_empty() {
                        return Some(KeyValidity::ContainsFunction);
                    }
                    let has_non_fn = allow_fn_bridge
                        && cl
                            .pos_conj
                            .iter()
                            .any(|&p| !matches!(arena.get(p), Some(TypeNode::Fn { .. })));
                    for &p in &cl.pos_conj {
                        if has_non_fn && matches!(arena.get(p), Some(TypeNode::Fn { .. })) {
                            continue;
                        }
                        stack.push(p);
                    }
                    stack.extend(cl.pos_disj.iter().copied());
                }
            }
        }
    }
    if dnf.atoms.cofinite {
        return Some(KeyValidity::ContainsFunction);
    }
    let mut pstack: Vec<&PayloadExpr> = dnf.atoms.payloads.values().collect();
    while let Some(expr) = pstack.pop() {
        match expr {
            PayloadExpr::Empty => {}
            PayloadExpr::Any | PayloadExpr::Not(_) => {
                return Some(KeyValidity::ContainsFunction);
            }
            PayloadExpr::Pos(ty) => stack.push(*ty),
            PayloadExpr::Or(es) | PayloadExpr::And(es) => pstack.extend(es.iter()),
        }
    }
    None
}

fn push_key_children(node: &TypeNode, stack: &mut Vec<TypeId>) {
    match node {
        TypeNode::AtomPayload { payload, .. } | TypeNode::Mu { body: payload, .. } => {
            stack.push(*payload);
        }
        TypeNode::Tuple(items) | TypeNode::Union(items) => stack.extend(items.iter().copied()),
        TypeNode::Record(rec) => stack.extend(rec.fields.iter().map(|f| f.ty)),
        TypeNode::Array { elem, .. } | TypeNode::Set(elem) | TypeNode::Range { elem, .. } => {
            stack.push(*elem);
        }
        TypeNode::Morphism {
            permission, val, ..
        } => {
            stack.push(*permission);
            stack.push(*val);
        }
        _ => {}
    }
}

enum DagStep {
    Leaf(bool),
    All(Vec<TypeId>),
    Any(Vec<TypeId>),
}

enum DagFrame {
    Enter(TypeId),
    FinishAll(TypeId, Vec<TypeId>),
    FinishAny(TypeId, Vec<TypeId>),
}

fn eval_dag_bool(
    root: TypeId,
    memo: &mut FastHashMap<TypeId, bool>,
    mut expand: impl FnMut(TypeId) -> DagStep,
) -> bool {
    let mut stack = vec![DagFrame::Enter(root)];
    while let Some(frame) = stack.pop() {
        match frame {
            DagFrame::Enter(cur) => {
                if memo.contains_key(&cur) {
                    continue;
                }
                match expand(cur) {
                    DagStep::Leaf(b) => {
                        memo.insert(cur, b);
                    }
                    DagStep::All(kids) => {
                        let to_push: Vec<TypeId> = kids
                            .iter()
                            .copied()
                            .filter(|k| !memo.contains_key(k))
                            .collect();
                        stack.push(DagFrame::FinishAll(cur, kids));
                        stack.extend(to_push.into_iter().map(DagFrame::Enter));
                    }
                    DagStep::Any(kids) => {
                        let to_push: Vec<TypeId> = kids
                            .iter()
                            .copied()
                            .filter(|k| !memo.contains_key(k))
                            .collect();
                        stack.push(DagFrame::FinishAny(cur, kids));
                        stack.extend(to_push.into_iter().map(DagFrame::Enter));
                    }
                }
            }
            DagFrame::FinishAll(cur, kids) => {
                let res = kids.iter().all(|k| memo.get(k).copied().unwrap_or(false));
                memo.insert(cur, res);
            }
            DagFrame::FinishAny(cur, kids) => {
                let res = kids.iter().any(|k| memo.get(k).copied().unwrap_or(false));
                memo.insert(cur, res);
            }
        }
    }
    memo.get(&root).copied().unwrap_or(false)
}

/// Returns `true` when `ty` is statically known to have finitely many inhabitants
/// (bounded integers, booleans, unit, bare atoms, finite tuples/closed records).
#[must_use]
pub fn is_finite_type(arena: &TypeArena, ty: TypeId) -> bool {
    let mut memo = FastHashMap::default();
    is_finite_type_memo(arena, ty, &mut memo)
}

fn is_finite_type_memo(
    arena: &TypeArena,
    ty: TypeId,
    memo: &mut FastHashMap<TypeId, bool>,
) -> bool {
    eval_dag_bool(ty, memo, |cur| match arena.get(cur) {
        Some(
            TypeNode::Never
            | TypeNode::Unit
            | TypeNode::Bool
            | TypeNode::BoolLit(_)
            | TypeNode::Atom(_),
        ) => DagStep::Leaf(true),
        Some(TypeNode::Int(dom)) => DagStep::Leaf(
            dom.finite_set().is_some()
                || matches!(
                    dom.interval(),
                    Interval::Empty
                        | Interval::Range {
                            lo: Bound::Finite(_),
                            hi: Bound::Finite(_),
                        }
                ),
        ),
        Some(TypeNode::AtomPayload { payload, .. }) => DagStep::All(vec![*payload]),
        Some(TypeNode::Tuple(items) | TypeNode::Union(items)) => DagStep::All(items.to_vec()),
        Some(TypeNode::Record(rec)) if !rec.open => {
            DagStep::All(rec.fields.iter().map(|f| f.ty).collect())
        }
        Some(TypeNode::Diff(lhs, _)) => DagStep::All(vec![*lhs]),
        Some(TypeNode::Inter(items)) => DagStep::Any(items.to_vec()),
        _ => DagStep::Leaf(false),
    })
}

/// Sound under-approximation returning `true` only when `ty` is provably
/// infinite (unbounded integers, strings, bytes, rationals, `any`, `#_`).
#[must_use]
pub fn is_provably_infinite_domain(arena: &TypeArena, ty: TypeId) -> bool {
    let mut stack = vec![ty];
    let mut visited = FastHashSet::default();
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur) {
            continue;
        }
        let Some(node) = arena.get(cur) else {
            continue;
        };
        match node {
            TypeNode::Int(dom) => {
                let unbounded = dom.finite_set().is_none()
                    && matches!(
                        dom.interval(),
                        Interval::Range {
                            lo: Bound::NegInf,
                            ..
                        } | Interval::Range {
                            hi: Bound::PosInf,
                            ..
                        }
                    );
                if unbounded {
                    return true;
                }
            }
            TypeNode::Rat
            | TypeNode::Utf8String
            | TypeNode::Bytes
            | TypeNode::AnyAtom
            | TypeNode::Any => return true,
            TypeNode::Union(items) => stack.extend(items.iter().copied()),
            TypeNode::AtomPayload { payload, .. } => stack.push(*payload),
            _ => {}
        }
    }
    false
}

/// Checks Zed's `finite()` requirement for structural `==`, `!=`, `len`, and folds.
///
/// Rejects unbounded open ranges (`Range { finite: false }`), non-finite
/// morphisms (`int -> int`, `int ->? int`), opaque functions (`Fn`), the
/// field-less universal record `{..}`, `any`, `#_`, and unnarrowed negations.
/// Records with declared fields (open or closed) are finite labelled products
/// and are checked through their declared field types.
#[must_use]
pub fn is_finite_collection(arena: &TypeArena, ty: TypeId) -> bool {
    let mut fin_memo = FastHashMap::default();
    let mut coll_memo = FastHashMap::default();
    is_finite_coll_memo(arena, ty, &mut fin_memo, &mut coll_memo)
}

fn is_finite_coll_memo(
    arena: &TypeArena,
    ty: TypeId,
    fin_memo: &mut FastHashMap<TypeId, bool>,
    coll_memo: &mut FastHashMap<TypeId, bool>,
) -> bool {
    let direct = eval_dag_bool(ty, coll_memo, |cur| match arena.get(cur) {
        Some(
            TypeNode::Never
            | TypeNode::Unit
            | TypeNode::Bool
            | TypeNode::BoolLit(_)
            | TypeNode::Int(_)
            | TypeNode::Rat
            | TypeNode::Float(_)
            | TypeNode::Utf8String
            | TypeNode::Bytes
            | TypeNode::Atom(_)
            | TypeNode::MuVar(_),
        ) => DagStep::Leaf(true),
        Some(TypeNode::Range { elem, finite }) => {
            DagStep::Leaf(*finite || is_finite_type_memo(arena, *elem, fin_memo))
        }
        Some(TypeNode::Morphism {
            permission,
            val,
            finite,
            ..
        }) => {
            if !*finite && !is_finite_type_memo(arena, *permission, fin_memo) {
                DagStep::Leaf(false)
            } else {
                DagStep::All(vec![*val])
            }
        }
        Some(
            TypeNode::Array { elem, .. }
            | TypeNode::Set(elem)
            | TypeNode::AtomPayload { payload: elem, .. }
            | TypeNode::Mu { body: elem, .. },
        ) => DagStep::All(vec![*elem]),
        Some(TypeNode::Tuple(items) | TypeNode::Union(items)) => DagStep::All(items.to_vec()),
        Some(TypeNode::Record(rec)) if !rec.is_any_struct() => {
            DagStep::All(rec.fields.iter().map(|f| f.ty).collect())
        }
        Some(TypeNode::Diff(lhs, _)) => DagStep::All(vec![*lhs]),
        Some(TypeNode::Inter(items)) => DagStep::Any(items.to_vec()),
        None
        | Some(
            TypeNode::Fn { .. }
            | TypeNode::Any
            | TypeNode::AnyAtom
            | TypeNode::Record(_)
            | TypeNode::Neg(_),
        ) => DagStep::Leaf(false),
    });
    if direct {
        return true;
    }
    if matches!(
        arena.get(ty),
        Some(TypeNode::Inter(_) | TypeNode::Diff(_, _) | TypeNode::Neg(_))
    ) {
        let Ok(dnf) = normalize_dnf(arena, ty) else {
            return false;
        };
        return is_dnf_finite_collection(arena, &dnf, fin_memo, coll_memo);
    }
    false
}

fn is_dnf_finite_collection(
    arena: &TypeArena,
    dnf: &Dnf,
    fin_memo: &mut FastHashMap<TypeId, bool>,
    coll_memo: &mut FastHashMap<TypeId, bool>,
) -> bool {
    if !dnf.fns.is_empty() || dnf.atoms.cofinite {
        return false;
    }
    let mut pstack: Vec<&PayloadExpr> = dnf.atoms.payloads.values().collect();
    while let Some(expr) = pstack.pop() {
        match expr {
            PayloadExpr::Empty => {}
            PayloadExpr::Any | PayloadExpr::Not(_) => return false,
            PayloadExpr::Pos(ty) => {
                if !is_finite_coll_memo(arena, *ty, fin_memo, coll_memo) {
                    return false;
                }
            }
            PayloadExpr::Or(es) | PayloadExpr::And(es) => pstack.extend(es.iter()),
        }
    }
    for (cdnf, allow_fn_bridge) in [
        (&dnf.tuples, false),
        (&dnf.structs, false),
        (&dnf.arrays, true),
        (&dnf.sets, true),
        (&dnf.maps, true),
        (&dnf.ranges, false),
    ] {
        match cdnf {
            CompoundDnf::Empty => {}
            CompoundDnf::UniverseMinus(_) => return false,
            CompoundDnf::Clauses(clauses) => {
                for cl in clauses {
                    if cl.pos_conj.is_empty() && cl.pos_disj.is_empty() {
                        return false;
                    }
                    if cl.pos_conj.iter().any(|p| cl.neg.contains(p)) {
                        continue;
                    }
                    if !cl.pos_conj.is_empty() {
                        let ok = cl.pos_conj.iter().any(|&p| {
                            !(allow_fn_bridge && matches!(arena.get(p), Some(TypeNode::Fn { .. })))
                                && is_finite_coll_memo(arena, p, fin_memo, coll_memo)
                        });
                        if !ok {
                            return false;
                        }
                    } else if !cl
                        .pos_disj
                        .iter()
                        .filter(|p| !cl.neg.contains(p))
                        .all(|&p| is_finite_coll_memo(arena, p, fin_memo, coll_memo))
                    {
                        return false;
                    }
                }
            }
        }
    }
    true
}

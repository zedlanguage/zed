//! First-class collection constructors (`Array` with length refinements, `Map`,
//! two-bound `Morphism`, `Set`, `Range`), key validity (IEEE NaN exclusion),
//! `finite()` classification, and lookup miss-atom rules (`#outOfBounds` vs `#notFound`).

use zed_domains::{Bound, IntDomain, Interval};
use zed_hash::{FastHashMap, FastHashSet};
use zed_num::Int;

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::dnf::{Dnf, normalize_dnf};
use crate::dnf_atom::PayloadExpr;
use crate::dnf_compound::CompoundDnf;
use crate::float_domain::FloatKind;
use crate::subtype::{is_disjoint, is_subtype};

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
/// (rejecting NaN-bearing float domains and first-class functions iteratively).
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
            TypeNode::Float(dom) if dom.may_nan() => return KeyValidity::MayContainNan(dom.kind()),
            TypeNode::Inter(_) | TypeNode::Diff(_, _) | TypeNode::Neg(_) => {
                let Ok(dnf) = normalize_dnf(arena, cur) else {
                    return KeyValidity::MayContainNan(FloatKind::F64);
                };
                if !dnf.fns.is_empty() {
                    return KeyValidity::ContainsFunction;
                }
                if let Some(kind) = first_nan_kind(&dnf) {
                    return KeyValidity::MayContainNan(kind);
                }
                if let Some(bad) = push_dnf_compound_children(&dnf, &mut stack) {
                    return bad;
                }
            }
            _ => push_key_children(node, &mut stack),
        }
    }
    KeyValidity::Valid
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

fn push_dnf_compound_children(dnf: &Dnf, stack: &mut Vec<TypeId>) -> Option<KeyValidity> {
    let carriers = [
        &dnf.tuples,
        &dnf.structs,
        &dnf.arrays,
        &dnf.sets,
        &dnf.maps,
        &dnf.ranges,
    ];
    for c in carriers {
        match c {
            CompoundDnf::Empty => {}
            CompoundDnf::UniverseMinus(_) => return Some(KeyValidity::ContainsFunction),
            CompoundDnf::Clauses(clauses) => {
                for cl in clauses {
                    if cl.pos_conj.is_empty() && cl.pos_disj.is_empty() {
                        return Some(KeyValidity::ContainsFunction);
                    }
                    stack.extend(cl.pos_conj.iter().copied());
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
        TypeNode::AtomPayload { payload, .. } => stack.push(*payload),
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
/// morphisms (`int -> int`, `int ->? int`), and opaque functions (`Fn`).
#[must_use]
pub fn is_finite_collection(arena: &TypeArena, ty: TypeId) -> bool {
    let mut fin_memo = FastHashMap::default();
    let mut coll_memo = FastHashMap::default();
    eval_dag_bool(ty, &mut coll_memo, |cur| match arena.get(cur) {
        None | Some(TypeNode::Fn { .. }) => DagStep::Leaf(false),
        Some(TypeNode::Range { elem, finite }) => {
            DagStep::Leaf(*finite || is_finite_type_memo(arena, *elem, &mut fin_memo))
        }
        Some(TypeNode::Morphism {
            permission,
            val,
            finite,
            ..
        }) => {
            if !*finite && !is_finite_type_memo(arena, *permission, &mut fin_memo) {
                DagStep::Leaf(false)
            } else {
                DagStep::All(vec![*val])
            }
        }
        Some(
            TypeNode::Array { elem, .. }
            | TypeNode::Set(elem)
            | TypeNode::AtomPayload { payload: elem, .. },
        ) => DagStep::All(vec![*elem]),
        Some(TypeNode::Tuple(items) | TypeNode::Union(items)) => DagStep::All(items.to_vec()),
        Some(TypeNode::Record(rec)) => DagStep::All(rec.fields.iter().map(|f| f.ty).collect()),
        Some(TypeNode::Diff(lhs, _)) => DagStep::All(vec![*lhs]),
        Some(TypeNode::Inter(items)) => DagStep::Any(items.to_vec()),
        _ => DagStep::Leaf(true),
    })
}

/// Classifies an indexing operation `recv_ty[key_ty]` according to Zed's
/// lookup miss-atom law (total on `L`, compile error disjoint from `U`,
/// `#outOfBounds` on contiguous integer intervals/arrays/bytes/ranges,
/// `#notFound` on general maps and sets).
pub fn classify_lookup(arena: &mut TypeArena, recv_ty: TypeId, key_ty: TypeId) -> LookupOutcome {
    let Some(node) = arena.get(recv_ty).cloned() else {
        return LookupOutcome::InvalidReceiver;
    };
    match node {
        TypeNode::Array { elem, len } => classify_array_lookup(arena, elem, len.as_ref(), key_ty),
        TypeNode::Bytes => classify_bytes_lookup(arena, key_ty),
        TypeNode::Range { elem, .. } => {
            let nonneg = arena.int_interval(Interval::at_least(Int::zero()));
            if is_disjoint(arena, key_ty, nonneg).unwrap_or(false) {
                LookupOutcome::AlwaysMiss
            } else {
                LookupOutcome::Fallible {
                    val: elem,
                    miss: MissAtomKind::OutOfBounds,
                }
            }
        }
        TypeNode::Morphism {
            guarantee,
            permission,
            val,
            ..
        } => classify_morphism_lookup(arena, guarantee, permission, val, key_ty),
        TypeNode::Set(elem) => {
            if is_disjoint(arena, key_ty, elem).unwrap_or(false) {
                LookupOutcome::AlwaysMiss
            } else {
                LookupOutcome::Fallible {
                    val: elem,
                    miss: MissAtomKind::NotFound,
                }
            }
        }
        TypeNode::Any => LookupOutcome::Fallible {
            val: arena.any,
            miss: MissAtomKind::OutOfBounds,
        },
        _ => LookupOutcome::InvalidReceiver,
    }
}

fn classify_array_lookup(
    arena: &mut TypeArena,
    elem: TypeId,
    len: Option<&IntDomain>,
    key_ty: TypeId,
) -> LookupOutcome {
    let max_idx = len.and_then(|d| match d.interval().hi() {
        Some(Bound::Finite(hi)) => Some(hi.sub(&Int::one())),
        _ => None,
    });
    let valid_iv = match max_idx {
        Some(hi) => Interval::closed(Bound::Finite(Int::zero()), Bound::Finite(hi)),
        None => Interval::at_least(Int::zero()),
    };
    let valid_ty = arena.int_interval(valid_iv);
    if valid_ty == arena.never || is_disjoint(arena, key_ty, valid_ty).unwrap_or(false) {
        return LookupOutcome::AlwaysMiss;
    }
    if let Some(d) = len
        && let Some(Bound::Finite(lo)) = d.interval().lo()
        && lo > &Int::zero()
    {
        let guar_iv = Interval::closed(
            Bound::Finite(Int::zero()),
            Bound::Finite(lo.sub(&Int::one())),
        );
        let guar_ty = arena.int_interval(guar_iv);
        if is_subtype(arena, key_ty, guar_ty).unwrap_or(false) {
            return LookupOutcome::Total(elem);
        }
    }
    LookupOutcome::Fallible {
        val: elem,
        miss: MissAtomKind::OutOfBounds,
    }
}

fn classify_bytes_lookup(arena: &mut TypeArena, key_ty: TypeId) -> LookupOutcome {
    let nonneg = arena.int_interval(Interval::at_least(Int::zero()));
    if is_disjoint(arena, key_ty, nonneg).unwrap_or(false) {
        return LookupOutcome::AlwaysMiss;
    }
    let u8_ty = arena.int_interval(Interval::from_i64(0, 255));
    LookupOutcome::Fallible {
        val: u8_ty,
        miss: MissAtomKind::OutOfBounds,
    }
}

fn classify_morphism_lookup(
    arena: &TypeArena,
    guarantee: TypeId,
    permission: TypeId,
    val: TypeId,
    key_ty: TypeId,
) -> LookupOutcome {
    if is_subtype(arena, key_ty, guarantee).unwrap_or(false) {
        return LookupOutcome::Total(val);
    }
    if is_disjoint(arena, key_ty, permission).unwrap_or(false) {
        return LookupOutcome::AlwaysMiss;
    }
    let miss = if guarantee == permission && is_contiguous_int_interval_type(arena, guarantee) {
        MissAtomKind::OutOfBounds
    } else {
        MissAtomKind::NotFound
    };
    LookupOutcome::Fallible { val, miss }
}

fn is_contiguous_int_interval_type(arena: &TypeArena, ty: TypeId) -> bool {
    let Some(TypeNode::Int(dom)) = arena.get(ty) else {
        return false;
    };
    if let Some(set) = dom.finite_set() {
        // Semantically contiguous iff cardinality equals bounding-interval width
        // `hi - lo + 1` (covers both singletons like `0..<1` and contiguous `{0, 1, 2}`).
        dom.interval()
            .width()
            .is_some_and(|w| w == Int::from(set.len() as u64))
    } else {
        dom.congruence().is_top()
    }
}

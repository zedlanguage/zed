//! First-class collection constructors (`Array` with length refinements, `Map`,
//! two-bound `Morphism`, `Set`, `Range`), key validity (IEEE NaN exclusion),
//! `finite()` classification, and lookup miss-atom rules (`#outOfBounds` vs `#notFound`).

use zed_domains::{Bound, IntDomain, Interval};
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
/// (rejecting NaN-bearing float domains, open records `{ .. }` / `{ x: T, .. }`
/// that admit arbitrary extra fields, and first-class functions iteratively).
#[must_use]
pub fn is_valid_key_type(arena: &TypeArena, key_ty: TypeId) -> KeyValidity {
    check_key_type_impl(arena, key_ty, false)
}

/// Validates declared fields of `key_ty` for surface `Set(Struct)` / `Map(Struct, V)`
/// type annotations where `struct` declarations lower to open records (`!rec.is_any_struct()`).
///
/// Always rejects `{..}` (`rec.is_any_struct()`), `Any`, `AnyAtom`, `Fn`, and NaN-admitting floats.
#[must_use]
pub fn is_valid_key_type_declared_fields(arena: &TypeArena, key_ty: TypeId) -> KeyValidity {
    check_key_type_impl(arena, key_ty, true)
}

fn check_key_type_impl(arena: &TypeArena, key_ty: TypeId, allow_open: bool) -> KeyValidity {
    let (mut stack, mut visited) = (vec![key_ty], FastHashSet::default());
    while let Some(cur) = stack.pop() {
        let Some(node) = (cur != arena.never && visited.insert(cur))
            .then(|| arena.get(cur))
            .flatten()
        else {
            continue;
        };
        match node {
            TypeNode::Fn { .. } | TypeNode::Any | TypeNode::AnyAtom => {
                return KeyValidity::ContainsFunction;
            }
            TypeNode::Record(rec) if (!allow_open && rec.open) || rec.is_any_struct() => {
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
            _ => push_key_children(arena, cur, node, &mut stack),
        }
    }
    KeyValidity::Valid
}

fn fallback_refusal_key_validity(arena: &TypeArena, ty: TypeId) -> KeyValidity {
    let (mut stack, mut visited) = (vec![ty], FastHashSet::default());
    while let Some(cur) = stack.pop() {
        let Some(node) = visited.insert(cur).then(|| arena.get(cur)).flatten() else {
            continue;
        };
        match node {
            TypeNode::Float(dom) if dom.may_nan() => return KeyValidity::MayContainNan(dom.kind()),
            TypeNode::Inter(items) => stack.extend(items.iter().copied()),
            TypeNode::Diff(lhs, _) => stack.push(*lhs),
            TypeNode::Neg(inner) => stack.push(*inner),
            _ => push_key_children(arena, cur, node, &mut stack),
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
    .find_map(|(m, k)| m.then_some(k))
}

fn is_fn_node(arena: &TypeArena, ty: TypeId) -> bool {
    matches!(arena.get(ty), Some(TypeNode::Fn { .. }))
}

fn dnf_carriers(dnf: &Dnf) -> [(&CompoundDnf, bool); 6] {
    [
        (&dnf.tuples, false),
        (&dnf.structs, false),
        (&dnf.arrays, true),
        (&dnf.sets, true),
        (&dnf.maps, true),
        (&dnf.ranges, false),
    ]
}

fn push_dnf_atom_payloads(dnf: &Dnf, out: &mut Vec<TypeId>) -> bool {
    if dnf.atoms.cofinite {
        return false;
    }
    let mut pstack: Vec<&PayloadExpr> = dnf.atoms.payloads.values().collect();
    while let Some(expr) = pstack.pop() {
        match expr {
            PayloadExpr::Empty => {}
            PayloadExpr::Any | PayloadExpr::Not(_) => return false,
            PayloadExpr::Pos(ty) => out.push(*ty),
            PayloadExpr::Or(es) | PayloadExpr::And(es) => pstack.extend(es.iter()),
        }
    }
    true
}

fn push_dnf_compound_children(
    arena: &TypeArena,
    dnf: &Dnf,
    stack: &mut Vec<TypeId>,
) -> Option<KeyValidity> {
    for (c, allow_fn_bridge) in dnf_carriers(dnf) {
        let CompoundDnf::Clauses(clauses) = c else {
            if matches!(c, CompoundDnf::UniverseMinus(_)) {
                return Some(KeyValidity::ContainsFunction);
            }
            continue;
        };
        for cl in clauses {
            if cl.pos_conj.is_empty() && cl.pos_disj.is_empty() {
                return Some(KeyValidity::ContainsFunction);
            }
            let skip_fn = allow_fn_bridge && cl.pos_conj.iter().any(|&p| !is_fn_node(arena, p));
            stack.extend(
                cl.pos_conj
                    .iter()
                    .copied()
                    .filter(|&p| !(skip_fn && is_fn_node(arena, p))),
            );
            stack.extend(cl.pos_disj.iter().copied());
        }
    }
    (!push_dnf_atom_payloads(dnf, stack)).then_some(KeyValidity::ContainsFunction)
}

fn push_key_children(arena: &TypeArena, cur: TypeId, node: &TypeNode, stack: &mut Vec<TypeId>) {
    match node {
        TypeNode::Mu { body, .. } => stack.push(arena.unfolded_mu(cur).unwrap_or(*body)),
        TypeNode::AtomPayload { payload: child, .. }
        | TypeNode::Array { elem: child, .. }
        | TypeNode::Set(child)
        | TypeNode::Range { elem: child, .. } => stack.push(*child),
        TypeNode::Tuple(items) | TypeNode::Union(items) => stack.extend(items.iter().copied()),
        TypeNode::Record(rec) => stack.extend(rec.fields.iter().map(|f| f.ty)),
        TypeNode::Morphism {
            permission, val, ..
        } => stack.extend([*permission, *val]),
        _ => {}
    }
}

enum DagStep {
    Leaf(bool),
    All(Vec<TypeId>),
    Any(Vec<TypeId>),
}

struct GfpNode(TypeId, bool, usize, bool, Vec<usize>);

/// Evaluates a monotone boolean system (`Leaf`, `All`, `Any`) to its exact
/// greatest fixed point in `O(V + E)`, safely handling cyclic `Mu` unfoldings.
fn eval_gfp_bool(
    root: TypeId,
    memo: &mut FastHashMap<TypeId, bool>,
    mut expand: impl FnMut(TypeId) -> DagStep,
) -> bool {
    if let Some(&cached) = memo.get(&root) {
        return cached;
    }
    let mut id_of = FastHashMap::default();
    id_of.insert(root, 0usize);
    let mut nodes = vec![GfpNode(root, true, 0, true, Vec::new())];
    let (mut stack, mut false_q) = (vec![0usize], Vec::new());
    while let Some(u) = stack.pop() {
        let (all, kids) = match expand(nodes[u].0) {
            DagStep::Leaf(true) => continue,
            DagStep::Leaf(false) => {
                nodes[u].3 = false;
                false_q.push(u);
                continue;
            }
            DagStep::All(k) => (true, k),
            DagStep::Any(k) => (false, k),
        };
        nodes[u].1 = all;
        if !all && kids.iter().any(|k| memo.get(k) == Some(&true)) {
            continue;
        }
        for k in kids {
            match memo.get(&k).copied() {
                Some(true) => {}
                Some(false) if all && nodes[u].3 => {
                    nodes[u].3 = false;
                    false_q.push(u);
                }
                Some(false) => {}
                None => {
                    let c = *id_of.entry(k).or_insert_with(|| {
                        let i = nodes.len();
                        nodes.push(GfpNode(k, true, 0, true, Vec::new()));
                        stack.push(i);
                        i
                    });
                    nodes[u].2 += usize::from(!all);
                    nodes[c].4.push(u);
                }
            }
        }
        if !all && nodes[u].2 == 0 {
            nodes[u].3 = false;
            false_q.push(u);
        }
    }
    propagate_gfp_false(&mut nodes, &mut false_q);
    let ans = nodes[0].3;
    for GfpNode(ty, _, _, val, _) in nodes {
        memo.insert(ty, val);
    }
    ans
}

fn propagate_gfp_false(nodes: &mut [GfpNode], false_q: &mut Vec<usize>) {
    while let Some(u) = false_q.pop() {
        for p in std::mem::take(&mut nodes[u].4) {
            if !nodes[p].3 {
                continue;
            }
            nodes[p].2 = nodes[p].2.saturating_sub(usize::from(!nodes[p].1));
            if nodes[p].1 || nodes[p].2 == 0 {
                nodes[p].3 = false;
                false_q.push(p);
            }
        }
    }
}

fn expand_structural_step(node: &TypeNode) -> DagStep {
    match node {
        TypeNode::AtomPayload { payload, .. } => DagStep::All(vec![*payload]),
        TypeNode::Tuple(items) | TypeNode::Union(items) => DagStep::All(items.to_vec()),
        TypeNode::Record(rec) if !rec.open => {
            DagStep::All(rec.fields.iter().map(|f| f.ty).collect())
        }
        TypeNode::Diff(lhs, _) => DagStep::All(vec![*lhs]),
        TypeNode::Inter(items) => DagStep::Any(items.to_vec()),
        _ => DagStep::Leaf(false),
    }
}

/// Returns `true` when `ty` is statically known to have finitely many inhabitants
/// (bounded integers, booleans, unit, bare atoms, finite tuples/closed records).
#[must_use]
pub fn is_finite_type(arena: &TypeArena, ty: TypeId) -> bool {
    is_finite_type_memo(arena, ty, &mut FastHashMap::default())
}

fn is_bounded_int(dom: &IntDomain) -> bool {
    dom.finite_set().is_some()
        || matches!(
            dom.interval(),
            Interval::Empty
                | Interval::Range {
                    lo: Bound::Finite(_),
                    hi: Bound::Finite(_)
                }
        )
}

fn is_finite_type_memo(
    arena: &TypeArena,
    ty: TypeId,
    memo: &mut FastHashMap<TypeId, bool>,
) -> bool {
    eval_gfp_bool(ty, memo, |cur| match arena.get(cur) {
        Some(
            TypeNode::Never
            | TypeNode::Unit
            | TypeNode::Bool
            | TypeNode::BoolLit(_)
            | TypeNode::Atom(_),
        ) => DagStep::Leaf(true),
        Some(TypeNode::Int(dom)) => DagStep::Leaf(is_bounded_int(dom)),
        Some(node) => expand_structural_step(node),
        None => DagStep::Leaf(false),
    })
}

/// Sound under-approximation returning `true` only when `ty` is provably
/// infinite (unbounded integers, strings, bytes, rationals, `any`, `#_`).
#[must_use]
pub fn is_provably_infinite_domain(arena: &TypeArena, ty: TypeId) -> bool {
    let (mut stack, mut visited) = (vec![ty], FastHashSet::default());
    while let Some(cur) = stack.pop() {
        let Some(node) = visited.insert(cur).then(|| arena.get(cur)).flatten() else {
            continue;
        };
        match node {
            TypeNode::Int(dom) if !is_bounded_int(dom) => return true,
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

/// Checks Zed's `finite()` requirement for structural `==` and `!=`, rejecting
/// open ranges, non-finite morphisms, functions, open records, `any`, `#_`, and `Neg`.
#[must_use]
pub fn is_finite_collection(arena: &TypeArena, ty: TypeId) -> bool {
    check_finite_coll(arena, ty, false)
}

/// Checks container-level finiteness for iteration (`.len`, `.keys`, `.values`,
/// `.sortBy`, `.chunkBy`, `.rekey`, `.group`, `.orderedValues`, folds): finite
/// arrays, sets, bounded ranges, and finite morphisms are iterable even with
/// open-record elements/values; open ranges, non-finite morphisms, bare open
/// records, functions, `any`, `#_`, and unnarrowed negations are rejected.
#[must_use]
pub fn is_finite_iterable(arena: &TypeArena, ty: TypeId) -> bool {
    check_finite_coll(arena, ty, true)
}

fn check_finite_coll(arena: &TypeArena, ty: TypeId, shallow: bool) -> bool {
    let (mut fin, mut coll) = (FastHashMap::default(), FastHashMap::default());
    is_finite_coll_memo(arena, ty, shallow, &mut fin, &mut coll)
}

fn expand_finite_coll_node(
    arena: &TypeArena,
    cur: TypeId,
    shallow: bool,
    fin_memo: &mut FastHashMap<TypeId, bool>,
) -> DagStep {
    match arena.get(cur) {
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
            permission, finite, ..
        }) if !*finite && !is_finite_type_memo(arena, *permission, fin_memo) => {
            DagStep::Leaf(false)
        }
        Some(TypeNode::Morphism { .. } | TypeNode::Array { .. } | TypeNode::Set(_)) if shallow => {
            DagStep::Leaf(true)
        }
        Some(TypeNode::Mu { body, .. }) => {
            DagStep::All(vec![arena.unfolded_mu(cur).unwrap_or(*body)])
        }
        Some(
            TypeNode::Array { elem, .. }
            | TypeNode::Set(elem)
            | TypeNode::Morphism { val: elem, .. },
        ) => DagStep::All(vec![*elem]),
        Some(node) => expand_structural_step(node),
        None => DagStep::Leaf(false),
    }
}

fn is_finite_coll_memo(
    arena: &TypeArena,
    ty: TypeId,
    shallow: bool,
    fin_memo: &mut FastHashMap<TypeId, bool>,
    coll_memo: &mut FastHashMap<TypeId, bool>,
) -> bool {
    if eval_gfp_bool(ty, coll_memo, |cur| {
        expand_finite_coll_node(arena, cur, shallow, fin_memo)
    }) {
        return true;
    }
    matches!(
        arena.get(ty),
        Some(TypeNode::Inter(_) | TypeNode::Diff(_, _) | TypeNode::Neg(_))
    ) && normalize_dnf(arena, ty)
        .is_ok_and(|dnf| is_dnf_finite_collection(arena, &dnf, shallow, fin_memo, coll_memo))
}

fn is_dnf_finite_collection(
    arena: &TypeArena,
    dnf: &Dnf,
    shallow: bool,
    fin_memo: &mut FastHashMap<TypeId, bool>,
    coll_memo: &mut FastHashMap<TypeId, bool>,
) -> bool {
    let mut payloads = Vec::new();
    if !dnf.fns.is_empty()
        || !push_dnf_atom_payloads(dnf, &mut payloads)
        || !payloads
            .into_iter()
            .all(|ty| is_finite_coll_memo(arena, ty, shallow, fin_memo, coll_memo))
    {
        return false;
    }
    for (cdnf, allow_fn_bridge) in dnf_carriers(dnf) {
        let CompoundDnf::Clauses(clauses) = cdnf else {
            if matches!(cdnf, CompoundDnf::UniverseMinus(_)) {
                return false;
            }
            continue;
        };
        for cl in clauses {
            if (cl.pos_conj.is_empty() && cl.pos_disj.is_empty())
                || (!cl.pos_conj.iter().any(|p| cl.neg.contains(p))
                    && !if !cl.pos_conj.is_empty() {
                        cl.pos_conj.iter().any(|&p| {
                            !(allow_fn_bridge && is_fn_node(arena, p))
                                && is_finite_coll_memo(arena, p, shallow, fin_memo, coll_memo)
                        })
                    } else {
                        cl.pos_disj
                            .iter()
                            .filter(|p| !cl.neg.contains(p))
                            .all(|&p| is_finite_coll_memo(arena, p, shallow, fin_memo, coll_memo))
                    })
            {
                return false;
            }
        }
    }
    true
}

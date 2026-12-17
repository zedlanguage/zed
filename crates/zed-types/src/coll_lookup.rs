//! Indexing lookup classification (`receiver[key]`) under Zed's lookup
//! miss-atom law (`design/04-01 §3.1`), supporting direct collections as well
//! as narrowed `Union`, `Inter`, and `Diff` collection receivers.

use zed_domains::{Bound, IntDomain, Interval};
use zed_hash::FastHashMap;
use zed_num::Int;

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::arena_repr::{clip_int_domain_ge, nonneg_int_domain};
use crate::carrier::Carrier;
use crate::dnf::{IntSet, normalize_dnf};
use crate::subtype::{is_disjoint, is_equiv, is_subtype};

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

enum LookupStep {
    Enter(TypeId),
    SaveMemo(TypeId),
    Emit(LookupOutcome),
    FinishUnion(Box<[TypeId]>),
    FinishInter(usize),
}

/// Classifies an indexing operation `recv_ty[key_ty]` according to Zed's
/// lookup miss-atom law (total on `L`, compile error disjoint from `U`,
/// `#outOfBounds` on contiguous integer intervals/arrays/bytes/ranges,
/// `#notFound` on general maps and sets), strictly iteratively and DAG-memoized
/// in `O(V + E)` with zero native call-stack recursion.
pub fn classify_lookup(arena: &mut TypeArena, recv_ty: TypeId, key_ty: TypeId) -> LookupOutcome {
    let mut work = vec![LookupStep::Enter(recv_ty)];
    let mut results: Vec<LookupOutcome> = Vec::new();
    let mut memo: FastHashMap<TypeId, LookupOutcome> = FastHashMap::default();
    while let Some(step) = work.pop() {
        match step {
            LookupStep::Emit(outcome) => results.push(outcome),
            LookupStep::SaveMemo(id) => {
                if let Some(&outcome) = results.last() {
                    memo.insert(id, outcome);
                }
            }
            LookupStep::Enter(id) => {
                if let Some(&cached) = memo.get(&id) {
                    results.push(cached);
                    continue;
                }
                work.push(LookupStep::SaveMemo(id));
                step_enter_lookup(arena, id, key_ty, &mut work, &mut results);
            }
            LookupStep::FinishUnion(arms) => {
                let start = results.len().saturating_sub(arms.len());
                let sub: Vec<LookupOutcome> = results.drain(start..).collect();
                results.push(combine_union_outcomes(arena, &arms, &sub));
            }
            LookupStep::FinishInter(count) => {
                let start = results.len().saturating_sub(count);
                let sub: Vec<LookupOutcome> = results.drain(start..).collect();
                results.push(combine_inter_outcomes(arena, &sub));
            }
        }
    }
    results.pop().unwrap_or(LookupOutcome::InvalidReceiver)
}

fn step_enter_lookup(
    arena: &mut TypeArena,
    recv_ty: TypeId,
    key_ty: TypeId,
    work: &mut Vec<LookupStep>,
    results: &mut Vec<LookupOutcome>,
) {
    let recv_ty = crate::mu::unfold_head(arena, recv_ty).unwrap_or(recv_ty);
    let Some(node) = arena.get(recv_ty).cloned() else {
        results.push(LookupOutcome::InvalidReceiver);
        return;
    };
    match node {
        TypeNode::Union(arms) => {
            if arms.is_empty() {
                results.push(LookupOutcome::InvalidReceiver);
                return;
            }
            work.push(LookupStep::FinishUnion(arms.clone()));
            for &arm in arms.iter().rev() {
                work.push(LookupStep::Enter(arm));
            }
        }
        TypeNode::Inter(arms) => schedule_inter_lookup(arena, &arms, key_ty, work, results),
        TypeNode::Diff(lhs, rhs) => {
            if let Some((elem, len)) = narrow_array_with_negations(arena, lhs, &[rhs]) {
                results.push(classify_array_lookup(arena, elem, len.as_ref(), key_ty));
            } else {
                work.push(LookupStep::Enter(lhs));
            }
        }
        other => results.push(classify_leaf_lookup(arena, other, key_ty)),
    }
}

fn classify_leaf_lookup(arena: &mut TypeArena, node: TypeNode, key_ty: TypeId) -> LookupOutcome {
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
        TypeNode::BiMap { key, val, total } => {
            let guarantee = if total { key } else { arena.never };
            classify_morphism_lookup(arena, guarantee, key, val, key_ty)
        }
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
        TypeNode::Fn { params, ret } if params.len() == 1 => {
            if is_subtype(arena, key_ty, params[0]).unwrap_or(false) {
                LookupOutcome::Total(ret)
            } else {
                LookupOutcome::InvalidReceiver
            }
        }
        TypeNode::Record(rec) => classify_record_lookup(arena, &rec, key_ty),
        TypeNode::Any => LookupOutcome::Fallible {
            val: arena.any,
            miss: MissAtomKind::OutOfBounds,
        },
        _ => LookupOutcome::InvalidReceiver,
    }
}

fn classify_record_lookup(
    arena: &mut TypeArena,
    rec: &crate::record::RecordType,
    key_ty: TypeId,
) -> LookupOutcome {
    if rec.fields.is_empty() {
        return if rec.open {
            LookupOutcome::Total(arena.any)
        } else {
            LookupOutcome::AlwaysMiss
        };
    }
    let (selected, key_sub_labels) = match normalize_dnf(arena, key_ty) {
        Ok(dnf) => {
            let selected: Vec<TypeId> = rec
                .fields
                .iter()
                .filter(|f| {
                    if dnf.atoms.cofinite {
                        !dnf.atoms.bare.contains(&f.name)
                    } else {
                        dnf.atoms.bare.contains(&f.name)
                    }
                })
                .map(|f| f.ty)
                .collect();
            let only_atoms = dnf.active_carriers().diff(Carrier::Atom.mask()).is_empty();
            let key_sub_labels = if dnf.atoms.cofinite
                || !dnf.atoms.bare.iter().all(|&sym| rec.field(sym).is_some())
            {
                false
            } else if only_atoms && dnf.atoms.payloads.is_empty() {
                true
            } else {
                let label_tys: Vec<TypeId> =
                    rec.fields.iter().map(|f| arena.atom(f.name)).collect();
                let labels = arena.union(label_tys);
                is_subtype(arena, key_ty, labels).unwrap_or(false)
            };
            (selected, key_sub_labels)
        }
        Err(_) => {
            // Sound fail-closed fallback on DNF refusal: never drop reachable fields.
            let all_tys = rec.fields.iter().map(|f| f.ty).collect();
            (all_tys, false)
        }
    };
    if key_sub_labels {
        return LookupOutcome::Total(arena.union(selected));
    }
    if rec.open {
        return LookupOutcome::Total(arena.any);
    }
    if selected.is_empty() {
        LookupOutcome::AlwaysMiss
    } else {
        LookupOutcome::Fallible {
            val: arena.union(selected),
            miss: MissAtomKind::NotFound,
        }
    }
}

fn combine_union_outcomes(
    arena: &mut TypeArena,
    arms: &[TypeId],
    outcomes: &[LookupOutcome],
) -> LookupOutcome {
    let mut vals = Vec::new();
    let mut all_total = true;
    let mut all_miss = true;
    let mut miss_kind: Option<MissAtomKind> = None;
    for (&arm, &outcome) in arms.iter().zip(outcomes) {
        match outcome {
            LookupOutcome::InvalidReceiver => return LookupOutcome::InvalidReceiver,
            LookupOutcome::Total(v) => {
                vals.push(v);
                all_miss = false;
            }
            LookupOutcome::Fallible { val, miss } => {
                vals.push(val);
                all_total = false;
                all_miss = false;
                miss_kind = merge_miss_kind(miss_kind, miss);
            }
            LookupOutcome::AlwaysMiss => {
                all_total = false;
                if let Some(m) = default_miss_kind(arena, arm) {
                    miss_kind = merge_miss_kind(miss_kind, m);
                }
            }
        }
    }
    if all_miss {
        LookupOutcome::AlwaysMiss
    } else if all_total {
        LookupOutcome::Total(arena.union(vals))
    } else {
        LookupOutcome::Fallible {
            val: arena.union(vals),
            miss: miss_kind.unwrap_or(MissAtomKind::NotFound),
        }
    }
}

fn schedule_inter_lookup(
    arena: &mut TypeArena,
    arms: &[TypeId],
    key_ty: TypeId,
    work: &mut Vec<LookupStep>,
    results: &mut Vec<LookupOutcome>,
) {
    let mut neg_inners = Vec::new();
    let mut pos_arms = Vec::new();
    for &arm in arms {
        if let Some(TypeNode::Neg(inner)) = arena.get(arm) {
            neg_inners.push(*inner);
        } else {
            pos_arms.push(arm);
        }
    }
    if pos_arms.is_empty() {
        results.push(LookupOutcome::InvalidReceiver);
        return;
    }
    let mut steps = Vec::with_capacity(pos_arms.len());
    for arm in pos_arms {
        if !neg_inners.is_empty()
            && let Some((elem, len)) = narrow_array_with_negations(arena, arm, &neg_inners)
        {
            steps.push(LookupStep::Emit(classify_array_lookup(
                arena,
                elem,
                len.as_ref(),
                key_ty,
            )));
        } else {
            steps.push(LookupStep::Enter(arm));
        }
    }
    work.push(LookupStep::FinishInter(steps.len()));
    work.extend(steps.into_iter().rev());
}

fn combine_inter_outcomes(arena: &mut TypeArena, outcomes: &[LookupOutcome]) -> LookupOutcome {
    let mut vals = Vec::new();
    let mut any_valid = false;
    let mut any_total = false;
    let mut miss_kind: Option<MissAtomKind> = None;
    for &outcome in outcomes {
        match outcome {
            LookupOutcome::InvalidReceiver => {}
            LookupOutcome::AlwaysMiss => return LookupOutcome::AlwaysMiss,
            LookupOutcome::Total(v) => {
                any_valid = true;
                any_total = true;
                vals.push(v);
            }
            LookupOutcome::Fallible { val, miss } => {
                any_valid = true;
                vals.push(val);
                miss_kind = merge_miss_kind(miss_kind, miss);
            }
        }
    }
    if !any_valid {
        return LookupOutcome::InvalidReceiver;
    }
    let val = arena.inter(vals);
    if any_total {
        LookupOutcome::Total(val)
    } else {
        LookupOutcome::Fallible {
            val,
            miss: miss_kind.unwrap_or(MissAtomKind::NotFound),
        }
    }
}

fn narrow_array_with_negations(
    arena: &TypeArena,
    lhs: TypeId,
    negs: &[TypeId],
) -> Option<(TypeId, Option<IntDomain>)> {
    let Some(TypeNode::Array { elem, len }) = arena.get(lhs) else {
        return None;
    };
    let mut cur_len = len.clone().unwrap_or_else(nonneg_int_domain);
    let mut changed = false;
    for &neg in negs {
        if let Some(TypeNode::Array {
            elem: neg_elem,
            len: Some(neg_len),
        }) = arena.get(neg)
            && is_subtype(arena, *elem, *neg_elem).unwrap_or(false)
            && let Some(Bound::Finite(lo)) = cur_len.interval().lo()
            && neg_len.contains(lo)
            && let Some(next) = clip_int_domain_ge(&cur_len, lo.add(&Int::one()))
        {
            cur_len = next;
            changed = true;
        }
    }
    changed.then_some((*elem, Some(cur_len)))
}

fn merge_miss_kind(acc: Option<MissAtomKind>, next: MissAtomKind) -> Option<MissAtomKind> {
    match acc {
        None => Some(next),
        Some(prev) if prev == next => Some(prev),
        Some(_) => Some(MissAtomKind::NotFound),
    }
}

fn default_miss_kind(arena: &TypeArena, recv: TypeId) -> Option<MissAtomKind> {
    match arena.get(recv)? {
        TypeNode::Array { .. } | TypeNode::Bytes | TypeNode::Range { .. } => {
            Some(MissAtomKind::OutOfBounds)
        }
        TypeNode::Morphism {
            guarantee,
            permission,
            ..
        } => {
            let exact_iv = is_equiv(arena, *guarantee, *permission).unwrap_or(false)
                && is_contiguous_int_interval_type(arena, *guarantee);
            Some(if exact_iv {
                MissAtomKind::OutOfBounds
            } else {
                MissAtomKind::NotFound
            })
        }
        TypeNode::BiMap { .. } | TypeNode::Set(_) | TypeNode::Record(_) => {
            Some(MissAtomKind::NotFound)
        }
        _ => None,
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
    LookupOutcome::Fallible {
        val: arena.int_interval(Interval::from_i64(0, 255)),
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
    let exact_iv = is_equiv(arena, guarantee, permission).unwrap_or(false)
        && is_contiguous_int_interval_type(arena, guarantee);
    let miss = if exact_iv {
        MissAtomKind::OutOfBounds
    } else {
        MissAtomKind::NotFound
    };
    LookupOutcome::Fallible { val, miss }
}

fn is_contiguous_int_interval_type(arena: &TypeArena, ty: TypeId) -> bool {
    match arena.get(ty) {
        Some(TypeNode::Int(dom)) => dom.finite_set().map_or_else(
            || dom.congruence().is_top(),
            |set| {
                dom.interval()
                    .width()
                    .is_some_and(|w| w == Int::from(set.len() as u64))
            },
        ),
        Some(TypeNode::Union(_) | TypeNode::Inter(_) | TypeNode::Diff(_, _)) => {
            normalize_dnf(arena, ty).is_ok_and(|dnf| {
                dnf.active_carriers() == Carrier::Int.mask()
                    && matches!(dnf.int, IntSet::Pure(ref spans) if spans.len() == 1)
            })
        }
        _ => false,
    }
}

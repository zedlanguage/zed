//! Per-unit DAG-memoized [`TypeId`] -> [`EdgeFact`] lowering cache.
//!
//! Narrowing chains across deep `if..else` / `match` trees produce chains of
//! `TypeNode::Diff(prev, excluded)` nodes of depth `d` over an immutable
//! hash-consed [`TypeArena`]. Memoizing per-`TypeId` [`ZirType`],
//! [`IntDomain`], and [`EdgeFact`] results makes lowering strictly `O(|DAG|)`
//! across the entire compilation unit instead of `O(d^2)`.

#![forbid(unsafe_code)]

use zed_domains::IntDomain;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_types::{FloatDomain, TypeArena, TypeId, TypeNode};
use zed_zir::{DomainSummary, EdgeFact, ZirType};

use crate::elab::lower_ty::{dedup_zir_union, int_domain_to_summary, pick_inter_representative};

#[derive(Clone)]
enum IntExtract {
    NonInt,
    Empty,
    Unknown,
    Domain(IntDomain),
}

/// Reusable per-unit memoization cache for translating semantic [`TypeId`]s
/// into [`EdgeFact`]s without re-traversing shared type-DAG prefixes.
/// Maximum expanded tree node count for a single lowered [`ZirType`], preventing
/// `O(2^d)` heap blowup when lowering DAG-shared type aliases into tree-shaped ZIR types.
const MAX_ZIR_TYPE_NODES: usize = 2048;

#[derive(Default)]
pub(crate) struct TypeFactCache {
    zir_ty: FastHashMap<TypeId, (ZirType, usize)>,
    int_dom: FastHashMap<TypeId, IntExtract>,
    facts: FastHashMap<TypeId, EdgeFact>,
}

impl TypeFactCache {
    /// Creates an empty cache.
    #[must_use]
    pub(crate) fn new() -> Self {
        Self::default()
    }

    /// Lowers an optional [`TypeId`], returning [`EdgeFact::unknown`] for `None`.
    #[must_use]
    pub(crate) fn lower_opt(&mut self, arena: &TypeArena, ty: Option<TypeId>) -> EdgeFact {
        ty.map_or_else(EdgeFact::unknown, |t| self.lower_fact(arena, t))
    }

    /// Read-only lookup falling back to a local DAG pass on cache miss.
    #[must_use]
    pub(crate) fn lower_opt_readonly(&self, arena: &TypeArena, ty: Option<TypeId>) -> EdgeFact {
        let Some(t) = ty else {
            return EdgeFact::unknown();
        };
        if let Some(fact) = self.facts.get(&t) {
            return fact.clone();
        }
        lower_type_to_edge_fact_dag(arena, t)
    }

    /// Lowers `root` into an [`EdgeFact`], reusing cached sub-DAG results.
    #[must_use]
    pub(crate) fn lower_fact(&mut self, arena: &TypeArena, root: TypeId) -> EdgeFact {
        lower_fact_with_state(arena, root, self)
    }
}

/// Lowers a single `root` [`TypeId`] using a fresh local DAG cache.
#[must_use]
pub(crate) fn lower_type_to_edge_fact_dag(arena: &TypeArena, root: TypeId) -> EdgeFact {
    let mut local = TypeFactCache::default();
    lower_fact_with_state(arena, root, &mut local)
}

fn lower_fact_with_state(arena: &TypeArena, root: TypeId, cache: &mut TypeFactCache) -> EdgeFact {
    if let Some(fact) = cache.facts.get(&root) {
        return fact.clone();
    }
    let ty = lower_zir_type_cached(arena, root, &mut cache.zir_ty);
    let mut fact = EdgeFact::typed(ty);
    if let Some(dom) = extract_domain_summary_cached(arena, root, &mut cache.int_dom) {
        fact = fact.with_domain(dom);
    }
    cache.facts.insert(root, fact.clone());
    fact
}

#[derive(Clone, Copy)]
enum UnaryCollTy {
    Array,
    Set,
    Range,
}

enum TyFrame {
    Unary(UnaryCollTy),
    Map,
    Tuple(usize),
    Record(Vec<SymId>),
    Union(usize),
    Fn { params: usize },
}

enum TyStep {
    Enter(TypeId),
    Alias(TypeId),
    Finish(TypeId, TyFrame),
}

fn lower_zir_type_cached(
    arena: &TypeArena,
    root: TypeId,
    cache: &mut FastHashMap<TypeId, (ZirType, usize)>,
) -> ZirType {
    if let Some((cached, _)) = cache.get(&root) {
        return cached.clone();
    }
    let mut work = vec![TyStep::Enter(root)];
    let mut vals: Vec<(ZirType, usize)> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            TyStep::Enter(id) => {
                if let Some(cached) = cache.get(&id) {
                    vals.push(cached.clone());
                } else {
                    enter_type_node(arena, id, &mut work, &mut vals, cache);
                }
            }
            TyStep::Alias(id) => {
                let entry = vals.last().cloned().unwrap_or((ZirType::Unknown, 1));
                cache.insert(id, entry);
            }
            TyStep::Finish(id, frame) => {
                let entry = finish_type_frame(frame, &mut vals);
                cache.insert(id, entry.clone());
                vals.push(entry);
            }
        }
    }
    vals.pop().map_or(ZirType::Unknown, |(ty, _)| ty)
}

fn enter_type_node(
    arena: &TypeArena,
    id: TypeId,
    work: &mut Vec<TyStep>,
    vals: &mut Vec<(ZirType, usize)>,
    cache: &mut FastHashMap<TypeId, (ZirType, usize)>,
) {
    let Some(node) = arena.get(id) else {
        vals.push((ZirType::Unknown, 1));
        return;
    };
    let leaf = match node {
        TypeNode::Unit => Some(ZirType::Unit),
        TypeNode::Never
        | TypeNode::Any
        | TypeNode::Neg(_)
        | TypeNode::Mu { .. }
        | TypeNode::MuVar(_) => Some(ZirType::Unknown),
        TypeNode::Bool | TypeNode::BoolLit(_) => Some(ZirType::Bool),
        TypeNode::Int(_) => Some(ZirType::Int),
        TypeNode::Rat => Some(ZirType::Rat),
        TypeNode::Float(fd) => Some(match fd {
            FloatDomain::F64(_) => ZirType::F64,
            FloatDomain::F32(_) | FloatDomain::F16(_) | FloatDomain::Bf16(_) => ZirType::F32,
        }),
        TypeNode::Utf8String => Some(ZirType::Str),
        TypeNode::Bytes => Some(ZirType::Bytes),
        TypeNode::AnyAtom | TypeNode::AtomPayload { .. } => Some(ZirType::Atom(None)),
        TypeNode::Atom(sym) => Some(ZirType::Atom(Some(*sym))),
        _ => None,
    };
    if let Some(ty) = leaf {
        cache.insert(id, (ty.clone(), 1));
        vals.push((ty, 1));
        return;
    }
    enter_compound_type_node(arena, id, node, work);
}

fn enter_compound_type_node(
    arena: &TypeArena,
    id: TypeId,
    node: &TypeNode,
    work: &mut Vec<TyStep>,
) {
    match node {
        TypeNode::Array { elem, .. } => {
            work.push(TyStep::Finish(id, TyFrame::Unary(UnaryCollTy::Array)));
            work.push(TyStep::Enter(*elem));
        }
        TypeNode::Set(elem) => {
            work.push(TyStep::Finish(id, TyFrame::Unary(UnaryCollTy::Set)));
            work.push(TyStep::Enter(*elem));
        }
        TypeNode::Range { elem, .. } => {
            work.push(TyStep::Finish(id, TyFrame::Unary(UnaryCollTy::Range)));
            work.push(TyStep::Enter(*elem));
        }
        TypeNode::Morphism {
            permission: key,
            val,
            ..
        }
        | TypeNode::BiMap { key, val, .. } => {
            work.push(TyStep::Finish(id, TyFrame::Map));
            work.push(TyStep::Enter(*val));
            work.push(TyStep::Enter(*key));
        }
        TypeNode::Tuple(items) => {
            work.push(TyStep::Finish(id, TyFrame::Tuple(items.len())));
            work.extend(items.iter().rev().copied().map(TyStep::Enter));
        }
        TypeNode::Record(rec) => {
            let names: Vec<SymId> = rec.fields.iter().map(|f| f.name).collect();
            work.push(TyStep::Finish(id, TyFrame::Record(names)));
            work.extend(rec.fields.iter().rev().map(|f| TyStep::Enter(f.ty)));
        }
        TypeNode::Fn { params, ret } => {
            work.push(TyStep::Finish(
                id,
                TyFrame::Fn {
                    params: params.len(),
                },
            ));
            work.push(TyStep::Enter(*ret));
            work.extend(params.iter().rev().copied().map(TyStep::Enter));
        }
        TypeNode::Union(arms) => {
            work.push(TyStep::Finish(id, TyFrame::Union(arms.len())));
            work.extend(arms.iter().rev().copied().map(TyStep::Enter));
        }
        TypeNode::Inter(arms) => {
            let picked = pick_inter_representative(arena, arms);
            work.push(TyStep::Alias(id));
            work.push(TyStep::Enter(picked));
        }
        TypeNode::Diff(lhs, _) => {
            work.push(TyStep::Alias(id));
            work.push(TyStep::Enter(*lhs));
        }
        _ => {}
    }
}

fn finish_type_frame(frame: TyFrame, vals: &mut Vec<(ZirType, usize)>) -> (ZirType, usize) {
    match frame {
        TyFrame::Unary(kind) => {
            let (elem, sz) = vals.pop().unwrap_or((ZirType::Unknown, 1));
            let total = sz.saturating_add(1);
            if total > MAX_ZIR_TYPE_NODES {
                return (ZirType::Unknown, 1);
            }
            let ty = match kind {
                UnaryCollTy::Array => ZirType::Array(Box::new(elem)),
                UnaryCollTy::Set => ZirType::Set(Box::new(elem)),
                UnaryCollTy::Range => ZirType::Range(Box::new(elem)),
            };
            (ty, total)
        }
        TyFrame::Map => {
            let (val, vsz) = vals.pop().unwrap_or((ZirType::Unknown, 1));
            let (key, ksz) = vals.pop().unwrap_or((ZirType::Unknown, 1));
            let total = ksz.saturating_add(vsz).saturating_add(1);
            if total > MAX_ZIR_TYPE_NODES {
                return (ZirType::Unknown, 1);
            }
            (ZirType::Map(Box::new(key), Box::new(val)), total)
        }
        TyFrame::Tuple(n) => {
            let start = vals.len().saturating_sub(n);
            let total = vals[start..]
                .iter()
                .fold(1usize, |acc, (_, s)| acc.saturating_add(*s));
            if total > MAX_ZIR_TYPE_NODES {
                vals.truncate(start);
                return (ZirType::Unknown, 1);
            }
            let elems: Vec<ZirType> = vals.drain(start..).map(|(t, _)| t).collect();
            (
                if elems.is_empty() {
                    ZirType::Unit
                } else {
                    ZirType::Tuple(elems)
                },
                total,
            )
        }
        TyFrame::Record(names) => {
            let start = vals.len().saturating_sub(names.len());
            let total = vals[start..]
                .iter()
                .fold(1usize, |acc, (_, s)| acc.saturating_add(*s));
            if total > MAX_ZIR_TYPE_NODES {
                vals.truncate(start);
                return (ZirType::Unknown, 1);
            }
            let ftys = vals.drain(start..).map(|(t, _)| t);
            (
                ZirType::Record(names.into_iter().zip(ftys).collect()),
                total,
            )
        }
        TyFrame::Union(n) => {
            let start = vals.len().saturating_sub(n);
            let total = vals[start..]
                .iter()
                .fold(1usize, |acc, (_, s)| acc.saturating_add(*s));
            if total > MAX_ZIR_TYPE_NODES {
                vals.truncate(start);
                return (ZirType::Unknown, 1);
            }
            let mut dedup = dedup_zir_union(vals.drain(start..).map(|(t, _)| t).collect());
            let ty = match dedup.len() {
                0 => ZirType::Unit,
                1 => dedup.pop().unwrap_or(ZirType::Unit),
                _ => ZirType::Union(dedup),
            };
            (ty, total)
        }
        TyFrame::Fn { params } => {
            let (ret, rsz) = vals.pop().unwrap_or((ZirType::Unknown, 1));
            let start = vals.len().saturating_sub(params);
            let total = vals[start..]
                .iter()
                .fold(rsz.saturating_add(1), |acc, (_, s)| acc.saturating_add(*s));
            if total > MAX_ZIR_TYPE_NODES {
                vals.truncate(start);
                return (ZirType::Unknown, 1);
            }
            let ps: Vec<ZirType> = vals.drain(start..).map(|(t, _)| t).collect();
            (
                ZirType::Function {
                    params: ps,
                    results: vec![ret],
                },
                total,
            )
        }
    }
}

enum DomStep {
    Enter(TypeId),
    Alias(TypeId),
    JoinUnion(TypeId, usize),
    MeetInter(TypeId, usize),
}

fn extract_domain_summary_cached(
    arena: &TypeArena,
    root: TypeId,
    cache: &mut FastHashMap<TypeId, IntExtract>,
) -> Option<DomainSummary> {
    match extract_int_domain_cached(arena, root, cache) {
        IntExtract::Empty => Some(DomainSummary::bottom()),
        IntExtract::Domain(dom) => int_domain_to_summary(&dom),
        IntExtract::NonInt | IntExtract::Unknown => None,
    }
}

fn extract_int_domain_cached(
    arena: &TypeArena,
    root: TypeId,
    cache: &mut FastHashMap<TypeId, IntExtract>,
) -> IntExtract {
    if let Some(cached) = cache.get(&root) {
        return cached.clone();
    }
    let mut work = vec![DomStep::Enter(root)];
    let mut vals: Vec<IntExtract> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            DomStep::Enter(id) => {
                if let Some(cached) = cache.get(&id) {
                    vals.push(cached.clone());
                } else {
                    enter_dom_node(arena, id, &mut work, &mut vals, cache);
                }
            }
            DomStep::Alias(id) => {
                let val = vals.last().cloned().unwrap_or(IntExtract::NonInt);
                cache.insert(id, val);
            }
            DomStep::JoinUnion(id, count) => {
                let start = vals.len().saturating_sub(count);
                let res = join_union_domains(vals.drain(start..));
                cache.insert(id, res.clone());
                vals.push(res);
            }
            DomStep::MeetInter(id, count) => {
                let start = vals.len().saturating_sub(count);
                let res = meet_inter_domains(vals.drain(start..));
                cache.insert(id, res.clone());
                vals.push(res);
            }
        }
    }
    vals.pop().unwrap_or(IntExtract::NonInt)
}

fn enter_dom_node(
    arena: &TypeArena,
    id: TypeId,
    work: &mut Vec<DomStep>,
    vals: &mut Vec<IntExtract>,
    cache: &mut FastHashMap<TypeId, IntExtract>,
) {
    let direct = match arena.get(id) {
        None | Some(TypeNode::Any | TypeNode::Neg(_)) => Some(IntExtract::Unknown),
        Some(TypeNode::Never) => Some(IntExtract::Empty),
        Some(TypeNode::Int(dom)) => Some(IntExtract::Domain(dom.clone())),
        Some(TypeNode::Diff(lhs, _)) => {
            work.push(DomStep::Alias(id));
            work.push(DomStep::Enter(*lhs));
            None
        }
        Some(TypeNode::Union(arms)) => {
            work.push(DomStep::JoinUnion(id, arms.len()));
            work.extend(arms.iter().rev().copied().map(DomStep::Enter));
            None
        }
        Some(TypeNode::Inter(arms)) => {
            work.push(DomStep::MeetInter(id, arms.len()));
            work.extend(arms.iter().rev().copied().map(DomStep::Enter));
            None
        }
        Some(_) => Some(IntExtract::NonInt),
    };
    if let Some(val) = direct {
        cache.insert(id, val.clone());
        vals.push(val);
    }
}

fn join_union_domains(iter: impl Iterator<Item = IntExtract>) -> IntExtract {
    let mut acc: Option<IntDomain> = None;
    let mut saw_empty = false;
    let mut saw_unknown = false;
    for item in iter {
        match item {
            IntExtract::Unknown => saw_unknown = true,
            IntExtract::Empty => saw_empty = true,
            IntExtract::Domain(dom) if !saw_unknown => {
                acc = Some(match acc {
                    None => dom,
                    Some(prev) => prev.join(&dom),
                });
            }
            IntExtract::Domain(_) | IntExtract::NonInt => {}
        }
    }
    if saw_unknown {
        IntExtract::Unknown
    } else if let Some(dom) = acc {
        IntExtract::Domain(dom)
    } else if saw_empty {
        IntExtract::Empty
    } else {
        IntExtract::NonInt
    }
}

fn meet_inter_domains(iter: impl Iterator<Item = IntExtract>) -> IntExtract {
    let mut acc: Option<IntDomain> = None;
    let mut saw_empty = false;
    for item in iter {
        match item {
            IntExtract::Empty => saw_empty = true,
            IntExtract::NonInt | IntExtract::Unknown => {}
            IntExtract::Domain(dom) if !saw_empty => {
                acc = Some(match acc {
                    None => dom,
                    Some(prev) => match prev.meet(&dom, zed_num::DEFAULT_CRT_MAX_BITS) {
                        Ok(Some(m)) => m,
                        Ok(None) => {
                            saw_empty = true;
                            prev
                        }
                        Err(_) => prev,
                    },
                });
            }
            IntExtract::Domain(_) => {}
        }
    }
    if saw_empty {
        IntExtract::Empty
    } else {
        acc.map_or(IntExtract::NonInt, IntExtract::Domain)
    }
}

#[cfg(test)]
mod ty_cache_tests;

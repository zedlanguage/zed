//! Iterative DNF normalization engine with per-pass shared-DAG memoization
//! (`O(V + E)` on linear shared-DAG type expressions, zero native recursion).

use zed_hash::FastHashMap;

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::dnf::{Dnf, FloatSet, IntSet};
use crate::dnf_atom::{AtomSet, PayloadExpr};
use crate::dnf_compound::CompoundDnf;
use crate::error::TypeRefusal;
use crate::float_domain::FloatKind;

enum DnfOp {
    Eval(TypeId),
    SaveMemo(TypeId),
    Neg,
    Union(usize),
    Inter(usize),
    Diff,
}

#[inline]
fn is_bool_or_mu(node: &TypeNode) -> bool {
    matches!(
        node,
        TypeNode::Union(_)
            | TypeNode::Inter(_)
            | TypeNode::Neg(_)
            | TypeNode::Diff(_, _)
            | TypeNode::Mu { .. }
    )
}

fn try_normalize_shallow(arena: &TypeArena, ty: TypeId) -> Option<Result<Dnf, TypeRefusal>> {
    let Some(node) = arena.get(ty) else {
        return Some(Ok(Dnf::empty()));
    };
    if !is_bool_or_mu(node) {
        return Some(leaf_node_to_dnf(arena, ty, node));
    }
    if let TypeNode::Union(items) = node
        && items.len() == 2
        && let (Some(n0), Some(n1)) = (arena.get(items[0]), arena.get(items[1]))
        && !is_bool_or_mu(n0)
        && !is_bool_or_mu(n1)
    {
        return Some((|| {
            let d0 = leaf_node_to_dnf(arena, items[0], n0)?;
            let d1 = leaf_node_to_dnf(arena, items[1], n1)?;
            Ok(d0.union(d1))
        })());
    }
    None
}

/// Iteratively normalizes `ty` into a carrier-partitioned [`Dnf`] (zero native recursion).
pub fn normalize_dnf(arena: &TypeArena, ty: TypeId) -> Result<Dnf, TypeRefusal> {
    arena.check_capacity()?;
    if let Some(res) = try_normalize_shallow(arena, ty) {
        return res;
    }
    eval_dnf_ops(arena, vec![DnfOp::Eval(ty)])
}

/// Iteratively normalizes `sub \ sup` (`sub & !sup`) directly into a [`Dnf`].
pub fn normalize_diff_dnf(arena: &TypeArena, sub: TypeId, sup: TypeId) -> Result<Dnf, TypeRefusal> {
    arena.check_capacity()?;
    if let (Some(lhs_res), Some(rhs_res)) = (
        try_normalize_shallow(arena, sub),
        try_normalize_shallow(arena, sup),
    ) {
        let lhs = lhs_res?;
        let rhs_neg = rhs_res?.complement()?;
        return lhs.inter(rhs_neg);
    }
    eval_dnf_ops(arena, vec![DnfOp::Diff, DnfOp::Eval(sup), DnfOp::Eval(sub)])
}

/// Iteratively normalizes `(⋂ pos) \ (⋃ neg)` directly into a [`Dnf`].
pub fn normalize_conj_diff_dnf(
    arena: &TypeArena,
    pos: &[TypeId],
    neg: &[TypeId],
) -> Result<Dnf, TypeRefusal> {
    let mut ops = Vec::with_capacity(pos.len() + neg.len() + 3);
    if !neg.is_empty() {
        ops.push(DnfOp::Diff);
        ops.push(DnfOp::Union(neg.len()));
        for &n in neg.iter().rev() {
            ops.push(DnfOp::Eval(n));
        }
    }
    if pos.is_empty() {
        ops.push(DnfOp::Eval(arena.any));
    } else if pos.len() == 1 {
        ops.push(DnfOp::Eval(pos[0]));
    } else {
        ops.push(DnfOp::Inter(pos.len()));
        for &p in pos.iter().rev() {
            ops.push(DnfOp::Eval(p));
        }
    }
    eval_dnf_ops(arena, ops)
}

/// Iteratively normalizes a [`PayloadExpr`] into a [`Dnf`].
pub(crate) fn normalize_payload_dnf(
    arena: &TypeArena,
    expr: &PayloadExpr,
) -> Result<Dnf, TypeRefusal> {
    enum PStep<'a> {
        Enter(&'a PayloadExpr),
        Neg,
        Or(usize),
        And(usize),
    }
    let mut work = vec![PStep::Enter(expr)];
    let mut vals: Vec<Dnf> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            PStep::Enter(PayloadExpr::Empty) => vals.push(Dnf::empty()),
            PStep::Enter(PayloadExpr::Any) => vals.push(Dnf::full()),
            PStep::Enter(PayloadExpr::Pos(ty)) => vals.push(normalize_dnf(arena, *ty)?),
            PStep::Enter(PayloadExpr::Not(inner)) => {
                work.push(PStep::Neg);
                work.push(PStep::Enter(inner));
            }
            PStep::Enter(PayloadExpr::Or(items)) => {
                work.push(PStep::Or(items.len()));
                for item in items.iter().rev() {
                    work.push(PStep::Enter(item));
                }
            }
            PStep::Enter(PayloadExpr::And(items)) => {
                work.push(PStep::And(items.len()));
                for item in items.iter().rev() {
                    work.push(PStep::Enter(item));
                }
            }
            PStep::Neg => {
                if let Some(v) = vals.pop() {
                    vals.push(v.complement()?);
                }
            }
            PStep::Or(n) => {
                let start = vals.len().saturating_sub(n);
                let acc = Dnf::union_many(vals.drain(start..));
                vals.push(acc);
            }
            PStep::And(n) => {
                let start = vals.len().saturating_sub(n);
                let acc = Dnf::inter_many(vals.drain(start..))?;
                vals.push(acc);
            }
        }
    }
    Ok(vals.pop().unwrap_or_else(Dnf::empty))
}

fn eval_dnf_ops(arena: &TypeArena, mut ops: Vec<DnfOp>) -> Result<Dnf, TypeRefusal> {
    arena.check_capacity()?;
    let mut remaining = count_shared_bool_nodes(arena, &ops);
    let mut memo: FastHashMap<TypeId, Dnf> = FastHashMap::default();
    let mut vals: Vec<Dnf> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            DnfOp::Eval(id) => {
                if !remaining.is_empty()
                    && let Some(rem) = remaining.get_mut(&id)
                {
                    if *rem <= 1
                        && let Some(cached) = memo.remove(&id)
                    {
                        remaining.remove(&id);
                        vals.push(cached);
                        continue;
                    }
                    if *rem > 1
                        && let Some(cached) = memo.get(&id)
                    {
                        *rem -= 1;
                        vals.push(cached.clone());
                        continue;
                    }
                    ops.push(DnfOp::SaveMemo(id));
                }
                eval_type_leaf(arena, id, &mut ops, &mut vals)?;
            }
            DnfOp::SaveMemo(id) => {
                if let Some(rem) = remaining.get_mut(&id)
                    && let Some(v) = vals.last()
                {
                    *rem = rem.saturating_sub(1);
                    memo.insert(id, v.clone());
                }
            }
            DnfOp::Neg => {
                if let Some(v) = vals.pop() {
                    vals.push(v.complement()?);
                }
            }
            DnfOp::Union(n) => {
                let start = vals.len().saturating_sub(n);
                let acc = Dnf::union_many(vals.drain(start..));
                vals.push(acc);
            }
            DnfOp::Inter(n) => {
                let start = vals.len().saturating_sub(n);
                let acc = Dnf::inter_many(vals.drain(start..))?;
                vals.push(acc);
            }
            DnfOp::Diff => {
                let rhs = vals.pop().unwrap_or_else(Dnf::empty);
                let lhs = vals.pop().unwrap_or_else(Dnf::empty);
                let rhs_neg = rhs.complement()?;
                vals.push(lhs.inter(rhs_neg)?);
            }
        }
    }
    Ok(vals.pop().unwrap_or_else(Dnf::empty))
}

fn count_shared_bool_nodes(arena: &TypeArena, ops: &[DnfOp]) -> FastHashMap<TypeId, usize> {
    let mut walk: Vec<TypeId> = Vec::new();
    for op in ops {
        if let DnfOp::Eval(id) = op
            && arena.get(*id).is_some_and(is_bool_or_mu)
        {
            walk.push(*id);
        }
    }
    if walk.is_empty() {
        return FastHashMap::default();
    }
    let mut counts: FastHashMap<TypeId, usize> = FastHashMap::default();
    while let Some(id) = walk.pop() {
        let Some(node) = arena.get(id) else {
            continue;
        };
        match node {
            TypeNode::Union(items) | TypeNode::Inter(items) => {
                let c = counts.entry(id).or_insert(0);
                *c += 1;
                if *c == 1 {
                    walk.extend(items.iter().copied());
                }
            }
            TypeNode::Neg(inner) => {
                let c = counts.entry(id).or_insert(0);
                *c += 1;
                if *c == 1 {
                    walk.push(*inner);
                }
            }
            TypeNode::Diff(lhs, rhs) => {
                let c = counts.entry(id).or_insert(0);
                *c += 1;
                if *c == 1 {
                    walk.push(*lhs);
                    walk.push(*rhs);
                }
            }
            TypeNode::Mu { .. } => {
                if let Some(unfolded) = arena.unfolded_mu(id) {
                    let c = counts.entry(id).or_insert(0);
                    *c += 1;
                    if *c == 1 {
                        walk.push(unfolded);
                    }
                }
            }
            _ => {}
        }
    }
    counts.retain(|_, c| *c > 1);
    counts
}

fn open_mu_refusal() -> TypeRefusal {
    TypeRefusal::recursive_budget_exceeded(
        "open or non-contractive recursive type has no set-theoretic meaning (design/04-01 §2.3)",
    )
}

fn eval_type_leaf(
    arena: &TypeArena,
    id: TypeId,
    ops: &mut Vec<DnfOp>,
    vals: &mut Vec<Dnf>,
) -> Result<(), TypeRefusal> {
    let Some(node) = arena.get(id) else {
        vals.push(Dnf::empty());
        return Ok(());
    };
    match node {
        TypeNode::Union(items) => {
            ops.push(DnfOp::Union(items.len()));
            for &child in items.iter().rev() {
                ops.push(DnfOp::Eval(child));
            }
        }
        TypeNode::Inter(items) => {
            ops.push(DnfOp::Inter(items.len()));
            for &child in items.iter().rev() {
                ops.push(DnfOp::Eval(child));
            }
        }
        TypeNode::Neg(inner) => {
            ops.push(DnfOp::Neg);
            ops.push(DnfOp::Eval(*inner));
        }
        TypeNode::Diff(lhs, rhs) => {
            ops.push(DnfOp::Diff);
            ops.push(DnfOp::Eval(*rhs));
            ops.push(DnfOp::Eval(*lhs));
        }
        TypeNode::Mu { .. } => {
            let Some(unfolded) = arena.unfolded_mu(id) else {
                return Err(open_mu_refusal());
            };
            ops.push(DnfOp::Eval(unfolded));
        }
        _ => vals.push(leaf_node_to_dnf(arena, id, node)?),
    }
    Ok(())
}

fn leaf_node_to_dnf(arena: &TypeArena, id: TypeId, node: &TypeNode) -> Result<Dnf, TypeRefusal> {
    let mut dnf = Dnf::empty();
    match node {
        TypeNode::Never => {}
        TypeNode::Any => return Ok(Dnf::full()),
        TypeNode::Unit => dnf.unit = true,
        TypeNode::Bool => dnf.bool_bits = 0b11,
        TypeNode::BoolLit(false) => dnf.bool_bits = 0b01,
        TypeNode::BoolLit(true) => dnf.bool_bits = 0b10,
        TypeNode::Int(dom) => dnf.int = IntSet::from_domain(dom),
        TypeNode::Rat => dnf.rat = true,
        TypeNode::Float(fd) => {
            let fs = FloatSet {
                ranges: fd.key_range().into_iter().collect(),
                may_nan: fd.may_nan(),
            };
            match fd.kind() {
                FloatKind::F16 => dnf.f16 = fs,
                FloatKind::Bf16 => dnf.bf16 = fs,
                FloatKind::F32 => dnf.f32 = fs,
                FloatKind::F64 => dnf.f64 = fs,
            }
        }
        TypeNode::Utf8String => dnf.str_ty = true,
        TypeNode::Bytes => dnf.bytes_ty = true,
        TypeNode::AnyAtom => dnf.atoms = AtomSet::all(),
        TypeNode::Atom(sym) => dnf.atoms = AtomSet::bare_tag(*sym),
        TypeNode::AtomPayload { tag, payload } => {
            dnf.atoms = AtomSet::payload_tag(arena, *tag, *payload);
        }
        TypeNode::Tuple(_) => dnf.tuples = CompoundDnf::single(id),
        TypeNode::Record(rec) if rec.is_any_struct() => {
            dnf.structs = CompoundDnf::UniverseMinus(Vec::new());
        }
        TypeNode::Record(_) => dnf.structs = CompoundDnf::single(id),
        TypeNode::Fn { params, .. } => {
            dnf.fns = CompoundDnf::single(id);
            if params.len() == 1 {
                dnf.maps = CompoundDnf::single(id);
                dnf.arrays = CompoundDnf::single(id);
                dnf.sets = CompoundDnf::single(id);
            }
        }
        TypeNode::Array { .. } => dnf.arrays = CompoundDnf::single(id),
        TypeNode::Set(_) => dnf.sets = CompoundDnf::single(id),
        TypeNode::Morphism { .. } => {
            dnf.maps = CompoundDnf::single(id);
            dnf.sets = CompoundDnf::single(id);
        }
        TypeNode::BiMap { .. } => {
            dnf.maps = CompoundDnf::single(id);
        }
        TypeNode::Range { .. } => dnf.ranges = CompoundDnf::single(id),
        TypeNode::MuVar(_) => return Err(open_mu_refusal()),
        TypeNode::Union(_)
        | TypeNode::Inter(_)
        | TypeNode::Neg(_)
        | TypeNode::Diff(_, _)
        | TypeNode::Mu { .. } => {}
    }
    Ok(dnf)
}

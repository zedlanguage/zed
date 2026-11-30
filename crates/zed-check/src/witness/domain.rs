//! `TypeId -> KeyDomain` lowering with exactness tracking and exact
//! counterexample inhabitation checking against original semantic [`TypeId`]s
//! (`R3-02a`).

use zed_domains::{IntDomain, KeyDomain, WitnessVal};
use zed_types::{TypeArena, TypeId, TypeNode};

use crate::witness::WitnessContext;

/// Lowers a semantic [`TypeId`] iteratively into its sound [`KeyDomain`]
/// representation for the 9-entry injectivity witness catalog.
#[must_use]
pub fn type_to_key_domain(arena: &TypeArena, ty: TypeId) -> KeyDomain {
    lower_type_to_key_domain(arena, ty).0
}

/// Lowers `ty` into `(domain, is_exact)`, where `is_exact == false` whenever
/// set union/difference/intersection was soundly over-approximated.
pub(crate) fn lower_type_to_key_domain(arena: &TypeArena, ty: TypeId) -> (KeyDomain, bool) {
    enum Step {
        Lower(TypeId),
        BuildTuple(usize),
    }
    let mut stack = vec![Step::Lower(ty)];
    let mut out: Vec<(KeyDomain, bool)> = Vec::new();

    while let Some(step) = stack.pop() {
        match step {
            Step::Lower(tid) => match arena.get(tid) {
                Some(TypeNode::Never) => out.push((KeyDomain::Finite(0), true)),
                Some(TypeNode::Unit | TypeNode::BoolLit(_) | TypeNode::Atom(_)) => {
                    out.push((KeyDomain::Finite(1), true));
                }
                Some(TypeNode::Bool) => out.push((KeyDomain::Finite(2), true)),
                Some(TypeNode::Int(dom)) => out.push((KeyDomain::Int(dom.clone()), true)),
                Some(TypeNode::Rat) => out.push((KeyDomain::Rat { singleton: None }, true)),
                Some(TypeNode::Tuple(elems)) => {
                    stack.push(Step::BuildTuple(elems.len()));
                    for &e in elems.iter().rev() {
                        stack.push(Step::Lower(e));
                    }
                }
                Some(TypeNode::Union(members)) => out.push(lower_union_domain(arena, members)),
                Some(TypeNode::Diff(lhs, _)) => {
                    let (dom, _) = lower_type_to_key_domain(arena, *lhs);
                    out.push((dom, false));
                }
                Some(TypeNode::Inter(parts)) => {
                    let dom = parts
                        .iter()
                        .find_map(|&p| match arena.get(p) {
                            Some(TypeNode::Int(d)) => Some(KeyDomain::Int(d.clone())),
                            _ => None,
                        })
                        .unwrap_or(KeyDomain::Unbounded);
                    out.push((dom, false));
                }
                _ => out.push((KeyDomain::Unbounded, true)),
            },
            Step::BuildTuple(n) => {
                let start = out.len().saturating_sub(n);
                let drained = out.split_off(start);
                let mut exact = true;
                let mut elems = Vec::with_capacity(drained.len());
                for (d, ex) in drained {
                    exact &= ex;
                    elems.push(d);
                }
                out.push((KeyDomain::Tuple(elems), exact));
            }
        }
    }
    out.pop().unwrap_or((KeyDomain::Unbounded, false))
}

fn lower_union_domain(arena: &TypeArena, members: &[TypeId]) -> (KeyDomain, bool) {
    let mut int_acc: Option<IntDomain> = None;
    let mut all_int = !members.is_empty();
    let mut finite_sum: Option<usize> = Some(0);
    for &m in members {
        match arena.get(m) {
            Some(TypeNode::Int(d)) => {
                int_acc = Some(match int_acc {
                    None => d.clone(),
                    Some(prev) => prev.join(d),
                });
                finite_sum = None;
            }
            Some(TypeNode::Unit | TypeNode::BoolLit(_) | TypeNode::Atom(_)) => {
                all_int = false;
                finite_sum = finite_sum.and_then(|s| s.checked_add(1));
            }
            Some(TypeNode::Bool) => {
                all_int = false;
                finite_sum = finite_sum.and_then(|s| s.checked_add(2));
            }
            _ => {
                all_int = false;
                finite_sum = None;
            }
        }
    }
    if all_int && let Some(dom) = int_acc {
        return (KeyDomain::Int(dom), members.len() <= 1);
    }
    if let Some(n) = finite_sum {
        return (KeyDomain::Finite(n), true);
    }
    (KeyDomain::Unbounded, false)
}

/// Builds `(domains, all_exact)` for all active coordinates in `ctx`.
pub(crate) fn build_coord_domains(ctx: &WitnessContext<'_>) -> (Vec<KeyDomain>, bool) {
    let mut out = Vec::new();
    let mut all_exact = true;
    for &(_, _, ty) in &ctx.key_params {
        if ctx.key_params.len() == 1
            && let Some(elems) = uniform_tuple_columns(ctx.arena, ty)
        {
            for col in elems {
                let (d, ex) = if col.len() == 1 {
                    lower_type_to_key_domain(ctx.arena, col[0])
                } else {
                    (lower_union_domain(ctx.arena, &col).0, false)
                };
                all_exact &= ex;
                out.push(d);
            }
        } else {
            let (d, ex) = lower_type_to_key_domain(ctx.arena, ty);
            all_exact &= ex;
            out.push(d);
        }
    }
    (out, all_exact)
}

fn uniform_tuple_columns(arena: &TypeArena, ty: TypeId) -> Option<Vec<Vec<TypeId>>> {
    match arena.get(ty)? {
        TypeNode::Tuple(elems) => Some(elems.iter().map(|&e| vec![e]).collect()),
        TypeNode::Union(members) if !members.is_empty() => {
            let first = match arena.get(members[0])? {
                TypeNode::Tuple(elems) => elems.len(),
                _ => return None,
            };
            let mut cols = vec![Vec::with_capacity(members.len()); first];
            for &m in members {
                let TypeNode::Tuple(elems) = arena.get(m)? else {
                    return None;
                };
                if elems.len() != first {
                    return None;
                }
                for (i, &e) in elems.iter().enumerate() {
                    cols[i].push(e);
                }
            }
            Some(cols)
        }
        _ => None,
    }
}

/// Returns `true` iff concrete witness key `key` is verified to inhabit the
/// exact original semantic types of `ctx.key_params`.
pub(crate) fn collision_key_inhabits_params(ctx: &WitnessContext<'_>, key: &WitnessVal) -> bool {
    if ctx.key_params.len() == 1 {
        let ty = ctx.key_params[0].2;
        return witness_val_inhabits_type(ctx.arena, key, ty);
    }
    let WitnessVal::Tuple(vals) = key else {
        return false;
    };
    vals.len() == ctx.key_params.len()
        && vals
            .iter()
            .zip(ctx.key_params.iter())
            .all(|(v, &(_, _, ty))| witness_val_inhabits_type(ctx.arena, v, ty))
}

fn witness_val_inhabits_type(arena: &TypeArena, root_val: &WitnessVal, root_ty: TypeId) -> bool {
    enum Step<'a> {
        Check(&'a WitnessVal, TypeId),
        All(usize),
        Any(usize),
        Diff,
    }
    let mut stack = vec![Step::Check(root_val, root_ty)];
    let mut res: Vec<bool> = Vec::new();

    while let Some(step) = stack.pop() {
        match step {
            Step::Check(val, ty) => match arena.get(ty) {
                Some(TypeNode::Never) | None => res.push(false),
                Some(TypeNode::Unit | TypeNode::BoolLit(_) | TypeNode::Atom(_)) => {
                    res.push(matches!(val, WitnessVal::OpaqueIdx(0)));
                }
                Some(TypeNode::Bool) => res.push(matches!(val, WitnessVal::OpaqueIdx(0 | 1))),
                Some(TypeNode::Int(dom)) => {
                    res.push(matches!(val, WitnessVal::Int(n) if dom.contains(n)));
                }
                Some(TypeNode::Rat) => res.push(matches!(val, WitnessVal::Rat(_))),
                Some(TypeNode::Tuple(elems)) => match val {
                    WitnessVal::Tuple(vs) if vs.len() == elems.len() => {
                        stack.push(Step::All(elems.len()));
                        for (v, &et) in vs.iter().zip(elems.iter()).rev() {
                            stack.push(Step::Check(v, et));
                        }
                    }
                    _ => res.push(false),
                },
                Some(TypeNode::Union(members)) => {
                    stack.push(Step::Any(members.len()));
                    for &m in members.iter().rev() {
                        stack.push(Step::Check(val, m));
                    }
                }
                Some(TypeNode::Inter(parts)) => {
                    stack.push(Step::All(parts.len()));
                    for &p in parts.iter().rev() {
                        stack.push(Step::Check(val, p));
                    }
                }
                Some(TypeNode::Diff(lhs, rhs)) => {
                    if matches!(val, WitnessVal::OpaqueIdx(_) | WitnessVal::OpaqueVal) {
                        res.push(false);
                    } else {
                        stack.push(Step::Diff);
                        stack.push(Step::Check(val, *rhs));
                        stack.push(Step::Check(val, *lhs));
                    }
                }
                Some(_) => res.push(matches!(val, WitnessVal::OpaqueIdx(_))),
            },
            Step::All(n) => {
                let start = res.len().saturating_sub(n);
                let ok = res.drain(start..).all(|b| b);
                res.push(ok);
            }
            Step::Any(n) => {
                let start = res.len().saturating_sub(n);
                let ok = res.drain(start..).any(|b| b);
                res.push(ok);
            }
            Step::Diff => {
                let in_rhs = res.pop().unwrap_or(true);
                let in_lhs = res.pop().unwrap_or(false);
                res.push(in_lhs && !in_rhs);
            }
        }
    }
    res.pop().unwrap_or(false)
}

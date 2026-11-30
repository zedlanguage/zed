//! Overload specificity ordering, prelude-only domain transfer refinement, and
//! indirect function / arrow-intersection call resolution for [`crate::calls`].

use zed_diag::DiagDoc;
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_types::{
    TypeArena, TypeId, TypeNode, extract_atoms, format_type, is_disjoint, is_subtype, without_atoms,
};

use crate::calls::ResolvedCallArg;
use crate::diag::{
    E_ARITY_MISMATCH, E_NOT_CALLABLE, E_TYPE_MISMATCH, MismatchDiag, ambiguous_call_diag,
    no_matching_overload_diag, type_mismatch_diag,
};
use crate::env::{FnSig, TypeEnv};
use crate::ops::extract_int_domain;

fn pick_most_specific_param_lists(arena: &TypeArena, lists: &[Vec<TypeId>]) -> Option<usize> {
    let mut best_idx: Option<usize> = None;
    for (i, cand) in lists.iter().enumerate() {
        let strictly_beats_all = lists.iter().enumerate().all(|(j, other)| {
            if i == j {
                return true;
            }
            is_strictly_more_specific_tys(arena, cand, other)
        });
        if strictly_beats_all {
            if best_idx.is_some() {
                return None;
            }
            best_idx = Some(i);
        }
    }
    best_idx
}

fn is_strictly_more_specific_tys(arena: &TypeArena, a: &[TypeId], b: &[TypeId]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut any_strict = false;
    for (&ta, &tb) in a.iter().zip(b.iter()) {
        if !is_subtype(arena, ta, tb).unwrap_or(false) {
            return false;
        }
        if !is_subtype(arena, tb, ta).unwrap_or(false) {
            any_strict = true;
        }
    }
    any_strict
}

/// Refines return intervals for standard prelude numeric helpers (`abs`, `min`,
/// `max`). Strictly gated on `sig.is_prelude` so user-defined functions with
/// the same names are never rewritten.
pub(crate) fn refine_prelude_return(
    env: &mut TypeEnv,
    interner: &Interner,
    sig: &FnSig,
    args: &[ResolvedCallArg],
) -> TypeId {
    if !sig.is_prelude {
        return sig.ret_ty;
    }
    let Some(name) = interner.resolve(sig.name) else {
        return sig.ret_ty;
    };
    match (name, args) {
        ("abs", [a]) => {
            if let Some(d) = extract_int_domain(&env.arena, a.ty) {
                return env.arena.int_interval(d.interval().abs());
            }
            sig.ret_ty
        }
        ("min", [a, b]) => {
            if let (Some(da), Some(db)) = (
                extract_int_domain(&env.arena, a.ty),
                extract_int_domain(&env.arena, b.ty),
            ) {
                return env.arena.int_interval(da.interval().min(db.interval()));
            }
            sig.ret_ty
        }
        ("max", [a, b]) => {
            if let (Some(da), Some(db)) = (
                extract_int_domain(&env.arena, a.ty),
                extract_int_domain(&env.arena, b.ty),
            ) {
                return env.arena.int_interval(da.interval().max(db.interval()));
            }
            sig.ret_ty
        }
        _ => sig.ret_ty,
    }
}

/// Resolves an indirect call through a single arrow `A -> B` or an intersection
/// of overloaded arrows `(A1 -> B1) & (A2 -> B2)`.
pub(crate) fn resolve_indirect_call(
    env: &mut TypeEnv,
    interner: &Interner,
    callee_ty: TypeId,
    callee_name: SymId,
    args: &[ResolvedCallArg],
    span: Span,
) -> TypeId {
    let callee_atoms = extract_atoms(&mut env.arena, callee_ty);
    let pure_callee = without_atoms(&mut env.arena, callee_ty);
    let arms = collect_arrow_arms(&env.arena, pure_callee);
    if arms.is_empty() {
        let ty_s = format_type(&env.arena, interner, pure_callee);
        env.push_diag(DiagDoc::error(
            E_NOT_CALLABLE,
            span,
            format!("value of type `{ty_s}` is not callable"),
        ));
        return env.arena.never;
    }
    if arms.len() == 1 {
        let (params, ret) = &arms[0];
        return check_single_arrow_call(env, interner, callee_atoms, params, *ret, args, span);
    }
    resolve_inter_arrow_call(env, interner, callee_atoms, callee_name, &arms, args, span)
}

fn collect_arrow_arms(arena: &TypeArena, ty: TypeId) -> Vec<(Vec<TypeId>, TypeId)> {
    match arena.get(ty) {
        Some(TypeNode::Fn { params, ret }) => vec![(params.to_vec(), *ret)],
        Some(TypeNode::Inter(items)) => items
            .iter()
            .filter_map(|&id| match arena.get(id) {
                Some(TypeNode::Fn { params, ret }) => Some((params.to_vec(), *ret)),
                _ => None,
            })
            .collect(),
        _ => Vec::new(),
    }
}

fn check_single_arrow_call(
    env: &mut TypeEnv,
    interner: &Interner,
    callee_atoms: TypeId,
    params: &[TypeId],
    ret: TypeId,
    args: &[ResolvedCallArg],
    span: Span,
) -> TypeId {
    if args.len() != params.len() {
        env.push_diag(DiagDoc::error(
            E_ARITY_MISMATCH,
            span,
            format!(
                "function expects {} argument(s), found {}",
                params.len(),
                args.len()
            ),
        ));
        return ret;
    }
    let mut bubbled = vec![callee_atoms];
    for (arg, &exp_param) in args.iter().zip(params.iter()) {
        let a_atoms = extract_atoms(&mut env.arena, arg.ty);
        if a_atoms != env.arena.never {
            bubbled.push(a_atoms);
        }
        let pure_arg = without_atoms(&mut env.arena, arg.ty);
        if !is_subtype(&env.arena, pure_arg, exp_param).unwrap_or(false) {
            let d = type_mismatch_diag(
                &env.arena,
                interner,
                MismatchDiag {
                    code: E_TYPE_MISMATCH,
                    span: arg.span,
                    expected: exp_param,
                    found: pure_arg,
                    context: "function argument type mismatch",
                    expected_span: None,
                    repairs: Vec::new(),
                },
            );
            env.push_diag(d);
        }
    }
    let all_atoms = env.arena.union(bubbled);
    if all_atoms == env.arena.never {
        ret
    } else {
        env.arena.union([ret, all_atoms])
    }
}

fn resolve_inter_arrow_call(
    env: &mut TypeEnv,
    interner: &Interner,
    callee_atoms: TypeId,
    callee_name: SymId,
    arms: &[(Vec<TypeId>, TypeId)],
    args: &[ResolvedCallArg],
    span: Span,
) -> TypeId {
    let mut bubbled = vec![callee_atoms];
    let mut pure_args = Vec::with_capacity(args.len());
    for a in args {
        let atoms = extract_atoms(&mut env.arena, a.ty);
        if atoms != env.arena.never {
            bubbled.push(atoms);
        }
        pure_args.push(ResolvedCallArg {
            label: a.label,
            ty: without_atoms(&mut env.arena, a.ty),
            span: a.span,
        });
    }
    let all_atoms = env.arena.union(bubbled);
    let matched: Vec<usize> = arms
        .iter()
        .enumerate()
        .filter(|(_, (params, _))| {
            params.len() == pure_args.len()
                && pure_args
                    .iter()
                    .zip(params.iter())
                    .all(|(a, &p)| is_subtype(&env.arena, a.ty, p).unwrap_or(false))
        })
        .map(|(i, _)| i)
        .collect();

    let ret = match matched.len() {
        0 => {
            if let Some(union_ret) = try_union_domain_arrow_ret(env, arms, &pure_args) {
                union_ret
            } else {
                let name = interner.resolve(callee_name).unwrap_or("fn");
                let arg_s = format_arg_list(&env.arena, interner, &pure_args);
                let notes: Vec<(Span, String)> = arms
                    .iter()
                    .map(|(p, r)| (span, format_arrow(&env.arena, interner, p, *r)))
                    .collect();
                env.push_diag(no_matching_overload_diag(span, name, &arg_s, notes));
                return all_atoms;
            }
        }
        1 => arms[matched[0]].1,
        _ => {
            let lists: Vec<Vec<TypeId>> = matched.iter().map(|&i| arms[i].0.clone()).collect();
            if let Some(best) = pick_most_specific_param_lists(&env.arena, &lists) {
                arms[matched[best]].1
            } else {
                let name = interner.resolve(callee_name).unwrap_or("fn");
                let arg_s = format_arg_list(&env.arena, interner, &pure_args);
                let info: Vec<(Span, String)> = matched
                    .iter()
                    .map(|&i| {
                        (
                            span,
                            format_arrow(&env.arena, interner, &arms[i].0, arms[i].1),
                        )
                    })
                    .collect();
                env.push_diag(ambiguous_call_diag(span, name, &arg_s, info));
                return env.arena.never;
            }
        }
    };
    if all_atoms == env.arena.never {
        ret
    } else {
        env.arena.union([ret, all_atoms])
    }
}

fn try_union_domain_arrow_ret(
    env: &mut TypeEnv,
    arms: &[(Vec<TypeId>, TypeId)],
    pure_args: &[ResolvedCallArg],
) -> Option<TypeId> {
    if pure_args.is_empty() {
        return None;
    }
    let arg_tup = env.arena.tuple(pure_args.iter().map(|a| a.ty));
    let mut doms = Vec::new();
    let mut rets = Vec::new();
    for (params, ret) in arms {
        if params.len() != pure_args.len() {
            continue;
        }
        let dom_tup = env.arena.tuple(params.clone());
        if !is_disjoint(&env.arena, arg_tup, dom_tup).unwrap_or(true) {
            doms.push(dom_tup);
            rets.push(*ret);
        }
    }
    if doms.is_empty() {
        return None;
    }
    let covered = env.arena.union(doms);
    is_subtype(&env.arena, arg_tup, covered)
        .unwrap_or(false)
        .then(|| env.arena.union(rets))
}

pub(crate) fn format_arg_list(
    arena: &TypeArena,
    interner: &Interner,
    args: &[ResolvedCallArg],
) -> String {
    args.iter()
        .map(|a| format_type(arena, interner, a.ty))
        .collect::<Vec<_>>()
        .join(", ")
}

pub(crate) fn format_sig(arena: &TypeArena, interner: &Interner, sig: &FnSig) -> String {
    let name = interner.resolve(sig.name).unwrap_or("?");
    let params: Vec<TypeId> = sig.params.iter().map(|p| p.ty).collect();
    format!(
        "{name}{}",
        format_arrow(arena, interner, &params, sig.ret_ty)
    )
}

fn format_arrow(arena: &TypeArena, interner: &Interner, params: &[TypeId], ret: TypeId) -> String {
    let ps = params
        .iter()
        .map(|&t| format_type(arena, interner, t))
        .collect::<Vec<_>>()
        .join(", ");
    format!("({ps}) -> {}", format_type(arena, interner, ret))
}

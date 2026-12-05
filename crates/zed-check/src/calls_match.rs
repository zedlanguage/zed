//! Overload specificity ordering, prelude-only domain transfer refinement, and
//! indirect function / arrow-intersection call resolution for [`crate::calls`].

use zed_diag::DiagDoc;
use zed_domains::{Bound, Interval};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::ExprId;
use zed_types::{
    TypeArena, TypeId, TypeNode, extract_atoms, format_type, is_disjoint, is_empty, is_subtype,
    without_atoms,
};

use crate::atom_bubble::{AtomBubblePolicy, split_arg_atoms};
use crate::calls::ResolvedCallArg;
use crate::diag::{
    E_ARITY_MISMATCH, E_NOT_CALLABLE, E_TYPE_MISMATCH, MismatchDiag, ambiguous_call_diag,
    no_matching_overload_diag, type_mismatch_diag,
};
use crate::diag_constraints::push_constrained_diag;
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
/// `max`, `bitOr`, `bitAnd`). Strictly gated on `sig.is_prelude` so
/// user-defined functions with the same names are never rewritten.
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
        ("abs", [a]) => extract_int_domain(&env.arena, a.ty)
            .map_or(sig.ret_ty, |d| env.arena.int_interval(d.interval().abs())),
        ("min" | "max" | "bitOr" | "bitAnd", [a, b]) => {
            let (Some(da), Some(db)) = (
                extract_int_domain(&env.arena, a.ty),
                extract_int_domain(&env.arena, b.ty),
            ) else {
                return sig.ret_ty;
            };
            let iv = match name {
                "min" => da.interval().min(db.interval()),
                "max" => da.interval().max(db.interval()),
                _ => match nonneg_bitwise_interval(da.interval(), db.interval(), name == "bitOr") {
                    Some(iv) => iv,
                    None => return sig.ret_ty,
                },
            };
            env.arena.int_interval(iv)
        }
        _ => sig.ret_ty,
    }
}

fn nonneg_bitwise_interval(a: &Interval, b: &Interval, is_or: bool) -> Option<Interval> {
    let (
        Interval::Range {
            lo: Bound::Finite(la),
            hi: Bound::Finite(ha),
        },
        Interval::Range {
            lo: Bound::Finite(lb),
            hi: Bound::Finite(hb),
        },
    ) = (a, b)
    else {
        return None;
    };
    if la.signum() < 0 || lb.signum() < 0 {
        return None;
    }
    if !is_or {
        return Some(Interval::closed(
            Bound::Finite(Int::zero()),
            Bound::Finite(ha.min(hb).clone()),
        ));
    }
    let bits = ha.max(hb).bit_len();
    let mask = if bits == 0 {
        Int::zero()
    } else if bits <= 126 {
        Int::from((1i128 << bits) - 1)
    } else {
        return None;
    };
    Some(Interval::closed(
        Bound::Finite(la.max(lb).clone()),
        Bound::Finite(mask),
    ))
}

/// Resolves an indirect call through a single arrow `A -> B` or an intersection
/// of overloaded arrows `(A1 -> B1) & (A2 -> B2)`.
pub(crate) fn resolve_indirect_call(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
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
        let d = DiagDoc::error(
            E_NOT_CALLABLE,
            span,
            format!("value of type `{ty_s}` is not callable"),
        );
        push_constrained_diag(env, interner, d);
        env.set_call_arg_bubbles(call_id, Vec::new());
        return env.arena.never;
    }
    if arms.len() == 1 {
        let (params, ret) = &arms[0];
        return check_single_arrow_call(
            env,
            interner,
            (call_id, span),
            callee_atoms,
            (params, *ret),
            args,
        );
    }
    resolve_inter_arrow_call(
        env,
        interner,
        (call_id, callee_name, span),
        callee_atoms,
        &arms,
        args,
    )
}

pub(crate) fn collect_arrow_arms(arena: &TypeArena, ty: TypeId) -> Vec<(Vec<TypeId>, TypeId)> {
    match arena.get(crate::rec::peel_mu_head(arena, ty)) {
        Some(TypeNode::Fn { params, ret }) => vec![(params.to_vec(), *ret)],
        Some(TypeNode::Inter(items)) => items
            .iter()
            .filter_map(|&id| match arena.get(crate::rec::peel_mu_head(arena, id)) {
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
    site: (ExprId, Span),
    callee_atoms: TypeId,
    arrow: (&[TypeId], TypeId),
    args: &[ResolvedCallArg],
) -> TypeId {
    let (call_id, span) = site;
    let (params, ret) = arrow;
    if args.len() != params.len() {
        let d = DiagDoc::error(
            E_ARITY_MISMATCH,
            span,
            format!(
                "function expects {} argument(s), found {}",
                params.len(),
                args.len()
            ),
        );
        push_constrained_diag(env, interner, d);
        env.set_call_arg_bubbles(call_id, Vec::new());
        return ret;
    }
    let mut bubbled = vec![callee_atoms];
    let mut bubbles = Vec::with_capacity(args.len());
    for (arg, &exp_param) in args.iter().zip(params.iter()) {
        let (passed_ty, arg_bubbled, policy) =
            split_indirect_arg_atoms(&mut env.arena, arg.ty, exp_param);
        bubbles.push(policy);
        if arg_bubbled != env.arena.never {
            bubbled.push(arg_bubbled);
        }
        if !is_subtype(&env.arena, passed_ty, exp_param).unwrap_or(false) {
            let d = type_mismatch_diag(
                &env.arena,
                interner,
                MismatchDiag {
                    code: E_TYPE_MISMATCH,
                    span: arg.span,
                    expected: exp_param,
                    found: passed_ty,
                    context: "function argument type mismatch",
                    expected_span: None,
                    repairs: Vec::new(),
                },
            );
            push_constrained_diag(env, interner, d);
        }
    }
    env.set_call_arg_bubbles(call_id, bubbles);
    let bubbled_ty = env.arena.union(bubbled);
    union_with_atoms(&mut env.arena, ret, bubbled_ty)
}

fn resolve_inter_arrow_call(
    env: &mut TypeEnv,
    interner: &Interner,
    site: (ExprId, SymId, Span),
    callee_atoms: TypeId,
    arms: &[(Vec<TypeId>, TypeId)],
    args: &[ResolvedCallArg],
) -> TypeId {
    let (call_id, callee_name, span) = site;
    // Phase 1: match raw arguments against the callable domain before stripping any atoms.
    let raw_matched = match_arrow_arms(&env.arena, arms, args);
    if !raw_matched.is_empty() {
        env.set_call_arg_bubbles(call_id, Vec::new());
        return finalize_arrow_selection(
            env,
            interner,
            (callee_name, span),
            arms,
            args,
            &raw_matched,
            callee_atoms,
        );
    }
    if let Some(union_ret) = try_union_domain_arrow_ret(env, arms, args) {
        env.set_call_arg_bubbles(call_id, Vec::new());
        return union_with_atoms(&mut env.arena, union_ret, callee_atoms);
    }

    // Phase 2: partition only unaccepted loose atoms against the arity-matching domain.
    let (passed_args, all_atoms, bubbles) = partition_inter_args(env, callee_atoms, arms, args);
    let matched = match_arrow_arms(&env.arena, arms, &passed_args);
    if !matched.is_empty() {
        env.set_call_arg_bubbles(call_id, bubbles);
        return finalize_arrow_selection(
            env,
            interner,
            (callee_name, span),
            arms,
            &passed_args,
            &matched,
            all_atoms,
        );
    }
    if let Some(union_ret) = try_union_domain_arrow_ret(env, arms, &passed_args) {
        env.set_call_arg_bubbles(call_id, bubbles);
        return union_with_atoms(&mut env.arena, union_ret, all_atoms);
    }
    env.set_call_arg_bubbles(call_id, Vec::new());
    let name = interner.resolve(callee_name).unwrap_or("fn");
    let arg_s = format_arg_list(&env.arena, interner, &passed_args);
    let notes: Vec<(Span, String)> = arms
        .iter()
        .map(|(p, r)| (span, format_arrow(&env.arena, interner, p, *r)))
        .collect();
    push_constrained_diag(
        env,
        interner,
        no_matching_overload_diag(span, name, &arg_s, notes),
    );
    all_atoms
}

fn match_arrow_arms(
    arena: &TypeArena,
    arms: &[(Vec<TypeId>, TypeId)],
    args: &[ResolvedCallArg],
) -> Vec<usize> {
    arms.iter()
        .enumerate()
        .filter(|(_, (params, _))| {
            params.len() == args.len()
                && args
                    .iter()
                    .zip(params.iter())
                    .all(|(a, &p)| is_subtype(arena, a.ty, p).unwrap_or(false))
        })
        .map(|(i, _)| i)
        .collect()
}

fn finalize_arrow_selection(
    env: &mut TypeEnv,
    interner: &Interner,
    site: (SymId, Span),
    arms: &[(Vec<TypeId>, TypeId)],
    effective_args: &[ResolvedCallArg],
    matched: &[usize],
    all_atoms: TypeId,
) -> TypeId {
    let (callee_name, span) = site;
    let ret = if matched.len() == 1 {
        arms[matched[0]].1
    } else if effective_args
        .iter()
        .any(|a| is_empty(&env.arena, a.ty).unwrap_or(false))
    {
        return all_atoms;
    } else {
        let lists: Vec<Vec<TypeId>> = matched.iter().map(|&i| arms[i].0.clone()).collect();
        if let Some(best) = pick_most_specific_param_lists(&env.arena, &lists) {
            arms[matched[best]].1
        } else {
            let name = interner.resolve(callee_name).unwrap_or("fn");
            let arg_s = format_arg_list(&env.arena, interner, effective_args);
            let info: Vec<(Span, String)> = matched
                .iter()
                .map(|&i| {
                    (
                        span,
                        format_arrow(&env.arena, interner, &arms[i].0, arms[i].1),
                    )
                })
                .collect();
            push_constrained_diag(env, interner, ambiguous_call_diag(span, name, &arg_s, info));
            return env.arena.never;
        }
    };
    union_with_atoms(&mut env.arena, ret, all_atoms)
}

fn partition_inter_args(
    env: &mut TypeEnv,
    callee_atoms: TypeId,
    arms: &[(Vec<TypeId>, TypeId)],
    args: &[ResolvedCallArg],
) -> (Vec<ResolvedCallArg>, TypeId, Vec<AtomBubblePolicy>) {
    let same_arity: Vec<&[TypeId]> = arms
        .iter()
        .filter(|(p, _)| p.len() == args.len())
        .map(|(p, _)| p.as_slice())
        .collect();
    let mut bubbled = vec![callee_atoms];
    let mut passed_args = Vec::with_capacity(args.len());
    let mut bubbles = Vec::with_capacity(args.len());
    for (idx, a) in args.iter().enumerate() {
        let (kept, arg_bub, policy) = if same_arity.is_empty() {
            (a.ty, env.arena.never, AtomBubblePolicy::None)
        } else {
            let dom_j = env.arena.union(same_arity.iter().map(|p| p[idx]));
            split_indirect_arg_atoms(&mut env.arena, a.ty, dom_j)
        };
        bubbles.push(policy);
        if arg_bub != env.arena.never {
            bubbled.push(arg_bub);
        }
        passed_args.push(ResolvedCallArg {
            label: a.label,
            ty: kept,
            span: a.span,
        });
    }
    (passed_args, env.arena.union(bubbled), bubbles)
}

fn split_indirect_arg_atoms(
    arena: &mut TypeArena,
    arg_ty: TypeId,
    expected_ty: TypeId,
) -> (TypeId, TypeId, AtomBubblePolicy) {
    if is_subtype(arena, arg_ty, expected_ty).unwrap_or(false) {
        return (arg_ty, arena.never, AtomBubblePolicy::None);
    }
    split_arg_atoms(arena, arg_ty, expected_ty).unwrap_or((
        arg_ty,
        arena.never,
        AtomBubblePolicy::None,
    ))
}

pub(crate) fn union_with_atoms(arena: &mut TypeArena, ret: TypeId, atoms: TypeId) -> TypeId {
    if atoms == arena.never {
        ret
    } else {
        arena.union([ret, atoms])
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

//! Overload specificity ordering, prelude-only domain transfer refinement, and
//! indirect function / arrow-intersection call resolution for [`crate::calls`].

use zed_diag::DiagDoc;
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_types::{
    TypeArena, TypeId, TypeNode, extract_atoms, format_type, is_disjoint, is_empty, is_subtype,
    without_atoms,
};

use crate::atom_bubble::{AtomBubblePolicy, split_arg_atoms};
use crate::calls::{CallSite, ResolvedCallArg};
use crate::diag::{
    E_NOT_CALLABLE, E_TYPE_MISMATCH, MismatchDiag, ambiguous_call_diag, no_matching_overload_diag,
    type_mismatch_diag,
};
use crate::diag_constraints::push_constrained_diag;
use crate::env::{FnSig, TypeEnv};
use crate::infer::CheckInputs;
pub(crate) use crate::prelude_refine::refine_prelude_return;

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

/// Resolves an indirect call through a single arrow `A -> B` or an intersection
/// of overloaded arrows `(A1 -> B1) & (A2 -> B2)`.
pub(crate) fn resolve_indirect_call(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: CallSite,
    callee_ty: TypeId,
    args: &[ResolvedCallArg],
) -> TypeId {
    let interner = inputs.interner;
    let callee_atoms = extract_atoms(&mut env.arena, callee_ty);
    let pure_callee = without_atoms(&mut env.arena, callee_ty);
    let arms = collect_arrow_arms(&env.arena, pure_callee);
    if arms.is_empty() {
        let ty_s = format_type(&env.arena, interner, pure_callee);
        let d = DiagDoc::error(
            E_NOT_CALLABLE,
            site.span,
            format!("value of type `{ty_s}` is not callable"),
        );
        push_constrained_diag(env, interner, d);
        env.set_call_arg_bubbles(site.call_id, Vec::new());
        return env.arena.never;
    }
    if arms.len() == 1 {
        let (params, ret) = &arms[0];
        return check_single_arrow_call(env, inputs, site, callee_atoms, (params, *ret), args);
    }
    resolve_inter_arrow_call(env, inputs, site, callee_atoms, &arms, args)
}

pub(crate) fn collect_arrow_arms(arena: &TypeArena, ty: TypeId) -> Vec<(Vec<TypeId>, TypeId)> {
    let mut stack = vec![ty];
    let mut visited = zed_hash::FastHashSet::default();
    let mut out = Vec::new();
    while let Some(cur) = stack.pop() {
        let head = crate::rec::peel_mu_head(arena, cur);
        if !visited.insert(head) {
            continue;
        }
        match arena.get(head) {
            Some(TypeNode::Fn { params, ret }) => out.push((params.to_vec(), *ret)),
            Some(TypeNode::Inter(items)) => {
                for &id in items.iter().rev() {
                    stack.push(id);
                }
            }
            _ => {}
        }
    }
    out
}

fn check_single_arrow_call(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: CallSite,
    callee_atoms: TypeId,
    arrow: (&[TypeId], TypeId),
    args: &[ResolvedCallArg],
) -> TypeId {
    let interner = inputs.interner;
    let (params, ret) = arrow;
    let Some(slot_to_arg) = crate::arrow_names::sites::resolve_indirect_arrow_slots(
        env,
        inputs,
        site.call_id,
        site.callee_expr,
        site.callee_name,
        params,
        args,
        site.span,
    ) else {
        env.set_call_arg_bubbles(site.call_id, Vec::new());
        return ret;
    };
    let mut bubbled = vec![callee_atoms];
    let mut bubbles = Vec::with_capacity(params.len());
    for (&arg_idx, &exp_param) in slot_to_arg.iter().zip(params.iter()) {
        let arg = &args[arg_idx];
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
    env.set_call_arg_bubbles(site.call_id, bubbles);
    let bubbled_ty = env.arena.union(bubbled);
    union_with_atoms(&mut env.arena, ret, bubbled_ty)
}

pub(crate) fn resolve_inter_arrow_call(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: CallSite,
    callee_atoms: TypeId,
    arms: &[(Vec<TypeId>, TypeId)],
    args: &[ResolvedCallArg],
) -> TypeId {
    let interner = inputs.interner;
    let (call_id, callee_name, span) = (site.call_id, site.callee_name, site.span);
    let reordered: Vec<ResolvedCallArg>;
    let args = if args.iter().any(|a| a.label.is_some()) {
        let shape = site
            .callee_expr
            .map(|ce| crate::arrow_names::sites::resolve_expr_shape(env, inputs, ce))
            .unwrap_or(crate::arrow_names::ArrowNameShape::None);
        let pnames = shape.arrow_param_names();
        let defaults = vec![false; pnames.map_or(args.len(), <[SymId]>::len)];
        let assigned =
            match crate::arrow_names::slots::assign_named_slots(pnames, &defaults, args, false) {
                Ok(s) => s,
                Err(err) => {
                    crate::arrow_names::slots::emit_slot_error_diag(
                        env,
                        interner,
                        callee_name,
                        pnames,
                        false,
                        &err,
                        span,
                    );
                    env.set_call_arg_bubbles(call_id, Vec::new());
                    return env.arena.never;
                }
            };
        let slot_to_arg: Vec<usize> = assigned.into_iter().flatten().collect();
        if slot_to_arg.iter().enumerate().any(|(slot, &a)| slot != a) {
            let mut arg_to_slot = vec![0usize; slot_to_arg.len()];
            for (slot, &arg_idx) in slot_to_arg.iter().enumerate() {
                arg_to_slot[arg_idx] = slot;
            }
            env.arrow_shapes
                .indirect_call_arg_order
                .insert(call_id, arg_to_slot);
        }
        reordered = slot_to_arg.into_iter().map(|i| args[i]).collect();
        &reordered
    } else {
        args
    };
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

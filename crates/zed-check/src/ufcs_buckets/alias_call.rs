//! Overload-alias call dispatch and annotation-domain enforcement.

use zed_diag::DiagDoc;
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_resolve::{DefId, OverloadSetId, Resolution};
use zed_span::Span;
use zed_syntax::ast::ExprId;
use zed_types::{TypeId, TypeNode, is_disjoint, is_subtype, without_atoms};

use crate::atom_bubble::{AtomBubblePolicy, split_arg_atoms_checked};
use crate::atom_split_policy::bubble_on_refusal;
use crate::calls::{CallSite, ResolvedCallArg, assign_arg_slots, resolve_overload_set_by_id};
use crate::diag::{E_ARITY_MISMATCH, E_TYPE_MISMATCH, MismatchDiag, type_mismatch_diag};
use crate::diag_constraints::push_constrained_diag;
use crate::env::TypeEnv;
use crate::infer::{CheckInputs, record};
use crate::infer_step::Step;
use crate::rec::peel_mu_head;

use super::value_sel::{has_top_aliases, lookup_top_alias};

/// Resolves a `Step::FinishCall` whose callee is a tracked local or top-level
/// overload alias directly through [`resolve_overload_set_by_id`], enforcing
/// any declared `Fn` type annotation on the alias before and after dispatch.
pub(crate) fn try_finish_alias_call(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    aliases: &FastHashMap<DefId, OverloadSetId>,
    step: &Step,
    vals: &mut Vec<TypeId>,
) -> bool {
    if aliases.is_empty() && !has_top_aliases(env) {
        return false;
    }
    let Step::FinishCall {
        id,
        callee: Some(callee_eid),
        callee_name,
        arg_meta,
        has_callee_ty: true,
        span,
    } = step
    else {
        return false;
    };
    let Some(Resolution::Single(alias_def)) = inputs.resolved.expr_resolution(*callee_eid) else {
        return false;
    };
    let Some(set_id) = aliases
        .get(alias_def)
        .copied()
        .or_else(|| lookup_top_alias(env, *alias_def))
    else {
        return false;
    };
    let start = vals.len().saturating_sub(arg_meta.len());
    let arg_tys: Vec<TypeId> = vals.drain(start..).collect();
    let callee_ty = vals.pop();
    let resolved_args: Vec<ResolvedCallArg> = arg_meta
        .iter()
        .copied()
        .zip(arg_tys)
        .map(|((label, sp), ty)| ResolvedCallArg {
            label,
            ty,
            span: sp,
        })
        .collect();
    let site = CallSite {
        call_id: *id,
        callee_expr: Some(*callee_eid),
        callee_ty,
        callee_name: *callee_name,
        span: *span,
    };
    let final_ty = dispatch_alias_call(env, inputs, site, set_id, &resolved_args);
    crate::arrow_names::expr_shapes::check_selected_call_arrow_shapes(
        env,
        inputs,
        *id,
        &resolved_args,
    );
    record(env, *id, final_ty, vals);
    true
}

fn dispatch_alias_call(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: CallSite,
    set_id: OverloadSetId,
    args: &[ResolvedCallArg],
) -> TypeId {
    if !crate::arrow_names::slots::validate_call_arg_order(env, inputs.interner, args) {
        return env.arena.never;
    }
    let exp_params = alias_expected_params(env, site.callee_ty);
    let Some(ep) = exp_params.as_deref() else {
        return resolve_overload_set_by_id(env, inputs, site, set_id, args);
    };
    let Some(dispatch_args) = prepare_alias_pre_dispatch(env, inputs.interner, site, args, ep)
    else {
        return env.arena.never;
    };
    let res = resolve_overload_set_by_id(env, inputs, site, set_id, &dispatch_args);
    validate_alias_selected_arm(env, inputs, site, set_id, args, ep, res)
}

fn alias_expected_params(env: &mut TypeEnv, callee_ty: Option<TypeId>) -> Option<Vec<TypeId>> {
    let pure = without_atoms(&mut env.arena, callee_ty?);
    match env.arena.get(peel_mu_head(&env.arena, pure)) {
        Some(TypeNode::Fn { params, .. }) => Some(params.to_vec()),
        _ => None,
    }
}

fn emit_alias_arg_mismatch(
    env: &mut TypeEnv,
    interner: &Interner,
    span: Span,
    expected: TypeId,
    found: TypeId,
) {
    let d = type_mismatch_diag(
        &env.arena,
        interner,
        MismatchDiag {
            code: E_TYPE_MISMATCH,
            span,
            expected,
            found,
            context: "function argument type mismatch",
            expected_span: None,
            repairs: Vec::new(),
        },
    );
    push_constrained_diag(env, interner, d);
}

fn prepare_alias_pre_dispatch(
    env: &mut TypeEnv,
    interner: &Interner,
    site: CallSite,
    args: &[ResolvedCallArg],
    exp_params: &[TypeId],
) -> Option<Vec<ResolvedCallArg>> {
    if args.len() != exp_params.len() {
        let name = interner.resolve(site.callee_name).unwrap_or("?");
        let msg = format!(
            "`{name}` expects {} argument(s), found {}",
            exp_params.len(),
            args.len()
        );
        push_constrained_diag(
            env,
            interner,
            DiagDoc::error(E_ARITY_MISMATCH, site.span, msg),
        );
        return None;
    }
    if args.iter().any(|a| a.label.is_some()) {
        return Some(args.to_vec());
    }
    let mut dispatch = Vec::with_capacity(args.len());
    for (arg, &exp_param) in args.iter().zip(exp_params) {
        let pure = without_atoms(&mut env.arena, arg.ty);
        if pure != env.arena.never && !is_subtype(&env.arena, pure, exp_param).unwrap_or(false) {
            emit_alias_arg_mismatch(env, interner, arg.span, exp_param, pure);
            return None;
        }
        // Strip excluded atoms from mixed arguments before overload selection so
        // excluded atoms cannot steer dispatch into a wider arm than the pure value.
        let eff_ty = strip_alias_arg_atoms(env, arg, exp_param).unwrap_or(arg.ty);
        dispatch.push(ResolvedCallArg {
            label: arg.label,
            ty: eff_ty,
            span: arg.span,
        });
    }
    Some(dispatch)
}

fn validate_alias_selected_arm(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: CallSite,
    set_id: OverloadSetId,
    args: &[ResolvedCallArg],
    exp_params: &[TypeId],
    mut res: TypeId,
) -> TypeId {
    let interner = inputs.interner;
    let Some((mut slots, mut param_tys)) = selected_arm_slots(env, interner, site.call_id, args)
    else {
        return res;
    };
    if let Some(narrowed) = strip_labeled_excluded_atoms(env, args, &slots, exp_params) {
        res = resolve_overload_set_by_id(env, inputs, site, set_id, &narrowed);
        let Some((s2, p2)) = selected_arm_slots(env, interner, site.call_id, args) else {
            return res;
        };
        (slots, param_tys) = (s2, p2);
    }
    let Some((extra_bubbles, extra_disallowed)) =
        check_alias_slots(env, interner, site, args, &slots, &param_tys, exp_params)
    else {
        return env.arena.never;
    };
    merge_alias_bubbles(env, site.call_id, &extra_bubbles);
    if extra_disallowed.is_empty() {
        res
    } else {
        let bad = env.arena.union(extra_disallowed);
        env.arena.union([res, bad])
    }
}

fn check_alias_slots(
    env: &mut TypeEnv,
    interner: &Interner,
    site: CallSite,
    args: &[ResolvedCallArg],
    slots: &[Option<usize>],
    param_tys: &[TypeId],
    exp_params: &[TypeId],
) -> Option<(Vec<AtomBubblePolicy>, Vec<TypeId>)> {
    let mut extra_bubbles: Vec<AtomBubblePolicy> = Vec::new();
    let mut extra_disallowed: Vec<TypeId> = Vec::new();
    for (slot_idx, opt_arg_idx) in slots.iter().copied().enumerate() {
        let Some(arg_idx) = opt_arg_idx else {
            continue;
        };
        let arg = &args[arg_idx];
        let Some(&exp_param) = exp_params.get(slot_idx) else {
            let name = interner.resolve(site.callee_name).unwrap_or("?");
            let msg = format!(
                "`{name}` expects {} argument(s), found parameter slot #{}",
                exp_params.len(),
                slot_idx + 1
            );
            push_constrained_diag(
                env,
                interner,
                DiagDoc::error(E_ARITY_MISMATCH, site.span, msg),
            );
            clear_alias_call(env, site.call_id);
            return None;
        };
        let pure = without_atoms(&mut env.arena, arg.ty);
        let bad_pure =
            pure != env.arena.never && !is_subtype(&env.arena, pure, exp_param).unwrap_or(false);
        let disjoint_arm = param_tys
            .get(slot_idx)
            .is_some_and(|&pt| is_disjoint(&env.arena, pt, exp_param).unwrap_or(false));
        if bad_pure || disjoint_arm {
            let found = if bad_pure { pure } else { arg.ty };
            emit_alias_arg_mismatch(env, interner, arg.span, exp_param, found);
            clear_alias_call(env, site.call_id);
            return None;
        }
        let split_res = match is_subtype(&env.arena, arg.ty, exp_param) {
            Ok(true) => Ok(None),
            Ok(false) => split_arg_atoms_checked(&mut env.arena, arg.ty, exp_param),
            Err(refusal) => Err(refusal),
        };
        let (disallowed, policy) = match split_res {
            Ok(Some((_, dis, pol))) => (dis, pol),
            Ok(None) => (env.arena.never, AtomBubblePolicy::None),
            Err(refusal) => bubble_on_refusal(env, arg.span, arg.ty, &refusal),
        };
        if disallowed != env.arena.never {
            extra_disallowed.push(disallowed);
        }
        if !policy.is_none() {
            if extra_bubbles.is_empty() {
                extra_bubbles.resize(param_tys.len(), AtomBubblePolicy::None);
            }
            extra_bubbles[slot_idx] = extra_bubbles[slot_idx].union_with(&policy);
        }
    }
    Some((extra_bubbles, extra_disallowed))
}

fn merge_alias_bubbles(env: &mut TypeEnv, call_id: ExprId, extra: &[AtomBubblePolicy]) {
    if extra.is_empty() {
        return;
    }
    let existing = env.call_arg_bubbles.get(&call_id);
    let merged: Vec<AtomBubblePolicy> = extra
        .iter()
        .enumerate()
        .map(|(i, p)| {
            existing
                .and_then(|v| v.get(i))
                .map_or_else(|| p.clone(), |prev| prev.union_with(p))
        })
        .collect();
    env.set_call_arg_bubbles(call_id, merged);
}

fn selected_arm_slots(
    env: &TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    args: &[ResolvedCallArg],
) -> Option<(Vec<Option<usize>>, Vec<TypeId>)> {
    let chosen = env.selected_calls.get(call_id.0).copied()?;
    let sig = env.fn_sigs.get(&chosen)?;
    let slots = assign_arg_slots(interner, sig, args).ok()?;
    Some((slots, sig.params.iter().map(|p| p.ty).collect()))
}

fn strip_labeled_excluded_atoms(
    env: &mut TypeEnv,
    args: &[ResolvedCallArg],
    slots: &[Option<usize>],
    exp_params: &[TypeId],
) -> Option<Vec<ResolvedCallArg>> {
    if !args.iter().any(|a| a.label.is_some()) {
        return None;
    }
    let mut narrowed = args.to_vec();
    let mut changed = false;
    for (slot_idx, opt_arg_idx) in slots.iter().enumerate() {
        let (Some(&arg_idx), Some(&exp_param)) = (opt_arg_idx.as_ref(), exp_params.get(slot_idx))
        else {
            continue;
        };
        if let Some(kept) = strip_alias_arg_atoms(env, &args[arg_idx], exp_param) {
            narrowed[arg_idx].ty = kept;
            changed = true;
        }
    }
    changed.then_some(narrowed)
}

fn strip_alias_arg_atoms(
    env: &mut TypeEnv,
    arg: &ResolvedCallArg,
    exp_param: TypeId,
) -> Option<TypeId> {
    if is_subtype(&env.arena, arg.ty, exp_param).unwrap_or(false) {
        return None;
    }
    match split_arg_atoms_checked(&mut env.arena, arg.ty, exp_param) {
        Ok(Some((kept, _, _))) if kept != env.arena.never => Some(kept),
        Ok(_) => None,
        Err(refusal) => {
            let _ = bubble_on_refusal(env, arg.span, arg.ty, &refusal);
            None
        }
    }
}

fn clear_alias_call(env: &mut TypeEnv, call_id: ExprId) {
    env.selected_calls.remove(call_id.0);
    env.set_call_arg_bubbles(call_id, Vec::new());
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_resolve::{PreludeConfig, resolve_unit};
    use zed_span::FileId;
    use zed_syntax::parse_module;

    #[test]
    fn alias_slot_and_strip_propagate_solver_refusal_fail_closed() {
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), "", &mut interner);
        let resolved = resolve_unit(
            &parsed.arena,
            &parsed.top_decls,
            &interner,
            &PreludeConfig::default(),
        );
        let mut env = TypeEnv::new(&resolved, &mut interner);
        let (int_ty, bool_ty) = (env.arena.int_ty, env.arena.bool_ty);
        let t_ib = env.arena.tuple([int_ty, bool_ty]);
        let t_bi = env.arena.tuple([bool_ty, int_ty]);
        let t_ii = env.arena.tuple([int_ty, int_ty]);
        let t_bb = env.arena.tuple([bool_ty, bool_ty]);
        let u1 = env.arena.union([t_ib, t_bi]);
        let u2 = env.arena.union([t_ii, t_bb]);
        let cross = env.arena.inter([u1, u2]);
        let tag = interner.intern("e");
        let pay_cross = env.arena.atom_payload(tag, cross);
        let arg_ty = env.arena.union([int_ty, pay_cross]);
        let exp_pay = env.arena.atom_payload(tag, int_ty);
        let exp_ty = env.arena.union([int_ty, exp_pay]);

        let arg = ResolvedCallArg {
            label: None,
            ty: arg_ty,
            span: Span::synthetic(),
        };
        assert!(strip_alias_arg_atoms(&mut env, &arg, exp_ty).is_none());
        assert_eq!(env.diags.len(), 1);

        let site = CallSite {
            call_id: ExprId(0),
            callee_expr: None,
            callee_ty: None,
            callee_name: tag,
            span: Span::synthetic(),
        };
        let res = check_alias_slots(
            &mut env,
            &interner,
            site,
            &[arg],
            &[Some(0)],
            &[exp_ty],
            &[exp_ty],
        );
        assert!(res.is_some());
        if let Some((bubbles, dis)) = res {
            assert_eq!(bubbles, vec![AtomBubblePolicy::AllExcept(Vec::new())]);
            assert_eq!(dis, vec![pay_cross]);
        }
        assert_eq!(env.diags.len(), 2);
    }
}

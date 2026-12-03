//! Value-position overload disambiguation (`R5-05e`): preserves
//! intersection-arrow checking, records a unique matching arm in
//! `env.selected_calls` when an expected function type or alias call uniquely
//! selects one overload, and rejects escaping unannotated overload values with
//! [`E_AMBIGUOUS_CALL`].

use zed_diag::DiagDoc;
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, OverloadSetId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{BindTarget, Decl, DeclId, Expr, ExprId};
use zed_types::{TypeId, TypeNode, is_disjoint, is_subtype, without_atoms};

use crate::calls::{CallSite, ResolvedCallArg, assign_arg_slots, resolve_overload_set_by_id};
use crate::diag::{
    E_AMBIGUOUS_CALL, E_ARITY_MISMATCH, E_TYPE_MISMATCH, E_UNBOUND, MismatchDiag,
    type_mismatch_diag,
};
use crate::diag_constraints::push_constrained_diag;
use crate::env::{FnSig, TypeEnv};
use crate::infer::{CheckInputs, CheckMode, record};
use crate::infer_step::Step;
use crate::rec::peel_mu_head;
use crate::ufcs_buckets::{BucketCacheKey, OverloadBuckets, TopOverloadAliases};
use crate::ufcs_coherence::compute_overload_set_type;

fn lookup_top_alias(env: &TypeEnv, def_id: DefId) -> Option<OverloadSetId> {
    env.overload_buckets
        .get(&BucketCacheKey::TopAliasTable)?
        .top_aliases
        .as_deref()?
        .aliases
        .get(&def_id)
        .copied()
}

fn has_top_aliases(env: &TypeEnv) -> bool {
    env.overload_buckets
        .get(&BucketCacheKey::TopAliasTable)
        .and_then(|b| b.top_aliases.as_deref())
        .is_some_and(|t| !t.aliases.is_empty())
}

fn try_bind_top_overload_alias(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    set_id: OverloadSetId,
    require_unannotated: bool,
) -> bool {
    let entry = env
        .overload_buckets
        .entry(BucketCacheKey::TopAliasTable)
        .or_insert_with(|| {
            let mut rhs_to_def = FastHashMap::default();
            for raw in 0..inputs.ast.decl_count() {
                let decl_id = DeclId(raw as u32);
                if let Some(Decl::Bind {
                    targets, ty, value, ..
                }) = inputs.ast.decl(decl_id)
                    && let [BindTarget::Name(_)] = targets.as_slice()
                    && matches!(inputs.ast.expr(*value), Some(Expr::Name(_)))
                    && let Some(bind_def) = inputs.resolved.decl_def(decl_id)
                    && inputs
                        .resolved
                        .def(bind_def)
                        .is_some_and(|info| info.is_top)
                {
                    rhs_to_def.insert(*value, (bind_def, ty.is_some()));
                }
            }
            OverloadBuckets::from_top_aliases(TopOverloadAliases {
                rhs_to_def,
                aliases: FastHashMap::default(),
            })
        });
    if let Some(table) = entry.top_aliases.as_deref_mut()
        && let Some(&(bind_def, has_ann)) = table.rhs_to_def.get(&id)
        && (!require_unannotated || !has_ann)
    {
        table.aliases.insert(bind_def, set_id);
        return true;
    }
    false
}

/// Synthesizes or checks an `Expr::Name` expression, caching overload
/// intersection types and applying value-position overload disambiguation.
pub(crate) fn enter_name_expr(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    aliases: &mut FastHashMap<DefId, OverloadSetId>,
    site: (ExprId, SymId, CheckMode, Span),
    work: &[Step],
    vals: &mut Vec<TypeId>,
) {
    let (id, sym, mode, span) = site;
    let is_callee =
        matches!(work.last(), Some(Step::AfterCallCallee { callee, .. }) if *callee == id);
    let ty = match inputs.resolved.expr_resolution(id) {
        Some(Resolution::Single(def_id)) => {
            let base = env.effective_type(*def_id).unwrap_or(env.arena.any);
            let alias_set = aliases
                .get(def_id)
                .copied()
                .or_else(|| lookup_top_alias(env, *def_id));
            if !is_callee && let Some(set_id) = alias_set {
                resolve_overload_value_expr(
                    env, inputs, id, sym, set_id, mode, base, span, work, aliases,
                )
            } else {
                base
            }
        }
        Some(Resolution::Overload(set_id)) => {
            let inter = if let Some(&cached) = env.overload_set_tys.get(&set_id.0) {
                cached
            } else if let Some(s) = inputs.resolved.overload_set(*set_id) {
                let computed = s
                    .candidates
                    .with_slice(|cands| compute_overload_set_type(env, cands));
                let unsettled = s.candidates.iter().any(|d| {
                    env.fn_sigs
                        .get(d)
                        .is_some_and(|sig| sig.ret_span.is_none() && sig.ret_ty == env.arena.any)
                });
                if !unsettled {
                    env.overload_set_tys.insert(set_id.0, computed);
                }
                computed
            } else {
                env.arena.any
            };
            if is_callee {
                inter
            } else {
                resolve_overload_value_expr(
                    env, inputs, id, sym, *set_id, mode, inter, span, work, aliases,
                )
            }
        }
        Some(Resolution::Error) | None => {
            let name = inputs.interner.resolve(sym).unwrap_or("?");
            env.push_diag(DiagDoc::error(
                E_UNBOUND,
                span,
                format!("unbound identifier `{name}`"),
            ));
            env.arena.never
        }
        Some(_) => env.arena.any,
    };
    record(env, id, ty, vals);
}

/// Resolves an overloaded identifier (or overload-alias binding) in value position.
#[expect(
    clippy::too_many_arguments,
    reason = "value-position overload disambiguation needs env, inputs, expr id, name, set, mode, inter type, span, worklist, and alias map"
)]
pub(crate) fn resolve_overload_value_expr(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    sym: SymId,
    set_id: OverloadSetId,
    mode: CheckMode,
    inter: TypeId,
    span: Span,
    work: &[Step],
    aliases: &mut FastHashMap<DefId, OverloadSetId>,
) -> TypeId {
    let exp_ty = match mode {
        CheckMode::Synth => {
            if try_bind_overload_alias(env, inputs, id, set_id, work, aliases, true) {
                return inter;
            }
            emit_ambiguous_overload_value(env, inputs.interner, sym, span);
            return env.arena.never;
        }
        CheckMode::Check(exp_ty) => exp_ty,
    };
    let exp_node = env.arena.get(peel_mu_head(&env.arena, exp_ty)).cloned();
    let Some(TypeNode::Fn {
        params: exp_params,
        ret: exp_ret,
    }) = exp_node
    else {
        if is_subtype(&env.arena, inter, exp_ty).unwrap_or(false) {
            emit_ambiguous_overload_value(env, inputs.interner, sym, span);
            return env.arena.never;
        }
        return inter;
    };
    if !is_subtype(&env.arena, inter, exp_ty).unwrap_or(false) {
        return inter;
    }
    if let Some(chosen) = select_unique_overload_arm(env, inputs, set_id, &exp_params, exp_ret) {
        env.set_selected_call(id, chosen);
        return inter;
    }
    if try_bind_overload_alias(env, inputs, id, set_id, work, aliases, false) {
        return inter;
    }
    emit_ambiguous_overload_value(env, inputs.interner, sym, span);
    env.arena.never
}

fn try_bind_overload_alias(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    set_id: OverloadSetId,
    work: &[Step],
    aliases: &mut FastHashMap<DefId, OverloadSetId>,
    require_unannotated: bool,
) -> bool {
    if let Some(Step::FinishBindStmt {
        targets,
        ann_ty,
        val_expr,
        stmt_span,
    }) = work.last()
        && (!require_unannotated || ann_ty.is_none())
        && *val_expr == id
        && let [BindTarget::Name(bind_sym)] = targets.as_slice()
        && let Some(bind_def) = env.binder_def(*bind_sym, *stmt_span)
    {
        aliases.insert(bind_def, set_id);
        return true;
    }
    if work.is_empty() {
        return try_bind_top_overload_alias(env, inputs, id, set_id, require_unannotated);
    }
    false
}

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
    let exp_params = alias_expected_params(env, site.callee_ty);
    if let Some(ep) = &exp_params
        && !validate_alias_pre_dispatch(env, inputs.interner, site, args, ep)
    {
        return env.arena.never;
    }
    let res = resolve_overload_set_by_id(env, inputs, site, set_id, args);
    let post_ok = exp_params
        .as_deref()
        .is_none_or(|ep| validate_alias_selected_arm(env, inputs.interner, site, args, ep));
    if post_ok { res } else { env.arena.never }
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

fn validate_alias_pre_dispatch(
    env: &mut TypeEnv,
    interner: &Interner,
    site: CallSite,
    args: &[ResolvedCallArg],
    exp_params: &[TypeId],
) -> bool {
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
        return false;
    }
    if args.iter().any(|a| a.label.is_some()) {
        return true;
    }
    for (arg, &exp_param) in args.iter().zip(exp_params) {
        let pure = without_atoms(&mut env.arena, arg.ty);
        if pure != env.arena.never && !is_subtype(&env.arena, pure, exp_param).unwrap_or(false) {
            emit_alias_arg_mismatch(env, interner, arg.span, exp_param, pure);
            return false;
        }
    }
    true
}

fn validate_alias_selected_arm(
    env: &mut TypeEnv,
    interner: &Interner,
    site: CallSite,
    args: &[ResolvedCallArg],
    exp_params: &[TypeId],
) -> bool {
    if let Some(chosen) = env.selected_calls.get(site.call_id.0).copied()
        && let Some(sig) = env.fn_sigs.get(&chosen).cloned()
        && let Ok(slots) = assign_arg_slots(interner, &sig, args)
    {
        for (slot_idx, opt_arg_idx) in slots.into_iter().enumerate() {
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
                env.selected_calls.remove(site.call_id.0);
                return false;
            };
            let pure = without_atoms(&mut env.arena, arg.ty);
            let bad_pure = pure != env.arena.never
                && !is_subtype(&env.arena, pure, exp_param).unwrap_or(false);
            let disjoint_arm = sig
                .params
                .get(slot_idx)
                .is_some_and(|p| is_disjoint(&env.arena, p.ty, exp_param).unwrap_or(false));
            if bad_pure || disjoint_arm {
                let found = if bad_pure { pure } else { arg.ty };
                emit_alias_arg_mismatch(env, interner, arg.span, exp_param, found);
                env.selected_calls.remove(site.call_id.0);
                return false;
            }
        }
    }
    true
}

fn select_unique_overload_arm(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    set_id: OverloadSetId,
    arg_tys: &[TypeId],
    exp_ret: TypeId,
) -> Option<DefId> {
    let mut overlapping: Vec<&FnSig> = Vec::new();
    for &d in inputs.resolved.overload_candidates(set_id) {
        let Some(sig) = env.fn_sigs.get(&d) else {
            continue;
        };
        let min_arity = sig.params.iter().filter(|p| !p.has_default).count();
        if arg_tys.len() < min_arity || arg_tys.len() > sig.params.len() {
            continue;
        }
        let overlaps = arg_tys
            .iter()
            .zip(&sig.params)
            .all(|(&at, p)| !is_disjoint(&env.arena, at, p.ty).unwrap_or(false));
        if overlaps {
            overlapping.push(sig);
        }
    }
    let winner = overlapping.iter().copied().find(|cand| {
        let accepts = arg_tys
            .iter()
            .zip(&cand.params)
            .all(|(&at, p)| is_subtype(&env.arena, at, p.ty).unwrap_or(false));
        accepts
            && overlapping.iter().all(|other| {
                other.def_id == cand.def_id
                    || cand
                        .params
                        .iter()
                        .zip(&other.params)
                        .all(|(cp, op)| is_subtype(&env.arena, cp.ty, op.ty).unwrap_or(false))
            })
    })?;
    if winner.params.len() != arg_tys.len()
        || !is_subtype(&env.arena, winner.ret_ty, exp_ret).unwrap_or(false)
    {
        return None;
    }
    Some(winner.def_id)
}

fn emit_ambiguous_overload_value(env: &mut TypeEnv, interner: &Interner, sym: SymId, span: Span) {
    let name = interner.resolve(sym).unwrap_or("?");
    push_constrained_diag(
        env,
        interner,
        DiagDoc::error(
            E_AMBIGUOUS_CALL,
            span,
            format!(
                "ambiguous overloaded function `{name}` used as a value; add an explicit function type annotation"
            ),
        ),
    );
}

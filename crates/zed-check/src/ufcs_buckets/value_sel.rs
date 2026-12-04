//! Value-position overload disambiguation: preserves
//! intersection-arrow checking, records a unique matching arm in
//! `env.selected_calls` / `env.selected_puns` when an expected function type
//! uniquely selects one overload, and rejects escaping unannotated overload
//! values (including punned arguments and record fields) with
//! [`E_AMBIGUOUS_CALL`].

use zed_diag::DiagDoc;
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, OverloadSetId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{BindTarget, CallArg, Decl, DeclId, Expr, ExprId};
use zed_types::{TypeId, TypeNode, is_disjoint, is_subtype};

use crate::calls::expected_call_param_types;

use crate::diag::{E_AMBIGUOUS_CALL, E_UNBOUND};
use crate::diag_constraints::push_constrained_diag;
use crate::env::{FnSig, TypeEnv};
use crate::infer::{CheckInputs, CheckMode, record};
use crate::infer_step::{PunSite, Step};
use crate::rec::peel_mu_head;
use crate::ufcs_buckets::{BucketCacheKey, OverloadBuckets, TopOverloadAliases};
use crate::ufcs_coherence::compute_overload_set_type;

pub(super) fn lookup_top_alias(env: &TypeEnv, def_id: DefId) -> Option<OverloadSetId> {
    env.overload_buckets
        .get(&BucketCacheKey::TopAliasTable)?
        .top_aliases
        .as_deref()?
        .aliases
        .get(&def_id)
        .copied()
}

pub(super) fn has_top_aliases(env: &TypeEnv) -> bool {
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

fn overload_set_inter_type(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    set_id: OverloadSetId,
) -> TypeId {
    if let Some(&cached) = env.overload_set_tys.get(&set_id.0) {
        return cached;
    }
    let Some(s) = inputs.resolved.overload_set(set_id) else {
        return env.arena.any;
    };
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
            let inter = overload_set_inter_type(env, inputs, *set_id);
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

/// Evaluates a punned call argument (`take(g:)`, `Wrap(g:)`) or record literal
/// field (`{ g: }`), consulting `zed-resolve`'s pun resolution tables and
/// enforcing overload/alias arm selection identically to [`enter_name_expr`].
#[expect(
    clippy::too_many_arguments,
    reason = "pun evaluation shares env, inputs, aliases, name, span, site, mode, and value stack"
)]
pub(crate) fn eval_pun_arg(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    aliases: &FastHashMap<DefId, OverloadSetId>,
    name: SymId,
    span: Span,
    site: PunSite,
    mode: CheckMode,
    vals: &mut Vec<TypeId>,
) {
    let pun_res = match site {
        PunSite::CallArg(expr, idx) => inputs.resolved.call_arg_pun_resolution(expr, idx as usize),
        PunSite::RecordField(expr, idx) => inputs
            .resolved
            .record_field_pun_resolution(expr, idx as usize),
    };
    let ty = match pun_res {
        Some(Resolution::Single(def_id)) => {
            let base = env.effective_type(*def_id).unwrap_or(env.arena.any);
            let alias_set = aliases
                .get(def_id)
                .copied()
                .or_else(|| lookup_top_alias(env, *def_id));
            if let Some(set_id) = alias_set {
                resolve_overload_pun(env, inputs, span, site, name, set_id, mode, base)
            } else {
                if inputs
                    .resolved
                    .def(*def_id)
                    .is_some_and(|i| !matches!(i.kind, zed_resolve::DefKind::Prelude { .. }))
                {
                    env.selected_puns.insert(site, Some(*def_id));
                } else {
                    env.selected_puns.remove(&site);
                }
                base
            }
        }
        Some(Resolution::Overload(set_id)) => {
            let inter = overload_set_inter_type(env, inputs, *set_id);
            resolve_overload_pun(env, inputs, span, site, name, *set_id, mode, inter)
        }
        None => {
            if let Some(def_id) = env.lookup_scope_sym(name) {
                env.effective_type(def_id).unwrap_or(env.arena.any)
            } else {
                emit_unbound_pun(env, inputs.interner, name, span)
            }
        }
        Some(Resolution::Error) => emit_unbound_pun(env, inputs.interner, name, span),
        Some(_) => env.arena.any,
    };
    vals.push(ty);
}

fn emit_unbound_pun(env: &mut TypeEnv, interner: &Interner, name: SymId, span: Span) -> TypeId {
    let text = interner.resolve(name).unwrap_or("?");
    env.push_diag(DiagDoc::error(
        E_UNBOUND,
        span,
        format!("unbound punned argument `{text}`"),
    ));
    env.arena.never
}

#[expect(
    clippy::too_many_arguments,
    reason = "overload pun disambiguation needs env, inputs, span, pun site, name, set id, mode, and intersection type"
)]
fn resolve_overload_pun(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    span: Span,
    site: PunSite,
    sym: SymId,
    set_id: OverloadSetId,
    mode: CheckMode,
    inter: TypeId,
) -> TypeId {
    let CheckMode::Check(exp_ty) = mode else {
        env.selected_puns.insert(site, None);
        emit_ambiguous_overload_value(env, inputs.interner, sym, span);
        return env.arena.never;
    };
    let Some(&TypeNode::Fn {
        params: ref exp_params,
        ret: exp_ret,
    }) = env.arena.get(peel_mu_head(&env.arena, exp_ty))
    else {
        env.selected_puns.insert(site, None);
        if is_subtype(&env.arena, inter, exp_ty).unwrap_or(false) {
            emit_ambiguous_overload_value(env, inputs.interner, sym, span);
            return env.arena.never;
        }
        return inter;
    };
    if !is_subtype(&env.arena, inter, exp_ty).unwrap_or(false) {
        env.selected_puns.insert(site, None);
        return inter;
    }
    if let Some(chosen) = select_unique_overload_arm(env, inputs, set_id, exp_params, exp_ret) {
        env.selected_puns.insert(site, Some(chosen));
        return inter;
    }
    env.selected_puns.insert(site, None);
    emit_ambiguous_overload_value(env, inputs.interner, sym, span);
    env.arena.never
}

/// Computes expected parameter types for call arguments, matching labeled/punned
/// arguments by parameter name when a single callee signature is known.
pub(crate) fn expected_call_arg_types_labeled(
    env: &TypeEnv,
    resolved: &ResolvedUnit,
    call_id: ExprId,
    callee_ty: Option<TypeId>,
    args: &[CallArg],
    is_method: bool,
) -> Option<Vec<TypeId>> {
    if args.iter().any(|a| a.label.is_some()) {
        let sig = match resolved.expr_resolution(call_id) {
            Some(Resolution::Single(d)) => env.fn_sigs.get(d),
            Some(Resolution::Ufcs { candidates, .. }) => resolved
                .overload_candidates(*candidates)
                .single()
                .and_then(|d| env.fn_sigs.get(&d)),
            _ => None,
        };
        if let Some(sig) = sig {
            let params = sig.params.get(usize::from(is_method)..)?;
            let mut assigned = vec![false; params.len()];
            let mut next_pos = 0usize;
            let out = args
                .iter()
                .map(|arg| match arg.label {
                    Some(lbl) => match params.iter().position(|p| p.name == lbl) {
                        Some(slot) => {
                            assigned[slot] = true;
                            params[slot].ty
                        }
                        None => env.arena.any,
                    },
                    None => {
                        while next_pos < assigned.len() && assigned[next_pos] {
                            next_pos += 1;
                        }
                        if next_pos < params.len() {
                            assigned[next_pos] = true;
                            let ty = params[next_pos].ty;
                            next_pos += 1;
                            ty
                        } else {
                            env.arena.any
                        }
                    }
                })
                .collect();
            return Some(out);
        }
    }
    expected_call_param_types(env, resolved, call_id, callee_ty, args.len())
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
    let Some(&TypeNode::Fn {
        params: ref exp_params,
        ret: exp_ret,
    }) = env.arena.get(peel_mu_head(&env.arena, exp_ty))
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
    if let Some(chosen) = select_unique_overload_arm(env, inputs, set_id, exp_params, exp_ret) {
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
